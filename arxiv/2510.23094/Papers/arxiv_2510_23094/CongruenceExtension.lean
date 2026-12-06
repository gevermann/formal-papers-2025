module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaohao Liu, Heyan Wang, Wenjuan Chen, "The
   completeness and congruences of quasi-Boolean algebras", arXiv:2510.23094v1,
   https://arxiv.org/abs/2510.23094. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.BooleanSubalgebra
public import Papers.arxiv_2510_23094.Preliminaries

import Mathlib.Order.SymmDiff

/-!
# Subalgebras and the Congruence Extension Property of Quasi-Boolean Algebras

This module formalizes the first part of Section 5 (lines 548–624) of Xiaohao Liu, Heyan Wang, and
Wenjuan Chen, *The completeness and congruences of quasi-Boolean algebras* (`arXiv:2510.23094v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_23094.QBSubalgebra`, `Papers.arxiv_2510_23094.QBHom.rangeSubalgebra`,
  `Papers.arxiv_2510_23094.QBEmbedding.equivRange`,
  `Papers.arxiv_2510_23094.regularQBSubalgebra`,
  `Papers.arxiv_2510_23094.QBSubalgebra.orderIsoBooleanSubalgebra`: subalgebras of a
  quasi-Boolean algebra, complete lattice structure, range subalgebras, regular subalgebra, and
  order isomorphism with `BooleanSubalgebra` on Boolean algebras.
* `Papers.arxiv_2510_23094.QBCon.restrict`, `Papers.arxiv_2510_23094.QBIso.conEquiv`,
  `Papers.arxiv_2510_23094.HasCEP`: congruence restriction $\theta^{\mathbf{D}} \cap D_0^2$,
  transport along `QB`-isomorphisms, and the congruence extension property predicate.
* `Papers.arxiv_2510_23094.booleanExtendCon`,
  `Papers.arxiv_2510_23094.booleanAlgebra_exists_congruence_extension`,
  `Papers.arxiv_2510_23094.hasCEP_booleanVariety`,
  `Papers.arxiv_2510_23094.flatExtendCon`,
  `Papers.arxiv_2510_23094.flat_exists_congruence_extension`,
  `Papers.arxiv_2510_23094.hasCEP_flatVariety`: explicit congruence extensions and the CEP for
  $\mathbb{B}$ and $\mathbb{FQB}$.
* `Papers.arxiv_2510_23094.quotChiConOf`, `Papers.arxiv_2510_23094.quotTauConOf`,
  `Papers.arxiv_2510_23094.exists_quotChi_quotTau_congruences`,
  `Papers.arxiv_2510_23094.chiCon_restrict`, `Papers.arxiv_2510_23094.tauCon_restrict`,
  `Papers.arxiv_2510_23094.quotChiSubalgebraEmbedding`,
  `Papers.arxiv_2510_23094.quotTauSubalgebraEmbedding`: subdirect congruence decomposition,
  restriction of $\chi$ and $\tau$, and quotient subalgebra embeddings.
* `Papers.arxiv_2510_23094.qbExtendCon`,
  `Papers.arxiv_2510_23094.qb_exists_congruence_extension`,
  `Papers.arxiv_2510_23094.hasCEP_qbVariety`,
  `Papers.arxiv_2510_23094.qb4SubalgebraQB6`, `Papers.arxiv_2510_23094.quotChiQB6IsoQB2`,
  `Papers.arxiv_2510_23094.quotTauQB6IsoF5`, `Papers.arxiv_2510_23094.qb6EmbeddingQB2ProdF5`,
  `Papers.arxiv_2510_23094.example51ExtendedCon`: the CEP for $\mathbb{QB}$ and concrete
  congruence extension on $\mathbf{4} \le \mathbf{6} \hookrightarrow \mathbf{2} \times
  \mathbf{F}_5$.

## Source correspondence

* Section 5 intro (lines 550–553): `QBSubalgebra`, `QBCon.restrict`, `HasCEP`.
* Lemma 5.1 (lines 555–557): `booleanExtendCon`,
  `booleanAlgebra_exists_congruence_extension`, `booleanSubalgebra_exists_congruence_extension`,
  `hasCEP_booleanVariety`.
* Lemma 5.2 (lines 561–567): `flatExtendCon`,
  `flat_exists_congruence_extension`, `hasCEP_flatVariety`.
* Lemma 5.3 (lines 570–576): `quotChiConOf`, `quotTauConOf`,
  `comap_subdirectEmbedding_quotChiConOf_prod_quotTauConOf`, `exists_quotChi_quotTau_congruences`.
* Lemma 5.4 (lines 578–584): `chiCon_restrict`, `tauCon_restrict`.
* Lemma 5.5 (lines 586–592): `quotChiSubalgebraEmbedding`,
  `quotChiSubalgebra`, `quotTauSubalgebraEmbedding`, `quotTauSubalgebra`.
* Theorem 5.1 (lines 594–601): `qbExtendCon`, `qb_exists_congruence_extension`,
  `hasCEP_qbVariety`.
* Example 5.1 (lines 606–623): `qb4SubalgebraQB6`, `quotChiQB6IsoQB2`,
  `quotTauQB6IsoF5`, `qb6EmbeddingQB2ProdF5`, `example51Theta1Prime`, `example51Theta2Prime`,
  `example51ExtendedCon`, `example51ProdCon_restrict`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_23094

open scoped symmDiff

universe u v w

/-! ### 1. Subalgebras of quasi-Boolean algebras -/

/-- A subalgebra of a quasi-Boolean algebra `Q` is a subset containing `⊥` and closed under join
`⊔`, meet `⊓`, and complement `ᶜ` (hence also containing `⊤ = ⊥ᶜ`). -/
structure QBSubalgebra (Q : Type*) [QuasiBooleanAlgebra Q] where
  /-- The underlying carrier set of the subalgebra. -/
  carrier : Set Q
  /-- Closure under join `⊔`. -/
  sup_mem' : ∀ {x y : Q}, x ∈ carrier → y ∈ carrier → x ⊔ y ∈ carrier
  /-- Closure under meet `⊓`. -/
  inf_mem' : ∀ {x y : Q}, x ∈ carrier → y ∈ carrier → x ⊓ y ∈ carrier
  /-- Closure under complement `ᶜ`. -/
  compl_mem' : ∀ {x : Q}, x ∈ carrier → xᶜ ∈ carrier
  /-- Containment of the bottom constant `⊥`. -/
  bot_mem' : (⊥ : Q) ∈ carrier

namespace QBSubalgebra
section Basic
variable {Q : Type*} [QuasiBooleanAlgebra Q]

/-- `SetLike` instance identifying a `QBSubalgebra Q` with its carrier subset of `Q`. -/
instance instSetLike : SetLike (QBSubalgebra Q) Q where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr

/-- Partial order on `QBSubalgebra Q` given by carrier inclusion. -/
instance instPartialOrder : PartialOrder (QBSubalgebra Q) := .ofSetLike (QBSubalgebra Q)

/-- Two subalgebras are equal if and only if they contain the same elements. -/
@[ext] theorem ext {S₁ S₂ : QBSubalgebra Q} (h : ∀ x : Q, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

theorem mem_carrier {S : QBSubalgebra Q} {x : Q} : x ∈ S.carrier ↔ x ∈ S := Iff.rfl
@[simp] theorem mem_mk (s : Set Q) (hsup hinf hcompl hbot) {x : Q} :
    x ∈ (⟨s, hsup, hinf, hcompl, hbot⟩ : QBSubalgebra Q) ↔ x ∈ s := Iff.rfl
@[simp, norm_cast] theorem coe_mk (s : Set Q) (hsup hinf hcompl hbot) :
    ((⟨s, hsup, hinf, hcompl, hbot⟩ : QBSubalgebra Q) : Set Q) = s := rfl

/-- A subalgebra is closed under join `⊔`. -/
theorem sup_mem {S : QBSubalgebra Q} {x y : Q} (hx : x ∈ S) (hy : y ∈ S) : x ⊔ y ∈ S :=
  S.sup_mem' hx hy

/-- A subalgebra is closed under meet `⊓`. -/
theorem inf_mem {S : QBSubalgebra Q} {x y : Q} (hx : x ∈ S) (hy : y ∈ S) : x ⊓ y ∈ S :=
  S.inf_mem' hx hy

/-- A subalgebra is closed under complement `ᶜ`. -/
theorem compl_mem {S : QBSubalgebra Q} {x : Q} (hx : x ∈ S) : xᶜ ∈ S := S.compl_mem' hx

@[simp, grind =] theorem compl_mem_iff {S : QBSubalgebra Q} {x : Q} : xᶜ ∈ S ↔ x ∈ S :=
  ⟨fun h ↦ by simpa using S.compl_mem h, S.compl_mem⟩

/-- Every subalgebra contains `⊥`. -/
@[simp, grind .] theorem bot_mem (S : QBSubalgebra Q) : (⊥ : Q) ∈ S := S.bot_mem'

/-- Every subalgebra contains `⊤` since `⊤ = ⊥ᶜ`. -/
@[simp, grind .] theorem top_mem (S : QBSubalgebra Q) : (⊤ : Q) ∈ S :=
  compl_bot_eq_top (Q := Q) ▸ S.compl_mem S.bot_mem

/-- Decidable membership in `S` inherited from decidability on `S.carrier`. -/
instance instDecidablePredMem (S : QBSubalgebra Q) [h : DecidablePred (· ∈ S.carrier)] :
    DecidablePred (· ∈ S) := h

/-- The largest subalgebra `⊤` with carrier `Set.univ`. -/
instance instTop : Top (QBSubalgebra Q) where
  top := ⟨Set.univ, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ ↦ trivial, trivial⟩

/-- The smallest subalgebra `⊥` generated by the constants `{⊥, ⊤}`. -/
instance instBot : Bot (QBSubalgebra Q) where
  bot :=
    { carrier := {⊥, ⊤}
      sup_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
      inf_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
      compl_mem' := by rintro _ (rfl | rfl) <;> simp
      bot_mem' := Or.inl rfl }

/-- Binary intersection of two subalgebras. -/
instance instMin : Min (QBSubalgebra Q) where
  min S₁ S₂ :=
    { carrier := S₁ ∩ S₂
      sup_mem' hx hy := ⟨S₁.sup_mem hx.1 hy.1, S₂.sup_mem hx.2 hy.2⟩
      inf_mem' hx hy := ⟨S₁.inf_mem hx.1 hy.1, S₂.inf_mem hx.2 hy.2⟩
      compl_mem' hx := ⟨S₁.compl_mem hx.1, S₂.compl_mem hx.2⟩
      bot_mem' := ⟨S₁.bot_mem, S₂.bot_mem⟩ }

/-- Arbitrary intersection of a set of subalgebras. -/
instance instInfSet : InfSet (QBSubalgebra Q) where
  sInf 𝒮 :=
    { carrier := ⋂ S ∈ 𝒮, (S : Set Q)
      sup_mem' hx hy := Set.mem_iInter₂.mpr fun S hS ↦
        S.sup_mem (Set.mem_iInter₂.mp hx S hS) (Set.mem_iInter₂.mp hy S hS)
      inf_mem' hx hy := Set.mem_iInter₂.mpr fun S hS ↦
        S.inf_mem (Set.mem_iInter₂.mp hx S hS) (Set.mem_iInter₂.mp hy S hS)
      compl_mem' hx := Set.mem_iInter₂.mpr fun S hS ↦
        S.compl_mem (Set.mem_iInter₂.mp hx S hS)
      bot_mem' := Set.mem_iInter₂.mpr fun S _ ↦ S.bot_mem }

/-- Default subalgebra `⊥`. -/
instance instInhabited : Inhabited (QBSubalgebra Q) := ⟨⊥⟩

@[simp, norm_cast] theorem coe_top : ((⊤ : QBSubalgebra Q) : Set Q) = Set.univ := rfl
@[simp, norm_cast] theorem coe_bot : ((⊥ : QBSubalgebra Q) : Set Q) = {⊥, ⊤} := rfl
@[simp, norm_cast] theorem coe_inf (S₁ S₂ : QBSubalgebra Q) :
    ((S₁ ⊓ S₂ : QBSubalgebra Q) : Set Q) = (S₁ : Set Q) ∩ S₂ := rfl
@[simp, norm_cast] theorem coe_sInf (𝒮 : Set (QBSubalgebra Q)) :
    ((sInf 𝒮 : QBSubalgebra Q) : Set Q) = ⋂ S ∈ 𝒮, (S : Set Q) := rfl
@[simp] theorem mem_top (x : Q) : x ∈ (⊤ : QBSubalgebra Q) := trivial
@[simp] theorem mem_bot {x : Q} : x ∈ (⊥ : QBSubalgebra Q) ↔ x = ⊥ ∨ x = ⊤ := Iff.rfl
@[simp] theorem mem_inf {S₁ S₂ : QBSubalgebra Q} {x : Q} : x ∈ S₁ ⊓ S₂ ↔ x ∈ S₁ ∧ x ∈ S₂ :=
  Iff.rfl
@[simp] theorem mem_sInf {𝒮 : Set (QBSubalgebra Q)} {x : Q} :
    x ∈ sInf 𝒮 ↔ ∀ S ∈ 𝒮, x ∈ S := by rw [← SetLike.mem_coe, coe_sInf, Set.mem_iInter₂]; rfl

/-- Subalgebras of a quasi-Boolean algebra form a complete lattice under inclusion. -/
instance instCompleteLattice : CompleteLattice (QBSubalgebra Q) where
  __ := completeLatticeOfInf (QBSubalgebra Q) fun _ ↦
    IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf
  bot := ⊥; bot_le S _ hx := hx.elim (fun h ↦ h ▸ S.bot_mem) (fun h ↦ h ▸ S.top_mem)
  top := ⊤; le_top _ _ _ := trivial
  inf := (· ⊓ ·); inf_le_left _ _ _ h := h.1; inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩

/-- Inherited join operation on the subtype of a subalgebra. -/
instance instMaxCoe (S : QBSubalgebra Q) : Max S :=
  ⟨fun x y ↦ ⟨(x : Q) ⊔ (y : Q), S.sup_mem x.2 y.2⟩⟩

/-- Inherited meet operation on the subtype of a subalgebra. -/
instance instMinCoe (S : QBSubalgebra Q) : Min S :=
  ⟨fun x y ↦ ⟨(x : Q) ⊓ (y : Q), S.inf_mem x.2 y.2⟩⟩

/-- Inherited complement operation on the subtype of a subalgebra. -/
instance instComplCoe (S : QBSubalgebra Q) : Compl S := ⟨fun x ↦ ⟨(x : Q)ᶜ, S.compl_mem x.2⟩⟩

/-- Inherited bottom element on the subtype of a subalgebra. -/
instance instBotCoe (S : QBSubalgebra Q) : Bot S := ⟨⟨⊥, S.bot_mem⟩⟩

/-- Inherited top element on the subtype of a subalgebra. -/
instance instTopCoe (S : QBSubalgebra Q) : Top S := ⟨⟨⊤, S.top_mem⟩⟩

@[simp, norm_cast, grind =] theorem val_sup (S : QBSubalgebra Q) (x y : S) :
    ((x ⊔ y : S) : Q) = (x : Q) ⊔ (y : Q) := rfl
@[simp, norm_cast, grind =] theorem val_inf (S : QBSubalgebra Q) (x y : S) :
    ((x ⊓ y : S) : Q) = (x : Q) ⊓ (y : Q) := rfl
@[simp, norm_cast, grind =] theorem val_compl (S : QBSubalgebra Q) (x : S) :
    ((xᶜ : S) : Q) = (x : Q)ᶜ := rfl
@[simp, norm_cast] theorem val_bot (S : QBSubalgebra Q) : ((⊥ : S) : Q) = ⊥ := rfl
@[simp, norm_cast] theorem val_top (S : QBSubalgebra Q) : ((⊤ : S) : Q) = ⊤ := rfl
@[simp] theorem mk_sup_mk {S : QBSubalgebra Q} (x y : Q) (hx : x ∈ S) (hy : y ∈ S) :
    (⟨x, hx⟩ : S) ⊔ ⟨y, hy⟩ = ⟨x ⊔ y, S.sup_mem hx hy⟩ := rfl
@[simp] theorem mk_inf_mk {S : QBSubalgebra Q} (x y : Q) (hx : x ∈ S) (hy : y ∈ S) :
    (⟨x, hx⟩ : S) ⊓ ⟨y, hy⟩ = ⟨x ⊓ y, S.inf_mem hx hy⟩ := rfl
@[simp] theorem compl_mk {S : QBSubalgebra Q} (x : Q) (hx : x ∈ S) :
    (⟨x, hx⟩ : S)ᶜ = ⟨xᶜ, S.compl_mem hx⟩ := rfl
@[simp] theorem mk_bot (S : QBSubalgebra Q) : (⟨⊥, S.bot_mem⟩ : S) = ⊥ := rfl
@[simp] theorem mk_top (S : QBSubalgebra Q) : (⟨⊤, S.top_mem⟩ : S) = ⊤ := rfl

/-- Every subalgebra `S` of a quasi-Boolean algebra `Q` inherits a canonical `QuasiBooleanAlgebra`
structure with operations restricted from `Q`. -/
instance instQuasiBooleanAlgebra (S : QBSubalgebra Q) : QuasiBooleanAlgebra S where
  sup_comm _ _ := Subtype.ext (QuasiLattice.sup_comm _ _)
  inf_comm _ _ := Subtype.ext (QuasiLattice.inf_comm _ _)
  sup_assoc _ _ _ := Subtype.ext (QuasiLattice.sup_assoc _ _ _)
  inf_assoc _ _ _ := Subtype.ext (QuasiLattice.inf_assoc _ _ _)
  sup_inf_self _ _ := Subtype.ext (QuasiLattice.sup_inf_self _ _)
  inf_sup_self _ _ := Subtype.ext (QuasiLattice.inf_sup_self _ _)
  sup_sup_idem_right _ _ := Subtype.ext (QuasiLattice.sup_sup_idem_right _ _)
  inf_inf_idem_right _ _ := Subtype.ext (QuasiLattice.inf_inf_idem_right _ _)
  sup_self_eq_inf_self _ := Subtype.ext (QuasiLattice.sup_self_eq_inf_self _)
  sup_inf_left _ _ _ := Subtype.ext (DistribQuasiLattice.sup_inf_left _ _ _)
  inf_sup_left _ _ _ := Subtype.ext (DistribQuasiLattice.inf_sup_left _ _ _)
  sup_top _ := Subtype.ext (QuasiBooleanAlgebra.sup_top _)
  inf_bot _ := Subtype.ext (QuasiBooleanAlgebra.inf_bot _)
  sup_compl _ := Subtype.ext (QuasiBooleanAlgebra.sup_compl _)
  inf_compl _ := Subtype.ext (QuasiBooleanAlgebra.inf_compl _)
  compl_inf_self _ := Subtype.ext (QuasiBooleanAlgebra.compl_inf_self _)
  compl_compl _ := Subtype.ext (QuasiBooleanAlgebra.compl_compl _)

/-- Canonical `QB`-embedding of a subalgebra `S` into its ambient algebra `Q`. -/
@[expose] def subtype (S : QBSubalgebra Q) : QBEmbedding S Q :=
  ⟨⟨Subtype.val, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩, Subtype.coe_injective⟩

@[simp, grind =] theorem subtype_apply (S : QBSubalgebra Q) (x : S) : S.subtype x = (x : Q) := rfl

/-- Canonical `QB`-embedding between nested subalgebras `S₁ ≤ S₂`. -/
@[expose] def inclusion {S₁ S₂ : QBSubalgebra Q} (h : S₁ ≤ S₂) : QBEmbedding S₁ S₂ :=
  ⟨⟨Set.inclusion h, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩, Set.inclusion_injective h⟩

@[simp, grind =] theorem coe_inclusion_apply {S₁ S₂ : QBSubalgebra Q} (h : S₁ ≤ S₂) (x : S₁) :
    (inclusion h x : Q) = (x : Q) := rfl

variable (Q) in
/-- Canonical `QB`-isomorphism between `(⊤ : QBSubalgebra Q)` and `Q`. -/
@[expose] def topIso : QBIso (⊤ : QBSubalgebra Q) Q :=
  ⟨Equiv.Set.univ Q, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩

@[simp, grind =] theorem topIso_apply (x : (⊤ : QBSubalgebra Q)) : topIso Q x = (x : Q) := rfl
@[simp, grind =] theorem coe_topIso_symm_apply (x : Q) : ((topIso Q).symm x : Q) = x := rfl

/-- Regularity in a subalgebra coincides with regularity in the ambient algebra. -/
theorem isRegular_iff_coe {S : QBSubalgebra Q} {x : S} : IsRegular x ↔ IsRegular (x : Q) :=
  (S.subtype.map_isRegular_iff).symm

/-- Irregularity in a subalgebra coincides with irregularity in the ambient algebra. -/
theorem isIrregular_iff_coe {S : QBSubalgebra Q} {x : S} : IsIrregular x ↔ IsIrregular (x : Q) :=
  (S.subtype.map_isIrregular_iff).symm

/-- The canonical quasi-order on a subalgebra coincides with the ambient quasi-order. -/
@[grind =] theorem qle_iff_coe {S : QBSubalgebra Q} {x y : S} : qle x y ↔ qle (x : Q) (y : Q) :=
  (S.subtype.map_qle_iff).symm

/-- A subalgebra `S` is flat if and only if the ambient quasi-Boolean algebra `Q` is flat. -/
theorem isFlat_iff_ambient (S : QBSubalgebra Q) : IsFlat S ↔ IsFlat Q := by
  rw [isFlat_iff, isFlat_iff, Subtype.ext_iff, S.val_top, S.val_bot]

/-- Every subalgebra of a flat quasi-Boolean algebra is flat. -/
theorem isFlat_of_isFlat (S : QBSubalgebra Q) (hQ : IsFlat Q) : IsFlat S :=
  (S.isFlat_iff_ambient).mpr hQ

/-- Direct product of two subalgebras as a subalgebra of `Q₁ × Q₂`. -/
@[expose] def prod {Q₁ Q₂ : Type*} [QuasiBooleanAlgebra Q₁] [QuasiBooleanAlgebra Q₂]
    (S₁ : QBSubalgebra Q₁) (S₂ : QBSubalgebra Q₂) : QBSubalgebra (Q₁ × Q₂) where
  carrier := (S₁ : Set Q₁) ×ˢ (S₂ : Set Q₂)
  sup_mem' hx hy := ⟨S₁.sup_mem hx.1 hy.1, S₂.sup_mem hx.2 hy.2⟩
  inf_mem' hx hy := ⟨S₁.inf_mem hx.1 hy.1, S₂.inf_mem hx.2 hy.2⟩
  compl_mem' hx := ⟨S₁.compl_mem hx.1, S₂.compl_mem hx.2⟩
  bot_mem' := ⟨S₁.bot_mem, S₂.bot_mem⟩

@[simp, grind =] theorem mem_prod_iff {Q₁ Q₂ : Type*} [QuasiBooleanAlgebra Q₁]
    [QuasiBooleanAlgebra Q₂] {S₁ : QBSubalgebra Q₁} {S₂ : QBSubalgebra Q₂} {p : Q₁ × Q₂} :
    p ∈ S₁.prod S₂ ↔ p.1 ∈ S₁ ∧ p.2 ∈ S₂ := Iff.rfl

/-- Canonical `QB`-isomorphism between `S₁ × S₂` and `S₁.prod S₂`. -/
@[expose] def prodIso {Q₁ Q₂ : Type*} [QuasiBooleanAlgebra Q₁] [QuasiBooleanAlgebra Q₂]
    (S₁ : QBSubalgebra Q₁) (S₂ : QBSubalgebra Q₂) : QBIso (S₁ × S₂) (S₁.prod S₂) :=
  ⟨⟨fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩, fun q ↦ (⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩),
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩

@[simp, grind =] theorem coe_prodIso_apply {Q₁ Q₂ : Type*} [QuasiBooleanAlgebra Q₁]
    [QuasiBooleanAlgebra Q₂] (S₁ : QBSubalgebra Q₁) (S₂ : QBSubalgebra Q₂) (p : S₁ × S₂) :
    (prodIso S₁ S₂ p : Q₁ × Q₂) = ((p.1 : Q₁), (p.2 : Q₂)) := rfl

end Basic

section Boolean
variable {B : Type*} [BooleanAlgebra B]

/-- A subalgebra of a Boolean algebra is closed under relative complement `\`. -/
theorem sdiff_mem (S : QBSubalgebra B) {x y : B} (hx : x ∈ S) (hy : y ∈ S) : x \ y ∈ S := by
  rw [sdiff_eq]; exact S.inf_mem hx (S.compl_mem hy)

/-- A subalgebra of a Boolean algebra is closed under Heyting implication `⇨`. -/
theorem himp_mem (S : QBSubalgebra B) {x y : B} (hx : x ∈ S) (hy : y ∈ S) : x ⇨ y ∈ S := by
  rw [himp_eq]; exact S.sup_mem hy (S.compl_mem hx)

/-- Inherited relative complement on a subalgebra of a Boolean algebra. -/
instance instSDiffCoe (S : QBSubalgebra B) : SDiff S :=
  ⟨fun x y ↦ ⟨(x : B) \ (y : B), S.sdiff_mem x.2 y.2⟩⟩

/-- Inherited Heyting implication on a subalgebra of a Boolean algebra. -/
instance instHImpCoe (S : QBSubalgebra B) : HImp S :=
  ⟨fun x y ↦ ⟨(x : B) ⇨ (y : B), S.himp_mem x.2 y.2⟩⟩

@[simp, norm_cast] theorem val_sdiff (S : QBSubalgebra B) (x y : S) :
    ((x \ y : S) : B) = (x : B) \ (y : B) := rfl
@[simp, norm_cast] theorem val_himp (S : QBSubalgebra B) (x y : S) :
    ((x ⇨ y : S) : B) = (x : B) ⇨ (y : B) := rfl

/-- Inherited partial order on a subalgebra of a Boolean algebra. -/
instance instPartialOrderCoe (S : QBSubalgebra B) : PartialOrder S :=
  PartialOrder.lift Subtype.val Subtype.coe_injective

/-- Every `QBSubalgebra` of a Boolean algebra inherits a compatible `BooleanAlgebra` structure. -/
instance instBooleanAlgebra (S : QBSubalgebra B) : BooleanAlgebra S :=
  Subtype.coe_injective.booleanAlgebra _ .rfl .rfl (val_sup S) (val_inf S) (val_top S) (val_bot S)
    (val_compl S) (val_sdiff S) (val_himp S)

/-- A subalgebra of a Boolean algebra is closed under symmetric difference `∆`. -/
theorem symmDiff_mem (S : QBSubalgebra B) {x y : B} (hx : x ∈ S) (hy : y ∈ S) : x ∆ y ∈ S := by
  rw [symmDiff_def]; exact S.sup_mem (S.sdiff_mem hx hy) (S.sdiff_mem hy hx)

@[simp, norm_cast, grind =] theorem val_symmDiff (S : QBSubalgebra B) (x y : S) :
    ((x ∆ y : S) : B) = (x : B) ∆ (y : B) := rfl

/-- Convert a `QBSubalgebra B` of a Boolean algebra `B` to a Mathlib `BooleanSubalgebra B`. -/
@[expose] def toBooleanSubalgebra (S : QBSubalgebra B) : _root_.BooleanSubalgebra B where
  carrier := S
  supClosed' _ hx _ hy := S.sup_mem hx hy; infClosed' _ hx _ hy := S.inf_mem hx hy
  compl_mem' hx := S.compl_mem hx; bot_mem' := S.bot_mem

@[simp] theorem coe_toBooleanSubalgebra (S : QBSubalgebra B) :
    (S.toBooleanSubalgebra : Set B) = S := rfl
@[simp] theorem mem_toBooleanSubalgebra {S : QBSubalgebra B} {x : B} :
    x ∈ S.toBooleanSubalgebra ↔ x ∈ S := Iff.rfl

end Boolean
end QBSubalgebra

/-- Convert a Mathlib `BooleanSubalgebra B` to a `QBSubalgebra B`. -/
@[expose] def BooleanSubalgebra.toQBSubalgebra {B : Type*} [BooleanAlgebra B]
    (L : _root_.BooleanSubalgebra B) : QBSubalgebra B :=
  ⟨L, L.sup_mem, L.inf_mem, L.compl_mem, L.bot_mem⟩

@[simp] theorem BooleanSubalgebra.coe_toQBSubalgebra {B : Type*} [BooleanAlgebra B]
    (L : _root_.BooleanSubalgebra B) : (BooleanSubalgebra.toQBSubalgebra L : Set B) = L := rfl
@[simp] theorem BooleanSubalgebra.mem_toQBSubalgebra {B : Type*} [BooleanAlgebra B]
    {L : _root_.BooleanSubalgebra B} {x : B} :
    x ∈ BooleanSubalgebra.toQBSubalgebra L ↔ x ∈ L := Iff.rfl

/-- Canonical `QB`-embedding of a `BooleanSubalgebra B` into `B`. -/
@[expose] def BooleanSubalgebra.qbSubtype {B : Type*} [BooleanAlgebra B]
    (L : _root_.BooleanSubalgebra B) : QBEmbedding L B :=
  ⟨⟨Subtype.val, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩, Subtype.coe_injective⟩

@[simp, grind =] theorem BooleanSubalgebra.qbSubtype_apply {B : Type*} [BooleanAlgebra B]
    (L : _root_.BooleanSubalgebra B) (x : L) : BooleanSubalgebra.qbSubtype L x = (x : B) := rfl

/-- Canonical `QB`-isomorphism between a `BooleanSubalgebra B` and its `QBSubalgebra B`
counterpart. -/
@[expose] def BooleanSubalgebra.isoToQBSubalgebra {B : Type*} [BooleanAlgebra B]
    (L : _root_.BooleanSubalgebra B) : QBIso L (BooleanSubalgebra.toQBSubalgebra L) :=
  ⟨Equiv.refl _, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩

@[simp, grind =] theorem BooleanSubalgebra.val_isoToQBSubalgebra_apply {B : Type*}
    [BooleanAlgebra B] (L : _root_.BooleanSubalgebra B) (x : L) :
    ((BooleanSubalgebra.isoToQBSubalgebra L x : BooleanSubalgebra.toQBSubalgebra L) : B) =
      (x : B) := rfl

/-- Order isomorphism between `QBSubalgebra B` and Mathlib's `BooleanSubalgebra B` on any Boolean
algebra `B`. -/
@[expose] def QBSubalgebra.orderIsoBooleanSubalgebra (B : Type*) [BooleanAlgebra B] :
    QBSubalgebra B ≃o _root_.BooleanSubalgebra B where
  toFun := QBSubalgebra.toBooleanSubalgebra; invFun := BooleanSubalgebra.toQBSubalgebra
  left_inv _ := QBSubalgebra.ext fun _ ↦ Iff.rfl
  right_inv _ := _root_.BooleanSubalgebra.ext fun _ ↦ Iff.rfl
  map_rel_iff' := Iff.rfl

/-- The regular elements $\mathscr{R}(Q)$ of `Q` bundled as a `QBSubalgebra Q`. -/
@[expose] def regularQBSubalgebra (Q : Type*) [QuasiBooleanAlgebra Q] : QBSubalgebra Q :=
  ⟨regularSet Q, fun _ _ ↦ isRegular_sup _ _, fun _ _ ↦ isRegular_inf _ _,
    fun hx ↦ hx.compl, isRegular_bot⟩

@[simp, norm_cast] theorem coe_regularQBSubalgebra (Q : Type*) [QuasiBooleanAlgebra Q] :
    (regularQBSubalgebra Q : Set Q) = regularSet Q := rfl
@[simp, grind =] theorem mem_regularQBSubalgebra {Q : Type*} [QuasiBooleanAlgebra Q] {x : Q} :
    x ∈ regularQBSubalgebra Q ↔ IsRegular x := Iff.rfl

/-- Canonical `QB`-isomorphism between `regularQBSubalgebra Q` and `RegularSubalgebra Q`. -/
@[expose] def regularQBSubalgebraIso (Q : Type*) [QuasiBooleanAlgebra Q] :
    QBIso (regularQBSubalgebra Q) (RegularSubalgebra Q) :=
  ⟨⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.val, x.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩

@[simp, grind =] theorem coe_regularQBSubalgebraIso_apply {Q : Type*} [QuasiBooleanAlgebra Q]
    (x : regularQBSubalgebra Q) : (regularQBSubalgebraIso Q x : Q) = (x : Q) := rfl

namespace QBHom
section Subalgebra
variable {Q₁ Q₂ : Type*} [QuasiBooleanAlgebra Q₁] [QuasiBooleanAlgebra Q₂]

/-- Preimage of a subalgebra along a `QB`-homomorphism. -/
@[expose] def comapSubalgebra (f : QBHom Q₁ Q₂) (S : QBSubalgebra Q₂) : QBSubalgebra Q₁ where
  carrier := f ⁻¹' S
  sup_mem' hx hy := by change f (_ ⊔ _) ∈ S; rw [f.map_sup]; exact S.sup_mem hx hy
  inf_mem' hx hy := by change f (_ ⊓ _) ∈ S; rw [f.map_inf]; exact S.inf_mem hx hy
  compl_mem' hx := by change f _ᶜ ∈ S; rw [f.map_compl]; exact S.compl_mem hx
  bot_mem' := by change f ⊥ ∈ S; rw [f.map_bot]; exact S.bot_mem

@[simp, grind =] theorem mem_comapSubalgebra {f : QBHom Q₁ Q₂} {S : QBSubalgebra Q₂} {x : Q₁} :
    x ∈ f.comapSubalgebra S ↔ f x ∈ S := Iff.rfl

/-- The range of a `QB`-homomorphism `f : QBHom Q₁ Q₂` as a subalgebra of `Q₂`. -/
@[expose] def rangeSubalgebra (f : QBHom Q₁ Q₂) : QBSubalgebra Q₂ where
  carrier := Set.range f
  sup_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x ⊔ y, f.map_sup x y⟩
  inf_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x ⊓ y, f.map_inf x y⟩
  compl_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨xᶜ, f.map_compl x⟩
  bot_mem' := ⟨⊥, f.map_bot⟩

@[simp, norm_cast] theorem coe_rangeSubalgebra (f : QBHom Q₁ Q₂) :
    (f.rangeSubalgebra : Set Q₂) = Set.range f := rfl
@[simp, grind =] theorem mem_rangeSubalgebra {f : QBHom Q₁ Q₂} {y : Q₂} :
    y ∈ f.rangeSubalgebra ↔ ∃ x : Q₁, f x = y := Iff.rfl

/-- Decidable membership in `f.rangeSubalgebra` when `Q₁` is finite and `Q₂` has decidable
equality. -/
instance instDecidableMemRangeSubalgebra [Fintype Q₁] [DecidableEq Q₂] (f : QBHom Q₁ Q₂) :
    DecidablePred (· ∈ f.rangeSubalgebra) :=
  fun _ ↦ Fintype.decidableExistsFintype

/-- Restriction of the codomain of a `QB`-homomorphism `f` to its range subalgebra. -/
@[expose] def rangeRestrict (f : QBHom Q₁ Q₂) : QBHom Q₁ f.rangeSubalgebra :=
  ⟨fun x ↦ ⟨f x, ⟨x, rfl⟩⟩, fun x y ↦ Subtype.ext (f.map_sup x y),
    fun x y ↦ Subtype.ext (f.map_inf x y), fun x ↦ Subtype.ext (f.map_compl x),
    Subtype.ext f.map_bot⟩

@[simp, grind =] theorem coe_rangeRestrict_apply (f : QBHom Q₁ Q₂) (x : Q₁) :
    (f.rangeRestrict x : Q₂) = f x := rfl
theorem surjective_rangeRestrict (f : QBHom Q₁ Q₂) : Function.Surjective f.rangeRestrict := by
  rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩

end Subalgebra
end QBHom

/-- Any `QB`-embedding `e : QBEmbedding Q₁ Q₂` induces a `QB`-isomorphism onto its range
subalgebra `e.toQBHom.rangeSubalgebra`. -/
@[expose] noncomputable def QBEmbedding.equivRange {Q₁ Q₂ : Type*} [QuasiBooleanAlgebra Q₁]
    [QuasiBooleanAlgebra Q₂] (e : QBEmbedding Q₁ Q₂) : QBIso Q₁ e.toQBHom.rangeSubalgebra :=
  QBIso.ofBijective (f := e.toQBHom.rangeRestrict)
    ⟨fun _ _ h ↦ e.injective (congrArg Subtype.val h), e.toQBHom.surjective_rangeRestrict⟩

@[simp, grind =] theorem QBEmbedding.coe_equivRange_apply {Q₁ Q₂ : Type*} [QuasiBooleanAlgebra Q₁]
    [QuasiBooleanAlgebra Q₂] (e : QBEmbedding Q₁ Q₂) (x : Q₁) :
    (e.equivRange x : Q₂) = e x := rfl

/-! ### 2. Congruence restriction, isomorphism transport, and the CEP predicate -/

namespace QBCon
section Restrict
variable {Q Q₁ Q₂ : Type*} [QuasiBooleanAlgebra Q] [QuasiBooleanAlgebra Q₁]
  [QuasiBooleanAlgebra Q₂]

/-- Restriction $\theta^{\mathbf{D}} \cap D_0^2$ of a congruence `θ` on `Q` to a subalgebra `S`. -/
@[expose] def restrict (S : QBSubalgebra Q) (θ : QBCon Q) : QBCon S := θ.comap S.subtype.toQBHom

theorem restrict_def (S : QBSubalgebra Q) (θ : QBCon Q) :
    θ.restrict S = θ.comap S.subtype.toQBHom := rfl
@[simp, grind =] theorem restrict_apply (S : QBSubalgebra Q) (θ : QBCon Q) (x y : S) :
    θ.restrict S x y ↔ θ (x : Q) (y : Q) := Iff.rfl
theorem restrict_eq_iff {S : QBSubalgebra Q} {θ : QBCon Q} {θ₀ : QBCon S} :
    θ.restrict S = θ₀ ↔ ∀ x y : S, θ (x : Q) (y : Q) ↔ θ₀ x y :=
  ⟨fun h _ _ ↦ h ▸ Iff.rfl, fun h ↦ QBCon.ext h⟩

@[simp] theorem restrict_bot (S : QBSubalgebra Q) : (⊥ : QBCon Q).restrict S = ⊥ :=
  QBCon.ext fun _ _ ↦ by rw [restrict_apply S]; exact Subtype.ext_iff.symm
@[simp] theorem restrict_top (S : QBSubalgebra Q) : (⊤ : QBCon Q).restrict S = ⊤ :=
  QBCon.ext fun _ _ ↦ by rw [restrict_apply S]; rfl
@[simp] theorem restrict_inf (S : QBSubalgebra Q) (θ₁ θ₂ : QBCon Q) :
    (θ₁ ⊓ θ₂).restrict S = θ₁.restrict S ⊓ θ₂.restrict S := rfl

/-- Restriction of a product congruence `θ₁.prod θ₂` to `S₁.prod S₂` coincides with the product of
the restricted congruences along `QBSubalgebra.prodIso`. -/
theorem comap_prodIso_restrict_prod (S₁ : QBSubalgebra Q₁) (S₂ : QBSubalgebra Q₂)
    (θ₁ : QBCon Q₁) (θ₂ : QBCon Q₂) :
    ((θ₁.prod θ₂).restrict (S₁.prod S₂)).comap (QBSubalgebra.prodIso S₁ S₂).toQBHom =
      (θ₁.restrict S₁).prod (θ₂.restrict S₂) := by ext p q; rfl

end Restrict
end QBCon

/-- Order isomorphism between congruence lattices `QBCon Q₁` and `QBCon Q₂` induced by a
`QB`-isomorphism `e : QBIso Q₁ Q₂`. -/
@[expose] def QBIso.conEquiv {Q₁ Q₂ : Type*} [QuasiBooleanAlgebra Q₁] [QuasiBooleanAlgebra Q₂]
    (e : QBIso Q₁ Q₂) : QBCon Q₁ ≃o QBCon Q₂ where
  toFun θ := θ.comap e.symm.toQBHom; invFun θ := θ.comap e.toQBHom
  left_inv θ := by ext x y; simp
  right_inv θ := by ext x y; simp
  map_rel_iff' {θ₁ θ₂} := by
    refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ h hxy⟩
    have h' : (θ₁.comap e.symm.toQBHom) (e x) (e y) := by simpa using hxy
    simpa using h h'

@[simp, grind =] theorem QBIso.conEquiv_apply {Q₁ Q₂ : Type*} [QuasiBooleanAlgebra Q₁]
    [QuasiBooleanAlgebra Q₂] (e : QBIso Q₁ Q₂) (θ : QBCon Q₁) (x y : Q₂) :
    e.conEquiv θ x y ↔ θ (e.symm x) (e.symm y) := Iff.rfl
@[simp, grind =] theorem QBIso.conEquiv_symm_apply {Q₁ Q₂ : Type*} [QuasiBooleanAlgebra Q₁]
    [QuasiBooleanAlgebra Q₂] (e : QBIso Q₁ Q₂) (θ : QBCon Q₂) (x y : Q₁) :
    e.conEquiv.symm θ x y ↔ θ (e x) (e y) := Iff.rfl
theorem QBIso.conEquiv_apply_map_iff {Q₁ Q₂ : Type*} [QuasiBooleanAlgebra Q₁]
    [QuasiBooleanAlgebra Q₂] (e : QBIso Q₁ Q₂) (θ : QBCon Q₁) (x y : Q₁) :
    e.conEquiv θ (e x) (e y) ↔ θ x y := by simp

/-- A class of quasi-Boolean algebras specified by `P` has the congruence extension property (CEP)
if for every algebra `D` satisfying `P`, every subalgebra `D₀` of `D`, and every congruence `θ₀` on
`D₀`, there exists a congruence `θ` on `D` whose restriction `θ.restrict D₀` equals `θ₀`. -/
@[expose] def HasCEP (P : ∀ (Q : Type u) [QuasiBooleanAlgebra Q], Prop) : Prop :=
  ∀ (D : Type u) [QuasiBooleanAlgebra D], P D →
    ∀ (D₀ : QBSubalgebra D) (θ₀ : QBCon D₀), ∃ θ : QBCon D, θ.restrict D₀ = θ₀

theorem hasCEP_def (P : ∀ (Q : Type u) [QuasiBooleanAlgebra Q], Prop) :
    HasCEP P = ∀ (D : Type u) [QuasiBooleanAlgebra D], P D →
      ∀ (D₀ : QBSubalgebra D) (θ₀ : QBCon D₀), ∃ θ : QBCon D, θ.restrict D₀ = θ₀ := rfl
@[grind =] theorem hasCEP_iff {P : ∀ (Q : Type u) [QuasiBooleanAlgebra Q], Prop} :
    HasCEP P ↔ ∀ (D : Type u) [QuasiBooleanAlgebra D], P D →
      ∀ (D₀ : QBSubalgebra D) (θ₀ : QBCon D₀), ∃ θ : QBCon D, θ.restrict D₀ = θ₀ := Iff.rfl

/-! ### 3. Congruence extension in Boolean algebras (Lemma 5.1) -/

section BooleanCEP

private theorem qbCon_symmDiff {α : Type*} [BooleanAlgebra α] (θ : QBCon α) {x y u v : α}
    (h₁ : θ x u) (h₂ : θ y v) : θ (x ∆ y) (u ∆ v) := by
  rw [symmDiff_eq, symmDiff_eq]
  exact θ.sup (θ.inf h₁ (θ.compl h₂)) (θ.inf h₂ (θ.compl h₁))

private theorem qbCon_iff_symmDiff_bot {α : Type*} [BooleanAlgebra α] (θ : QBCon α) (x y : α) :
    θ x y ↔ θ (x ∆ y) ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := qbCon_symmDiff θ h (θ.refl y); rwa [symmDiff_self] at h'
  · have h' := qbCon_symmDiff θ (θ.refl x) h
    rw [symmDiff_symmDiff_cancel_left, symmDiff_bot] at h'; exact θ.symm h'

private theorem symmDiff_sup_le_sup_symmDiff {α : Type*} [BooleanAlgebra α] (x₁ x₂ y₁ y₂ : α) :
    (x₁ ⊔ y₁) ∆ (x₂ ⊔ y₂) ≤ (x₁ ∆ x₂) ⊔ (y₁ ∆ y₂) := by
  rw [symmDiff_le_iff]; refine ⟨?_, ?_⟩
  · calc x₁ ⊔ y₁ ≤ ((x₁ ∆ x₂) ⊔ x₂) ⊔ ((y₁ ∆ y₂) ⊔ y₂) :=
          sup_le_sup (le_symmDiff_sup_right x₁ x₂) (le_symmDiff_sup_right y₁ y₂)
      _ = (x₂ ⊔ y₂) ⊔ ((x₁ ∆ x₂) ⊔ (y₁ ∆ y₂)) := by ac_rfl
  · calc x₂ ⊔ y₂ ≤ ((x₁ ∆ x₂) ⊔ x₁) ⊔ ((y₁ ∆ y₂) ⊔ y₁) :=
          sup_le_sup (le_symmDiff_sup_left x₁ x₂) (le_symmDiff_sup_left y₁ y₂)
      _ = (x₁ ⊔ y₁) ⊔ ((x₁ ∆ x₂) ⊔ (y₁ ∆ y₂)) := by ac_rfl

private theorem symmDiff_inf_le_sup_symmDiff {α : Type*} [BooleanAlgebra α] (x₁ x₂ y₁ y₂ : α) :
    (x₁ ⊓ y₁) ∆ (x₂ ⊓ y₂) ≤ (x₁ ∆ x₂) ⊔ (y₁ ∆ y₂) := by
  calc (x₁ ⊓ y₁) ∆ (x₂ ⊓ y₂)
      = (x₁ ⊓ y₁)ᶜ ∆ (x₂ ⊓ y₂)ᶜ := (compl_symmDiff_compl _ _).symm
    _ = (x₁ᶜ ⊔ y₁ᶜ) ∆ (x₂ᶜ ⊔ y₂ᶜ) := by rw [compl_inf_distrib, compl_inf_distrib]
    _ ≤ (x₁ᶜ ∆ x₂ᶜ) ⊔ (y₁ᶜ ∆ y₂ᶜ) := symmDiff_sup_le_sup_symmDiff _ _ _ _
    _ = (x₁ ∆ x₂) ⊔ (y₁ ∆ y₂) := by rw [compl_symmDiff_compl, compl_symmDiff_compl]

/-- Explicit least congruence on a Boolean algebra `B` extending a congruence `θ₀` on a subalgebra
`B₀`, relating `x` and `y` iff `x ∆ y` is bounded by some element `a ∈ B₀` in the `⊥`-class of
`θ₀`. -/
@[expose] def booleanExtendCon {B : Type u} [BooleanAlgebra B]
    (B₀ : QBSubalgebra B) (θ₀ : QBCon B₀) : QBCon B where
  r x y := ∃ a : B₀, θ₀ a ⊥ ∧ x ∆ y ≤ (a : B)
  iseqv := by
    refine ⟨fun x ↦ ⟨⊥, θ₀.refl ⊥, by simp⟩,
      fun ⟨a, ha, hle⟩ ↦ ⟨a, ha, by rwa [symmDiff_comm]⟩, ?_⟩
    rintro x y z ⟨a₁, ha₁, h₁⟩ ⟨a₂, ha₂, h₂⟩
    exact ⟨a₁ ⊔ a₂, by simpa using θ₀.sup ha₁ ha₂,
      (symmDiff_triangle x y z).trans (sup_le_sup h₁ h₂)⟩
  sup' := by
    rintro x y u v ⟨a₁, ha₁, h₁⟩ ⟨a₂, ha₂, h₂⟩
    exact ⟨a₁ ⊔ a₂, by simpa using θ₀.sup ha₁ ha₂,
      (symmDiff_sup_le_sup_symmDiff x y u v).trans (sup_le_sup h₁ h₂)⟩
  inf' := by
    rintro x y u v ⟨a₁, ha₁, h₁⟩ ⟨a₂, ha₂, h₂⟩
    exact ⟨a₁ ⊔ a₂, by simpa using θ₀.sup ha₁ ha₂,
      (symmDiff_inf_le_sup_symmDiff x y u v).trans (sup_le_sup h₁ h₂)⟩
  compl' := by
    rintro x y ⟨a, ha, hle⟩; exact ⟨a, ha, by simpa only [compl_symmDiff_compl] using hle⟩

@[simp, grind =] theorem booleanExtendCon_apply {B : Type u} [BooleanAlgebra B]
    (B₀ : QBSubalgebra B) (θ₀ : QBCon B₀) (x y : B) :
    booleanExtendCon B₀ θ₀ x y ↔ ∃ a : B₀, θ₀ a ⊥ ∧ x ∆ y ≤ (a : B) := Iff.rfl

/-- Restricting `booleanExtendCon B₀ θ₀` back to `B₀` recovers `θ₀`. -/
@[simp] theorem booleanExtendCon_restrict {B : Type u} [BooleanAlgebra B] (B₀ : QBSubalgebra B)
    (θ₀ : QBCon B₀) : (booleanExtendCon B₀ θ₀).restrict B₀ = θ₀ := by
  ext x y; rw [QBCon.restrict_apply, booleanExtendCon_apply]
  refine ⟨?_, fun h ↦ ⟨x ∆ y, (qbCon_iff_symmDiff_bot θ₀ x y).mp h, le_rfl⟩⟩
  rintro ⟨a, ha, hle⟩
  have hle' : x ∆ y ≤ a := hle
  have hbot : θ₀ (x ∆ y) ⊥ := by
    have h' := θ₀.inf (θ₀.refl (x ∆ y)) ha
    rwa [inf_eq_left.mpr hle', QuasiBooleanAlgebra.inf_bot] at h'
  exact (qbCon_iff_symmDiff_bot θ₀ x y).mpr hbot

/-- `booleanExtendCon B₀ θ₀` is the smallest congruence on `B` whose restriction to `B₀` contains
`θ₀`. -/
theorem booleanExtendCon_le {B : Type u} [BooleanAlgebra B] {B₀ : QBSubalgebra B}
    {θ₀ : QBCon B₀} {θ : QBCon B} (h : θ₀ ≤ θ.restrict B₀) :
    booleanExtendCon B₀ θ₀ ≤ θ := by
  rintro x y ⟨a, ha, hle⟩
  have hinf : θ ((x ∆ y) ⊓ (a : B)) ((x ∆ y) ⊓ ⊥) := θ.inf (θ.refl (x ∆ y)) (h ha)
  rw [inf_eq_left.mpr hle, QuasiBooleanAlgebra.inf_bot] at hinf
  exact (qbCon_iff_symmDiff_bot θ x y).mpr hinf

/-- Every congruence on a subalgebra `B₀` of a Boolean algebra `B` extends to a congruence on `B`.
-/
theorem booleanAlgebra_exists_congruence_extension {B : Type u} [BooleanAlgebra B]
    (B₀ : QBSubalgebra B) (θ₀ : QBCon B₀) : ∃ θ : QBCon B, θ.restrict B₀ = θ₀ :=
  ⟨booleanExtendCon B₀ θ₀, booleanExtendCon_restrict B₀ θ₀⟩

/-- Every congruence on a `BooleanSubalgebra B` extends to a congruence on `B`. -/
theorem booleanSubalgebra_exists_congruence_extension {B : Type u} [BooleanAlgebra B]
    (B₀ : _root_.BooleanSubalgebra B) (θ₀ : QBCon B₀) :
    ∃ θ : QBCon B, θ.comap (BooleanSubalgebra.qbSubtype B₀).toQBHom = θ₀ := by
  let e := BooleanSubalgebra.isoToQBSubalgebra B₀
  refine ⟨booleanExtendCon (BooleanSubalgebra.toQBSubalgebra B₀) (e.conEquiv θ₀), ?_⟩
  ext x y
  have h := QBCon.restrict_eq_iff.mp
    (booleanExtendCon_restrict (BooleanSubalgebra.toQBSubalgebra B₀) (e.conEquiv θ₀)) (e x) (e y)
  simpa [e] using h

/-- The variety of Boolean algebras (characterized inside quasi-Boolean algebras by every element
being regular) has the congruence extension property. -/
theorem hasCEP_booleanVariety : HasCEP.{u} (fun Q _ ↦ ∀ x : Q, IsRegular x) := by
  intro D inst hreg
  let bInst : BooleanAlgebra D := booleanAlgebraOfForallIsRegular hreg
  have hEq : @instQuasiBooleanAlgebraOfBooleanAlgebra D bInst = inst := rfl
  rw [← hEq]; exact @booleanAlgebra_exists_congruence_extension D bInst

end BooleanCEP

/-! ### 4. Congruence extension in flat quasi-Boolean algebras (Lemma 5.2) -/

section FlatCEP

/-- Explicit congruence $\theta' = \theta_0 \cup \Delta_F$ on a flat quasi-Boolean algebra `F`
extending a congruence `θ₀` on a subalgebra `F₀`. -/
@[expose] def flatExtendCon {F : Type u} [QuasiBooleanAlgebra F] (hF : IsFlat F)
    (F₀ : QBSubalgebra F) (θ₀ : QBCon F₀) : QBCon F where
  r x y := (∃ (hx : x ∈ F₀) (hy : y ∈ F₀), θ₀ ⟨x, hx⟩ ⟨y, hy⟩) ∨ x = y
  iseqv := by
    refine ⟨fun _ ↦ Or.inr rfl,
      fun h ↦ h.elim (fun ⟨hx, hy, hxy⟩ ↦ Or.inl ⟨hy, hx, θ₀.symm hxy⟩) (fun hxy ↦ Or.inr hxy.symm),
      ?_⟩
    rintro x y z (⟨hx, hy, hxy⟩ | rfl) h₂
    · rcases h₂ with ⟨_, hz, hyz⟩ | rfl
      · exact Or.inl ⟨hx, hz, θ₀.trans hxy hyz⟩
      · exact Or.inl ⟨hx, hy, hxy⟩
    · exact h₂
  sup' := by
    intro x y u v _ _
    exact Or.inr ((sup_eq_bot_of_isFlat hF x u).trans (sup_eq_bot_of_isFlat hF y v).symm)
  inf' := by
    intro x y u v _ _
    exact Or.inr ((inf_eq_bot_of_isFlat hF x u).trans (inf_eq_bot_of_isFlat hF y v).symm)
  compl' := by
    rintro x y (⟨hx, hy, hxy⟩ | rfl)
    · exact Or.inl ⟨F₀.compl_mem hx, F₀.compl_mem hy, θ₀.compl hxy⟩
    · exact Or.inr rfl

@[simp, grind =] theorem flatExtendCon_apply {F : Type u} [QuasiBooleanAlgebra F] (hF : IsFlat F)
    (F₀ : QBSubalgebra F) (θ₀ : QBCon F₀) (x y : F) :
    flatExtendCon hF F₀ θ₀ x y ↔
      (∃ (hx : x ∈ F₀) (hy : y ∈ F₀), θ₀ ⟨x, hx⟩ ⟨y, hy⟩) ∨ x = y := Iff.rfl

/-- Restricting `flatExtendCon hF F₀ θ₀` to `F₀` recovers `θ₀`. -/
@[simp] theorem flatExtendCon_restrict {F : Type u} [QuasiBooleanAlgebra F] (hF : IsFlat F)
    (F₀ : QBSubalgebra F) (θ₀ : QBCon F₀) :
    (flatExtendCon hF F₀ θ₀).restrict F₀ = θ₀ := by
  ext x y; rw [QBCon.restrict_apply, flatExtendCon_apply]
  refine ⟨?_, fun h ↦ Or.inl ⟨x.2, y.2, h⟩⟩
  rintro (⟨_, _, h⟩ | hxy); · exact h
  exact Subtype.ext hxy ▸ θ₀.refl x

/-- `flatExtendCon hF F₀ θ₀` is the smallest congruence on `F` whose restriction to `F₀` contains
`θ₀`. -/
theorem flatExtendCon_le {F : Type u} [QuasiBooleanAlgebra F] (hF : IsFlat F)
    {F₀ : QBSubalgebra F} {θ₀ : QBCon F₀} {θ : QBCon F} (h : θ₀ ≤ θ.restrict F₀) :
    flatExtendCon hF F₀ θ₀ ≤ θ := by
  rintro x y (⟨_, _, hxy⟩ | rfl); · exact h hxy
  exact θ.refl x

/-- Every congruence on a subalgebra `F₀` of a flat quasi-Boolean algebra `F` extends to a
congruence on `F`. -/
theorem flat_exists_congruence_extension {F : Type u} [QuasiBooleanAlgebra F] (hF : IsFlat F)
    (F₀ : QBSubalgebra F) (θ₀ : QBCon F₀) : ∃ θ : QBCon F, θ.restrict F₀ = θ₀ :=
  ⟨flatExtendCon hF F₀ θ₀, flatExtendCon_restrict hF F₀ θ₀⟩

/-- The variety of flat quasi-Boolean algebras has the congruence extension property. -/
theorem hasCEP_flatVariety : HasCEP.{u} (fun F _ ↦ IsFlat F) :=
  fun _ _ hF F₀ θ₀ ↦ flat_exists_congruence_extension hF F₀ θ₀

end FlatCEP

/-! ### 5. Subdirect congruence decomposition (Lemma 5.3) -/

section SubdirectCongruenceDecomposition
variable {Q : Type u} [QuasiBooleanAlgebra Q]

private theorem sup_self_of_inf_eq (x y : Q) :
    (x ⊓ y) ⊔ (x ⊓ y) = (x ⊔ x) ⊓ (y ⊔ y) := by
  rw [QuasiLattice.sup_self_eq_inf_self (x ⊓ y), QuasiLattice.sup_self_eq_inf_self x,
    QuasiLattice.sup_self_eq_inf_self y]; ac_rfl

/-- The Boolean quotient congruence $\theta_1$ on $\mathbf{Q}/\chi$ associated to `θ : QBCon Q`,
relating `x/χ` and `y/χ` iff `θ (x ⊔ x) (y ⊔ y)`. -/
@[expose] def quotChiConOf (θ : QBCon Q) : QBCon (QuotChi Q) where
  r := _root_.Quotient.lift₂ (fun x y ↦ θ (x ⊔ x) (y ⊔ y)) (by
    intro _ _ _ _ hx hy
    exact propext <| by rw [chiCon_iff_sup_self.mp hx, chiCon_iff_sup_self.mp hy])
  iseqv := by
    refine ⟨QBCon.Quotient.ind fun x ↦ θ.refl (x ⊔ x),
      fun {q₁ q₂} ↦ QBCon.Quotient.ind₂ (fun _ _ h ↦ θ.symm h) q₁ q₂,
      fun {q₁ q₂ q₃} ↦ QBCon.Quotient.ind (fun _ ↦
        QBCon.Quotient.ind₂ (fun _ _ h₁ h₂ ↦ θ.trans h₁ h₂) q₁ q₂) q₃⟩
  sup' := by
    intro q₁ q₂ q₃ q₄
    refine QBCon.Quotient.ind₂ (fun x y ↦ QBCon.Quotient.ind₂ (fun u v h₁ h₂ ↦ ?_) q₃ q₄) q₁ q₂
    change θ ((x ⊔ u) ⊔ (x ⊔ u)) ((y ⊔ v) ⊔ (y ⊔ v))
    have hxu : (x ⊔ u) ⊔ (x ⊔ u) = (x ⊔ x) ⊔ (u ⊔ u) := by ac_rfl
    have hyv : (y ⊔ v) ⊔ (y ⊔ v) = (y ⊔ y) ⊔ (v ⊔ v) := by ac_rfl
    rw [hxu, hyv]; exact θ.sup h₁ h₂
  inf' := by
    intro q₁ q₂ q₃ q₄
    refine QBCon.Quotient.ind₂ (fun x y ↦ QBCon.Quotient.ind₂ (fun u v h₁ h₂ ↦ ?_) q₃ q₄) q₁ q₂
    change θ ((x ⊓ u) ⊔ (x ⊓ u)) ((y ⊓ v) ⊔ (y ⊓ v))
    rw [sup_self_of_inf_eq, sup_self_of_inf_eq]; exact θ.inf h₁ h₂
  compl' := by
    intro q₁ q₂; refine QBCon.Quotient.ind₂ (fun x y h ↦ ?_) q₁ q₂
    change θ (xᶜ ⊔ xᶜ) (yᶜ ⊔ yᶜ)
    rw [← compl_sup_self_eq, ← compl_sup_self_eq]; exact θ.compl h

@[simp, grind =] theorem quotChiConOf_mkQuot (θ : QBCon Q) (x y : Q) :
    quotChiConOf θ ((chiCon Q).mkQuot x) ((chiCon Q).mkQuot y) ↔ θ (x ⊔ x) (y ⊔ y) := Iff.rfl

@[simp] theorem quotChiConOf_bot : quotChiConOf (⊥ : QBCon Q) = ⊥ := by
  ext q₁ q₂; refine QBCon.Quotient.ind₂ (fun x y ↦ ?_) q₁ q₂
  rw [quotChiConOf_mkQuot, QBCon.bot_apply, QBCon.bot_apply, QBCon.mkQuot_eq_iff,
    chiCon_iff_sup_self]

@[simp] theorem quotChiConOf_top : quotChiConOf (⊤ : QBCon Q) = ⊤ := by
  ext q₁ q₂; exact QBCon.Quotient.ind₂ (fun _ _ ↦ Iff.rfl) q₁ q₂

private theorem con_self_sup_of_con {θ : QBCon Q} {x y : Q} (hxy : θ x y) (hx : θ x (x ⊔ x)) :
    θ y (y ⊔ y) := θ.trans (θ.symm hxy) (θ.trans hx (θ.sup hxy hxy))

private theorem con_self_sup_of_isRegular (θ : QBCon Q) {x : Q} (hx : IsRegular x) :
    θ x (x ⊔ x) := by rw [hx.sup_eq_self]

private theorem tauFactorRel_symm {θ : QBCon Q} {x y : Q}
    (h : θ x y ∨ (θ x (x ⊔ x) ∧ θ y (y ⊔ y))) :
    θ y x ∨ (θ y (y ⊔ y) ∧ θ x (x ⊔ x)) :=
  h.elim (fun hxy ↦ Or.inl (θ.symm hxy)) (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩)

private theorem tauFactorRel_trans {θ : QBCon Q} {x y z : Q}
    (h₁ : θ x y ∨ (θ x (x ⊔ x) ∧ θ y (y ⊔ y)))
    (h₂ : θ y z ∨ (θ y (y ⊔ y) ∧ θ z (z ⊔ z))) :
    θ x z ∨ (θ x (x ⊔ x) ∧ θ z (z ⊔ z)) := by
  rcases h₁ with hxy | ⟨hx, hy⟩
  · rcases h₂ with hyz | ⟨hy, hz⟩
    · exact Or.inl (θ.trans hxy hyz)
    · exact Or.inr ⟨con_self_sup_of_con (θ.symm hxy) hy, hz⟩
  · rcases h₂ with hyz | ⟨_, hz⟩
    · exact Or.inr ⟨hx, con_self_sup_of_con hyz hy⟩
    · exact Or.inr ⟨hx, hz⟩

private theorem tauFactorRel_wd_left {θ : QBCon Q} {x x' y : Q} (hx : tauCon Q x x') :
    (θ x y ∨ (θ x (x ⊔ x) ∧ θ y (y ⊔ y))) ↔ (θ x' y ∨ (θ x' (x' ⊔ x') ∧ θ y (y ⊔ y))) := by
  rw [tauCon_iff] at hx
  rcases hx with rfl | ⟨hrx, hrx'⟩; · rfl
  have hx₁ := con_self_sup_of_isRegular θ hrx
  have hx₂ := con_self_sup_of_isRegular θ hrx'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hxy | ⟨_, hy⟩
    · exact Or.inr ⟨hx₂, con_self_sup_of_con hxy hx₁⟩
    · exact Or.inr ⟨hx₂, hy⟩
  · rcases h with hx'y | ⟨_, hy⟩
    · exact Or.inr ⟨hx₁, con_self_sup_of_con hx'y hx₂⟩
    · exact Or.inr ⟨hx₁, hy⟩

/-- The flat quotient congruence $\theta_2$ on $\mathbf{Q}/\tau$ associated to `θ : QBCon Q`,
relating `x/τ` and `y/τ` iff `θ x y` or both `x` and `y` are `θ`-congruent to their regular
projections `x ⊔ x` and `y ⊔ y`. -/
@[expose] def quotTauConOf (θ : QBCon Q) : QBCon (QuotTau Q) where
  r := _root_.Quotient.lift₂ (fun x y ↦ θ x y ∨ (θ x (x ⊔ x) ∧ θ y (y ⊔ y))) (by
    intro _ _ _ _ hx hy
    refine propext ((tauFactorRel_wd_left hx).trans ?_)
    exact ⟨fun h ↦ tauFactorRel_symm ((tauFactorRel_wd_left hy).mp (tauFactorRel_symm h)),
      fun h ↦ tauFactorRel_symm ((tauFactorRel_wd_left hy).mpr (tauFactorRel_symm h))⟩)
  iseqv := by
    refine ⟨QBCon.Quotient.ind fun x ↦ Or.inl (θ.refl x),
      fun {q₁ q₂} ↦ QBCon.Quotient.ind₂ (fun _ _ ↦ tauFactorRel_symm) q₁ q₂,
      fun {q₁ q₂ q₃} ↦ QBCon.Quotient.ind (fun _ ↦
        QBCon.Quotient.ind₂ (fun _ _ ↦ tauFactorRel_trans) q₁ q₂) q₃⟩
  sup' := by
    intro q₁ q₂ q₃ q₄
    refine QBCon.Quotient.ind₂ (fun x y ↦ QBCon.Quotient.ind₂ (fun u v _ _ ↦ ?_) q₃ q₄) q₁ q₂
    exact Or.inr ⟨con_self_sup_of_isRegular θ (isRegular_sup x u),
      con_self_sup_of_isRegular θ (isRegular_sup y v)⟩
  inf' := by
    intro q₁ q₂ q₃ q₄
    refine QBCon.Quotient.ind₂ (fun x y ↦ QBCon.Quotient.ind₂ (fun u v _ _ ↦ ?_) q₃ q₄) q₁ q₂
    exact Or.inr ⟨con_self_sup_of_isRegular θ (isRegular_inf x u),
      con_self_sup_of_isRegular θ (isRegular_inf y v)⟩
  compl' := by
    intro q₁ q₂; refine QBCon.Quotient.ind₂ (fun x y h ↦ ?_) q₁ q₂
    rcases h with hxy | ⟨hx, hy⟩
    · exact Or.inl (θ.compl hxy)
    · refine Or.inr ⟨?_, ?_⟩
      · rw [← compl_sup_self_eq]; exact θ.compl hx
      · rw [← compl_sup_self_eq]; exact θ.compl hy

@[simp, grind =] theorem quotTauConOf_mkQuot (θ : QBCon Q) (x y : Q) :
    quotTauConOf θ ((tauCon Q).mkQuot x) ((tauCon Q).mkQuot y) ↔
      θ x y ∨ (θ x (x ⊔ x) ∧ θ y (y ⊔ y)) := Iff.rfl

@[simp] theorem quotTauConOf_bot : quotTauConOf (⊥ : QBCon Q) = ⊥ := by
  ext q₁ q₂; refine QBCon.Quotient.ind₂ (fun x y ↦ ?_) q₁ q₂
  rw [quotTauConOf_mkQuot, QBCon.bot_apply, QBCon.bot_apply, QBCon.bot_apply, QBCon.bot_apply,
    QBCon.mkQuot_eq_iff, tauCon_iff, isRegular_iff, isRegular_iff]
  exact ⟨fun h ↦ h.elim Or.inl fun ⟨hx, hy⟩ ↦ Or.inr ⟨hx.symm, hy.symm⟩,
    fun h ↦ h.elim Or.inl fun ⟨hx, hy⟩ ↦ Or.inr ⟨hx.symm, hy.symm⟩⟩

@[simp] theorem quotTauConOf_top : quotTauConOf (⊤ : QBCon Q) = ⊤ := by
  ext q₁ q₂; refine QBCon.Quotient.ind₂ (fun _ _ ↦ ?_) q₁ q₂; simp

/-- Pointwise decomposition of `θ` as the pullback of `quotChiConOf θ × quotTauConOf θ` along
`subdirectEmbedding Q`. -/
theorem iff_quotChiConOf_prod_quotTauConOf (θ : QBCon Q) (x y : Q) :
    θ x y ↔ ((quotChiConOf θ).prod (quotTauConOf θ))
      (subdirectEmbedding Q x) (subdirectEmbedding Q y) := by
  rw [subdirectEmbedding_apply, subdirectEmbedding_apply, QBCon.prod_apply, quotChiConOf_mkQuot,
    quotTauConOf_mkQuot]
  refine ⟨fun h ↦ ⟨θ.sup h h, Or.inl h⟩, ?_⟩
  rintro ⟨hchi, hxy | ⟨hx, hy⟩⟩; · exact hxy
  exact θ.trans hx (θ.trans hchi (θ.symm hy))

/-- Every congruence `θ` on `Q` equals the pullback of `(quotChiConOf θ).prod (quotTauConOf θ)`
along `subdirectEmbedding Q`. -/
@[simp] theorem comap_subdirectEmbedding_quotChiConOf_prod_quotTauConOf (θ : QBCon Q) :
    ((quotChiConOf θ).prod (quotTauConOf θ)).comap (subdirectEmbedding Q).toQBHom = θ :=
  QBCon.ext fun x y ↦ (iff_quotChiConOf_prod_quotTauConOf θ x y).symm

/-- For every congruence `θ` on a quasi-Boolean algebra `Q`, there exist congruences `θ₁` on
`QuotChi Q` and `θ₂` on `QuotTau Q` such that `θ x y` holds iff `(x/χ, x/τ)` and `(y/χ, y/τ)` are
related by `θ₁ × θ₂`. -/
theorem exists_quotChi_quotTau_congruences (θ : QBCon Q) :
    ∃ (θ₁ : QBCon (QuotChi Q)) (θ₂ : QBCon (QuotTau Q)),
      ∀ x y : Q, θ x y ↔ (θ₁.prod θ₂) (subdirectEmbedding Q x) (subdirectEmbedding Q y) :=
  ⟨quotChiConOf θ, quotTauConOf θ, iff_quotChiConOf_prod_quotTauConOf θ⟩

end SubdirectCongruenceDecomposition

/-! ### 6. Quotient subalgebras and the CEP for quasi-Boolean algebras (Lemmas 5.4–5.5, Theorem 5.1)
-/

section QBCEP
variable {Q : Type u} [QuasiBooleanAlgebra Q]

/-- For any subalgebra `Q₀` of `Q`, restricting `chiCon Q` to `Q₀` yields `chiCon Q₀`
($\chi^{\mathbf{Q}_0} = \chi^{\mathbf{Q}} \cap Q_0^2$). -/
@[simp] theorem chiCon_restrict (Q₀ : QBSubalgebra Q) : (chiCon Q).restrict Q₀ = chiCon Q₀ := by
  ext x y
  rw [QBCon.restrict_apply, chiCon_iff_sup_self, chiCon_iff_sup_self, Subtype.ext_iff,
    QBSubalgebra.val_sup, QBSubalgebra.val_sup]

/-- For any subalgebra `Q₀` of `Q`, restricting `tauCon Q` to `Q₀` yields `tauCon Q₀`
($\tau^{\mathbf{Q}_0} = \tau^{\mathbf{Q}} \cap Q_0^2$). -/
@[simp] theorem tauCon_restrict (Q₀ : QBSubalgebra Q) : (tauCon Q).restrict Q₀ = tauCon Q₀ := by
  ext x y
  rw [QBCon.restrict_apply, tauCon_iff, tauCon_iff, Subtype.ext_iff, QBSubalgebra.isRegular_iff_coe,
    QBSubalgebra.isRegular_iff_coe]

/-- Canonical `QB`-embedding `θ₀.Quotient → θ.Quotient` induced whenever a congruence `θ` on `Q`
restricts to `θ₀` on a subalgebra `Q₀`. -/
@[expose] def QBCon.quotientSubalgebraEmbedding (Q₀ : QBSubalgebra Q) {θ : QBCon Q} {θ₀ : QBCon Q₀}
    (h : θ.restrict Q₀ = θ₀) : QBEmbedding θ₀.Quotient θ.Quotient where
  toQBHom := θ₀.lift (θ.mkQuot.comp Q₀.subtype.toQBHom) (by
    intro _ _ hxy; exact QBCon.mkQuot_eq_iff.mpr ((QBCon.restrict_eq_iff.mp h _ _).mpr hxy))
  inj' := by
    intro q₁ q₂; refine QBCon.Quotient.ind₂ (fun x y hq ↦ ?_) q₁ q₂
    change θ.mkQuot (x : Q) = θ.mkQuot (y : Q) at hq
    rw [QBCon.mkQuot_eq_iff] at hq ⊢; exact (QBCon.restrict_eq_iff.mp h x y).mp hq

@[simp, grind =] theorem QBCon.quotientSubalgebraEmbedding_mkQuot (Q₀ : QBSubalgebra Q)
    {θ : QBCon Q} {θ₀ : QBCon Q₀} (h : θ.restrict Q₀ = θ₀) (x : Q₀) :
    QBCon.quotientSubalgebraEmbedding Q₀ h (θ₀.mkQuot x) = θ.mkQuot (x : Q) := rfl

/-- Canonical `QB`-embedding of $\mathbf{Q}_0/\chi^{\mathbf{Q}_0}$ into
$\mathbf{Q}/\chi^{\mathbf{Q}}$ for any subalgebra `Q₀` of `Q`. -/
@[expose] def quotChiSubalgebraEmbedding (Q₀ : QBSubalgebra Q) :
    QBEmbedding (QuotChi Q₀) (QuotChi Q) :=
  QBCon.quotientSubalgebraEmbedding Q₀ (chiCon_restrict Q₀)

@[simp, grind =] theorem quotChiSubalgebraEmbedding_mkQuot (Q₀ : QBSubalgebra Q) (x : Q₀) :
    quotChiSubalgebraEmbedding Q₀ ((chiCon Q₀).mkQuot x) = (chiCon Q).mkQuot (x : Q) := rfl

/-- Image of $\mathbf{Q}_0/\chi^{\mathbf{Q}_0}$ as a subalgebra of $\mathbf{Q}/\chi^{\mathbf{Q}}$.
-/
@[expose] def quotChiSubalgebra (Q₀ : QBSubalgebra Q) : QBSubalgebra (QuotChi Q) :=
  (quotChiSubalgebraEmbedding Q₀).toQBHom.rangeSubalgebra

/-- Canonical `QB`-isomorphism between $\mathbf{Q}_0/\chi^{\mathbf{Q}_0}$ and
`quotChiSubalgebra Q₀`. -/
@[expose] noncomputable def quotChiSubalgebraIso (Q₀ : QBSubalgebra Q) :
    QBIso (QuotChi Q₀) (quotChiSubalgebra Q₀) := (quotChiSubalgebraEmbedding Q₀).equivRange

@[simp, grind =] theorem coe_quotChiSubalgebraIso_apply (Q₀ : QBSubalgebra Q) (q : QuotChi Q₀) :
    (quotChiSubalgebraIso Q₀ q : QuotChi Q) = quotChiSubalgebraEmbedding Q₀ q := rfl

/-- Canonical `QB`-embedding of $\mathbf{Q}_0/\tau^{\mathbf{Q}_0}$ into
$\mathbf{Q}/\tau^{\mathbf{Q}}$ for any subalgebra `Q₀` of `Q`. -/
@[expose] def quotTauSubalgebraEmbedding (Q₀ : QBSubalgebra Q) :
    QBEmbedding (QuotTau Q₀) (QuotTau Q) :=
  QBCon.quotientSubalgebraEmbedding Q₀ (tauCon_restrict Q₀)

@[simp, grind =] theorem quotTauSubalgebraEmbedding_mkQuot (Q₀ : QBSubalgebra Q) (x : Q₀) :
    quotTauSubalgebraEmbedding Q₀ ((tauCon Q₀).mkQuot x) = (tauCon Q).mkQuot (x : Q) := rfl

/-- Image of $\mathbf{Q}_0/\tau^{\mathbf{Q}_0}$ as a subalgebra of $\mathbf{Q}/\tau^{\mathbf{Q}}$.
-/
@[expose] def quotTauSubalgebra (Q₀ : QBSubalgebra Q) : QBSubalgebra (QuotTau Q) :=
  (quotTauSubalgebraEmbedding Q₀).toQBHom.rangeSubalgebra

/-- Canonical `QB`-isomorphism between $\mathbf{Q}_0/\tau^{\mathbf{Q}_0}$ and
`quotTauSubalgebra Q₀`. -/
@[expose] noncomputable def quotTauSubalgebraIso (Q₀ : QBSubalgebra Q) :
    QBIso (QuotTau Q₀) (quotTauSubalgebra Q₀) := (quotTauSubalgebraEmbedding Q₀).equivRange

@[simp, grind =] theorem coe_quotTauSubalgebraIso_apply (Q₀ : QBSubalgebra Q) (q : QuotTau Q₀) :
    (quotTauSubalgebraIso Q₀ q : QuotTau Q) = quotTauSubalgebraEmbedding Q₀ q := rfl

/-- Congruence extension on any quasi-Boolean algebra `Q` obtained by decomposing `θ₀ : QBCon Q₀`
onto `QuotChi Q₀ × QuotTau Q₀`, extending on the Boolean factor `QuotChi Q` and the flat factor
`QuotTau Q`, and pulling back along `subdirectEmbedding Q`. -/
@[expose] noncomputable def qbExtendCon (Q₀ : QBSubalgebra Q) (θ₀ : QBCon Q₀) : QBCon Q :=
  let θ₁' : QBCon (QuotChi Q) :=
    booleanExtendCon (quotChiSubalgebra Q₀) ((quotChiSubalgebraIso Q₀).conEquiv (quotChiConOf θ₀))
  let θ₂' : QBCon (QuotTau Q) :=
    flatExtendCon (isFlat_quotTau Q) (quotTauSubalgebra Q₀)
      ((quotTauSubalgebraIso Q₀).conEquiv (quotTauConOf θ₀))
  (θ₁'.prod θ₂').comap (subdirectEmbedding Q).toQBHom

/-- Restricting `qbExtendCon Q₀ θ₀` to `Q₀` recovers `θ₀`. -/
@[simp] theorem qbExtendCon_restrict (Q₀ : QBSubalgebra Q) (θ₀ : QBCon Q₀) :
    (qbExtendCon Q₀ θ₀).restrict Q₀ = θ₀ := by
  let θ₁ := quotChiConOf θ₀; let θ₂ := quotTauConOf θ₀
  let e₁ := quotChiSubalgebraIso Q₀; let e₂ := quotTauSubalgebraIso Q₀
  let θ₁' := booleanExtendCon (quotChiSubalgebra Q₀) (e₁.conEquiv θ₁)
  let θ₂' := flatExtendCon (isFlat_quotTau Q) (quotTauSubalgebra Q₀) (e₂.conEquiv θ₂)
  have h₁ : ∀ q₁ q₂ : QuotChi Q₀,
      θ₁' (quotChiSubalgebraEmbedding Q₀ q₁) (quotChiSubalgebraEmbedding Q₀ q₂) ↔ θ₁ q₁ q₂ := by
    intro q₁ q₂
    simpa [e₁, θ₁'] using QBCon.restrict_eq_iff.mp
      (booleanExtendCon_restrict (quotChiSubalgebra Q₀) (e₁.conEquiv θ₁)) (e₁ q₁) (e₁ q₂)
  have h₂ : ∀ r₁ r₂ : QuotTau Q₀,
      θ₂' (quotTauSubalgebraEmbedding Q₀ r₁) (quotTauSubalgebraEmbedding Q₀ r₂) ↔ θ₂ r₁ r₂ := by
    intro r₁ r₂
    simpa [e₂, θ₂'] using QBCon.restrict_eq_iff.mp
      (flatExtendCon_restrict (isFlat_quotTau Q) (quotTauSubalgebra Q₀) (e₂.conEquiv θ₂))
      (e₂ r₁) (e₂ r₂)
  ext x y
  change (θ₁'.prod θ₂') (subdirectEmbedding Q (x : Q)) (subdirectEmbedding Q (y : Q)) ↔ θ₀ x y
  rw [subdirectEmbedding_apply, subdirectEmbedding_apply, QBCon.prod_apply,
    ← quotChiSubalgebraEmbedding_mkQuot, ← quotChiSubalgebraEmbedding_mkQuot,
    ← quotTauSubalgebraEmbedding_mkQuot, ← quotTauSubalgebraEmbedding_mkQuot,
    h₁, h₂, iff_quotChiConOf_prod_quotTauConOf θ₀ x y, subdirectEmbedding_apply,
    subdirectEmbedding_apply, QBCon.prod_apply]

/-- Every congruence on a subalgebra `Q₀` of a quasi-Boolean algebra `Q` extends to a congruence
on `Q`. -/
theorem qb_exists_congruence_extension (Q₀ : QBSubalgebra Q) (θ₀ : QBCon Q₀) :
    ∃ θ : QBCon Q, θ.restrict Q₀ = θ₀ :=
  ⟨qbExtendCon Q₀ θ₀, qbExtendCon_restrict Q₀ θ₀⟩

/-- The variety of all quasi-Boolean algebras has the congruence extension property. -/
theorem hasCEP_qbVariety : HasCEP.{u} (fun _ _ ↦ True) :=
  fun _ _ _ Q₀ θ₀ ↦ qb_exists_congruence_extension Q₀ θ₀

/-- Every subclass (in particular, every subvariety) of quasi-Boolean algebras has the congruence
extension property. -/
theorem hasCEP_of_pred (P : ∀ (Q : Type u) [QuasiBooleanAlgebra Q], Prop) : HasCEP.{u} P :=
  fun _ _ _ Q₀ θ₀ ↦ qb_exists_congruence_extension Q₀ θ₀

end QBCEP

/-! ### 7. Concrete congruence extension on $\mathbf{4} \le \mathbf{6} \hookrightarrow \mathbf{2}
\times \mathbf{F}_5$ (Example 5.1) -/

section Example51

/-- The four-element subalgebra $\{0, a, b, 1\}$ of $\mathbf{6}$, realized as the range of
`qb4EmbeddingQB6`. -/
@[expose] def qb4SubalgebraQB6 : QBSubalgebra QB6 := qb4EmbeddingQB6.toQBHom.rangeSubalgebra

/-- Decidable membership in `qb4SubalgebraQB6`. -/
instance instDecidableMemQB4SubalgebraQB6 : DecidablePred (· ∈ qb4SubalgebraQB6) :=
  inferInstanceAs (DecidablePred (· ∈ qb4EmbeddingQB6.toQBHom.rangeSubalgebra))

@[simp, grind =] theorem mem_qb4SubalgebraQB6_iff {x : QB6} :
    x ∈ qb4SubalgebraQB6 ↔ x = .zero ∨ x = .a ∨ x = .b ∨ x = .one := by
  change (∃ y : QB4, qb4EmbeddingQB6 y = x) ↔ _; cases x <;> decide

/-- Carrier equation `(qb4SubalgebraQB6 : Set QB6) = {.zero, .a, .b, .one}`. -/
theorem coe_qb4SubalgebraQB6 : (qb4SubalgebraQB6 : Set QB6) = {.zero, .a, .b, .one} := by
  ext x; simp [mem_qb4SubalgebraQB6_iff]

/-- Computable `QB`-isomorphism between `QB4` and `qb4SubalgebraQB6`. -/
@[expose] def qb4IsoSubalgebraQB6 : QBIso QB4 qb4SubalgebraQB6 where
  toEquiv :=
    { toFun := fun x ↦ ⟨qb4EmbeddingQB6 x, ⟨x, rfl⟩⟩
      invFun := fun y ↦ match y.1 with
        | .zero => .zero | .a => .a | .b => .b | .one => .one | .e | .f => .zero
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun ⟨y, hy⟩ ↦ by
        rcases y with _ | _ | _ | _ | _ | _ <;> try rfl
        all_goals rcases hy with ⟨z, hz⟩; cases z <;> cases hz }
  map_sup' x y := Subtype.ext (qb4EmbeddingQB6.toQBHom.map_sup x y)
  map_inf' x y := Subtype.ext (qb4EmbeddingQB6.toQBHom.map_inf x y)
  map_compl' x := Subtype.ext (qb4EmbeddingQB6.toQBHom.map_compl x)
  map_bot' := Subtype.ext qb4EmbeddingQB6.toQBHom.map_bot

/-- The cloud $0/\chi^{\mathbf{6}}$ in $\mathbf{6}$ equals $\{0, a, e\}$. -/
theorem cloud_zero_qb6 : cloud (QB6.zero) = {.zero, .a, .e} := by
  ext x; rw [mem_cloud_iff]; cases x <;> decide

/-- The cloud $1/\chi^{\mathbf{6}}$ in $\mathbf{6}$ equals $\{f, b, 1\}$. -/
theorem cloud_one_qb6 : cloud (QB6.one) = {.f, .b, .one} := by
  ext x; rw [mem_cloud_iff]; cases x <;> decide

/-- Explicit `QB`-isomorphism $\mathbf{6}/\chi \cong \mathbf{2}$ (`Bool`). -/
@[expose] def quotChiQB6IsoBool : QBIso (QuotChi QB6) Bool where
  toFun := _root_.Quotient.lift (fun | .zero | .a | .e => false | .f | .b | .one => true) (by
    intro x y h; change chiCon QB6 x y at h; rw [chiCon_iff_sup_self] at h
    cases x <;> cases y <;> cases h <;> rfl)
  invFun b := cond b ((chiCon QB6).mkQuot .one) ((chiCon QB6).mkQuot .zero)
  left_inv q := QBCon.Quotient.ind (fun x ↦ by
    cases x <;> exact (QBCon.mkQuot_eq_iff (θ := chiCon QB6)).mpr
      (chiCon_iff_sup_self.mpr rfl)) q
  right_inv b := by cases b <;> rfl
  map_sup' q₁ q₂ := QBCon.Quotient.ind₂ (by decide) q₁ q₂
  map_inf' q₁ q₂ := QBCon.Quotient.ind₂ (by decide) q₁ q₂
  map_compl' q := QBCon.Quotient.ind (by decide) q
  map_bot' := rfl

/-- Explicit `QB`-isomorphism $\mathbf{6}/\chi \cong \mathbf{2}$ (`QB2`). -/
@[expose] def quotChiQB6IsoQB2 : QBIso (QuotChi QB6) QB2 := quotChiQB6IsoBool.trans qb2IsoBool.symm

/-- Explicit `QB`-isomorphism $\mathbf{6}/\tau \cong \mathbf{F}_5$, identifying $0/\tau = \{0, 1\}$
with `0` and the complementary irregular pairs $(a, b)$ and $(e, f)$ with $(g, i)$ and $(h, j)$. -/
@[expose] def quotTauQB6IsoF5 : QBIso (QuotTau QB6) F5 where
  toFun := _root_.Quotient.lift
    (fun | .zero | .one => F5.zero | .a => .g | .e => .h | .b => .i | .f => .j) (by
      intro x y h; change tauCon QB6 x y at h; rw [tauCon_iff] at h
      rcases h with rfl | ⟨hx, hy⟩; · rfl
      rw [isRegular_iff] at hx hy; cases x <;> cases hx <;> cases y <;> cases hy <;> rfl)
  invFun
    | .zero => (tauCon QB6).mkQuot .zero | .g => (tauCon QB6).mkQuot .a
    | .h => (tauCon QB6).mkQuot .e | .i => (tauCon QB6).mkQuot .b | .j => (tauCon QB6).mkQuot .f
  left_inv q := QBCon.Quotient.ind (fun x ↦ by
    cases x <;> first | rfl |
      exact (QBCon.mkQuot_eq_iff (θ := tauCon QB6)).mpr (Or.inr ⟨rfl, rfl⟩)) q
  right_inv y := by cases y <;> rfl
  map_sup' q₁ q₂ := QBCon.Quotient.ind₂ (by decide) q₁ q₂
  map_inf' q₁ q₂ := QBCon.Quotient.ind₂ (by decide) q₁ q₂
  map_compl' q := QBCon.Quotient.ind (by decide) q
  map_bot' := rfl

/-- Explicit subdirect `QB`-embedding of $\mathbf{6}$ into $\mathbf{2} \times \mathbf{F}_5$. -/
@[expose] def qb6EmbeddingQB2ProdF5 : QBEmbedding QB6 (QB2 × F5) :=
  (subdirectEmbedding QB6).trans (QBIso.prodCongr quotChiQB6IsoQB2 quotTauQB6IsoF5).toQBEmbedding

/-- Canonical `QB`-embedding of $\mathbf{F}_3$ into $\mathbf{F}_5$ sending `(0, c, d)` to
`(0, g, i)`. -/
@[expose] def f3EmbeddingF5 : QBEmbedding F3 F5 where
  toQBHom := ⟨fun | .zero => .zero | .c => .g | .d => .i, by decide, by decide, by decide, rfl⟩
  inj' x y h := by cases x <;> cases y <;> cases h <;> rfl

/-- Subalgebra $\{0, g, i\} \cong \mathbf{F}_3$ inside $\mathbf{F}_5$. -/
@[expose] def f3SubalgebraF5 : QBSubalgebra F5 := f3EmbeddingF5.toQBHom.rangeSubalgebra

/-- Compatibility of `qb4EmbeddingQB6` and `qb6EmbeddingQB2ProdF5` with `qb4EmbeddingQB2ProdF3`
and `f3EmbeddingF5`. -/
theorem qb6EmbeddingQB2ProdF5_comp_qb4 (x : QB4) :
    qb6EmbeddingQB2ProdF5 (qb4EmbeddingQB6 x) =
      ((qb4EmbeddingQB2ProdF3 x).1, f3EmbeddingF5 (qb4EmbeddingQB2ProdF3 x).2) := by
  cases x <;> rfl

/-- The subalgebra `quotChiSubalgebra qb4SubalgebraQB6` equals the whole Boolean quotient
$\mathbf{6}/\chi$, reflecting $\mathbf{4}/\chi^{\mathbf{4}} \cong \mathbf{6}/\chi^{\mathbf{6}}$. -/
theorem quotChiSubalgebra_qb4SubalgebraQB6_eq_top :
    quotChiSubalgebra qb4SubalgebraQB6 = ⊤ := by
  ext q; refine ⟨fun _ ↦ trivial, fun _ ↦ QBCon.Quotient.ind (fun x ↦ ?_) q⟩
  rcases x with _ | _ | _ | _ | _ | _
  · exact ⟨(chiCon qb4SubalgebraQB6).mkQuot ⊥, rfl⟩
  · refine ⟨(chiCon qb4SubalgebraQB6).mkQuot ⊥, ?_⟩
    exact (QBCon.mkQuot_eq_iff (θ := chiCon QB6)).mpr (chiCon_iff_sup_self.mpr rfl)
  · refine ⟨(chiCon qb4SubalgebraQB6).mkQuot ⊥, ?_⟩
    exact (QBCon.mkQuot_eq_iff (θ := chiCon QB6)).mpr (chiCon_iff_sup_self.mpr rfl)
  · refine ⟨(chiCon qb4SubalgebraQB6).mkQuot ⊤, ?_⟩
    exact (QBCon.mkQuot_eq_iff (θ := chiCon QB6)).mpr (chiCon_iff_sup_self.mpr rfl)
  · refine ⟨(chiCon qb4SubalgebraQB6).mkQuot ⊤, ?_⟩
    exact (QBCon.mkQuot_eq_iff (θ := chiCon QB6)).mpr (chiCon_iff_sup_self.mpr rfl)
  · exact ⟨(chiCon qb4SubalgebraQB6).mkQuot ⊤, rfl⟩

/-- `QB`-isomorphism $\mathbf{4}/\chi^{\mathbf{4}} \cong \mathbf{6}/\chi^{\mathbf{6}}$ induced by
the inclusion $\mathbf{4} \le \mathbf{6}$. -/
@[expose] noncomputable def quotChiQB4SubalgebraIsoQuotChiQB6 :
    QBIso (QuotChi qb4SubalgebraQB6) (QuotChi QB6) :=
  QBIso.ofBijective (f := (quotChiSubalgebraEmbedding qb4SubalgebraQB6).toQBHom)
    ⟨(quotChiSubalgebraEmbedding qb4SubalgebraQB6).injective, fun q ↦ by
      have hq : q ∈ quotChiSubalgebra qb4SubalgebraQB6 := by
        rw [quotChiSubalgebra_qb4SubalgebraQB6_eq_top]; trivial
      exact hq⟩

/-- In the concrete congruence extension of $\theta = \nabla_{\mathbf{4}}$, the Boolean quotient
factor $\theta_1'$ on $\mathbf{6}/\chi^{\mathbf{6}}$ is $\nabla$. -/
@[expose] noncomputable def example51Theta1Prime : QBCon (QuotChi QB6) :=
  booleanExtendCon (quotChiSubalgebra qb4SubalgebraQB6)
    ((quotChiSubalgebraIso qb4SubalgebraQB6).conEquiv (quotChiConOf (⊤ : QBCon qb4SubalgebraQB6)))

@[simp] theorem example51Theta1Prime_eq_top : example51Theta1Prime = ⊤ := by
  ext q₁ q₂; simp only [QBCon.top_apply, iff_true]
  change ∃ a : quotChiSubalgebra qb4SubalgebraQB6,
    ((quotChiSubalgebraIso qb4SubalgebraQB6).conEquiv
      (quotChiConOf (⊤ : QBCon qb4SubalgebraQB6))) a ⊥ ∧ q₁ ∆ q₂ ≤ (a : QuotChi QB6)
  exact ⟨⊤, by simp, le_top⟩

/-- In the concrete congruence extension of $\theta = \nabla_{\mathbf{4}}$, the flat quotient
factor $\theta_2' = \theta_2 \cup \{\langle e, e \rangle, \langle f, f \rangle\}$ on
$\mathbf{6}/\tau^{\mathbf{6}}$. -/
@[expose] noncomputable def example51Theta2Prime : QBCon (QuotTau QB6) :=
  flatExtendCon (isFlat_quotTau QB6) (quotTauSubalgebra qb4SubalgebraQB6)
    ((quotTauSubalgebraIso qb4SubalgebraQB6).conEquiv (quotTauConOf (⊤ : QBCon qb4SubalgebraQB6)))

private theorem mkQuot_mem_quotTauSubalgebra_qb4_iff (x : QB6) :
    (tauCon QB6).mkQuot x ∈ quotTauSubalgebra qb4SubalgebraQB6 ↔ x ∈ qb4SubalgebraQB6 := by
  refine ⟨?_, fun hx ↦ ⟨(tauCon qb4SubalgebraQB6).mkQuot ⟨x, hx⟩, rfl⟩⟩
  rintro ⟨q, hq⟩; refine QBCon.Quotient.ind (fun z hz ↦ ?_) q hq
  change quotTauSubalgebraEmbedding qb4SubalgebraQB6 ((tauCon qb4SubalgebraQB6).mkQuot z) =
    (tauCon QB6).mkQuot x at hz
  rw [quotTauSubalgebraEmbedding_mkQuot, QBCon.mkQuot_eq_iff, tauCon_iff] at hz
  rcases hz with rfl | ⟨_, hxr⟩; · exact z.2
  rw [isRegular_iff] at hxr; cases x <;> cases hxr <;> simp

/-- Explicit characterization of $\theta_2'$ on $\mathbf{6}/\tau^{\mathbf{6}}$: two $\tau$-classes
`x/τ` and `y/τ` are related iff either both `x, y ∈ {0, a, b, 1}` (the $\theta_2$-block) or
`x = y` (giving the singleton blocks `{e}` and `{f}`). -/
theorem example51Theta2Prime_mkQuot_iff (x y : QB6) :
    example51Theta2Prime ((tauCon QB6).mkQuot x) ((tauCon QB6).mkQuot y) ↔
      (x ∈ qb4SubalgebraQB6 ∧ y ∈ qb4SubalgebraQB6) ∨ x = y := by
  rw [example51Theta2Prime, flatExtendCon_apply]
  refine ⟨?_, ?_⟩
  · rintro (⟨hx, hy, _⟩ | hxy)
    · exact Or.inl ⟨(mkQuot_mem_quotTauSubalgebra_qb4_iff x).mp hx,
        (mkQuot_mem_quotTauSubalgebra_qb4_iff y).mp hy⟩
    · rw [QBCon.mkQuot_eq_iff, tauCon_iff] at hxy
      rcases hxy with rfl | ⟨hx, hy⟩; · exact Or.inr rfl
      rw [isRegular_iff] at hx hy
      exact Or.inl ⟨by cases x <;> cases hx <;> simp, by cases y <;> cases hy <;> simp⟩
  · rintro (⟨hx, hy⟩ | rfl)
    · exact Or.inl ⟨(mkQuot_mem_quotTauSubalgebra_qb4_iff x).mpr hx,
        (mkQuot_mem_quotTauSubalgebra_qb4_iff y).mpr hy, by simp⟩
    · exact Or.inr rfl

/-- The congruence on $\mathbf{6}$ extending $\nabla_{\mathbf{4}}$ constructed by the subdirect
extension procedure. -/
@[expose] noncomputable def example51ExtendedCon : QBCon QB6 := qbExtendCon qb4SubalgebraQB6 ⊤

/-- Explicit characterization of `example51ExtendedCon` on $\mathbf{6}$: `x` and `y` are related
iff both belong to $\{0, a, b, 1\}$ or `x = y`. -/
theorem example51ExtendedCon_iff (x y : QB6) :
    example51ExtendedCon x y ↔ (x ∈ qb4SubalgebraQB6 ∧ y ∈ qb4SubalgebraQB6) ∨ x = y := by
  change (example51Theta1Prime.prod example51Theta2Prime)
    (subdirectEmbedding QB6 x) (subdirectEmbedding QB6 y) ↔ _
  rw [subdirectEmbedding_apply, subdirectEmbedding_apply, QBCon.prod_apply,
    example51Theta1Prime_eq_top, QBCon.top_apply, true_and, example51Theta2Prime_mkQuot_iff]

/-- `example51ExtendedCon` restricts to $\nabla$ on `qb4SubalgebraQB6` while remaining strictly
smaller than $\nabla_{\mathbf{6}}$ (`e` and `f` form singleton congruence classes). -/
theorem example51ExtendedCon_restrict_and_ne_top :
    example51ExtendedCon.restrict qb4SubalgebraQB6 = ⊤ ∧ example51ExtendedCon ≠ ⊤ := by
  refine ⟨qbExtendCon_restrict qb4SubalgebraQB6 ⊤, fun h ↦ ?_⟩
  have hef : example51ExtendedCon .e .f := by rw [h]; trivial
  rw [example51ExtendedCon_iff] at hef
  rcases hef with ⟨he, _⟩ | hef
  · rw [mem_qb4SubalgebraQB6_iff] at he; rcases he with h | h | h | h <;> cases h
  · cases hef

/-- Product congruence $\theta_1' \times \theta_2'$ transported to $\mathbf{2} \times \mathbf{F}_5$,
whose restriction to the subalgebra $\mathbf{2} \times \mathbf{F}_3$ recovers
$\nabla_{\mathbf{2}} \times \nabla_{\mathbf{F}_3}$. -/
@[expose] noncomputable def example51ProdCon : QBCon (QB2 × F5) :=
  (quotChiQB6IsoQB2.conEquiv example51Theta1Prime).prod
    (quotTauQB6IsoF5.conEquiv example51Theta2Prime)

/-- Restricting `example51ProdCon` on $\mathbf{2} \times \mathbf{F}_5$ to the subalgebra
$\mathbf{2} \times \mathbf{F}_3$ yields $\nabla_{\mathbf{2}} \times \nabla_{\mathbf{F}_3}$. -/
theorem example51ProdCon_restrict :
    (example51ProdCon.restrict ((⊤ : QBSubalgebra QB2).prod f3SubalgebraF5)).comap
      (QBSubalgebra.prodIso (⊤ : QBSubalgebra QB2) f3SubalgebraF5).toQBHom =
      (⊤ : QBCon (⊤ : QBSubalgebra QB2)).prod (⊤ : QBCon f3SubalgebraF5) := by
  rw [example51ProdCon, QBCon.comap_prodIso_restrict_prod]
  congr 1
  · ext x y; simp [example51Theta1Prime_eq_top]
  · ext ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    simp only [QBCon.restrict_apply, QBCon.top_apply, iff_true, QBIso.conEquiv_apply]
    cases x <;> cases y <;>
      exact (example51Theta2Prime_mkQuot_iff _ _).mpr (Or.inl ⟨by simp, by simp⟩)

end Example51

end Papers.arxiv_2510_23094
