module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula Menchón, Ricardo O. Rodriguez,
   "Twist-structures isomorphic to modal Nelson lattices", arXiv:2504.08109,
   https://arxiv.org/abs/2504.08109. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08109.ModalNelson
public import PaperLib.Logic.NonClassical.NelsonSubvariety

/-!
# Subvarieties of Modal Nelson Lattices: $\mathcal{MNN}$ and $\mathcal{MNR}$

This module formalizes Section 5 (`\label{sec5}`, lines 875–1000 of
`articuloversionfinal__1_.tex`) from Paula Menchón and Ricardo O. Rodriguez,
*Twist-structures isomorphic to modal Nelson lattices* (`arXiv:2504.08109`).

## Main declarations

- `Papers.arxiv_2504_08109.phiHomo_paper`: twist coordinate formulas (`\eqref{fipares}`),
  Busaniche–Cignoli Theorem 5.4, and normality equation (`\eqref{NormalN3}`).
- `Papers.arxiv_2504_08109.IsModalNormalNelson`: variety $\mathcal{MNN}$ of modal normal
  Nelson lattices (`\nabla x = \Delta x`), dense-filter lemmas, and the modal
  twist characterization `modalNormalNelson_iff_exists_twist_denseFilter`.
- `Papers.arxiv_2504_08109.IsModalPhiRegularNelson`: variety $\mathcal{MNR}$ of modal
  $\phi$-regular Nelson lattices, lift of $\Phi(\mathbf{A})$ to a modal Nelson subalgebra,
  crisp-witnessed regularity closure, and Theorem
  `\label{CharRegNelsonlattice}` (`isModalPhiRegularNelson_iff_idempotentHeyting`,
  `isModalPhiRegularNelson_twist_iff`, and `charRegNelsonLattice_paper`).
- Concrete witness and separation theorems on `Order.AsNelson Bool`, `Order.NelsonThree`, and
  `Fig2Nelson`.

## Axiom profile & errata

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2504_08109

universe u

open Order
open Order.FLewAlgebra (sneg)
open Order.NelsonLattice (IdempotentHeyting PhiAlg nabla nabla_eq delta delta_eq phi phi_eq
  phiHom phiHom_apply phiHom_surjective phi_sneg phi_idem phiSubalgebra mem_phiSubalgebra_iff
  IsNormal isNormal_def isNormal_iff_equiv isNormal_iff_of_nelsonEquiv isNormal_nelsonTwist_iff
  isNormal_iff_canonicalBooleanFilter_eq_bot isNormal_iff_exists_twist_denseBooleanFilter
  IsPhiRegular isPhiRegular_def isPhiRegular_iff isPhiRegular_iff_of_nelsonEquiv
  isPhiRegular_nelsonTwist_iff isPhiRegular_iff_heyting_stone isPhiRegular_iff_stone_eq
  canonicalBooleanFilter sq_idem)

/-! ### Unary Operators, Twist Coordinates, and Theorem `\label{PhiHomo}` -/

/-- Definitional equations for the Busaniche–Cignoli unary operators $\nabla$, $\Delta$, and
$\phi$ in any Nelson lattice (Section 5, L880–884). -/
theorem unary_ops_paper {A : Type*} [NelsonLattice A] (x : A) :
    nabla x = sneg ((sneg (x ^ 2)) ^ 2) ∧
      delta x = (sneg ((sneg x) ^ 2)) ^ 2 ∧
      phi x = delta x ⊓ (nabla (x ⊔ sneg x) ⊔ x) :=
  ⟨nabla_eq x, delta_eq x, phi_eq x⟩

/-- Coordinate formulas `\eqref{fipares}` (L886–890) for $\nabla$, $\Delta$, and $\phi$ on any
Nelson twist-structure `NelsonTwist F`. -/
theorem twist_unary_ops_paper {H : Type*} [HeytingAlgebra H] {F : BooleanFilter H}
    (p : NelsonTwist F) :
    ((nabla p).fst = p.fstᶜᶜ ∧ (nabla p).snd = p.fstᶜ) ∧
      ((delta p).fst = p.sndᶜ ∧ (delta p).snd = p.sndᶜᶜ) ∧
      ((phi p).fst = p.fstᶜᶜ ∧ (phi p).snd = p.sndᶜᶜ) :=
  ⟨⟨NelsonTwist.fst_nabla p, NelsonTwist.snd_nabla p⟩,
    ⟨NelsonTwist.fst_delta p, NelsonTwist.snd_delta p⟩,
    ⟨NelsonTwist.fst_phi p, NelsonTwist.snd_phi p⟩⟩

/-- Pointwise equivalence between `\eqref{NormalN3}` ($\nabla x = \Delta x$) and
$\sim x^2 \Rightarrow x^2 = (\sim x \Rightarrow x)^2$ (L904–910). -/
theorem nabla_eq_delta_iff_himp_eq {A : Type*} [NelsonLattice A] (x : A) :
    nabla x = delta x ↔ sneg (x ^ 2) ⇨ x ^ 2 = (sneg x ⇨ x) ^ 2 := by
  rw [Order.NelsonLattice.nabla_eq_sneg_sq_himp_sq, Order.NelsonLattice.delta_eq_sneg_himp_sq]

/-- Busaniche–Cignoli Theorem 5.4 (`\label{PhiHomo}`, L895–899): the image $\phi(A)$ carried by
`PhiAlg A` forms a Nelson lattice with lattice operations $x \star' y = \phi(x \star y)$ and
inherited $*$, $\Rightarrow$, $\top$, $\bot$, and `phiHom A` is a surjective Nelson
homomorphism onto `PhiAlg A`. -/
theorem phiHomo_paper (A : Type*) [NelsonLattice A] :
    (∀ y : A, (∃ u : PhiAlg A, u.val = y) ↔ y ∈ Set.range (phi : A → A)) ∧
      (∀ u v : PhiAlg A,
        (u ⊔ v).val = phi (u.val ⊔ v.val) ∧ (u ⊓ v).val = phi (u.val ⊓ v.val) ∧
          (u * v).val = u.val * v.val ∧ (u ⇨ v).val = u.val ⇨ v.val) ∧
      ((⊤ : PhiAlg A).val = ⊤ ∧ (⊥ : PhiAlg A).val = ⊥) ∧
      (∀ a : A, (phiHom A a).val = phi a) ∧ Function.Surjective (phiHom A) := by
  refine ⟨fun y ↦ ⟨fun ⟨u, hu⟩ ↦ ⟨u.val, hu ▸ u.isFixed⟩,
      fun hy ↦ ⟨⟨y, Order.NelsonLattice.phi_eq_self_of_mem_range hy⟩, rfl⟩⟩,
    fun u v ↦ ⟨PhiAlg.val_sup u v, PhiAlg.val_inf u v, PhiAlg.val_mul u v, PhiAlg.val_himp u v⟩,
    ⟨PhiAlg.val_top, PhiAlg.val_bot⟩, fun a ↦ phiHom_apply a, phiHom_surjective A⟩

/-! ### Section 5.1: Modal Normal Nelson Lattices ($\mathcal{MNN}$) -/

/-- Lemma `\label{DensequivHeyting}` (Busaniche–Cignoli Lemma 6.2, L914–922): four equivalent
conditions characterizing $x \wedge y = \bot$ and $x \vee y \in D(\mathbf{H})$. -/
theorem densequiv_heyting {H : Type*} [HeytingAlgebra H] (x y : H) :
    List.TFAE [x ⊓ y = ⊥ ∧ x ⊔ y ∈ denseFilter H, x ⊓ y = ⊥ ∧ xᶜ ⊓ yᶜ = ⊥,
      xᶜ = yᶜᶜ, xᶜ ⇨ x = yᶜ] :=
  Order.denseFilter_tfae x y

/-- Theorem `\label{CharacNormalNelsonAlgebras}` (Busaniche–Cignoli Theorem 6.3, L924–926):
a Nelson lattice satisfies $\nabla x = \Delta x$ iff it is isomorphic to the twist-structure over
the dense filter $D(\mathbf{H})$ of some Heyting algebra $\mathbf{H}$. -/
theorem characNormalNelsonAlgebras {A : Type u} [NelsonLattice A] :
    (∀ x : A, nabla x = delta x) ↔
      ∃ (H : Type u) (_ : HeytingAlgebra H),
        Nonempty (NelsonEquiv A (NelsonTwist (denseBooleanFilter H))) := by
  rw [← isNormal_def]; exact isNormal_iff_exists_twist_denseBooleanFilter

/-- A modal Nelson lattice belongs to the subvariety $\mathcal{MNN}$ of *modal normal Nelson
lattices* (L928) if its non-modal reduct satisfies `\eqref{NormalN3}` ($\nabla x = \Delta x$). -/
def IsModalNormalNelson (A : Type*) [ModalNelsonLattice A] : Prop := IsNormal A
/-- Definitional equality for `IsModalNormalNelson`. -/
theorem isModalNormalNelson_def (A : Type*) [ModalNelsonLattice A] :
    IsModalNormalNelson A = IsNormal A := by rfl
/-- Equivalence between `IsModalNormalNelson` and non-modal normality `IsNormal`. -/
@[simp, grind =] theorem isModalNormalNelson_iff (A : Type*) [ModalNelsonLattice A] :
    IsModalNormalNelson A ↔ IsNormal A := Iff.rfl
theorem isModalNormalNelson_iff_nabla_eq_delta (A : Type*) [ModalNelsonLattice A] :
    IsModalNormalNelson A ↔ ∀ x : A, nabla x = delta x := isNormal_def A
theorem isModalNormalNelson_iff_himp_eq (A : Type*) [ModalNelsonLattice A] :
    IsModalNormalNelson A ↔ ∀ x : A, sneg (x ^ 2) ⇨ x ^ 2 = (sneg x ⇨ x) ^ 2 :=
  isNormal_iff_equiv
theorem isModalNormalNelson_iff_of_modalEquiv {A B : Type*} [ModalNelsonLattice A]
    [ModalNelsonLattice B] (e : ModalNelsonEquiv A B) :
    IsModalNormalNelson A ↔ IsModalNormalNelson B :=
  isNormal_iff_of_nelsonEquiv e.toNelsonEquiv

/-- Bridge noting that `IsModalDenseCompatible H` from `ModalHeyting.lean` encodes equations
`\eqref{N1}` and `\eqref{N2}` (L932–933). -/
theorem isModalDenseCompatible_paper_eqs {H : Type*} [ModalHeytingAlgebra H] :
    IsModalDenseCompatible H ↔
      (∀ a : H, (ModalHeytingAlgebra.box a)ᶜᶜ = (ModalHeytingAlgebra.diamond aᶜ)ᶜ) ∧
        (∀ a : H, (ModalHeytingAlgebra.box aᶜ)ᶜ = (ModalHeytingAlgebra.diamond a)ᶜᶜ) :=
  isModalDenseCompatible_iff

/-- Lemma `\label{normal1}` (filter compatibility, L936–942): if `H` satisfies `\eqref{N1}` and
`\eqref{N2}` (`IsModalDenseCompatible H`), then `denseBooleanFilter H` satisfies `(F)`. -/
theorem isModalTwistFilter_denseBooleanFilter {H : Type*} [ModalHeytingAlgebra H]
    (h : IsModalDenseCompatible H) : IsModalTwistFilter (denseBooleanFilter H) := by
  rw [isModalTwistFilter_iff]; intro a b hab hmem
  have hmem' : a ⊔ b ∈ denseFilter H :=
    Order.mem_denseFilter_iff.mpr (BooleanFilter.mem_bot.mp hmem)
  have hac : aᶜ = bᶜᶜ := ((densequiv_heyting a b).out 1 3).mp
    (show a ⊓ b = ⊥ ∧ a ⊔ b ∈ denseFilter H from ⟨hab, hmem'⟩)
  have h1 : (ModalHeytingAlgebra.box a)ᶜ = (ModalHeytingAlgebra.diamond bᶜᶜ)ᶜᶜ := by
    rw [h.compl_box a, hac]
  have h2 : (ModalHeytingAlgebra.diamond bᶜᶜ)ᶜᶜ = (ModalHeytingAlgebra.box bᶜ)ᶜ :=
    (h.compl_box bᶜ).symm
  have hdense : ModalHeytingAlgebra.box a ⊓ ModalHeytingAlgebra.diamond b = ⊥ ∧
      ModalHeytingAlgebra.box a ⊔ ModalHeytingAlgebra.diamond b ∈ denseFilter H :=
    ((densequiv_heyting (ModalHeytingAlgebra.box a) (ModalHeytingAlgebra.diamond b)).out 3 1).mp
      (h1.trans (h2.trans (h.compl_box_compl b)))
  exact BooleanFilter.mem_bot.mpr (Order.mem_denseFilter_iff.mp hdense.2)

/-- Lemma `\label{normal1}` (subalgebra form, L936–938): under `IsModalDenseCompatible H`,
`NelsonTwist (denseBooleanFilter H)` embeds as a modal Nelson subalgebra of
`NelsonTwist (fullBooleanFilter H)`. -/
def denseTwistSubalgebra {H : Type*} [ModalHeytingAlgebra H] (h : IsModalDenseCompatible H) :
    ModalNelsonSubalgebra (NelsonTwist (fullBooleanFilter H)) :=
  twistSubalgebraOfModalFilter (denseBooleanFilter H) (isModalTwistFilter_denseBooleanFilter h)
theorem mem_denseTwistSubalgebra_iff {H : Type*} [ModalHeytingAlgebra H]
    (h : IsModalDenseCompatible H) {p : NelsonTwist (fullBooleanFilter H)} :
    p ∈ denseTwistSubalgebra h ↔ p.fst ⊔ p.snd ∈ denseBooleanFilter H :=
  mem_twistSubalgebraOfModalFilter_iff (denseBooleanFilter H)
    (isModalTwistFilter_denseBooleanFilter h)
/-- Canonical isomorphism between `NelsonTwist (denseBooleanFilter H)` and
`denseTwistSubalgebra h` under `IsModalDenseCompatible H`. -/
def denseTwistSubalgebraEquiv {H : Type*} [ModalHeytingAlgebra H] (h : IsModalDenseCompatible H) :
    let _ : Fact (IsModalTwistFilter (denseBooleanFilter H)) :=
      ⟨isModalTwistFilter_denseBooleanFilter h⟩
    ModalNelsonEquiv (NelsonTwist (denseBooleanFilter H)) (denseTwistSubalgebra h) :=
  twistSubalgebraEquiv (denseBooleanFilter H) (isModalTwistFilter_denseBooleanFilter h)

/-- Lemma `\label{normal2}` (L944–950): if `A` is a modal normal Nelson lattice, then its
idempotent skeleton `IdempotentHeyting A` satisfies equations `\eqref{N1}` and `\eqref{N2}`. -/
theorem isModalDenseCompatible_idempotentHeyting {A : Type*} [ModalNelsonLattice A]
    (h : IsModalNormalNelson A) : IsModalDenseCompatible (IdempotentHeyting A) := by
  have hn : ∀ x : A, nabla x = delta x := (isModalNormalNelson_iff_nabla_eq_delta A).mp h
  refine isModalDenseCompatible_iff.mpr ⟨fun a ↦ IdempotentHeyting.ext ?_,
    fun a ↦ IdempotentHeyting.ext ?_⟩
  · have hlhs : ((ModalHeytingAlgebra.box a)ᶜᶜ).val = delta (ModalNelsonLattice.mbox a.val) := by
      simp only [IdempotentHeyting.val_compl, idempotent_box_val]
      rw [← nabla_eq, hn (ModalNelsonLattice.mbox a.val), delta_eq, sq_idem, ← delta_eq]
    have hrhs : ((ModalHeytingAlgebra.diamond aᶜ)ᶜ).val =
        delta (ModalNelsonLattice.mbox a.val) := by
      simp only [IdempotentHeyting.val_compl, idempotent_diamond_val,
        ModalNelsonLattice.mdiamond_sq_idem]
      rw [← ModalNelsonLattice.sneg_mbox_eq_mdiamond_sneg, ← delta_eq]
    exact hlhs.trans hrhs.symm
  · have hlhs : ((ModalHeytingAlgebra.box aᶜ)ᶜ).val =
        delta (ModalNelsonLattice.mdiamond a.val) := by
      simp only [IdempotentHeyting.val_compl, idempotent_box_val, ModalNelsonLattice.mbox_sq_idem]
      rw [← ModalNelsonLattice.sneg_mdiamond_eq_mbox_sneg, ← delta_eq]
    have hrhs : ((ModalHeytingAlgebra.diamond a)ᶜᶜ).val =
        delta (ModalNelsonLattice.mdiamond a.val) := by
      simp only [IdempotentHeyting.val_compl, idempotent_diamond_val]
      rw [← nabla_eq, hn (ModalNelsonLattice.mdiamond a.val), delta_eq, sq_idem, ← delta_eq]
    exact hlhs.trans hrhs.symm

private def twistCastEquiv {H : Type*} [ModalHeytingAlgebra H] {F₁ F₂ : BooleanFilter H}
    (heq : F₁ = F₂) (h₁ : IsModalTwistFilter F₁) (h₂ : IsModalTwistFilter F₂) :
    let _ : Fact (IsModalTwistFilter F₁) := ⟨h₁⟩
    let _ : Fact (IsModalTwistFilter F₂) := ⟨h₂⟩
    ModalNelsonEquiv (NelsonTwist F₁) (NelsonTwist F₂) := by
  let _ : Fact (IsModalTwistFilter F₁) := ⟨h₁⟩
  let _ : Fact (IsModalTwistFilter F₂) := ⟨h₂⟩
  refine ⟨⟨⟨fun p ↦ ⟨p.fst, p.snd, p.disjoint, heq ▸ p.sup_mem⟩,
        ?_, ?_, ?_, ?_, ?_⟩, fun q ↦ ⟨q.fst, q.snd, q.disjoint, heq.symm ▸ q.sup_mem⟩,
      ?_, ?_⟩, ?_, ?_⟩ <;> (try intro _; try intro _) <;> exact NelsonTwist.ext rfl rfl

/-- Theorem (Section 5.1, L954–956): a modal Nelson lattice `A` belongs to $\mathcal{MNN}$ iff
there exists a modal Heyting algebra `H` satisfying `\eqref{N1}` and `\eqref{N2}` such that `A` is
isomorphic as a modal Nelson lattice to `NelsonTwist (denseBooleanFilter H)`. -/
theorem modalNormalNelson_iff_exists_twist_denseFilter {A : Type u} [ModalNelsonLattice A] :
    IsModalNormalNelson A ↔
      ∃ (H : Type u) (_ : ModalHeytingAlgebra H) (h : IsModalDenseCompatible H),
        let _ : Fact (IsModalTwistFilter (denseBooleanFilter H)) :=
          ⟨isModalTwistFilter_denseBooleanFilter h⟩
        Nonempty (ModalNelsonEquiv A (NelsonTwist (denseBooleanFilter H))) := by
  constructor
  · intro h
    have hc := isModalDenseCompatible_idempotentHeyting h
    have hbot : canonicalBooleanFilter A = denseBooleanFilter (IdempotentHeyting A) :=
      (isNormal_iff_canonicalBooleanFilter_eq_bot A).mp ((isModalNormalNelson_iff A).mp h)
    let _ : Fact (IsModalTwistFilter (denseBooleanFilter (IdempotentHeyting A))) :=
      ⟨isModalTwistFilter_denseBooleanFilter hc⟩
    refine ⟨IdempotentHeyting A, inferInstance, hc, ⟨(canonicalModalEquiv A).trans
      (twistCastEquiv hbot (isModalTwistFilter_canonicalBooleanFilter A)
        (isModalTwistFilter_denseBooleanFilter hc))⟩⟩
  · rintro ⟨H, _, hcompat, ⟨e⟩⟩
    let _ : Fact (IsModalTwistFilter (denseBooleanFilter H)) :=
      ⟨isModalTwistFilter_denseBooleanFilter hcompat⟩
    exact (isModalNormalNelson_iff_of_modalEquiv e).mpr
      ((isModalNormalNelson_iff _).mpr ((isNormal_nelsonTwist_iff _).mpr rfl))

/-! ### Section 5.2: Modal $\phi$-Regular Nelson Lattices ($\mathcal{MNR}$) -/

/-- Non-modal equational characterization of $\phi$-regularity (L967–971). -/
theorem isPhiRegular_iff_paper_eq (A : Type*) [NelsonLattice A] :
    IsPhiRegular A ↔ ∀ x : A, (sneg (x ^ 2)) ^ 2 ⊔ (sneg ((sneg (x ^ 2)) ^ 2)) ^ 2 = ⊤ :=
  isPhiRegular_iff_stone_eq A

/-- A modal Nelson lattice belongs to the subvariety $\mathcal{MNR}$ of *modal $\phi$-regular
Nelson lattices* (L973–976) if its non-modal reduct is $\phi$-regular and
$\blacksquare \phi(x) = \phi(\blacksquare x)$ for all $x$. -/
def IsModalPhiRegularNelson (A : Type*) [ModalNelsonLattice A] : Prop :=
  IsPhiRegular A ∧ ∀ x : A, ModalNelsonLattice.mbox (phi x) = phi (ModalNelsonLattice.mbox x)
/-- Definitional equality for `IsModalPhiRegularNelson`. -/
theorem isModalPhiRegularNelson_def (A : Type*) [ModalNelsonLattice A] :
    IsModalPhiRegularNelson A =
      (IsPhiRegular A ∧
        ∀ x : A, ModalNelsonLattice.mbox (phi x) = phi (ModalNelsonLattice.mbox x)) := by rfl
/-- Unfolded characterization of `IsModalPhiRegularNelson`. -/
@[simp, grind =] theorem isModalPhiRegularNelson_iff (A : Type*) [ModalNelsonLattice A] :
    IsModalPhiRegularNelson A ↔
      IsPhiRegular A ∧
        ∀ x : A, ModalNelsonLattice.mbox (phi x) = phi (ModalNelsonLattice.mbox x) := Iff.rfl
theorem IsModalPhiRegularNelson.isPhiRegular {A : Type*} [ModalNelsonLattice A]
    (h : IsModalPhiRegularNelson A) : IsPhiRegular A := h.1
theorem IsModalPhiRegularNelson.mbox_phi {A : Type*} [ModalNelsonLattice A]
    (h : IsModalPhiRegularNelson A) (x : A) :
    ModalNelsonLattice.mbox (phi x) = phi (ModalNelsonLattice.mbox x) := h.2 x
/-- In any modal $\phi$-regular Nelson lattice, $\phi$ also commutes with $\blacklozenge$. -/
theorem IsModalPhiRegularNelson.mdiamond_phi {A : Type*} [ModalNelsonLattice A]
    (h : IsModalPhiRegularNelson A) (x : A) :
    ModalNelsonLattice.mdiamond (phi x) = phi (ModalNelsonLattice.mdiamond x) := by
  rw [ModalNelsonLattice.mdiamond_eq, ModalNelsonLattice.mdiamond_eq, ← phi_sneg, h.mbox_phi,
    phi_sneg]

/-- Lift of `Order.NelsonLattice.phiSubalgebra` to a `ModalNelsonSubalgebra A` when `A` is modal
$\phi$-regular (L975). -/
def modalPhiSubalgebra {A : Type*} [ModalNelsonLattice A] (h : IsModalPhiRegularNelson A) :
    ModalNelsonSubalgebra A where
  toNelsonSubalgebra := phiSubalgebra h.isPhiRegular
  mbox_mem' {a} ha := (mem_phiSubalgebra_iff h.isPhiRegular).mpr <| by
    have ha' : phi a = a := (mem_phiSubalgebra_iff h.isPhiRegular).mp ha
    rw [← h.mbox_phi a, ha']
  mdiamond_mem' {a} ha := (mem_phiSubalgebra_iff h.isPhiRegular).mpr <| by
    have ha' : phi a = a := (mem_phiSubalgebra_iff h.isPhiRegular).mp ha
    rw [← h.mdiamond_phi a, ha']
@[simp, grind =] theorem mem_modalPhiSubalgebra_iff {A : Type*} [ModalNelsonLattice A]
    (h : IsModalPhiRegularNelson A) {a : A} : a ∈ modalPhiSubalgebra h ↔ phi a = a :=
  mem_phiSubalgebra_iff h.isPhiRegular
theorem coe_modalPhiSubalgebra_eq {A : Type*} [ModalNelsonLattice A]
    (h : IsModalPhiRegularNelson A) :
    (modalPhiSubalgebra h : Set A) = {a : A | phi a = a} :=
  Set.ext fun _ ↦ mem_modalPhiSubalgebra_iff h

/-- Endomorphism realization of $\phi$ as a `ModalNelsonHom A A` when `A` is modal
$\phi$-regular. -/
def modalPhiEndo {A : Type*} [ModalNelsonLattice A] (h : IsModalPhiRegularNelson A) :
    ModalNelsonHom A A where
  toNelsonHom := Order.NelsonLattice.phiEndo h.isPhiRegular
  map_mbox' a := by
    change (Order.NelsonLattice.phiEndo h.isPhiRegular) (ModalNelsonLattice.mbox a) =
      ModalNelsonLattice.mbox ((Order.NelsonLattice.phiEndo h.isPhiRegular) a)
    rw [Order.NelsonLattice.phiEndo_apply, Order.NelsonLattice.phiEndo_apply, h.mbox_phi]
  map_mdiamond' a := by
    change (Order.NelsonLattice.phiEndo h.isPhiRegular) (ModalNelsonLattice.mdiamond a) =
      ModalNelsonLattice.mdiamond ((Order.NelsonLattice.phiEndo h.isPhiRegular) a)
    rw [Order.NelsonLattice.phiEndo_apply, Order.NelsonLattice.phiEndo_apply, h.mdiamond_phi]
@[simp, grind =] theorem modalPhiEndo_apply {A : Type*} [ModalNelsonLattice A]
    (h : IsModalPhiRegularNelson A) (a : A) : modalPhiEndo h a = phi a := by
  change (modalPhiEndo h).toNelsonHom a = phi a
  rw [show (modalPhiEndo h).toNelsonHom = Order.NelsonLattice.phiEndo h.isPhiRegular from rfl,
    Order.NelsonLattice.phiEndo_apply]
theorem isModalPhiRegularNelson_iff_modalPhiEndo {A : Type*} [ModalNelsonLattice A] :
    IsModalPhiRegularNelson A ↔ ∃ f : ModalNelsonHom A A, ∀ a : A, f a = phi a := by
  refine ⟨fun h ↦ ⟨modalPhiEndo h, modalPhiEndo_apply h⟩, fun ⟨f, hf⟩ ↦ ?_⟩
  refine ⟨Order.NelsonLattice.isPhiRegular_iff_nelsonHom.mpr ⟨f.toNelsonHom, hf⟩, fun x ↦ ?_⟩
  rw [← hf x, ← f.map_mbox, hf (ModalNelsonLattice.mbox x)]

private lemma modalEquiv_map_phi {A B : Type*} [ModalNelsonLattice A] [ModalNelsonLattice B]
    (e : ModalNelsonEquiv A B) (a : A) : e (phi a) = phi (e a) := by
  rw [← e.toNelsonEquiv_apply, Order.NelsonEquiv.map_phi, e.toNelsonEquiv_apply]

theorem isModalPhiRegularNelson_iff_of_modalEquiv {A B : Type*} [ModalNelsonLattice A]
    [ModalNelsonLattice B] (e : ModalNelsonEquiv A B) :
    IsModalPhiRegularNelson A ↔ IsModalPhiRegularNelson B := by
  rw [isModalPhiRegularNelson_iff, isModalPhiRegularNelson_iff,
    isPhiRegular_iff_of_nelsonEquiv e.toNelsonEquiv]
  refine and_congr Iff.rfl ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · have hy := congr_arg e (h (e.symm y))
    rwa [e.map_mbox, modalEquiv_map_phi e, modalEquiv_map_phi e, e.map_mbox,
      e.apply_symm_apply] at hy
  · have hx := congr_arg e.symm (h (e x))
    rwa [e.symm.map_mbox, modalEquiv_map_phi e.symm, modalEquiv_map_phi e.symm, e.symm.map_mbox,
      e.symm_apply_apply] at hx

/-- Bridge for Definition `\label{crisp-wit}` (L978–988): crisp-witnessed modal Heyting
algebras satisfy `Heyting.IsRegular` closure under both $\square$ and $\Diamond$. -/
theorem crispWitnessed_regular_closure {H : Type*} [ModalHeytingAlgebra H]
    (h : IsCrispWitnessed H) {x : H} (hx : Heyting.IsRegular x) :
    Heyting.IsRegular (ModalHeytingAlgebra.box x) ∧
      Heyting.IsRegular (ModalHeytingAlgebra.diamond x) :=
  ⟨h.isRegular_box hx, h.isRegular_diamond hx⟩

/-- Transport a `ModalNelsonEquiv A B` to a `ModalHeytingEquiv` on idempotent skeletons. -/
def modalHeytingEquivOfModalNelsonEquiv {A B : Type*} [ModalNelsonLattice A]
    [ModalNelsonLattice B] (e : ModalNelsonEquiv A B) :
    ModalHeytingEquiv (IdempotentHeyting A) (IdempotentHeyting B) where
  toFun x := ⟨e x.val, by rw [← e.map_pow, x.property]⟩
  invFun y := ⟨e.symm y.val, by rw [← e.symm.map_pow, y.property]⟩
  left_inv x := IdempotentHeyting.ext (e.symm_apply_apply x.val)
  right_inv y := IdempotentHeyting.ext (e.apply_symm_apply y.val)
  map_rel_iff' := e.map_le_map_iff
  map_box' x := IdempotentHeyting.ext (by simp only [idempotent_box_val, e.map_pow, e.map_mbox])
  map_diamond' x :=
    IdempotentHeyting.ext (by simp only [idempotent_diamond_val, e.map_pow, e.map_mdiamond])

/-- Fact-parameterized twist-structure characterization of $\mathcal{MNR}$. -/
theorem isModalPhiRegularNelson_twist_iff_of_fact {H : Type*} [ModalHeytingAlgebra H]
    (F : BooleanFilter H) [Fact (IsModalTwistFilter F)] :
    IsModalPhiRegularNelson (NelsonTwist F) ↔ IsCrispWitnessed H ∧ ∀ x : H, xᶜ ⊔ xᶜᶜ = ⊤ := by
  rw [isModalPhiRegularNelson_iff, isPhiRegular_nelsonTwist_iff F, isCrispWitnessed_iff]
  refine ⟨fun ⟨hstone, hm⟩ ↦ ⟨⟨fun x ↦ ?_, fun x ↦ ?_⟩, hstone⟩,
    fun ⟨⟨hbox, hdia⟩, hstone⟩ ↦ ⟨hstone, fun p ↦ ?_⟩⟩
  · let p : NelsonTwist F := ⟨x, xᶜ, inf_compl_self x, F.sup_compl_mem x⟩
    have hp := congr_arg NelsonTwist.fst (hm p)
    simp only [fst_twist_mbox, NelsonTwist.fst_phi] at hp; exact hp.symm
  · let q : NelsonTwist F := ⟨xᶜ, x, compl_inf_self x, sup_comm (a := xᶜ) _ ▸ F.sup_compl_mem x⟩
    have hq := congr_arg NelsonTwist.snd (hm q)
    simp only [snd_twist_mbox, NelsonTwist.snd_phi] at hq; exact hq.symm
  · exact NelsonTwist.ext (by simp only [fst_twist_mbox, NelsonTwist.fst_phi, hbox p.fst])
      (by simp only [snd_twist_mbox, NelsonTwist.snd_phi, hdia p.snd])

/-- Theorem `\label{CharRegNelsonlattice}` (twist-structure form, L990–1000): a modal
twist-structure `NelsonTwist F` is modal $\phi$-regular iff `H` is crisp-witnessed and satisfies
Stone's identity $-x \vee --x = \top$. -/
theorem isModalPhiRegularNelson_twist_iff {H : Type*} [ModalHeytingAlgebra H]
    (F : BooleanFilter H) (hF : IsModalTwistFilter F) :
    @IsModalPhiRegularNelson (NelsonTwist F) (modalNelsonOfTwist F hF) ↔
      IsCrispWitnessed H ∧ ∀ x : H, xᶜ ⊔ xᶜᶜ = ⊤ :=
  let _ : Fact (IsModalTwistFilter F) := ⟨hF⟩
  isModalPhiRegularNelson_twist_iff_of_fact F

/-- Theorem `\label{CharRegNelsonlattice}` (skeleton form, L990–1000): a modal Nelson lattice `A`
is modal $\phi$-regular iff its associated modal Heyting algebra `IdempotentHeyting A` is
crisp-witnessed and satisfies Stone's identity. -/
theorem isModalPhiRegularNelson_iff_idempotentHeyting {A : Type*} [ModalNelsonLattice A] :
    IsModalPhiRegularNelson A ↔
      IsCrispWitnessed (IdempotentHeyting A) ∧ ∀ x : IdempotentHeyting A, xᶜ ⊔ xᶜᶜ = ⊤ := by
  rw [isModalPhiRegularNelson_iff_of_modalEquiv (canonicalModalEquiv A),
    isModalPhiRegularNelson_twist_iff_of_fact (canonicalBooleanFilter A)]

/-- Theorem `\label{CharRegNelsonlattice}` (full existential form, L990–1000): `A` is modal
$\phi$-regular iff there exist a crisp-witnessed Stone modal Heyting algebra `H` and a compatible
Boolean filter `F` with `A ≃ₘₙ NelsonTwist F` and `H ≃ₘₕ IdempotentHeyting A`. -/
theorem charRegNelsonLattice_paper {A : Type u} [ModalNelsonLattice A] :
    IsModalPhiRegularNelson A ↔
      ∃ (H : Type u) (_ : ModalHeytingAlgebra H) (F : BooleanFilter H)
        (hF : IsModalTwistFilter F),
        let _ : Fact (IsModalTwistFilter F) := ⟨hF⟩
        IsCrispWitnessed H ∧ (∀ x : H, xᶜ ⊔ xᶜᶜ = ⊤) ∧
          Nonempty (ModalNelsonEquiv A (NelsonTwist F)) ∧
          Nonempty (ModalHeytingEquiv H (IdempotentHeyting A)) := by
  constructor
  · intro h
    have hid := isModalPhiRegularNelson_iff_idempotentHeyting.mp h
    exact ⟨IdempotentHeyting A, inferInstance, canonicalBooleanFilter A,
      isModalTwistFilter_canonicalBooleanFilter A, hid.1, hid.2, ⟨canonicalModalEquiv A⟩,
      ⟨ModalHeytingEquiv.refl (IdempotentHeyting A)⟩⟩
  · rintro ⟨H, _, F, hF, hcw, hst, ⟨e⟩, _⟩
    let _ : Fact (IsModalTwistFilter F) := ⟨hF⟩
    exact (isModalPhiRegularNelson_iff_of_modalEquiv e).mpr
      ((isModalPhiRegularNelson_twist_iff_of_fact F).mpr ⟨hcw, hst⟩)

/-! ### Concrete Witness and Separation Checks -/

/-- Trivial identity modal Nelson lattice structure $(\blacksquare = \mathrm{id},
\blacklozenge = \mathrm{id})$ on any Nelson lattice `A`. -/
@[instance_reducible]
def identityModalNelson (A : Type*) [NelsonLattice A] : ModalNelsonLattice A :=
  ModalNelsonLattice.ofBoxRegular id id (fun x ↦ (Order.NelsonLattice.sneg_sneg x).symm)
    (fun _ _ h ↦ ⟨h, h⟩) (fun _ _ ↦ rfl)
theorem identityModalNelson_mbox {A : Type*} [NelsonLattice A] (a : A) :
    @ModalNelsonLattice.mbox A (identityModalNelson A) a = a := by rfl
theorem identityModalNelson_mdiamond {A : Type*} [NelsonLattice A] (a : A) :
    @ModalNelsonLattice.mdiamond A (identityModalNelson A) a = a := by rfl

/-- Positive non-trivial witness: `Order.AsNelson Bool` equipped with trivial identity modal
operators belongs to both $\mathcal{MNN}$ and $\mathcal{MNR}$. -/
theorem asNelsonBool_modalNormal_and_phiRegular :
    let _ := identityModalNelson (AsNelson Bool)
    Nontrivial (AsNelson Bool) ∧
      IsModalNormalNelson (AsNelson Bool) ∧ IsModalPhiRegularNelson (AsNelson Bool) := by
  let _ := identityModalNelson (AsNelson Bool)
  exact ⟨inferInstance, (isModalNormalNelson_iff _).mpr AsNelson.isNormal,
    (isModalPhiRegularNelson_iff _).mpr ⟨AsNelson.isPhiRegular, fun _ ↦ rfl⟩⟩

/-- `Fig1Heyting` is Stonean, yet fails crisp-witnessedness at `.b` since
`box (.bᶜᶜ) = .c ≠ .top = (box .b)ᶜᶜ`. -/
theorem fig1Heyting_stone_and_not_crispWitnessed :
    (∀ x : Fig1Heyting, xᶜ ⊔ xᶜᶜ = ⊤) ∧ ¬ IsCrispWitnessed Fig1Heyting := by
  refine ⟨fun x ↦ by cases x <;> decide, fun hcw ↦ ?_⟩
  have hbad := hcw.compl_compl_box .b; revert hbad; decide

/-- `Fig2Nelson` is non-modally $\phi$-regular, yet belongs to neither $\mathcal{MNN}$ (broken by
`fig2n5 = (⊥, ⊥)`) nor $\mathcal{MNR}$ (since `Fig1Heyting` fails crisp-witnessedness at `.b`). -/
theorem fig2Nelson_not_modalNormal_not_modalPhiRegular :
    IsPhiRegular Fig2Nelson ∧
      ¬ IsModalNormalNelson Fig2Nelson ∧ ¬ IsModalPhiRegularNelson Fig2Nelson := by
  refine ⟨(isPhiRegular_nelsonTwist_iff _).mpr fig1Heyting_stone_and_not_crispWitnessed.1,
    fun hnorm ↦ ?_, fun hreg ↦ ?_⟩
  · have hnd := (isModalNormalNelson_iff_nabla_eq_delta Fig2Nelson).mp hnorm fig2n5
    have hfst_eq : fig2n5.fst = fig2n5.snd :=
      ((NelsonTwist.fst_sneg fig2n5).symm.trans
        (congr_arg NelsonTwist.fst fig2n5_fixed_points.1)).symm
    have hbot : fig2n5.fst = ⊥ := by
      rw [← inf_idem fig2n5.fst]
      conv_lhs => rhs; rw [hfst_eq]
      exact fig2n5.disjoint
    have hfst := congr_arg NelsonTwist.fst hnd
    rw [NelsonTwist.fst_nabla, NelsonTwist.fst_delta, hbot, hfst_eq.symm.trans hbot] at hfst
    revert hfst; decide
  · exact fig1Heyting_stone_and_not_crispWitnessed.2
      ((isModalPhiRegularNelson_twist_iff_of_fact _).mp hreg).1

/-- All four Boolean combinations of $(\mathcal{MNN}, \mathcal{MNR})$ are inhabited by nontrivial
modal Nelson lattices, proving independence of the two subvarieties. -/
theorem mnn_mnr_four_quadrants :
    (∃ (A : Type) (_ : ModalNelsonLattice A),
        Nontrivial A ∧ IsModalNormalNelson A ∧ IsModalPhiRegularNelson A) ∧
      (∃ (A : Type) (_ : ModalNelsonLattice A),
        Nontrivial A ∧ ¬ IsModalNormalNelson A ∧ IsModalPhiRegularNelson A) ∧
      (∃ (A : Type) (_ : ModalNelsonLattice A),
        Nontrivial A ∧ IsModalNormalNelson A ∧ ¬ IsModalPhiRegularNelson A) ∧
      (∃ (A : Type) (_ : ModalNelsonLattice A),
        Nontrivial A ∧ ¬ IsModalNormalNelson A ∧ ¬ IsModalPhiRegularNelson A) := by
  refine ⟨⟨AsNelson Bool, identityModalNelson _, asNelsonBool_modalNormal_and_phiRegular⟩, ?_, ?_,
    ⟨Fig2Nelson, inferInstance, ?_, fig2Nelson_not_modalNormal_not_modalPhiRegular.2⟩⟩
  · let _ := identityModalNelson NelsonThree
    exact ⟨NelsonThree, inferInstance, inferInstance,
      fun h ↦ NelsonThree.not_isNormal ((isModalNormalNelson_iff _).mp h),
      (isModalPhiRegularNelson_iff _).mpr ⟨NelsonThree.isPhiRegular, fun _ ↦ rfl⟩⟩
  · obtain ⟨A, _, hnt, hnorm, hnreg⟩ :=
      Order.NelsonLattice.exists_nontrivial_isNormal_not_isPhiRegular
    let _ := identityModalNelson A
    exact ⟨A, inferInstance, hnt, (isModalNormalNelson_iff _).mpr hnorm,
      fun h ↦ hnreg ((isModalPhiRegularNelson_iff _).mp h).1⟩
  · refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
    have hf := congr_arg NelsonTwist.fst h
    rw [NelsonTwist.fst_bot, NelsonTwist.fst_top] at hf
    exact bot_ne_top hf

end Papers.arxiv_2504_08109
