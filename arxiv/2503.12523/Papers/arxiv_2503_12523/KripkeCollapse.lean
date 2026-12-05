module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chrysafis, Hartonas, "Distribution-Free
   Modal Logics: Sahlqvist -- Van Benthem Correspondence", arXiv:2503.12523 (v1),
   https://arxiv.org/abs/2503.12523v1, DOI: https://doi.org/10.3390/logics3030010. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12523.SahlqvistCorrespondence
public import PaperLib.Logic.Modal.Correspondence
public import PaperLib.Logic.Modal.StandardTranslation

/-!
# Classical Kripke Collapse and Substructural Extensions (Section 5)

Formalization of Section 5.1, Remark `\label{double-duals in Kripke}`,
and Section 5.2 of *Distribution-Free Modal Logics: Sahlqvist -- Van
Benthem Correspondence* (`arXiv:2503.12523v1`).

## Source correspondence

- `main.tex`: lines 363--374,
  1647--1656, and 1657--1677.

## Formalization Notes

In Section 5.2 (`main.tex` line 1667), the third inequality in the residuation condition on
`G(Z_∂)` is printed as `B ⊆ G ↤ B`, a typographical slip for `D ⊆ G ↤ B`, which dualizes to
`A ⊇ F ↚ C` (`GrishinDualResiduation`).
-/

@[expose] public section

abbrev FirstOrder.Language.kripkeLanguage := @PaperLib.FirstOrder.Language.kripkeLanguage
abbrev SetRel.toKripkeStructure := @PaperLib.SetRel.toKripkeStructure
abbrev ModalFormula.standardTranslation := @PaperLib.ModalFormula.standardTranslation

namespace Papers.arxiv_2503_12523

open FirstOrder FirstOrder.MSLanguage
open scoped FirstOrder.MSLanguage

section KripkeFrames

universe u

/-- Classical Kripke frame `⟨W, R⟩` embedded as a sorted frame with `Z₁ = Z_∂ = W`,
`I = (· = ·)`, `RDia = RBox = R`, `RNeg = RN`, and `TImp y x v ↔ y = x ∧ x = v`. -/
@[reducible] def ofKripkeFrame (W : Type u) [Nonempty W] (R : SetRel W W)
    (RN : W → W → Prop) : SortedFrame.{u} where
  Z₁ := W
  Z₂ := W
  nonempty_one := inferInstance
  nonempty_dual := inferInstance
  I := (· = ·)
  RDia x z := (x, z) ∈ R
  RBox y v := (y, v) ∈ R
  RNeg := RN
  TImp y x v := y = x ∧ x = v

section KripkeCollapseProperties
variable (W : Type u) [Nonempty W] (R : SetRel W W) (RN : W → W → Prop)

/-! ### Polarity, closure, and double-dual collapse on `ofKripkeFrame` -/

theorem polarOne_ofKripkeFrame (U : Set W) : polarOne (ofKripkeFrame W R RN).I U = Uᶜ := by
  ext y; rw [mem_polarOne_iff, Set.mem_compl_iff]
  exact ⟨fun h hy ↦ h hy rfl, fun h x hx heq ↦ h (heq ▸ hx)⟩

theorem polarDual_ofKripkeFrame (V : Set W) : polarDual (ofKripkeFrame W R RN).I V = Vᶜ := by
  ext x; rw [mem_polarDual_iff, Set.mem_compl_iff]
  exact ⟨fun h hx ↦ h hx rfl, fun h y hy heq ↦ h (heq ▸ hy)⟩

theorem closureOne_ofKripkeFrame (U : Set W) : closureOne (ofKripkeFrame W R RN).I U = U := by
  rw [closureOne_def, polarOne_ofKripkeFrame W R RN, polarDual_ofKripkeFrame W R RN, compl_compl]

theorem closureDual_ofKripkeFrame (V : Set W) : closureDual (ofKripkeFrame W R RN).I V = V := by
  rw [closureDual_def, polarDual_ofKripkeFrame W R RN, polarOne_ofKripkeFrame W R RN, compl_compl]

theorem isGaloisOne_ofKripkeFrame (U : Set W) : IsGaloisOne (ofKripkeFrame W R RN).I U :=
  isGaloisOne_iff.mpr (closureOne_ofKripkeFrame W R RN U)

theorem isGaloisDual_ofKripkeFrame (V : Set W) : IsGaloisDual (ofKripkeFrame W R RN).I V :=
  isGaloisDual_iff.mpr (closureDual_ofKripkeFrame W R RN V)

theorem preceqOne_ofKripkeFrame_iff {x z : W} : preceqOne (ofKripkeFrame W R RN).I x z ↔ x = z := by
  rw [preceqOne_iff_forall]; exact ⟨fun h ↦ h z rfl, fun h y hy ↦ h.trans hy⟩

theorem preceqDual_ofKripkeFrame_iff {y w : W} :
    preceqDual (ofKripkeFrame W R RN).I y w ↔ y = w := by
  rw [preceqDual_iff_forall]; exact ⟨fun h ↦ (h w rfl).symm, fun h x hx ↦ hx.trans h.symm⟩

/-- Every `ofKripkeFrame W R RN` satisfies `(F0)`--`(F3)`. -/
theorem ofKripkeFrame_isExtendedFrame : (ofKripkeFrame W R RN).IsExtendedFrame := by
  refine ⟨⟨fun x ↦ ⟨x, rfl⟩, fun y ↦ ⟨y, rfl⟩⟩,
    ⟨fun _ _ h _ ↦ (preceqOne_ofKripkeFrame_iff W R RN).mp h,
     fun _ _ h _ ↦ (preceqDual_ofKripkeFrame_iff W R RN).mp h⟩,
    ⟨fun _ ↦ isGaloisOne_ofKripkeFrame W R RN _, fun _ ↦ isGaloisDual_ofKripkeFrame W R RN _,
     fun _ ↦ isGaloisOne_ofKripkeFrame W R RN _,
     ⟨fun _ _ ↦ isGaloisOne_ofKripkeFrame W R RN _,
      fun _ _ ↦ isGaloisDual_ofKripkeFrame W R RN _⟩⟩,
    ⟨fun _ _ _ _ hx hz h ↦ by
      rw [preceqOne_ofKripkeFrame_iff W R RN] at hx hz; subst hx hz; exact h,
     fun _ _ _ _ hy hv h ↦ by
      rw [preceqDual_ofKripkeFrame_iff W R RN] at hy hv; subst hy hv; exact h,
     fun _ _ _ _ hy hz h ↦ by
      rw [preceqDual_ofKripkeFrame_iff W R RN] at hy
      rw [preceqOne_ofKripkeFrame_iff W R RN] at hz; subst hy hz; exact h,
     fun _ _ _ _ _ _ hy hu hv h ↦ by
      rw [preceqDual_ofKripkeFrame_iff W R RN] at hy hv
      rw [preceqOne_ofKripkeFrame_iff W R RN] at hu; subst hy hu hv; exact h⟩⟩

theorem RDia'_ofKripkeFrame {y z : W} : (ofKripkeFrame W R RN).RDia' y z ↔ (y, z) ∉ R := by
  change (∀ x : W, (x, z) ∈ R → x ≠ y) ↔ (y, z) ∉ R
  exact ⟨fun h hy ↦ h y hy rfl, fun h x hx heq ↦ h (heq ▸ hx)⟩

theorem RDia''_ofKripkeFrame {y v : W} : (ofKripkeFrame W R RN).RDia'' y v ↔ (y, v) ∈ R := by
  change (∀ z : W, (ofKripkeFrame W R RN).RDia' y z → z ≠ v) ↔ (y, v) ∈ R
  simp only [RDia'_ofKripkeFrame W R RN]
  exact ⟨fun h ↦ by_contra fun hn ↦ h v hn rfl, fun h z hn heq ↦ hn (heq ▸ h)⟩

theorem RBox'_ofKripkeFrame {x v : W} : (ofKripkeFrame W R RN).RBox' x v ↔ (x, v) ∉ R := by
  change (∀ y : W, (y, v) ∈ R → x ≠ y) ↔ (x, v) ∉ R
  exact ⟨fun h hx ↦ h x hx rfl, fun h y hy heq ↦ h (heq ▸ hy)⟩

theorem RBox''_ofKripkeFrame {x z : W} : (ofKripkeFrame W R RN).RBox'' x z ↔ (x, z) ∈ R := by
  change (∀ v : W, (ofKripkeFrame W R RN).RBox' x v → z ≠ v) ↔ (x, z) ∈ R
  simp only [RBox'_ofKripkeFrame W R RN]
  exact ⟨fun h ↦ by_contra fun hn ↦ h z hn rfl, fun h v hn heq ↦ hn (heq.symm ▸ h)⟩

theorem RNeg'_ofKripkeFrame {x z : W} : (ofKripkeFrame W R RN).RNeg' x z ↔ ¬ RN x z := by
  change (∀ y : W, RN y z → x ≠ y) ↔ ¬ RN x z
  exact ⟨fun h hx ↦ h x hx rfl, fun h y hy heq ↦ h (heq ▸ hy)⟩

theorem RNeg''_ofKripkeFrame {x y : W} : (ofKripkeFrame W R RN).RNeg'' x y ↔ RN x y := by
  change (∀ z : W, (ofKripkeFrame W R RN).RNeg' x z → z ≠ y) ↔ RN x y
  simp only [RNeg'_ofKripkeFrame W R RN]
  exact ⟨fun h ↦ by_contra fun hn ↦ h y hn rfl, fun h z hn heq ↦ hn (heq ▸ h)⟩

theorem T'_ofKripkeFrame {x u y : W} : (ofKripkeFrame W R RN).T' x u y ↔ ¬ (x = u ∧ u = y) := by
  change (∀ w : W, (w = u ∧ u = y) → x ≠ w) ↔ ¬ (x = u ∧ u = y)
  exact ⟨fun h ⟨h1, h2⟩ ↦ h x ⟨h1, h2⟩ rfl, fun h w ⟨h1, h2⟩ hxw ↦ h ⟨hxw.trans h1, h2⟩⟩

theorem R111_ofKripkeFrame {u z x : W} : (ofKripkeFrame W R RN).R111 u z x ↔ u = z ∧ z = x := by
  change (∀ v : W, (ofKripkeFrame W R RN).T' x z v → u ≠ v) ↔ u = z ∧ z = x
  simp only [T'_ofKripkeFrame W R RN]
  exact ⟨fun h ↦ by_contra fun hn ↦ h u (fun ⟨h1, h2⟩ ↦ hn ⟨h2.symm, h1.symm⟩) rfl,
    by rintro ⟨rfl, rfl⟩ v hn huv; exact hn ⟨rfl, huv⟩⟩

theorem odot_ofKripkeFrame (A B : Set W) : (ofKripkeFrame W R RN).odot A B = A ∩ B := by
  ext x; rw [SortedFrame.mem_odot_iff, Set.mem_inter_iff]; simp only [R111_ofKripkeFrame W R RN]
  exact ⟨by rintro ⟨u, z, hu, hz, rfl, rfl⟩; exact ⟨hu, hz⟩, fun h ↦ ⟨x, x, h.1, h.2, rfl, rfl⟩⟩

theorem tright_ofKripkeFrame (A B : Set W) : (ofKripkeFrame W R RN).tright A B = A ∩ B := by
  ext y; rw [SortedFrame.mem_tright_iff, Set.mem_inter_iff]
  exact ⟨by rintro ⟨x, v, hx, hv, rfl, rfl⟩; exact ⟨hx, hv⟩, fun h ↦ ⟨y, y, h.1, h.2, rfl, rfl⟩⟩

theorem impPow_ofKripkeFrame (A C : Set W) : (ofKripkeFrame W R RN).impPow A C = Aᶜ ∪ C := by
  ext x; rw [SortedFrame.mem_impPow_iff, Set.mem_union, Set.mem_compl_iff]
  simp only [R111_ofKripkeFrame W R RN]; rw [← imp_iff_not_or]
  exact ⟨fun h hx ↦ h x x hx ⟨rfl, rfl⟩, by rintro h z u hu ⟨rfl, rfl⟩; exact h hu⟩

theorem cImp_ofKripkeFrame (A C : Set W) : (ofKripkeFrame W R RN).cImp A C = Aᶜ ∪ C := by
  have hsm := (ofKripkeFrame_isExtendedFrame W R RN).2.2.1.2.2.2
  rw [SortedFrame.cImp_eq_impPow hsm A (isGaloisOne_ofKripkeFrame W R RN C),
    impPow_ofKripkeFrame W R RN]

end KripkeCollapseProperties

/-- Collapse of `◇|` and `◇-` when `hEq : F.Z₂ = F.Z₁`. -/
theorem diaVert_singleton_eq_diaMinus_iff {F : SortedFrame.{u}} (hEq : F.Z₂ = F.Z₁) :
    (∀ x : F.Z₁, F.diaVert {x} = hEq ▸ F.diaMinus {hEq.symm ▸ x}) ↔ F.RDia = hEq ▸ F.RBox := by
  rcases F with ⟨Z₁, Z₂, n1, n2, I, RDia, RBox, RNeg, TImp⟩; dsimp only at hEq; subst hEq
  refine ⟨fun h ↦ funext₂ fun y x ↦ ?_, fun h x ↦ Set.ext fun y ↦ ?_⟩
  · have hy := congrArg (y ∈ ·) (h x)
    change (∃ z, RDia y z ∧ z = x) = (∃ v, RBox y v ∧ v = x) at hy
    simp only [exists_eq_right] at hy; exact hy
  · dsimp only at h; change (∃ z, RDia y z ∧ z = x) ↔ (∃ v, RBox y v ∧ v = x)
    simp only [exists_eq_right]; rw [h]

/-- Cast-free specialization of `diaVert_singleton_eq_diaMinus_iff` on a shared carrier `W`. -/
theorem diaVert_singleton_eq_diaMinus_iff_sameSort {W : Type u} [Nonempty W]
    (I RD RB RN : W → W → Prop) (T : W → W → W → Prop) :
    let F : SortedFrame.{u} := ⟨W, W, inferInstance, inferInstance, I, RD, RB, RN, T⟩
    (∀ x : W, F.diaVert {x} = F.diaMinus {x}) ↔ F.RDia = F.RBox :=
  diaVert_singleton_eq_diaMinus_iff
    (F := ⟨W, W, inferInstance, inferInstance, I, RD, RB, RN, T⟩) rfl

/-- Translation from classical `ModalFormula ℕ` into `DfMLFormula` (`¬ φ ↦ φ ↣ ⊥`). -/
def ModalFormula.toDfML : ModalFormula ℕ → DfMLFormula
  | .var k => .var k | .top => .top | .bot => .bot
  | .and φ ψ => .and (ModalFormula.toDfML φ) (ModalFormula.toDfML ψ)
  | .or φ ψ => .or (ModalFormula.toDfML φ) (ModalFormula.toDfML ψ)
  | .neg φ => .imp (ModalFormula.toDfML φ) .bot
  | .box φ => .box (ModalFormula.toDfML φ) | .dia φ => .dia (ModalFormula.toDfML φ)

/-- Relational `DfMLModel` on `ofKripkeFrame W R (fun _ _ ↦ False)` induced by `V : ℕ → Set W`. -/
def kripkeDfMLModel (W : Type u) [Nonempty W] (R : SetRel W W) (V : ℕ → Set W) :
    DfMLModel (ofKripkeFrame W R (fun _ _ ↦ False)) :=
  DfMLModel.ofStable V (fun p ↦ isGaloisOne_ofKripkeFrame W R _ (V p))

theorem cosat_ofKripkeFrame_eq_compl_sat {W : Type u} [Nonempty W] (R : SetRel W W)
    {RN : W → W → Prop} (M : DfMLModel (ofKripkeFrame W R RN)) (φ : DfMLFormula) :
    M.cosat φ = (M.sat φ)ᶜ := by
  have hsm := (ofKripkeFrame_isExtendedFrame W R RN).2.2.1
  ext y; rw [M.mem_cosat_iff_polarOne_sat hsm φ y, Set.mem_compl_iff]
  exact ⟨fun h hy ↦ h y hy rfl, fun h x hx heq ↦ h (heq ▸ hx)⟩

/-- Satisfaction of `ModalFormula.toDfML φ` in `kripkeDfMLModel W R V` equals `φ.truthSet R V`. -/
theorem sat_toDfML_eq_truthSet {W : Type u} [Nonempty W] (R : SetRel W W) (V : ℕ → Set W)
    (φ : ModalFormula ℕ) :
    (kripkeDfMLModel W R V).sat (ModalFormula.toDfML φ) = φ.truthSet R V := by
  induction φ with
  | var _ | top => rfl
  | bot =>
    rw [ModalFormula.toDfML, DfMLModel.sat_bot, polarDual_ofKripkeFrame W R (fun _ _ ↦ False),
      Set.compl_univ]; rfl
  | and _ _ ih₁ ih₂ => simp only [ModalFormula.toDfML, DfMLModel.sat_and, ih₁, ih₂]; rfl
  | or _ _ ih₁ ih₂ =>
    simp only [ModalFormula.toDfML, DfMLModel.sat_or, cosat_ofKripkeFrame_eq_compl_sat, ih₁, ih₂]
    rw [polarDual_ofKripkeFrame W R (fun _ _ ↦ False), Set.compl_inter, compl_compl, compl_compl]
    rfl
  | neg _ ih =>
    simp only [ModalFormula.toDfML, DfMLModel.sat_imp, DfMLModel.sat_bot, ih]
    rw [polarDual_ofKripkeFrame W R (fun _ _ ↦ False), Set.compl_univ,
      impPow_ofKripkeFrame W R (fun _ _ ↦ False), Set.union_empty]; rfl
  | box _ ih =>
    simp only [ModalFormula.toDfML, DfMLModel.sat_box, ih]; ext x
    rw [SortedFrame.mem_boxMinus_iff]; simp only [RBox''_ofKripkeFrame W R (fun _ _ ↦ False)]; rfl
  | dia _ ih =>
    simp only [ModalFormula.toDfML, DfMLModel.sat_dia, cosat_ofKripkeFrame_eq_compl_sat, ih]
    rw [polarDual_ofKripkeFrame W R (fun _ _ ↦ False)]; ext x
    rw [Set.mem_compl_iff, SortedFrame.mem_boxVert_iff]
    simp only [RDia''_ofKripkeFrame W R (fun _ _ ↦ False), Set.mem_compl_iff]; push Not; rfl

theorem cosat_toDfML_eq_compl_truthSet {W : Type u} [Nonempty W] (R : SetRel W W) (V : ℕ → Set W)
    (φ : ModalFormula ℕ) :
    (kripkeDfMLModel W R V).cosat (ModalFormula.toDfML φ) = (φ.truthSet R V)ᶜ := by
  rw [cosat_ofKripkeFrame_eq_compl_sat, sat_toDfML_eq_truthSet]

/-- Standard-translation bridge between `kripkeDfMLModel` and `R.toKripkeStructure V`. -/
theorem sat_toDfML_iff_realize_standardTranslation {W : Type u} [Nonempty W] (R : SetRel W W)
    (V : ℕ → Set W) (w : W) (φ : ModalFormula ℕ) :
    w ∈ (kripkeDfMLModel W R V).sat (ModalFormula.toDfML φ) ↔
      @FirstOrder.Language.Formula.Realize (FirstOrder.Language.kripkeLanguage ℕ) W
        (R.toKripkeStructure V) Unit (φ.standardTranslation ()) (fun _ ↦ w) := by
  rw [sat_toDfML_eq_truthSet, ← ModalFormula.satisfies_iff,
    PaperLib.SetRel.satisfies_iff_realize_standardTranslation_unit]

private lemma eq_kripkeDfMLModel {W : Type u} [Nonempty W] (R : SetRel W W)
    (M : DfMLModel (ofKripkeFrame W R (fun _ _ ↦ False))) :
    kripkeDfMLModel W R M.valOne = M :=
  DfMLModel.ext <| funext fun _ ↦ ComplexAlgebra.extent_injective rfl

theorem validOnFrame_toDfML_iff {W : Type u} [Nonempty W] (R : SetRel W W) (φ : ModalFormula ℕ) :
    (DfMLSequent.mk .top (ModalFormula.toDfML φ)).ValidOnFrame
        (ofKripkeFrame W R (fun _ _ ↦ False)) ↔
      φ.ValidOnFrame R := by
  rw [DfMLSequent.validOnFrame_iff, ModalFormula.validOnFrame_iff]
  refine ⟨fun h V w ↦ ?_, fun h M w _ ↦ ?_⟩
  · rw [ModalFormula.satisfies_iff, ← sat_toDfML_eq_truthSet]
    exact h (kripkeDfMLModel W R V) (by simp)
  · rw [← eq_kripkeDfMLModel R M, sat_toDfML_eq_truthSet]; exact h M.valOne w

theorem validOnFrame_imp_toDfML_iff {W : Type u} [Nonempty W] (R : SetRel W W)
    (φ ψ : ModalFormula ℕ) :
    (DfMLSequent.mk (ModalFormula.toDfML φ) (ModalFormula.toDfML ψ)).ValidOnFrame
        (ofKripkeFrame W R (fun _ _ ↦ False)) ↔ (φ.imp ψ).ValidOnFrame R := by
  rw [DfMLSequent.validOnFrame_iff, ModalFormula.validOnFrame_iff]
  refine ⟨fun h V w ↦ ?_, fun h M w hw ↦ ?_⟩
  · rw [ModalFormula.satisfies_imp, ModalFormula.satisfies_iff, ModalFormula.satisfies_iff,
      ← sat_toDfML_eq_truthSet, ← sat_toDfML_eq_truthSet]
    exact fun hw ↦ h (kripkeDfMLModel W R V) hw
  · rw [← eq_kripkeDfMLModel R M, sat_toDfML_eq_truthSet] at hw ⊢
    exact ModalFormula.satisfies_imp.mp (h M.valOne w) hw

private lemma isGaloisAt_ofKripkeFrame {W : Type u} [Nonempty W] (R : SetRel W W)
    {RN : W → W → Prop} (s : FrameSort) (S : Set ((ofKripkeFrame W R RN).carrier s)) :
    IsGaloisAt (ofKripkeFrame W R RN).I s S := by
  cases s <;> [exact isGaloisOne_ofKripkeFrame W R RN _; exact isGaloisDual_ofKripkeFrame W R RN _]

/-- Every `t-INV` conjunct holds trivially (`↔ True`) in `SortedModel (ofKripkeFrame W R RN)`. -/
theorem tInvConjunct_ofKripkeFrame_iff_true {W : Type u} [Nonempty W] (R : SetRel W W)
    {RN : W → W → Prop} (M : SortedModel (ofKripkeFrame W R RN))
    {αVar : FrameSort → Type*} {Γ : List FrameSort} (p : FrameSort × ℕ)
    (v : ∀ s, αVar s → (ofKripkeFrame W R RN).carrier s)
    (xs : ∀ ⦃s⦄, BVar Γ s → (ofKripkeFrame W R RN).carrier s) :
    @MSBoundedFormula.Realize FrameSort modelLang (ofKripkeFrame W R RN).carrier
        M.toModelStructure _ _ (tInvConjunct p) v xs ↔ True := by
  rw [realize_tInvConjunct_iff, iff_true]; exact isGaloisAt_ofKripkeFrame R p.1 _

/-- The full `t-INV` guard `S.tInvFormula` holds trivially in
`SortedModel (ofKripkeFrame W R RN)`. -/
theorem tInvFormula_ofKripkeFrame_iff_true {W : Type u} [Nonempty W] (R : SetRel W W)
    {RN : W → W → Prop} (M : SortedModel (ofKripkeFrame W R RN))
    {s : FrameSort} (S : InequalitySystem s) {αVar : FrameSort → Type*} {Γ : List FrameSort}
    (v : ∀ t, αVar t → (ofKripkeFrame W R RN).carrier t)
    (xs : ∀ ⦃t⦄, BVar Γ t → (ofKripkeFrame W R RN).carrier t) :
    @MSBoundedFormula.Realize FrameSort modelLang (ofKripkeFrame W R RN).carrier
        M.toModelStructure _ _ S.tInvFormula v xs ↔ True := by
  rw [S.realize_tInvFormula_iff, iff_true]; exact fun p _ ↦ isGaloisAt_ofKripkeFrame R p.1 _

/-- Canonical Sahlqvist target for `□p₀ ⊢ p₀` (`T`). -/
def sysAxiomT : InequalitySystem .one :=
  ⟨[(.one, 0)], [], .boxMinus (.var .one 0), .var .one 0⟩

/-- Canonical Sahlqvist target for `□p₀ ⊢ □□p₀` (`4`). -/
def sysAxiomFour : InequalitySystem .one :=
  ⟨[(.one, 0)], [], .boxMinus (.var .one 0), .boxMinus (.boxMinus (.var .one 0))⟩

/-- Canonical Sahlqvist target for `◇◇p₀ ⊢ ◇p₀` (dual `4`). -/
def sysDiaFour : InequalitySystem .dual :=
  ⟨[], [⟨.dual, 0, 0⟩], .boxVert (.var .dual 0),
    .prime (.diaVert (.prime (.boxVert (.var .dual 0))))⟩

private lemma kripke_corr_one {W : Type u} [Nonempty W] (R : SetRel W W)
    (seq : DfMLSequent) (hbt1 : seq.ant.IsBotTopFree) (hbt2 : seq.cons.IsBotTopFree)
    {α η : SortedFormula .one} (hα : α ∈ seq.ant.allTranslations)
    (hη : η ∈ seq.cons.allTranslations) {S : InequalitySystem .one}
    (hred : SoundReduces (InequalitySystem.ofSequent ⟨α, η⟩) S) (hcan : S.IsCanonicalSahlqvist) :
    seq.ValidOnFrame (ofKripkeFrame W R (fun _ _ ↦ False)) ↔
      @MSSentence.Realize FrameSort frameLang (ofKripkeFrame W R (fun _ _ ↦ False)).carrier
        (ofKripkeFrame W R (fun _ _ ↦ False)).toMSStructure
        (localFormulaToSentence S.localCorrespondent) := by
  have hF2 := (ofKripkeFrame_isExtendedFrame W R (fun _ _ ↦ False)).2.2.1
  rw [seq.validOnFrame_iff_sortedTranslation_botTopFree hF2 hbt1 hbt2 hα hη]
  have hfe := SoundReduces.frameEquiv hF2 hred
  have h1 : (∀ M : SortedModel (ofKripkeFrame W R (fun _ _ ↦ False)),
        (SortedSequent.mk α η).ValidInModel M) ↔
      ∀ M : SortedModel (ofKripkeFrame W R (fun _ _ ↦ False)),
        S.SatisfiesConstraints M → S.mainSequent.ValidInModel M :=
    ⟨fun h M hM ↦ hfe.mp (fun N _ ↦ h N) M hM,
      fun h M ↦ hfe.mpr h M (SortedSequent.ofSequent_satisfiesConstraints _ M)⟩
  exact h1.trans (S.localCorrespondent_correct hcan
    (hred.wellFormedCvc (InequalitySystem.ofSequent_wellFormedCvc _)) _)

/-- Classical `T` correspondence (`R.IsRefl ↔ (□p₀ → p₀).ValidOnFrame R`) on `ofKripkeFrame`. -/
theorem correspondent_axiomT_ofKripkeFrame {W : Type u} [Nonempty W] (R : SetRel W W) :
    ((DfMLSequent.mk (.box (.var 0)) (.var 0)).ValidOnFrame
        (ofKripkeFrame W R (fun _ _ ↦ False)) ↔
      @MSSentence.Realize FrameSort frameLang (ofKripkeFrame W R (fun _ _ ↦ False)).carrier
        (ofKripkeFrame W R (fun _ _ ↦ False)).toMSStructure
        (localFormulaToSentence sysAxiomT.localCorrespondent)) ∧
    (@MSSentence.Realize FrameSort frameLang (ofKripkeFrame W R (fun _ _ ↦ False)).carrier
        (ofKripkeFrame W R (fun _ _ ↦ False)).toMSStructure
        (localFormulaToSentence sysAxiomT.localCorrespondent) ↔ R.IsRefl) ∧
    (R.IsRefl ↔ ((ModalFormula.var 0).box.imp (.var 0)).ValidOnFrame R) := by
  let F := ofKripkeFrame W R (fun _ _ ↦ False)
  have hred : SoundReduces
      (InequalitySystem.ofSequent ⟨.boxMinus (.closure (.var .one 0)), .closure (.var .one 0)⟩)
      sysAxiomT :=
    .single <| SoundReductionStep.r4 [] [] _ _ (.one, 0) (.inr (by decide)) ⟨rfl, rfl⟩
  have htrans := kripke_corr_one R ⟨.box (.var 0), .var 0⟩ trivial trivial (by decide) (by decide)
    hred (by decide)
  have hsent : @MSSentence.Realize FrameSort frameLang F.carrier F.toMSStructure
      (localFormulaToSentence sysAxiomT.localCorrespondent) ↔ R.IsRefl := by
    rw [realize_localFormulaToSentence_iff]
    simp_rw [← sysAxiomT.localCorrespondent_correct_local (s := .one) rfl ⟨rfl, rfl⟩ F]
    refine ⟨fun h ↦ ⟨fun w ↦ ?_⟩, fun hR w M _ hbox ↦ ?_⟩
    · have hw := h w ⟨fun _ ↦ {z : W | (w, z) ∈ R}, fun _ ↦ ∅⟩
        (fun p _ ↦ isGaloisAt_ofKripkeFrame R p.1 _)
      change (∀ z : W, F.RBox'' w z → z ∈ {z : W | (w, z) ∈ R}) → (w, w) ∈ R at hw
      exact hw fun z hz ↦ (RBox''_ofKripkeFrame W R _).mp hz
    · change ∀ z : W, F.RBox'' w z → z ∈ M.valOne 0 at hbox
      exact hbox w ((RBox''_ofKripkeFrame W R _).mpr (hR.refl w))
  exact ⟨htrans, hsent, SetRel.isRefl_iff_validOnFrame_axiomT_var (R := R) 0⟩

/-- Correspondence for `◇◇p ⊢ ◇p` (`↔ R.IsTrans`) on `ofKripkeFrame` via `RDia''`. -/
theorem correspondent_diaFour_ofKripkeFrame {W : Type u} [Nonempty W] (R : SetRel W W) :
    ((DfMLSequent.mk (.dia (.dia (.var 0))) (.dia (.var 0))).ValidOnFrame
        (ofKripkeFrame W R (fun _ _ ↦ False)) ↔
      @MSSentence.Realize FrameSort frameLang (ofKripkeFrame W R (fun _ _ ↦ False)).carrier
        (ofKripkeFrame W R (fun _ _ ↦ False)).toMSStructure
        (localFormulaToSentence sysDiaFour.localCorrespondent)) ∧
    (@MSSentence.Realize FrameSort frameLang (ofKripkeFrame W R (fun _ _ ↦ False)).carrier
        (ofKripkeFrame W R (fun _ _ ↦ False)).toMSStructure
        (localFormulaToSentence sysDiaFour.localCorrespondent) ↔ R.IsTrans) ∧
    ((((ModalFormula.var 0).dia.dia).imp (ModalFormula.var 0).dia).ValidOnFrame R ↔
      R.IsTrans) := by
  let F := ofKripkeFrame W R (fun _ _ ↦ False)
  have hF2 := (ofKripkeFrame_isExtendedFrame W R (fun _ _ ↦ False)).2.2.1
  have hred : SoundReduces (InequalitySystem.ofSequent
      ⟨(DfMLFormula.dia (.var 0)).circ, (DfMLFormula.dia (.dia (.var 0))).circ⟩) sysDiaFour :=
    .head (SoundReductionStep.r4 [] [] _ _ (.one, 0) (.inl (by decide)) ⟨rfl, rfl⟩)
      (.head (SoundReductionStep.r5_ant [(.one, 0)] [] _
        (SortedFormula.boxVert (.prime (.var .one 0))) _ (by decide))
        (.head (SoundReductionStep.r5_cons (s := .dual) [(.one, 0)] [] _ _
          (.prime (.diaVert (.prime (.boxVert (.prime (.var .one 0)))))) (by decide))
          (.head (SoundReductionStep.r6 [(.one, 0)] [] _ _ (.one, 0) 0
            (.inl (by decide)) ⟨rfl, rfl⟩ (by decide))
            (.single (SoundReductionStep.r1 [] [] (.one, 0) [⟨.dual, 0, 0⟩] _ _
              ⟨by decide, by decide⟩)))))
  have htrans : (DfMLSequent.mk (.dia (.dia (.var 0))) (.dia (.var 0))).ValidOnFrame F ↔
      @MSSentence.Realize FrameSort frameLang F.carrier F.toMSStructure
        (localFormulaToSentence sysDiaFour.localCorrespondent) := by
    rw [DfMLSequent.validOnFrame_iff_sortedCotranslation_botTopFree hF2
      (seq := DfMLSequent.mk (.dia (.dia (.var 0))) (.dia (.var 0))) trivial trivial
      (DfMLFormula.circ_mem_allCotranslations _) (DfMLFormula.circ_mem_allCotranslations _)]
    have hfe := SoundReduces.frameEquiv hF2 hred
    have h1 : (∀ M : SortedModel F, (SortedSequent.mk (DfMLFormula.dia (.var 0)).circ
          (DfMLFormula.dia (.dia (.var 0))).circ).ValidInModel M) ↔
        ∀ M : SortedModel F,
          sysDiaFour.SatisfiesConstraints M → sysDiaFour.mainSequent.ValidInModel M :=
      ⟨fun h M hM ↦ hfe.mp (fun N _ ↦ h N) M hM,
        fun h M ↦ hfe.mpr h M (SortedSequent.ofSequent_satisfiesConstraints _ M)⟩
    exact h1.trans (sysDiaFour.localCorrespondent_correct (by decide)
      (hred.wellFormedCvc (InequalitySystem.ofSequent_wellFormedCvc _)) F)
  have hsent : @MSSentence.Realize FrameSort frameLang F.carrier F.toMSStructure
      (localFormulaToSentence sysDiaFour.localCorrespondent) ↔ R.IsTrans := by
    rw [realize_localFormulaToSentence_iff]
    simp_rw [← sysDiaFour.localCorrespondent_correct_local (s := .dual) rfl ⟨rfl, rfl⟩ F]
    have hcons : ∀ (M : SortedModel F) (y : W), y ∈ sysDiaFour.cons.evalSet M ↔
        ∀ z v : W, (y, z) ∈ R → (z, v) ∈ R → v ∈ M.valDual 0 := fun M y ↦ by
      change y ∈ polarOne F.I (F.diaVert (polarDual F.I (F.boxVert (M.valDual 0)))) ↔ _
      rw [F.polarOne_diaVert_polarDual_eq_boxVert hF2.1 (isGaloisDual_ofKripkeFrame W R _ _)]
      change (∀ v : W, (ofKripkeFrame W R (fun _ _ ↦ False)).RDia'' y v →
        ∀ v₁ : W, (ofKripkeFrame W R (fun _ _ ↦ False)).RDia'' v v₁ → v₁ ∈ M.valDual 0) ↔ _
      simp only [RDia''_ofKripkeFrame W R (fun _ _ ↦ False)]
      exact ⟨fun h z v hyz hzv ↦ h z hyz v hzv, fun h z hyz v hzv ↦ h z v hyz hzv⟩
    refine ⟨fun h ↦ ⟨fun y z v hyz hzv ↦ ?_⟩, fun hT y M _ hbox ↦ ?_⟩
    · have hy := h y ⟨fun _ ↦ ∅, fun _ ↦ {u : W | (y, u) ∈ R}⟩
        (fun p _ ↦ isGaloisAt_ofKripkeFrame R p.1 _)
      rw [hcons] at hy; change (∀ u : W, F.RDia'' y u → (y, u) ∈ R) → _ at hy
      exact hy (fun u hu ↦ (RDia''_ofKripkeFrame W R _).mp hu) z v hyz hzv
    · rw [hcons]; change ∀ u : W, F.RDia'' y u → u ∈ M.valDual 0 at hbox
      exact fun z v hyz hzv ↦ hbox v ((RDia''_ofKripkeFrame W R _).mpr (hT.trans y z v hyz hzv))
  exact ⟨htrans, hsent,
    (validOnFrame_imp_toDfML_iff R (.dia (.dia (.var 0))) (.dia (.var 0))).symm.trans
      (htrans.trans hsent)⟩

/-- Classical `4` correspondence (`R.IsTrans ↔ (□p₀ → □□p₀).ValidOnFrame R`) on `ofKripkeFrame`.
-/
theorem correspondent_axiomFour_ofKripkeFrame {W : Type u} [Nonempty W] (R : SetRel W W) :
    ((DfMLSequent.mk (.box (.var 0)) (.box (.box (.var 0)))).ValidOnFrame
        (ofKripkeFrame W R (fun _ _ ↦ False)) ↔
      @MSSentence.Realize FrameSort frameLang (ofKripkeFrame W R (fun _ _ ↦ False)).carrier
        (ofKripkeFrame W R (fun _ _ ↦ False)).toMSStructure
        (localFormulaToSentence sysAxiomFour.localCorrespondent)) ∧
    (@MSSentence.Realize FrameSort frameLang (ofKripkeFrame W R (fun _ _ ↦ False)).carrier
        (ofKripkeFrame W R (fun _ _ ↦ False)).toMSStructure
        (localFormulaToSentence sysAxiomFour.localCorrespondent) ↔ R.IsTrans) ∧
    (R.IsTrans ↔ ((ModalFormula.var 0).box.imp (ModalFormula.var 0).box.box).ValidOnFrame R) := by
  let F := ofKripkeFrame W R (fun _ _ ↦ False)
  have hred : SoundReduces
      (InequalitySystem.ofSequent
        ⟨.boxMinus (.closure (.var .one 0)), .boxMinus (.boxMinus (.closure (.var .one 0)))⟩)
      sysAxiomFour :=
    .single <| SoundReductionStep.r4 [] [] _ _ (.one, 0) (.inl (by decide)) ⟨rfl, rfl⟩
  have htrans := kripke_corr_one R ⟨.box (.var 0), .box (.box (.var 0))⟩ trivial trivial
    (by decide) (by decide) hred (by decide)
  have hsent : @MSSentence.Realize FrameSort frameLang F.carrier F.toMSStructure
      (localFormulaToSentence sysAxiomFour.localCorrespondent) ↔ R.IsTrans := by
    rw [realize_localFormulaToSentence_iff]
    simp_rw [← sysAxiomFour.localCorrespondent_correct_local (s := .one) rfl ⟨rfl, rfl⟩ F]
    refine ⟨fun h ↦ ⟨fun w z v hwz hzv ↦ ?_⟩, fun hT w M _ hbox z hz v hv ↦ ?_⟩
    · have hw := h w ⟨fun _ ↦ {u : W | (w, u) ∈ R}, fun _ ↦ ∅⟩
        (fun p _ ↦ isGaloisAt_ofKripkeFrame R p.1 _)
      change (∀ u : W, F.RBox'' w u → (w, u) ∈ R) →
        ∀ z' : W, F.RBox'' w z' → ∀ v' : W, F.RBox'' z' v' → (w, v') ∈ R at hw
      exact hw (fun u hu ↦ (RBox''_ofKripkeFrame W R _).mp hu) z
        ((RBox''_ofKripkeFrame W R _).mpr hwz) v ((RBox''_ofKripkeFrame W R _).mpr hzv)
    · change ∀ u : W, F.RBox'' w u → u ∈ M.valOne 0 at hbox
      exact hbox v ((RBox''_ofKripkeFrame W R _).mpr
        (hT.trans w z v ((RBox''_ofKripkeFrame W R _).mp hz) ((RBox''_ofKripkeFrame W R _).mp hv)))
  exact ⟨htrans, hsent, SetRel.isTrans_iff_validOnFrame_axiomFour_var (R := R) 0⟩

end KripkeFrames

section SubstructuralAndGrishin

universe u

private lemma nontrivial_complexAlgebra_of_quasiSerial {F : SortedFrame.{u}}
    (h0 : F.IsQuasiSerial) : Nontrivial (ComplexAlgebra F) :=
  ⟨⊥, ⊤, fun h ↦ by
    have hx := Classical.choice F.nonempty_one
    have hmem : hx ∈ (⊤ : ComplexAlgebra F).extent := by rw [ComplexAlgebra.extent_top]; trivial
    rw [← h, ComplexAlgebra.bot_extent_eq_empty_iff.mpr h0.1] at hmem; exact hmem⟩

/-- A `SortedFrame` enriched with `tt : Z₁` whose Galois closure `𝕀 := {tt}'' = Γ tt` is a
two-sided unit for `⧆` (`fodot`) on `G(Z₁)`. -/
structure LambekFrame : Type (u + 1) extends SortedFrame.{u} where
  /-- Distinguished element `tt ∈ Z₁` interpreting the Lambek unit `t`. -/
  tt : Z₁
  /-- Left unit axiom `𝕀 ⧆ A = A` on `G(Z₁)`. -/
  fodot_unit_left : ∀ {A : Set Z₁}, IsGaloisOne I A →
    toSortedFrame.fodot (closureOne I {tt}) A = A
  /-- Right unit axiom `A ⧆ 𝕀 = A` on `G(Z₁)`. -/
  fodot_unit_right : ∀ {A : Set Z₁}, IsGaloisOne I A →
    toSortedFrame.fodot A (closureOne I {tt}) = A

/-- The Lambek unit element `𝕀 := {tt}'' = Γ tt` in `G(Z₁)`. -/
def LambekFrame.unitSet (F : LambekFrame.{u}) : Set F.Z₁ := closureOne F.I {F.tt}

lemma LambekFrame.unitSet_eq_gammaOne (F : LambekFrame.{u}) :
    F.unitSet = gammaOne F.I F.tt := (gammaOne_eq_closureOne_singleton F.tt).symm

/-- Non-vacuity witness: a finite nontrivial `LambekFrame.{0}` on `Bool` satisfying `(F0)`--`(F3)`
with a nontrivial `ComplexAlgebra`. -/
theorem exists_nontrivial_lambekFrame :
    ∃ (F : LambekFrame.{0}), Nontrivial F.Z₁ ∧ Nontrivial F.Z₂ ∧
      F.toSortedFrame.IsExtendedFrame ∧ Nontrivial (ComplexAlgebra F.toSortedFrame) := by
  let eqRel : SetRel Bool Bool := {p : Bool × Bool | p.1 = p.2}
  let base : SortedFrame.{0} :=
    { Z₁ := Bool, Z₂ := Bool, nonempty_one := ⟨true⟩, nonempty_dual := ⟨true⟩,
      I := (· = ·), RDia := (· = ·), RBox := (· = ·), RNeg := (· = ·),
      TImp := fun w a b ↦ b = (a == w) }
  have hI : ∀ U : Set Bool, closureOne base.I U = U := closureOne_ofKripkeFrame Bool eqRel (· = ·)
  have hR111 : ∀ u z x : Bool, base.R111 u z x ↔ u = (z == x) := fun u z x ↦ by
    change (∀ v : Bool, (∀ w : Bool, v = (z == w) → x ≠ w) → u ≠ v) ↔ u = (z == x)
    cases u <;> cases z <;> cases x <;> decide
  have hunitL : ∀ {A : Set base.Z₁}, IsGaloisOne base.I A →
      base.fodot (closureOne base.I {true}) A = A := fun {_} _ ↦ by
    change closureOne base.I (base.odot (closureOne base.I {true}) _) = _
    rw [hI, hI]; ext x; rw [SortedFrame.mem_odot_iff]; simp only [hR111]
    exact ⟨by rintro ⟨u, z, rfl, hz, rfl⟩; cases z <;> exact hz,
      fun hx ↦ ⟨true, x, rfl, hx, by cases x <;> rfl⟩⟩
  have hunitR : ∀ {A : Set base.Z₁}, IsGaloisOne base.I A →
      base.fodot A (closureOne base.I {true}) = A := fun {_} _ ↦ by
    change closureOne base.I (base.odot _ (closureOne base.I {true})) = _
    rw [hI, hI]; ext x; rw [SortedFrame.mem_odot_iff]; simp only [hR111]
    exact ⟨by rintro ⟨u, z, hu, hz, h⟩; cases hz; cases u <;> cases h <;> exact hu,
      fun hx ↦ ⟨x, true, hx, rfl, by cases x <;> rfl⟩⟩
  let F : LambekFrame.{0} := ⟨base, true, hunitL, hunitR⟩
  have hK := ofKripkeFrame_isExtendedFrame Bool eqRel (· = ·)
  have hF2 : base.IsSmooth :=
    ⟨fun _ ↦ isGaloisOne_ofKripkeFrame Bool eqRel (· = ·) _,
     fun _ ↦ isGaloisDual_ofKripkeFrame Bool eqRel (· = ·) _,
     fun _ ↦ isGaloisOne_ofKripkeFrame Bool eqRel (· = ·) _,
     ⟨fun _ _ ↦ isGaloisOne_ofKripkeFrame Bool eqRel (· = ·) _,
      fun _ _ ↦ isGaloisDual_ofKripkeFrame Bool eqRel (· = ·) _⟩⟩
  have hF3 : base.IsMonotoneRels :=
    ⟨hK.2.2.2.1, hK.2.2.2.2.1, hK.2.2.2.2.2.1, fun _ _ _ _ _ _ hy hu hv h ↦ by
      rw [preceqDual_ofKripkeFrame_iff Bool eqRel (· = ·)] at hy hv
      rw [preceqOne_ofKripkeFrame_iff Bool eqRel (· = ·)] at hu; subst hy hu hv; exact h⟩
  exact ⟨F, inferInstanceAs (Nontrivial Bool), inferInstanceAs (Nontrivial Bool),
    ⟨hK.1, hK.2.1, hF2, hF3⟩, nontrivial_complexAlgebra_of_quasiSerial hK.1⟩

namespace SortedFrame

variable (F : SortedFrame.{u})

/-- Reverse implication powerset operator `{x ∈ Z₁ | ∀ z u, u ∈ U → z R¹¹¹ x u → z ∈ W}`. -/
def revImpPow (U W : Set F.Z₁) : Set F.Z₁ :=
  {x : F.Z₁ | ∀ z u : F.Z₁, u ∈ U → F.R111 z x u → z ∈ W}

/-- Reverse sorted binary image operator on `Z_∂` dualizing `revImpPow` via `T'`. -/
def revTright (A : Set F.Z₁) (V : Set F.Z₂) : Set F.Z₂ :=
  {y : F.Z₂ | ∃ u ∈ A, ∃ v ∈ V, ∀ x : F.Z₁, F.T' u x v → ¬ F.I x y}

/-- Complex algebra reverse implication `C ⟻ B = (revTright B C')'`. -/
def cRevImp (B C : Set F.Z₁) : Set F.Z₁ :=
  polarDual F.I (F.revTright B (polarOne F.I C))

variable {F}

@[simp, grind =] lemma mem_revImpPow_iff {U W : Set F.Z₁} {x : F.Z₁} :
    x ∈ F.revImpPow U W ↔ ∀ z u : F.Z₁, u ∈ U → F.R111 z x u → z ∈ W := Iff.rfl

@[simp, grind =] lemma mem_revTright_iff {A : Set F.Z₁} {V : Set F.Z₂} {y : F.Z₂} :
    y ∈ F.revTright A V ↔ ∃ u ∈ A, ∃ v ∈ V, ∀ x : F.Z₁, F.T' u x v → ¬ F.I x y := Iff.rfl

lemma cRevImp_def (B C : Set F.Z₁) :
    F.cRevImp B C = polarDual F.I (F.revTright B (polarOne F.I C)) := rfl

theorem mem_cRevImp_iff_T' (hT : F.SmoothTImp) (B C : Set F.Z₁) (x : F.Z₁) :
    x ∈ F.cRevImp B C ↔ ∀ u : F.Z₁, ∀ v : F.Z₂, u ∈ B → v ∈ polarOne F.I C → F.T' u x v := by
  rw [cRevImp_def, mem_polarDual_iff]
  refine ⟨fun h u v hu hv ↦ ?_, fun h y ⟨u, hu, v, hv, hy⟩ ↦ hy x (h u v hu hv)⟩
  have hcl : x ∈ closureOne F.I {x' : F.Z₁ | F.T' u x' v} := by
    rw [mem_closureOne_iff]; exact fun y hy ↦ h ⟨u, hu, v, hv, fun x' hx' hI ↦ hy x' hx' hI⟩
  rwa [isGaloisOne_iff.mp (hT.1 u v)] at hcl

theorem odot_subset_iff_subset_revImpPow (A B C : Set F.Z₁) :
    F.odot A B ⊆ C ↔ A ⊆ F.revImpPow B C :=
  ⟨fun h _ hx _ _ hu hR ↦ h ⟨_, _, hx, hu, hR⟩, fun h _ ⟨_, _, hx, hu, hR⟩ ↦ h hx _ _ hu hR⟩

theorem fodot_subset_iff_subset_revImpPow {A B C : Set F.Z₁} (hC : IsGaloisOne F.I C) :
    F.fodot A B ⊆ C ↔ A ⊆ F.revImpPow B C := by
  change closureOne F.I (F.odot A B) ⊆ C ↔ _
  rw [closureOne_subset_iff hC, odot_subset_iff_subset_revImpPow]

theorem cRevImp_eq_revImpPow (hT : F.SmoothTImp) (B : Set F.Z₁) {C : Set F.Z₁}
    (hC : IsGaloisOne F.I C) : F.cRevImp B C = F.revImpPow B C := by
  ext x; rw [mem_cRevImp_iff_T' hT B C, mem_revImpPow_iff]
  refine ⟨fun h z u hu hR ↦ ?_, fun h u v hu hv ↦ ?_⟩
  · rw [← isGaloisOne_iff.mp hC, mem_closureOne_iff]
    exact fun v hv ↦ hR v (h u v hu hv)
  · have hsec : IsGaloisDual F.I {w : F.Z₂ | F.RDual11 w x u} := hT.2 u x
    rw [← isGaloisOne_iff.mp hC] at h
    have hv_mem : v ∈ polarOne F.I {z : F.Z₁ | F.R111 z x u} := fun z hz ↦ by
      have hz' := h z u hu hz; rw [closureOne_def, mem_polarDual_iff] at hz'; exact hz' hv
    change v ∈ closureDual F.I {w : F.Z₂ | F.RDual11 w x u} at hv_mem
    rwa [isGaloisDual_iff.mp hsec] at hv_mem

theorem fodot_subset_iff_subset_cRevImp (hT : F.SmoothTImp) {A B C : Set F.Z₁}
    (hC : IsGaloisOne F.I C) : F.fodot A B ⊆ C ↔ A ⊆ F.cRevImp B C := by
  rw [fodot_subset_iff_subset_revImpPow hC, cRevImp_eq_revImpPow hT B hC]

theorem revImpPow_ofKripkeFrame {W : Type u} [Nonempty W] (R : SetRel W W)
    (RN : W → W → Prop) (B C : Set W) : (ofKripkeFrame W R RN).revImpPow B C = Bᶜ ∪ C := by
  ext x; rw [mem_revImpPow_iff, Set.mem_union, Set.mem_compl_iff]
  simp only [R111_ofKripkeFrame W R RN]; rw [← imp_iff_not_or]
  exact ⟨fun h hx ↦ h x x hx ⟨rfl, rfl⟩, by rintro h z u hu ⟨rfl, rfl⟩; exact h hu⟩

theorem cRevImp_ofKripkeFrame {W : Type u} [Nonempty W] (R : SetRel W W)
    (RN : W → W → Prop) (B C : Set W) : (ofKripkeFrame W R RN).cRevImp B C = Bᶜ ∪ C := by
  have hsm := (ofKripkeFrame_isExtendedFrame W R RN).2.2.1.2.2.2
  rw [cRevImp_eq_revImpPow hsm B (isGaloisOne_ofKripkeFrame W R RN C),
    revImpPow_ofKripkeFrame R RN]

end SortedFrame

/-- Translated Exchange system `{∅ | (P₀'' ⊙ P₁'')'' ≤₁ (P₁'' ⊙ P₀'')''}`.
-/
def exchangeTranslatedSys : InequalitySystem .one :=
  ⟨[], [], (SortedFormula.odot (.closure (.var .one 0)) (.closure (.var .one 1))).closure,
    (SortedFormula.odot (.closure (.var .one 1)) (.closure (.var .one 0))).closure⟩

/-- Post-`(R4)` Exchange system `{P₀'' ≤₁ P₀, P₁'' ≤₁ P₁ | (P₀ ⊙ P₁)'' ≤₁ (P₁ ⊙ P₀)''}`. -/
def exchangeMidSys : InequalitySystem .one :=
  ⟨[(.one, 0), (.one, 1)], [], (SortedFormula.odot (.var .one 0) (.var .one 1)).closure,
    (SortedFormula.odot (.var .one 1) (.var .one 0)).closure⟩

/-- Canonical Sahlqvist Exchange system `{P₀'' ≤₁ P₀, P₁'' ≤₁ P₁ | P₀ ⊙ P₁ ≤₁ (P₁ ⊙ P₀)''}`
via `(R3)` (`main.tex:1665`). -/
def exchangeCanonicalSys : InequalitySystem .one :=
  ⟨[(.one, 0), (.one, 1)], [], SortedFormula.odot (.var .one 0) (.var .one 1),
    (SortedFormula.odot (.var .one 1) (.var .one 0)).closure⟩

theorem exchange_reduces_mid_to_canonical :
    SoundReductionStep exchangeMidSys exchangeCanonicalSys :=
  SoundReductionStep.r3 [(.one, 0), (.one, 1)] []
    (SortedFormula.odot (.var .one 0) (.var .one 1))
    (SortedFormula.odot (.var .one 1) (.var .one 0))

theorem exchange_soundReduces : SoundReduces exchangeTranslatedSys exchangeCanonicalSys :=
  .head (SoundReductionStep.r4 [] [] _ _ (.one, 0) (.inl (by decide)) ⟨rfl, rfl⟩)
    (.head (SoundReductionStep.r4 [(.one, 0)] [] _ _ (.one, 1) (.inl (by decide)) ⟨rfl, rfl⟩)
      (.single exchange_reduces_mid_to_canonical))

theorem exchangeCanonicalSys_isCanonicalSahlqvist : exchangeCanonicalSys.IsCanonicalSahlqvist := by
  decide

/-- First-order and algebraic correspondence for Exchange (`p₀ ∘ p₁ ⊢ p₁ ∘ p₀`) on smooth frames. -/
theorem exchange_correspondence {F : SortedFrame.{u}} (hF : F.IsSmooth) :
    ((∀ M : SortedModel F, exchangeTranslatedSys.mainSequent.ValidInModel M) ↔
      (∀ A B : Set F.Z₁, IsGaloisOne F.I A → IsGaloisOne F.I B → F.fodot A B ⊆ F.fodot B A)) ∧
    ((∀ A B : Set F.Z₁, IsGaloisOne F.I A → IsGaloisOne F.I B → F.fodot A B ⊆ F.fodot B A) ↔
      @MSSentence.Realize FrameSort frameLang F.carrier F.toMSStructure
        (localFormulaToSentence exchangeCanonicalSys.localCorrespondent)) ∧
    (@MSSentence.Realize FrameSort frameLang F.carrier F.toMSStructure
        (localFormulaToSentence exchangeCanonicalSys.localCorrespondent) ↔
      ∀ w u z : F.Z₁, F.R111 w u z →
        w ∈ F.fodot (closureOne F.I {z}) (closureOne F.I {u})) := by
  have hfe := SoundReduces.frameEquiv hF exchange_soundReduces
  have hcorr := exchangeCanonicalSys.localCorrespondent_correct
    exchangeCanonicalSys_isCanonicalSahlqvist ⟨(fun _ hc ↦ by cases hc), List.Pairwise.nil⟩ F
  have hcan_iff :
      (∀ M : SortedModel F, exchangeCanonicalSys.SatisfiesConstraints M →
        exchangeCanonicalSys.mainSequent.ValidInModel M) ↔
      (∀ A B : Set F.Z₁, IsGaloisOne F.I A → IsGaloisOne F.I B → F.fodot A B ⊆ F.fodot B A) := by
    refine ⟨fun h A B hA hB ↦ ?_, fun h M hM ↦ ?_⟩
    · have hM : exchangeCanonicalSys.SatisfiesConstraints
          ⟨fun | 0 => A | 1 => B | _ + 2 => ∅, fun _ ↦ ∅⟩ := by
        refine ⟨fun p hp ↦ ?_, fun _ hc ↦ nomatch hc⟩
        simp only [exchangeCanonicalSys, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact subset_of_eq (isGaloisOne_iff.mp hA)
        · exact subset_of_eq (isGaloisOne_iff.mp hB)
      have hv := h _ hM
      change F.odot A B ⊆ closureOne F.I (F.odot B A) at hv
      change closureOne F.I (F.odot A B) ⊆ closureOne F.I (F.odot B A)
      exact (closureOne_subset_iff (isGaloisOne_closureOne _) _).mpr hv
    · have h0 : IsGaloisOne F.I (M.valOne 0) :=
        isGaloisOne_iff.mpr (Set.Subset.antisymm (hM.1 (.one, 0) (by decide)) (subset_closureOne _))
      have h1 : IsGaloisOne F.I (M.valOne 1) :=
        isGaloisOne_iff.mpr (Set.Subset.antisymm (hM.1 (.one, 1) (by decide)) (subset_closureOne _))
      change F.odot (M.valOne 0) (M.valOne 1) ⊆ closureOne F.I (F.odot (M.valOne 1) (M.valOne 0))
      exact (subset_closureOne _).trans (h (M.valOne 0) (M.valOne 1) h0 h1)
  have h1 : (∀ M : SortedModel F, exchangeTranslatedSys.mainSequent.ValidInModel M) ↔
      (∀ A B : Set F.Z₁, IsGaloisOne F.I A → IsGaloisOne F.I B → F.fodot A B ⊆ F.fodot B A) :=
    ⟨fun h ↦ hcan_iff.mp (hfe.mp (fun N _ ↦ h N)),
     fun h M ↦ hfe.mpr (hcan_iff.mpr h) M ⟨(fun _ hp ↦ by cases hp), (fun _ hc ↦ by cases hc)⟩⟩
  have h2 := hcan_iff.symm.trans hcorr
  refine ⟨h1, h2, h2.symm.trans ⟨fun h w u z hw ↦ ?_, fun h A B hA hB ↦ ?_⟩⟩
  · exact h (closureOne F.I {u}) (closureOne F.I {z})
      (isGaloisOne_closureOne _) (isGaloisOne_closureOne _)
      (subset_closureOne _ ⟨u, z, subset_closureOne _ rfl, subset_closureOne _ rfl, hw⟩)
  · change closureOne F.I (F.odot A B) ⊆ closureOne F.I (F.odot B A)
    rw [closureOne_subset_iff (isGaloisOne_closureOne _)]
    rintro w ⟨u, z, hu, hz, hw⟩
    have hsubB : closureOne F.I {z} ⊆ B :=
      (closureOne_subset_iff hB _).mpr (Set.singleton_subset_iff.mpr hz)
    have hsubA : closureOne F.I {u} ⊆ A :=
      (closureOne_subset_iff hA _).mpr (Set.singleton_subset_iff.mpr hu)
    have hmono : F.odot (closureOne F.I {z}) (closureOne F.I {u}) ⊆ F.odot B A :=
      fun _ ⟨a, b, ha, hb, hy⟩ ↦ ⟨a, b, hsubB ha, hsubA hb, hy⟩
    exact closureOne_mono hmono (h w u z hw)

/-- Grishin residuation structure `(oast, rMap, lMap)` on `G(Z_∂)` (`main.tex:1667`):
`B ⊆ rMap D G ↔ oast D B ⊆ G ↔ D ⊆ lMap G B` for Galois co-stable `B, D, G` (correcting the
printed typographical slip `B ⊆ G ↤ B` to `D ⊆ G ↤ B`). -/
structure GrishinDualResiduation (F : SortedFrame.{u}) : Type u where
  /-- Co-tensor / binary diamond `oast` on `Z_∂` preserving `G(Z_∂)`. -/
  oast : Set F.Z₂ → Set F.Z₂ → Set F.Z₂
  /-- Right residual `↦` on `Z_∂` (`B ⊆ D ↦ G ↔ D oast B ⊆ G`). -/
  rMap : Set F.Z₂ → Set F.Z₂ → Set F.Z₂
  /-- Left residual `↤` on `Z_∂` (`D oast B ⊆ G ↔ D ⊆ G ↤ B`). -/
  lMap : Set F.Z₂ → Set F.Z₂ → Set F.Z₂
  /-- `oast` preserves Galois co-stability. -/
  oast_isGaloisDual : ∀ {D B : Set F.Z₂},
    IsGaloisDual F.I D → IsGaloisDual F.I B → IsGaloisDual F.I (oast D B)
  /-- `rMap` preserves Galois co-stability. -/
  rMap_isGaloisDual : ∀ {D G : Set F.Z₂},
    IsGaloisDual F.I D → IsGaloisDual F.I G → IsGaloisDual F.I (rMap D G)
  /-- `lMap` preserves Galois co-stability. -/
  lMap_isGaloisDual : ∀ {G B : Set F.Z₂},
    IsGaloisDual F.I G → IsGaloisDual F.I B → IsGaloisDual F.I (lMap G B)
  /-- Residuation equivalences `B ⊆ D ↦ G ↔ D oast B ⊆ G ↔ D ⊆ G ↤ B` on `G(Z_∂)`. -/
  residuation : ∀ {B D G : Set F.Z₂},
    IsGaloisDual F.I B → IsGaloisDual F.I D → IsGaloisDual F.I G →
      (B ⊆ rMap D G ↔ oast D B ⊆ G) ∧ (oast D B ⊆ G ↔ D ⊆ lMap G B)

namespace GrishinDualResiduation

variable {F : SortedFrame.{u}} (gr : GrishinDualResiduation F)

/-- Galois dual binary box `A ⊠ C := (A' ⊛ C')'` on `Set F.Z₁`. -/
def boxAst (A C : Set F.Z₁) : Set F.Z₁ :=
  polarDual F.I (gr.oast (polarOne F.I A) (polarOne F.I C))

/-- Galois dual right Grishin co-residual `A ⇁ C := (A' ↦ C')'` on `Set F.Z₁`. -/
def rArrow (A C : Set F.Z₁) : Set F.Z₁ :=
  polarDual F.I (gr.rMap (polarOne F.I A) (polarOne F.I C))

/-- Galois dual left Grishin co-residual `C ↚ A := (C' ↤ A')'` on `Set F.Z₁`. -/
def lArrow (C A : Set F.Z₁) : Set F.Z₁ :=
  polarDual F.I (gr.lMap (polarOne F.I C) (polarOne F.I A))

private lemma polarDual_subset_iff_of_isGalois {V : Set F.Z₂} {A : Set F.Z₁}
    (hV : IsGaloisDual F.I V) (hA : IsGaloisOne F.I A) :
    polarDual F.I V ⊆ A ↔ polarOne F.I A ⊆ V := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := polarOne_anti (I := F.I) h; change polarOne F.I A ⊆ closureDual F.I V at h1
    rwa [isGaloisDual_iff.mp hV] at h1
  · rw [← isGaloisOne_iff.mp hA, closureOne_def]; exact polarDual_anti (I := F.I) h

/-- Set-level Grishin co-residuation on `G(Z₁)`: `A ⊇ F' ↚ C ↔ A ⊠ C ⊇ F' ↔ C ⊇ A ⇁ F'`. -/
theorem set_coResiduation {A F' C : Set F.Z₁}
    (hA : IsGaloisOne F.I A) (hC : IsGaloisOne F.I C) :
    (gr.lArrow F' C ⊆ A ↔ F' ⊆ gr.boxAst A C) ∧
      (F' ⊆ gr.boxAst A C ↔ gr.rArrow A F' ⊆ C) := by
  have hres := gr.residuation (isGaloisDual_polarOne C) (isGaloisDual_polarOne A)
    (isGaloisDual_polarOne F')
  have hl := polarDual_subset_iff_of_isGalois
    (gr.lMap_isGaloisDual (isGaloisDual_polarOne F') (isGaloisDual_polarOne C)) hA
  have hr := polarDual_subset_iff_of_isGalois
    (gr.rMap_isGaloisDual (isGaloisDual_polarOne A) (isGaloisDual_polarOne F')) hC
  have hm : F' ⊆ gr.boxAst A C ↔
      gr.oast (polarOne F.I A) (polarOne F.I C) ⊆ polarOne F.I F' :=
    (subset_polarOne_iff (I := F.I)).symm
  exact ⟨hl.trans (hres.2.symm.trans hm.symm), hm.trans (hres.1.symm.trans hr.symm)⟩

/-- Grishin binary box `boxAst` lifted to `ComplexAlgebra F`. -/
def caBoxAst (a c : ComplexAlgebra F) : ComplexAlgebra F :=
  ComplexAlgebra.ofGaloisOne (A := gr.boxAst a.extent c.extent) (isGaloisOne_polarDual _)

/-- Grishin right co-residual `rArrow` lifted to `ComplexAlgebra F`. -/
def caRArrow (a f : ComplexAlgebra F) : ComplexAlgebra F :=
  ComplexAlgebra.ofGaloisOne (A := gr.rArrow a.extent f.extent) (isGaloisOne_polarDual _)

/-- Grishin left co-residual `lArrow` lifted to `ComplexAlgebra F`. -/
def caLArrow (f c : ComplexAlgebra F) : ComplexAlgebra F :=
  ComplexAlgebra.ofGaloisOne (A := gr.lArrow f.extent c.extent) (isGaloisOne_polarDual _)

/-- Exact Grishin co-residuation on `ComplexAlgebra F` (`G(Z₁)`):
`a ≥ f ↚ c ↔ a ⊠ c ≥ f ↔ c ≥ a ⇁ f` (`main.tex` line 1667). -/
theorem coResiduation (a f c : ComplexAlgebra F) :
    (gr.caLArrow f c ≤ a ↔ f ≤ gr.caBoxAst a c) ∧
      (f ≤ gr.caBoxAst a c ↔ gr.caRArrow a f ≤ c) := by
  simp only [ComplexAlgebra.le_iff_extent]
  exact gr.set_coResiduation a.isGaloisOne_extent c.isGaloisOne_extent

end GrishinDualResiduation

/-- Non-vacuity witness: a finite nontrivial Kripke frame on `Bool` equipped with a concrete
`GrishinDualResiduation` (`boxAst = ∪`, `rArrow A F' = F' \ A`, `lArrow F' C = F' \ C`). -/
theorem exists_nontrivial_grishinDualResiduation :
    ∃ (F : SortedFrame.{0}) (gr : GrishinDualResiduation F),
      Nontrivial F.Z₁ ∧ F.IsExtendedFrame ∧ Nontrivial (ComplexAlgebra F) ∧
      (∀ A C : Set F.Z₁, gr.boxAst A C = A ∪ C) ∧
      (∀ A F' : Set F.Z₁, gr.rArrow A F' = F' \ A) ∧
      (∀ F' C : Set F.Z₁, gr.lArrow F' C = F' \ C) := by
  let eqRel : SetRel Bool Bool := {p : Bool × Bool | p.1 = p.2}
  let F := ofKripkeFrame Bool eqRel (fun _ _ ↦ False)
  let gr : GrishinDualResiduation F :=
    { oast := fun D B ↦ D ∩ B, rMap := fun D G ↦ Dᶜ ∪ G, lMap := fun G B ↦ Bᶜ ∪ G
      oast_isGaloisDual := fun _ _ ↦ isGaloisDual_ofKripkeFrame Bool eqRel _ _
      rMap_isGaloisDual := fun _ _ ↦ isGaloisDual_ofKripkeFrame Bool eqRel _ _
      lMap_isGaloisDual := fun _ _ ↦ isGaloisDual_ofKripkeFrame Bool eqRel _ _
      residuation := fun {B D G} _ _ _ ↦
        ⟨⟨fun h x hx ↦ (h hx.2).elim (fun hD ↦ absurd hx.1 hD) id,
          fun h x hxB ↦ by_cases (fun hxD : x ∈ D ↦ .inr (h ⟨hxD, hxB⟩)) .inl⟩,
         ⟨fun h x hxD ↦ by_cases (fun hxB : x ∈ B ↦ .inr (h ⟨hxD, hxB⟩)) .inl,
          fun h x hx ↦ (h hx.1).elim (fun hB ↦ absurd hx.2 hB) id⟩⟩ }
  have hExt := ofKripkeFrame_isExtendedFrame Bool eqRel (fun _ _ ↦ False)
  refine ⟨F, gr, inferInstanceAs (Nontrivial Bool), hExt,
    nontrivial_complexAlgebra_of_quasiSerial hExt.1, ?_, ?_, ?_⟩
  · intro A C; change polarDual F.I (polarOne F.I A ∩ polarOne F.I C) = A ∪ C
    rw [polarOne_ofKripkeFrame Bool eqRel _, polarOne_ofKripkeFrame Bool eqRel _,
      polarDual_ofKripkeFrame Bool eqRel _, Set.compl_inter, compl_compl, compl_compl]
  · intro A F'; change polarDual F.I ((polarOne F.I A)ᶜ ∪ polarOne F.I F') = F' \ A
    rw [polarOne_ofKripkeFrame Bool eqRel _, polarOne_ofKripkeFrame Bool eqRel _,
      polarDual_ofKripkeFrame Bool eqRel _, Set.compl_union, compl_compl, compl_compl,
      Set.inter_comm, Set.sdiff_eq]
  · intro F' C; change polarDual F.I ((polarOne F.I C)ᶜ ∪ polarOne F.I F') = F' \ C
    rw [polarOne_ofKripkeFrame Bool eqRel _, polarOne_ofKripkeFrame Bool eqRel _,
      polarDual_ofKripkeFrame Bool eqRel _, Set.compl_union, compl_compl, compl_compl,
      Set.inter_comm, Set.sdiff_eq]

end SubstructuralAndGrishin

end Papers.arxiv_2503_12523
