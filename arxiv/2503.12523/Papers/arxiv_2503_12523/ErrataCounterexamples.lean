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

/-!
# Errata Counterexamples and Sharp Repairs for arXiv:2503.12523v1

Finite counterexamples on structures satisfying all standing and local assumptions of
`arXiv:2503.12523v1`, paired with sharp repaired statements, for all seven errata (`E1`--`E7`):

1. **E1** (`main.tex`, Table 1 `\label{proof system}`, lines 268 & 272):
   - **E1a**: `DfMLTable1RawProof.ded_imp` proves `⊤ ⊢ p₀ ↣ p₀`, refuted on `e1aFrame` and
     `e1aChainLattice`, and unprovable in `DfMLProof` (`DfMLProof.sound_sortedFrame`).
   - **E1b**: Table 1 omits `(A1)` converse `(φ ↣ ϑ) ∧ (ψ ↣ ϑ) ⊢ (φ ∨ ψ) ↣ ϑ`; a `Bool × Bool`
     model validates `DfMLTable1RawProof` while falsifying it (`DfMLProof.imp_or_left`).
2. **E2** (`main.tex`, Section 2.2.2, line 309): `(Fin 2, Fin 2, ≤)` satisfies separation and
   quasi-seriality yet `λ_I(ρ_I {0}) = ∅ ≠ {0} = {0}''` (`rhoDualI_lambdaDualI_eq_closureDual`).
3. **E3** (`main.tex`, Table 2 `\label{frames axioms}`, lines 388--407, 563--565, 807--830):
   `e3Frame` satisfies `IsTable2Frame` and `(F3)` without `(F0)`, refuting `⊥ = ∅`,
   `fullAbstraction`, and `fullAbstraction_sequent` (repaired via `bot_extent_eq_empty_iff`,
   `DfMLFormula.fullAbstraction`, `DfMLFormula.allTranslations_sound_of_isSmooth_botTopFree`).
4. **E4** (`main.tex`, `(R5.6a)`, line 982): `(η ∩ ζ)'' ↦ η'' ∩ ζ''` fails on `e4Frame`;
   `closureOne_inter_subset` gives `(U₁ ∩ U₂)'' ⊆ U₁'' ∩ U₂''`.
5. **E5** (`main.tex`, `(R5.9)`, line 993): `P₂ ↣ (P₁ ↣ Q) ↦ (P₁ ⊙ P₂) ↣ Q` fails on `e5Frame`;
   repaired under `R111` associativity (`impPow_impPow_eq_odot_impPow_of_assoc`).
6. **E6** (`main.tex`, `(R8)`, line 944): `(ζ ↣ P) ≤₁ (ξ ↣ P) ↦ ξ ≤₁ ζ` fails on `e6Frame`;
   repaired by `r8_backward` and `r8_frameEquiv_repaired`.
7. **E7** (`main.tex`, `(R9)`, line 946 & Example `(K1)`, lines 1412--1416):
   `ζ'' ∩ ⊞ P ≤ ξ ↦ ζ ∩ ⊞ P ≤ ξ` fails on `e7Frame` (`(K1)`); repaired by `r9_forward` and
   `r9_equiv_of_isGalois`.
-/

@[expose] public section

namespace Papers.arxiv_2503_12523

section FrameHelpers

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 :=
  match x with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr (.inl rfl) | ⟨2, _⟩ => .inr (.inr rfl)

private lemma isGaloisOne_of_all {Z₁ Z₂ : Type*} (I : Z₁ → Z₂ → Prop) {S : Set Z₁}
    (h : ∀ x, x ∈ S) : IsGaloisOne I S := by
  rw [Set.eq_univ_iff_forall.mpr h]; exact isGaloisOne_univ

private lemma isGaloisDual_of_all {Z₁ Z₂ : Type*} (I : Z₁ → Z₂ → Prop) {S : Set Z₂}
    (h : ∀ y, y ∈ S) : IsGaloisDual I S := by
  rw [Set.eq_univ_iff_forall.mpr h]; exact isGaloisDual_univ

private lemma isExtendedFrame_of_eq (F : SortedFrame.{0}) (hZ₁ : F.Z₁ = F.Z₂)
    (hI : ∀ x : F.Z₁, ∀ y : F.Z₂, F.I x y ↔ hZ₁ ▸ x = y) : F.IsExtendedFrame := by
  rcases F with ⟨Z₁, Z₂, ne₁, ne₂, I, RD, RB, RN, TI⟩
  dsimp only at hZ₁ hI; subst hZ₁
  have hIeq : I = (· = ·) := funext fun x ↦ funext fun y ↦ propext (hI x y)
  subst hIeq
  have h1 : ∀ {x z : Z₁}, preceqOne (· = ·) x z → x = z := fun h ↦
    (preceqOne_iff_forall.mp h) _ rfl
  have h2 : ∀ {y w : Z₁}, preceqDual (· = ·) y w → y = w := fun h ↦
    ((preceqDual_iff_forall.mp h) _ rfl).symm
  have hc1 : ∀ U : Set Z₁, IsGaloisOne (· = ·) U := fun U ↦ isGaloisOne_iff.mpr <|
    Set.Subset.antisymm (fun x hx ↦ by
      by_contra hxU
      exact (mem_closureOne_iff.mp hx) x (fun u hu heq ↦ hxU (heq ▸ hu)) rfl)
      (subset_closureOne U)
  have hc2 : ∀ V : Set Z₁, IsGaloisDual (· = ·) V := fun V ↦ isGaloisDual_iff.mpr <|
    Set.Subset.antisymm (fun y hy ↦ by
      by_contra hyV
      exact (mem_closureDual_iff.mp hy) y (fun v hv heq ↦ hyV (heq ▸ hv)) rfl)
      (subset_closureDual V)
  refine ⟨⟨fun x ↦ ⟨x, rfl⟩, fun y ↦ ⟨y, rfl⟩⟩,
    ⟨fun _ _ h _ ↦ h1 h, fun _ _ h _ ↦ h2 h⟩,
    ⟨fun _ ↦ hc1 _, fun _ ↦ hc2 _, fun _ ↦ hc1 _, ⟨fun _ _ ↦ hc1 _, fun _ _ ↦ hc2 _⟩⟩,
    ⟨fun _ _ _ _ hx hz h ↦ ?_, fun _ _ _ _ hy hv h ↦ ?_,
     fun _ _ _ _ hy hz h ↦ ?_, fun _ _ _ _ _ _ hy hu hv h ↦ ?_⟩⟩
  · cases h1 hx; cases h1 hz; exact h
  · cases h2 hy; cases h2 hv; exact h
  · cases h2 hy; cases h1 hz; exact h
  · cases h2 hy; cases h1 hu; cases h2 hv; exact h

private lemma ne_fin3_base (F : SortedFrame.{0}) (hZ₁ : F.Z₁ = Fin 3) (hZ₂ : F.Z₂ = Fin 3)
    (hI : ∀ x : F.Z₁, ∀ y : F.Z₂, F.I x y ↔ (hZ₁ ▸ x) ≠ (hZ₂ ▸ y)) :
    F.IsQuasiSerial ∧ F.IsSeparated ∧ F.IsMonotoneRels := by
  rcases F with ⟨Z₁, Z₂, ne₁, ne₂, I, RD, RB, RN, TI⟩
  dsimp only at hZ₁ hZ₂ hI; subst hZ₁; subst hZ₂
  have hIeq : I = (· ≠ ·) := funext fun x ↦ funext fun y ↦ propext (hI x y)
  subst hIeq
  have h1 : ∀ {x z : Fin 3}, preceqOne (· ≠ ·) x z → x = z := fun h ↦ by
    by_contra hne; exact (preceqOne_iff_forall.mp h) _ (Ne.symm hne) rfl
  have h2 : ∀ {y w : Fin 3}, preceqDual (· ≠ ·) y w → y = w := fun h ↦ by
    by_contra hne; exact (preceqDual_iff_forall.mp h) _ hne rfl
  refine ⟨⟨fun x ↦ ?_, fun y ↦ ?_⟩, ⟨fun _ _ h _ ↦ h1 h, fun _ _ h _ ↦ h2 h⟩,
    ⟨fun _ _ _ _ hx hz h ↦ ?_, fun _ _ _ _ hy hv h ↦ ?_,
     fun _ _ _ _ hy hz h ↦ ?_, fun _ _ _ _ _ _ hy hu hv h ↦ ?_⟩⟩
  · rcases fin3_cases x with rfl | rfl | rfl
    exacts [⟨1, (by decide : (0 : Fin 3) ≠ 1)⟩, ⟨2, (by decide : (1 : Fin 3) ≠ 2)⟩,
      ⟨0, (by decide : (2 : Fin 3) ≠ 0)⟩]
  · rcases fin3_cases y with rfl | rfl | rfl
    exacts [⟨1, (by decide : (1 : Fin 3) ≠ 0)⟩, ⟨2, (by decide : (2 : Fin 3) ≠ 1)⟩,
      ⟨0, (by decide : (0 : Fin 3) ≠ 2)⟩]
  · cases h1 hx; cases h1 hz; exact h
  · cases h2 hy; cases h2 hv; exact h
  · cases h2 hy; cases h1 hz; exact h
  · cases h2 hy; cases h1 hu; cases h2 hv; exact h

private lemma ne_fin3_closureOne_singleton (a : Fin 3) :
    closureOne (Z₁ := Fin 3) (Z₂ := Fin 3) (· ≠ ·) {a} = {a} := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (subset_closureOne {a})
  rw [mem_closureOne_iff] at hx
  have hxa : ¬ (x ≠ a) := hx a fun u hu ↦ by
    rw [Set.mem_singleton_iff] at hu; subst hu; exact not_not.mpr rfl
  exact Set.mem_singleton_iff.mpr (not_not.mp hxa)

private lemma ne_fin3_closureOne_of_two {a b : Fin 3} (hab : a ≠ b) {U : Set (Fin 3)}
    (ha : a ∈ U) (hb : b ∈ U) :
    closureOne (Z₁ := Fin 3) (Z₂ := Fin 3) (· ≠ ·) U = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun _ ↦ mem_closureOne_iff.mpr fun y hy ↦ ?_
  by_cases hya : y = a
  · subst hya; exact False.elim (hy b hb hab.symm)
  · exact False.elim (hy a ha (Ne.symm hya))

private lemma not_equiv_and_frameEquiv_of_s2_valid {F : SortedFrame.{0}} {s : FrameSort}
    {S₁ S₂ : InequalitySystem s} (M : SortedModel F) (hc₁ : S₁.SatisfiesConstraints M)
    (hc₂ : S₂.SatisfiesConstraints M)
    (h2_all : ∀ N : SortedModel F, S₂.SatisfiesConstraints N → S₂.mainSequent.ValidInModel N)
    (h1 : ¬ S₁.mainSequent.ValidInModel M) :
    ¬ InequalitySystem.Equiv F S₁ S₂ ∧ ¬ InequalitySystem.FrameEquiv F S₁ S₂ :=
  ⟨fun h ↦ h1 ((h M hc₁ hc₂).mpr (h2_all M hc₂)),
   fun h ↦ h1 (((InequalitySystem.frameEquiv_iff F S₁ S₂).mp h).mpr h2_all M hc₁)⟩

end FrameHelpers

section ErratumE1

/-! ### E1: Table 1 Deduction Rule (`ded_imp`) and Missing `(A1)` Converse -/

theorem table1_raw_proves_top_imp_id : DfMLTable1RawProof .top (.imp (.var 0) (.var 0)) :=
  DfMLTable1RawProof.ded_imp (.refl (.var 0))

/-- Extended sorted frame on `Bool` falsifying `⊤ ⊢ p₀ ↣ p₀`. -/
@[reducible] def e1aFrame : SortedFrame.{0} :=
  { Z₁ := Bool, Z₂ := Bool, nonempty_one := ⟨false⟩, nonempty_dual := ⟨false⟩, I := (· = ·),
    RDia := fun _ _ ↦ False, RBox := fun _ _ ↦ False, RNeg := fun _ _ ↦ False,
    TImp := fun _ _ _ ↦ True }

theorem e1aFrame_isExtendedFrame : e1aFrame.IsExtendedFrame :=
  isExtendedFrame_of_eq e1aFrame rfl (fun _ _ ↦ Iff.rfl)

theorem e1a_frame_counterexample :
    ¬ (DfMLSequent.mk .top (.imp (.var 0) (.var 0))).ValidOnFrame e1aFrame := by
  intro h
  let M : DfMLModel e1aFrame := DfMLModel.ofStable (fun _ ↦ {true}) fun _ ↦
    isGaloisOne_iff.mpr (Set.Subset.antisymm (fun x hx ↦ by
      by_contra hxne
      exact (mem_closureOne_iff.mp hx) x (fun u hu heq ↦ hxne (heq ▸ hu)) rfl)
      (subset_closureOne _))
  have hmem : false ∈ M.sat (.imp (.var 0) (.var 0)) := h M (by rw [DfMLModel.sat_top]; trivial)
  rw [DfMLModel.sat_imp, SortedFrame.mem_impPow_iff] at hmem
  have hfalse : false ∈ M.sat (.var 0) := by
    apply hmem false true
    · rw [DfMLModel.sat_var, DfMLModel.ofStable_valOne]; rfl
    · intro _ hv; exact False.elim (hv false trivial rfl)
  rw [DfMLModel.sat_var, DfMLModel.ofStable_valOne] at hfalse
  exact Bool.false_ne_true (Set.mem_singleton_iff.mp hfalse)

/-- Three-element chain modal lattice on `Fin 3` (`0 < 1 < 2`) falsifying `⊤ ⊢ p₀ ↣ p₀`. -/
@[instance_reducible] def e1aChainLattice : ModalLattice (Fin 3) where
  box := id
  dia := id
  wn x := if x = 0 then 2 else 0
  imp x y := if x = 0 ∨ y = 2 then 2 else 0
  box_inf _ _ := rfl
  box_top := rfl
  dia_sup _ _ := rfl
  dia_bot := rfl
  wn_bot := rfl
  wn_sup a b := by
    rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  imp_sup_left a b c := by
    rcases fin3_cases a with rfl | rfl | rfl <;>
      rcases fin3_cases b with rfl | rfl | rfl <;>
      rcases fin3_cases c with rfl | rfl | rfl <;> rfl
  imp_inf_right a b c := by
    rcases fin3_cases a with rfl | rfl | rfl <;>
      rcases fin3_cases b with rfl | rfl | rfl <;>
      rcases fin3_cases c with rfl | rfl | rfl <;> rfl
  bot_imp _ := rfl
  imp_top a := by rcases fin3_cases a with rfl | rfl | rfl <;> rfl

theorem e1a_chain_counterexample :
    ¬ @DfMLSequent.ValidInModalLattice (.mk .top (.imp (.var 0) (.var 0)))
        (Fin 3) e1aChainLattice := by
  intro h; rw [DfMLSequent.validInModalLattice_iff] at h
  have hv := h (fun _ ↦ (1 : Fin 3))
  change (2 : Fin 3) ≤ e1aChainLattice.imp 1 1 at hv; exact absurd hv (by decide)

theorem e1a_repaired_unprovable : ¬ DfMLProof .top (.imp (.var 0) (.var 0)) :=
  fun h ↦ e1a_frame_counterexample (h.sound_sortedFrame e1aFrame e1aFrame_isExtendedFrame.2.2.1)

/-- Box operator on the 4-element `(A1)`-converse countermodel `Bool × Bool`. -/
def a1Box (x : Bool × Bool) : Bool × Bool := x

/-- Diamond operator on the 4-element `(A1)`-converse countermodel `Bool × Bool`. -/
def a1Dia (x : Bool × Bool) : Bool × Bool := x

/-- Weak negation operator on the 4-element `(A1)`-converse countermodel `Bool × Bool`. -/
def a1Wn (x : Bool × Bool) : Bool × Bool := (!x.1, !x.2)

/-- Implication on `Bool × Bool` validating `DfMLTable1RawProof` while failing `(A1)` converse. -/
def a1Imp (x y : Bool × Bool) : Bool × Bool := if x = (true, true) then y else (true, true)

theorem a1Box_normal :
    IsNormalLatticeOp (DistType.of1 .dual .dual) (fun xs : Fin 1 → Bool × Bool ↦ a1Box (xs 0)) :=
  (isNormalLatticeOp_box_iff a1Box).mpr ⟨rfl, fun _ _ ↦ rfl⟩

theorem a1Dia_normal :
    IsNormalLatticeOp (DistType.of1 .one .one) (fun xs : Fin 1 → Bool × Bool ↦ a1Dia (xs 0)) :=
  (isNormalLatticeOp_dia_iff a1Dia).mpr ⟨rfl, fun _ _ ↦ rfl⟩

theorem a1Wn_normal :
    IsNormalLatticeOp (DistType.of1 .one .dual) (fun xs : Fin 1 → Bool × Bool ↦ a1Wn (xs 0)) :=
  (isNormalLatticeOp_wn_iff a1Wn).mpr ⟨rfl, fun a b ↦ by
    rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;> rfl⟩

/-- Formula evaluation in the `Bool × Bool` countermodel for Table 1's `(A1)` omission. -/
@[simp] def a1Eval (v : ℕ → Bool × Bool) : DfMLFormula → Bool × Bool
  | .var i => v i | .top => (true, true) | .bot => (false, false)
  | .and φ ψ => a1Eval v φ ⊓ a1Eval v ψ | .or φ ψ => a1Eval v φ ⊔ a1Eval v ψ
  | .box φ => a1Box (a1Eval v φ) | .dia φ => a1Dia (a1Eval v φ)
  | .wn φ => a1Wn (a1Eval v φ) | .imp φ ψ => a1Imp (a1Eval v φ) (a1Eval v ψ)

private lemma a1Eval_subst (v : ℕ → Bool × Bool) (θ φ : DfMLFormula) (p : ℕ) :
    a1Eval v (φ.subst θ p) = a1Eval (fun i ↦ if i = p then a1Eval v θ else v i) φ := by
  let v' := fun i ↦ if i = p then a1Eval v θ else v i
  induction φ with
  | var i =>
    change a1Eval v (if i = p then θ else .var i) = if i = p then a1Eval v θ else v i
    split_ifs <;> rfl
  | top | bot => rfl
  | and φ₁ φ₂ ih₁ ih₂ =>
    change a1Eval v (φ₁.subst θ p) ⊓ a1Eval v (φ₂.subst θ p) = a1Eval v' φ₁ ⊓ a1Eval v' φ₂
    rw [ih₁, ih₂]
  | or φ₁ φ₂ ih₁ ih₂ =>
    change a1Eval v (φ₁.subst θ p) ⊔ a1Eval v (φ₂.subst θ p) = a1Eval v' φ₁ ⊔ a1Eval v' φ₂
    rw [ih₁, ih₂]
  | box φ₁ ih => change a1Box (a1Eval v (φ₁.subst θ p)) = a1Box (a1Eval v' φ₁); rw [ih]
  | dia φ₁ ih => change a1Dia (a1Eval v (φ₁.subst θ p)) = a1Dia (a1Eval v' φ₁); rw [ih]
  | wn φ₁ ih => change a1Wn (a1Eval v (φ₁.subst θ p)) = a1Wn (a1Eval v' φ₁); rw [ih]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    change a1Imp (a1Eval v (φ₁.subst θ p)) (a1Eval v (φ₂.subst θ p)) =
      a1Imp (a1Eval v' φ₁) (a1Eval v' φ₂)
    rw [ih₁, ih₂]

private lemma a1Wn_or (x y : Bool × Bool) : a1Wn x ⊓ a1Wn y ≤ a1Wn (x ⊔ y) := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> decide

private lemma a1Wn_anti {x y : Bool × Bool} (h : x ≤ y) : a1Wn y ≤ a1Wn x := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> revert h <;> decide

private lemma a1Imp_mono {x₁ x₂ y₁ y₂ : Bool × Bool} (hx : x₂ ≤ x₁) (hy : y₁ ≤ y₂) :
    a1Imp x₁ y₁ ≤ a1Imp x₂ y₂ := by
  rcases x₁ with ⟨_ | _, _ | _⟩ <;> rcases x₂ with ⟨_ | _, _ | _⟩ <;>
    rcases y₁ with ⟨_ | _, _ | _⟩ <;> rcases y₂ with ⟨_ | _, _ | _⟩ <;>
    revert hx hy <;> decide

private lemma a1Imp_top (x : Bool × Bool) : (true, true) ≤ a1Imp x (true, true) := by
  rcases x with ⟨_ | _, _ | _⟩ <;> decide

private lemma a1Imp_and_right (w x y : Bool × Bool) :
    a1Imp w x ⊓ a1Imp w y ≤ a1Imp w (x ⊓ y) := by
  rcases w with ⟨_ | _, _ | _⟩ <;> rcases x with ⟨_ | _, _ | _⟩ <;>
    rcases y with ⟨_ | _, _ | _⟩ <;> decide

private lemma a1Imp_ded {x y : Bool × Bool} (h : x ≤ y) : (true, true) ≤ a1Imp x y := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> revert h <;> decide

/-- Soundness of the literal Table 1 calculus `DfMLTable1RawProof` in `a1Eval` on `Bool × Bool`. -/
theorem DfMLTable1RawProof.valid_in_a1Countermodel {φ ψ : DfMLFormula}
    (h : DfMLTable1RawProof φ ψ) : ∀ v : ℕ → Bool × Bool, a1Eval v φ ≤ a1Eval v ψ := by
  intro v
  induction h generalizing v with
  | refl => exact le_rfl | or_inl => exact le_sup_left | or_inr => exact le_sup_right
  | le_top => exact _root_.le_top | and_inl => exact inf_le_left
  | and_inr => exact inf_le_right | bot_le => exact _root_.bot_le
  | subst θ p _ ih => rw [a1Eval_subst, a1Eval_subst]; exact ih _
  | cut _ _ ih₁ ih₂ => exact (ih₁ v).trans (ih₂ v)
  | or_elim _ _ ih₁ ih₂ => exact sup_le (ih₁ v) (ih₂ v)
  | and_intro _ _ ih₁ ih₂ => exact le_inf (ih₁ v) (ih₂ v)
  | dia_bot | dia_or | top_box | box_and | top_wn | top_bot_imp => exact le_rfl
  | dia_mono _ ih | box_mono _ ih => exact ih v
  | wn_or φ₁ φ₂ => exact a1Wn_or (a1Eval v φ₁) (a1Eval v φ₂)
  | wn_anti _ ih => exact a1Wn_anti (ih v)
  | top_imp_top φ₁ => exact a1Imp_top (a1Eval v φ₁)
  | imp_or_left_printed =>
    exact le_inf (a1Imp_mono le_sup_left le_rfl) (a1Imp_mono le_sup_right le_rfl)
  | imp_and_right ϑ φ₁ φ₂ => exact a1Imp_and_right (a1Eval v ϑ) (a1Eval v φ₁) (a1Eval v φ₂)
  | ded_imp _ ih => exact a1Imp_ded (ih v)
  | imp_mono _ _ ih₁ ih₂ => exact a1Imp_mono (ih₁ v) (ih₂ v)

theorem table1_a1_converse_unprovable :
    ¬ DfMLTable1RawProof
      (((DfMLFormula.var 0).imp (.var 2)).and ((DfMLFormula.var 1).imp (.var 2)))
      (((DfMLFormula.var 0).or (.var 1)).imp (.var 2)) := by
  intro h
  let v : ℕ → Bool × Bool
    | 0 => (true, false) | 1 => (false, true) | _ => (false, false)
  exact absurd (h.valid_in_a1Countermodel v) (by decide)

theorem e1b_repaired_provable :
    DfMLProof
      (((DfMLFormula.var 0).imp (.var 2)).and ((DfMLFormula.var 1).imp (.var 2)))
      (((DfMLFormula.var 0).or (.var 1)).imp (.var 2)) :=
  DfMLProof.imp_or_left (.var 0) (.var 1) (.var 2)

end ErratumE1

section ErratumE2

/-! ### E2: `λ(ρ V) = V''` in Section 2.2.2 -/

/-- Separated, quasi-serial polarity `(Fin 2, Fin 2, ≤)`. -/
def e2Polarity (x y : Fin 2) : Prop := x ≤ y

theorem e2Polarity_isSeparated : IsSeparatedPolarity e2Polarity :=
  ⟨fun _ z h₁ h₂ ↦ le_antisymm ((preceqOne_iff_forall.mp h₁) z le_rfl)
     ((preceqOne_iff_forall.mp h₂) _ le_rfl),
   fun y _ h₁ h₂ ↦ le_antisymm ((preceqDual_iff_forall.mp h₂) y le_rfl)
     ((preceqDual_iff_forall.mp h₁) _ le_rfl)⟩

theorem e2Polarity_isQuasiSerial :
    (∀ x : Fin 2, ∃ y : Fin 2, e2Polarity x y) ∧
    (∀ y : Fin 2, ∃ x : Fin 2, e2Polarity x y) :=
  ⟨fun x ↦ ⟨x, le_rfl⟩, fun y ↦ ⟨y, le_rfl⟩⟩

theorem e2_lambdaI_rhoI_ne_closureDual :
    lambdaI e2Polarity (rhoI e2Polarity {0}) = ∅ ∧
    closureDual e2Polarity {0} = {0} ∧
    lambdaI e2Polarity (rhoI e2Polarity {0}) ≠ closureDual e2Polarity {0} := by
  have hrho : rhoI e2Polarity {0} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    rw [mem_rhoI_iff] at hx; exact absurd (hx 1 (Fin.le_last x)) (by decide)
  have hlam : lambdaI e2Polarity (rhoI e2Polarity {0}) = ∅ := by
    rw [hrho]; exact Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      rw [mem_lambdaI_iff] at hy; obtain ⟨_, _, hx⟩ := hy; exact hx
  have hcl : closureDual e2Polarity {0} = {0} := by
    refine Set.Subset.antisymm (fun y hy ↦ ?_) (subset_closureDual {0})
    rw [mem_closureDual_iff] at hy
    have hnot : ¬ e2Polarity 1 y := hy 1 fun v hv ↦ by
      rw [Set.mem_singleton_iff] at hv; subst hv; change ¬ ((1 : Fin 2) ≤ 0); decide
    rcases fin2_cases y with rfl | rfl
    · exact rfl
    · exact absurd (le_rfl : e2Polarity 1 1) hnot
  refine ⟨hlam, hcl, ?_⟩; rw [hlam, hcl]; exact Set.empty_ne_singleton 0

theorem e2_repaired_closureDual :
    rhoDualI e2Polarity (lambdaDualI e2Polarity {0}) = closureDual e2Polarity {0} :=
  rhoDualI_lambdaDualI_eq_closureDual {0}

end ErratumE2

section ErratumE3

/-! ### E3: Omission of Quasi-Seriality `(F0)` in Table 2 -/

/-- Table 2 + `(F3)` frame failing `(F0)` (`I x y ↔ x = 0 ∧ y = 0`, `RBox y v ↔ v = 0`). -/
@[reducible] def e3Frame : SortedFrame.{0} :=
  { Z₁ := Fin 2, Z₂ := Fin 2, nonempty_one := ⟨0⟩, nonempty_dual := ⟨0⟩,
    I := fun x y ↦ x = 0 ∧ y = 0, RDia := fun _ _ ↦ False, RBox := fun _ v ↦ v = 0,
    RNeg := fun _ _ ↦ False, TImp := fun _ _ _ ↦ False }

private lemma e3_isGaloisOne_of_one_mem {U : Set (Fin 2)} (h1 : (1 : Fin 2) ∈ U) :
    IsGaloisOne e3Frame.I U := by
  refine isGaloisOne_iff.mpr (Set.Subset.antisymm (fun x hx ↦ ?_) (subset_closureOne U))
  rcases fin2_cases x with rfl | rfl
  · by_contra h0; exact (mem_closureOne_iff.mp hx) 0 (fun _ hu hIu ↦ h0 (hIu.1 ▸ hu)) ⟨rfl, rfl⟩
  · exact h1

private lemma e3_isGaloisDual_of_one_mem {V : Set (Fin 2)} (h1 : (1 : Fin 2) ∈ V) :
    IsGaloisDual e3Frame.I V := by
  refine isGaloisDual_iff.mpr (Set.Subset.antisymm (fun y hy ↦ ?_) (subset_closureDual V))
  rcases fin2_cases y with rfl | rfl
  · by_contra h0; exact (mem_closureDual_iff.mp hy) 0 (fun _ hv hIv ↦ h0 (hIv.2 ▸ hv)) ⟨rfl, rfl⟩
  · exact h1

theorem e3Frame_table2_and_f3_not_f0 :
    e3Frame.IsTable2Frame ∧ e3Frame.IsMonotoneRels ∧ ¬ e3Frame.IsQuasiSerial := by
  have hF1 : e3Frame.IsSeparated := by
    refine ⟨fun x z h₁ h₂ ↦ ?_, fun y w h₁ h₂ ↦ ?_⟩
    · rcases fin2_cases x with rfl | rfl <;> rcases fin2_cases z with rfl | rfl
      exacts [rfl, absurd ((preceqOne_iff_forall.mp h₂) 0 ⟨rfl, rfl⟩).1 (by decide),
        absurd ((preceqOne_iff_forall.mp h₁) 0 ⟨rfl, rfl⟩).1 (by decide), rfl]
    · rcases fin2_cases y with rfl | rfl <;> rcases fin2_cases w with rfl | rfl
      exacts [rfl, absurd ((preceqDual_iff_forall.mp h₂) 0 ⟨rfl, rfl⟩).2 (by decide),
        absurd ((preceqDual_iff_forall.mp h₁) 0 ⟨rfl, rfl⟩).2 (by decide), rfl]
  have hF2 : e3Frame.IsSmooth :=
    ⟨fun _ ↦ e3_isGaloisOne_of_one_mem (fun _ h ↦ False.elim h),
     fun _ ↦ e3_isGaloisDual_of_one_mem (fun _ h _ ↦ absurd (by exact h : (1 : Fin 2) = 0)
       (by decide)),
     fun _ ↦ e3_isGaloisOne_of_one_mem (fun _ h ↦ False.elim h),
     ⟨fun _ _ ↦ e3_isGaloisOne_of_one_mem (fun _ h ↦ False.elim h),
      fun _ _ ↦ e3_isGaloisDual_of_one_mem (fun _ h ↦ False.elim h)⟩⟩
  have hF3 : e3Frame.IsMonotoneRels :=
    ⟨fun _ _ _ _ _ _ h ↦ h, fun _ _ _ _ _ hv h ↦ ((preceqDual_iff_forall.mp hv) 0 ⟨rfl, h⟩).2,
     fun _ _ _ _ _ _ h ↦ h, fun _ _ _ _ _ _ _ _ _ h ↦ h⟩
  exact ⟨⟨hF1, hF2⟩, hF3, fun hF0 ↦ by
    obtain ⟨_, hy⟩ := hF0.1 1; exact absurd (by exact hy.1 : (1 : Fin 2) = 0) (by decide)⟩

theorem e3_bot_extent_ne_empty :
    (⊥ : ComplexAlgebra e3Frame).extent = {1} ∧ (⊥ : ComplexAlgebra e3Frame).extent ≠ ∅ := by
  have heq : (⊥ : ComplexAlgebra e3Frame).extent = {1} := by
    rw [ComplexAlgebra.extent_bot]
    refine Set.Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
    · rw [mem_closureOne_iff] at hx
      rcases fin2_cases x with rfl | rfl
      · exact False.elim ((hx 0 (fun _ h _ ↦ h)) ⟨rfl, rfl⟩)
      · exact rfl
    · rw [Set.mem_singleton_iff] at hx; subst hx; rw [mem_closureOne_iff]
      intro _ _ hI; exact absurd hI.1 (by decide)
  refine ⟨heq, ?_⟩; rw [heq]; exact Set.singleton_ne_empty 1

theorem e3_fullAbstraction_bot_fails :
    let M : SortedModel e3Frame := ⟨fun _ ↦ ∅, fun _ ↦ ∅⟩
    DfMLFormula.bot.bullet.evalSet M = ∅ ∧ M.toDfMLModel.sat .bot = {1} ∧
    DfMLFormula.bot.bullet.evalSet M ≠ M.toDfMLModel.sat .bot := by
  intro M
  have hbul : DfMLFormula.bot.bullet.evalSet M = ∅ := by
    change (SortedFormula.bot .one).evalSet M = ∅; exact SortedFormula.evalSet_bot M .one
  have hsat : M.toDfMLModel.sat .bot = {1} := by
    rw [DfMLModel.sat_bot, ← polarOne_empty (I := e3Frame.I), ← closureOne_def,
      ← ComplexAlgebra.extent_bot]
    exact e3_bot_extent_ne_empty.1
  refine ⟨hbul, hsat, ?_⟩; rw [hbul, hsat]; exact Ne.symm (Set.singleton_ne_empty 1)

theorem e3_fullAbstraction_sequent_fails :
    let seq := DfMLSequent.mk (.box .bot) .bot
    seq.ValidOnFrame e3Frame ∧
    ∃ M : SortedModel e3Frame,
      ¬ (SortedSequent.mk seq.ant.bullet seq.cons.bullet).ValidInModel M := by
  intro seq
  have hval : seq.ValidOnFrame e3Frame := by
    intro N x hx
    change x ∈ N.sat (.box .bot) at hx
    rw [DfMLModel.sat_box, SortedFrame.mem_boxMinus_iff] at hx
    have hbot : N.sat .bot = {1} := by
      rw [DfMLModel.sat_bot, ← polarOne_empty (I := e3Frame.I), ← closureOne_def,
        ← ComplexAlgebra.extent_bot]
      exact e3_bot_extent_ne_empty.1
    rw [hbot]
    rcases fin2_cases x with rfl | rfl
    · have h0 := hx 0 fun v hv ↦ by
        rcases fin2_cases v with rfl | rfl
        · exact False.elim (hv 0 rfl ⟨rfl, rfl⟩)
        · intro hI; exact absurd hI.2 (by decide)
      exact absurd (hbot ▸ h0) (by decide)
    · exact rfl
  refine ⟨hval, ⟨fun _ ↦ ∅, fun _ ↦ ∅⟩, fun hM ↦ ?_⟩
  rw [SortedSequent.validInModel_iff] at hM
  have h1 : (1 : Fin 2) ∈
      seq.ant.bullet.evalSet (⟨fun _ ↦ ∅, fun _ ↦ ∅⟩ : SortedModel e3Frame) := by
    change (1 : Fin 2) ∈ polarDual e3Frame.I (e3Frame.diaMinus (Set.univ : Set (Fin 2)))
    rw [mem_polarDual_iff]; intro _ _ hI; exact absurd hI.1 (by decide)
  have h0 : (1 : Fin 2) ∈
      seq.cons.bullet.evalSet (⟨fun _ ↦ ∅, fun _ ↦ ∅⟩ : SortedModel e3Frame) := hM h1
  change (1 : Fin 2) ∈ (∅ : Set (Fin 2)) at h0; exact h0

theorem e3_bot_extent_eq_empty_iff :
    (⊥ : ComplexAlgebra e3Frame).extent = ∅ ↔ ∀ x : e3Frame.Z₁, ∃ y : e3Frame.Z₂, e3Frame.I x y :=
  ComplexAlgebra.bot_extent_eq_empty_iff

theorem e3_botTopFree_box_sound (M : SortedModel e3Frame) :
    (DfMLFormula.box (.var 0)).bullet.evalSet M = M.toDfMLModel.sat (.box (.var 0)) :=
  (@DfMLFormula.allTranslations_sound_of_isSmooth_botTopFree _
    e3Frame_table2_and_f3_not_f0.1.2 M (.box (.var 0)) trivial).1
    _ (DfMLFormula.bullet_mem_allTranslations (.box (.var 0)))

end ErratumE3

section ErratumE4

/-! ### E4: Unsoundness of `(R5.6a)` (`(η ∩ ζ)'' ↦ η'' ∩ ζ''`) -/

/-- Extended sorted frame on `(Fin 3, Fin 3, ≠)` falsifying `(R5.6a)`. -/
@[reducible] def e4Frame : SortedFrame.{0} :=
  { Z₁ := Fin 3, Z₂ := Fin 3, nonempty_one := ⟨0⟩, nonempty_dual := ⟨0⟩, I := (· ≠ ·),
    RDia := fun _ _ ↦ False, RBox := fun _ _ ↦ False, RNeg := fun _ _ ↦ False,
    TImp := fun _ _ _ ↦ False }

theorem e4Frame_isExtendedFrame : e4Frame.IsExtendedFrame := by
  obtain ⟨hQ, hS, hM⟩ := ne_fin3_base e4Frame rfl rfl (fun _ _ ↦ Iff.rfl)
  exact ⟨hQ, hS, ⟨fun _ ↦ isGaloisOne_of_all _ fun _ _ h ↦ False.elim h,
    fun _ ↦ isGaloisDual_of_all _ fun _ _ h ↦ False.elim h,
    fun _ ↦ isGaloisOne_of_all _ fun _ _ h ↦ False.elim h,
    ⟨fun _ _ ↦ isGaloisOne_of_all _ fun _ _ h ↦ False.elim h,
     fun _ _ ↦ isGaloisDual_of_all _ fun _ _ h ↦ False.elim h⟩⟩, hM⟩

/-- Un-repaired `(R5.6a)` source system `P₀'' ∩ P₁'' ≤₁ (P₀ ∩ P₁)''`. -/
def e4Sys₁ : InequalitySystem .one :=
  { stb := [], cvc := [], ant := .inter (.closure (.var .one 0)) (.closure (.var .one 1)),
    cons := (SortedFormula.inter (.var .one 0) (.var .one 1)).closure }

/-- Un-repaired `(R5.6a)` target system `P₀'' ∩ P₁'' ≤₁ P₀'' ∩ P₁''`. -/
def e4Sys₂ : InequalitySystem .one :=
  { stb := [], cvc := [], ant := .inter (.closure (.var .one 0)) (.closure (.var .one 1)),
    cons := .inter (.closure (.var .one 0)) (.closure (.var .one 1)) }

theorem e4_paperReductionStep : PaperReductionStep e4Sys₁ e4Sys₂ :=
  PaperReductionStep.r5_paper_cons [] [] _ _ _ (List.Mem.head _)

private lemma e4_sys1_countermodel :
    ∃ M : SortedModel e4Frame, e4Sys₁.SatisfiesConstraints M ∧ e4Sys₂.SatisfiesConstraints M ∧
      ¬ e4Sys₁.mainSequent.ValidInModel M := by
  let M : SortedModel e4Frame :=
    { valOne := fun | 0 => {0, 1} | 1 => {0, 2} | _ => ∅, valDual := fun _ ↦ ∅ }
  refine ⟨M, SortedSequent.ofSequent_satisfiesConstraints e4Sys₁.mainSequent M,
    SortedSequent.ofSequent_satisfiesConstraints e4Sys₂.mainSequent M, fun hv ↦ ?_⟩
  rw [SortedSequent.validInModel_iff] at hv
  have hc0 : closureOne e4Frame.I (M.valOne 0) = Set.univ :=
    ne_fin3_closureOne_of_two (by decide : (0 : Fin 3) ≠ 1) (Set.mem_insert 0 _)
      (Set.mem_insert_of_mem 0 rfl)
  have hc1 : closureOne e4Frame.I (M.valOne 1) = Set.univ :=
    ne_fin3_closureOne_of_two (by decide : (0 : Fin 3) ≠ 2) (Set.mem_insert 0 _)
      (Set.mem_insert_of_mem 0 rfl)
  have hant : (1 : Fin 3) ∈ e4Sys₁.ant.evalSet M := by
    change (1 : Fin 3) ∈ closureOne e4Frame.I (M.valOne 0) ∩ closureOne e4Frame.I (M.valOne 1)
    rw [hc0, hc1]; exact ⟨trivial, trivial⟩
  have hcons : (1 : Fin 3) ∈ e4Sys₁.cons.evalSet M := hv hant
  change (1 : Fin 3) ∈ closureOne e4Frame.I (M.valOne 0 ∩ M.valOne 1) at hcons
  have hinter : M.valOne 0 ∩ M.valOne 1 = ({0} : Set (Fin 3)) := by
    ext x; change x ∈ ({0, 1} : Set (Fin 3)) ∩ {0, 2} ↔ x = 0
    rcases fin3_cases x with rfl | rfl | rfl
    · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨Or.inl rfl, Or.inl rfl⟩⟩
    · exact ⟨fun hx ↦ by rcases hx.2 with h | h <;> exact absurd h (by decide),
        fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun hx ↦ by rcases hx.1 with h | h <;> exact absurd h (by decide),
        fun h ↦ absurd h (by decide)⟩
  rw [hinter, ne_fin3_closureOne_singleton] at hcons
  exact absurd (Set.mem_singleton_iff.mp hcons) (by decide)

theorem e4_not_equiv : ¬ InequalitySystem.Equiv e4Frame e4Sys₁ e4Sys₂ := by
  obtain ⟨M, hc₁, hc₂, h1⟩ := e4_sys1_countermodel
  exact (not_equiv_and_frameEquiv_of_s2_valid M hc₁ hc₂ (fun _ _ _ hx ↦ hx) h1).1

theorem e4_not_frameEquiv : ¬ InequalitySystem.FrameEquiv e4Frame e4Sys₁ e4Sys₂ := by
  obtain ⟨M, hc₁, hc₂, h1⟩ := e4_sys1_countermodel
  exact (not_equiv_and_frameEquiv_of_s2_valid M hc₁ hc₂ (fun _ _ _ hx ↦ hx) h1).2

/-- True one-way containment for `(R5.6a)`: `(U₁ ∩ U₂)'' ⊆ U₁'' ∩ U₂''`. -/
theorem closureOne_inter_subset {Z₁ Z₂ : Type*} (I : Z₁ → Z₂ → Prop) (U₁ U₂ : Set Z₁) :
    closureOne I (U₁ ∩ U₂) ⊆ closureOne I U₁ ∩ closureOne I U₂ :=
  Set.subset_inter (closureOne_mono Set.inter_subset_left) (closureOne_mono Set.inter_subset_right)

end ErratumE4

section ErratumE5

/-! ### E5: Unsoundness of `(R5.9)` (`P₂ ↣ (P₁ ↣ Q) ↦ (P₁ ⊙ P₂) ↣ Q`) -/

/-- Extended sorted frame on `(Fin 2, Fin 2, =)` falsifying `(R5.9)`. -/
@[reducible] def e5Frame : SortedFrame.{0} :=
  { Z₁ := Fin 2, Z₂ := Fin 2, nonempty_one := ⟨0⟩, nonempty_dual := ⟨0⟩, I := (· = ·),
    RDia := fun _ _ ↦ False, RBox := fun _ _ ↦ False, RNeg := fun _ _ ↦ False,
    TImp := fun _ x v ↦ v = 0 ∧ x = 0 }

theorem e5Frame_isExtendedFrame : e5Frame.IsExtendedFrame :=
  isExtendedFrame_of_eq e5Frame rfl (fun _ _ ↦ Iff.rfl)

/-- `(R5.9)` source system `P₁ ↣ (P₀ ↣ P₂) ≤₁ (P₀ ⊙ P₁) ↣ P₂`. -/
def e5Sys₁ : InequalitySystem .one :=
  { stb := [], cvc := [], ant := .impPow (.var .one 1) (.impPow (.var .one 0) (.var .one 2)),
    cons := .impPow (.odot (.var .one 0) (.var .one 1)) (.var .one 2) }

/-- `(R5.9)` target system `(P₀ ⊙ P₁) ↣ P₂ ≤₁ (P₀ ⊙ P₁) ↣ P₂`. -/
def e5Sys₂ : InequalitySystem .one :=
  { stb := [], cvc := [], ant := .impPow (.odot (.var .one 0) (.var .one 1)) (.var .one 2),
    cons := .impPow (.odot (.var .one 0) (.var .one 1)) (.var .one 2) }

theorem e5_paperReductionStep : PaperReductionStep e5Sys₁ e5Sys₂ :=
  PaperReductionStep.r5_paper_ant [] [] _ _ _ (List.Mem.head _)

private lemma e5_r111_iff (w u x : Fin 2) : e5Frame.R111 w u x ↔ (w = 0 ∧ u = 0) := by
  constructor
  · intro h
    have hw : w = 0 := by
      rcases fin2_cases w with rfl | rfl
      · rfl
      · exact absurd (h 1 (fun _ hw' _ ↦ absurd (by exact hw'.1 : (1 : Fin 2) = 0) (by decide))
          rfl) False.elim
    subst hw
    have hu : u = 0 := by by_contra hune; exact h 0 (fun _ hw' _ ↦ hune hw'.2) rfl
    exact ⟨rfl, hu⟩
  · rintro ⟨rfl, rfl⟩ v hv heq; have hv' : (0 : Fin 2) = v := heq; subst hv'
    exact hv x ⟨rfl, rfl⟩ rfl

private lemma e5_sys1_countermodel :
    ∃ M : SortedModel e5Frame, e5Sys₁.SatisfiesConstraints M ∧ e5Sys₂.SatisfiesConstraints M ∧
      ¬ e5Sys₁.mainSequent.ValidInModel M := by
  let M : SortedModel e5Frame :=
    { valOne := fun | 0 => {0} | 1 => {1} | 2 => {1} | _ => ∅, valDual := fun _ ↦ ∅ }
  refine ⟨M, SortedSequent.ofSequent_satisfiesConstraints e5Sys₁.mainSequent M,
    SortedSequent.ofSequent_satisfiesConstraints e5Sys₂.mainSequent M, fun hv ↦ ?_⟩
  rw [SortedSequent.validInModel_iff] at hv
  have hant : (0 : Fin 2) ∈ e5Sys₁.ant.evalSet M := by
    change (0 : Fin 2) ∈ e5Frame.impPow (M.valOne 1) (e5Frame.impPow (M.valOne 0) (M.valOne 2))
    rw [SortedFrame.mem_impPow_iff]; intro _ u hu hR; rw [e5_r111_iff] at hR
    exact absurd ((Set.mem_singleton_iff.mp hu) ▸ hR.2) (by decide)
  have hcons : (0 : Fin 2) ∈ e5Sys₁.cons.evalSet M := hv hant
  change (0 : Fin 2) ∈ e5Frame.impPow (e5Frame.odot (M.valOne 0) (M.valOne 1)) (M.valOne 2)
    at hcons
  rw [SortedFrame.mem_impPow_iff] at hcons
  have hodot : (0 : Fin 2) ∈ e5Frame.odot (M.valOne 0) (M.valOne 1) := by
    rw [SortedFrame.mem_odot_iff]; exact ⟨0, 1, rfl, rfl, (e5_r111_iff 0 0 1).mpr ⟨rfl, rfl⟩⟩
  exact absurd (Set.mem_singleton_iff.mp (hcons 0 0 hodot ((e5_r111_iff 0 0 0).mpr ⟨rfl, rfl⟩)))
    (by decide)

theorem e5_not_equiv : ¬ InequalitySystem.Equiv e5Frame e5Sys₁ e5Sys₂ := by
  obtain ⟨M, hc₁, hc₂, h1⟩ := e5_sys1_countermodel
  exact (not_equiv_and_frameEquiv_of_s2_valid M hc₁ hc₂ (fun _ _ _ hx ↦ hx) h1).1

theorem e5_not_frameEquiv : ¬ InequalitySystem.FrameEquiv e5Frame e5Sys₁ e5Sys₂ := by
  obtain ⟨M, hc₁, hc₂, h1⟩ := e5_sys1_countermodel
  exact (not_equiv_and_frameEquiv_of_s2_valid M hc₁ hc₂ (fun _ _ _ hx ↦ hx) h1).2

theorem e5_repaired_of_assoc {F : SortedFrame.{0}}
    (hassoc : ∀ w x u₁ u₂ : F.Z₁,
      (∃ z : F.Z₁, F.R111 z u₂ x ∧ F.R111 w u₁ z) ↔
      (∃ r : F.Z₁, F.R111 r u₁ u₂ ∧ F.R111 w r x)) (M : SortedModel F) :
    e5Sys₁.ant.evalSet M = e5Sys₁.cons.evalSet M :=
  impPow_impPow_eq_odot_impPow_of_assoc hassoc (M.valOne 0) (M.valOne 1) (M.valOne 2)

end ErratumE5

section ErratumE6

/-! ### E6: Unsoundness of `(R8)` (`(ζ ↣ P) ≤₁ (ξ ↣ P) ↦ ξ ≤₁ ζ`) -/

/-- Extended sorted frame on `(Fin 2, Fin 2, =)` with `TImp = ⊥` falsifying `(R8)`. -/
@[reducible] def e6Frame : SortedFrame.{0} :=
  { Z₁ := Fin 2, Z₂ := Fin 2, nonempty_one := ⟨0⟩, nonempty_dual := ⟨0⟩, I := (· = ·),
    RDia := fun _ _ ↦ False, RBox := fun _ _ ↦ False, RNeg := fun _ _ ↦ False,
    TImp := fun _ _ _ ↦ False }

theorem e6Frame_isExtendedFrame : e6Frame.IsExtendedFrame :=
  isExtendedFrame_of_eq e6Frame rfl (fun _ _ ↦ Iff.rfl)

/-- `(R8)` source system `P₀ ↣ P₂ ≤₁ P₁ ↣ P₂`. -/
def e6Sys₁ : InequalitySystem .one :=
  { stb := [], cvc := [], ant := .impPow (.var .one 0) (.var .one 2),
    cons := .impPow (.var .one 1) (.var .one 2) }

/-- `(R8)` target system `P₁ ≤₁ P₀`. -/
def e6Sys₂ : InequalitySystem .one :=
  { stb := [], cvc := [], ant := .var .one 1, cons := .var .one 0 }

theorem e6_paperReductionStep : PaperReductionStep e6Sys₁ e6Sys₂ :=
  PaperReductionStep.r8 [] [] (.var .one 0) (.var .one 1) 2

private lemma e6_sys_countermodel :
    (∀ M : SortedModel e6Frame, e6Sys₁.SatisfiesConstraints M → e6Sys₁.mainSequent.ValidInModel M) ∧
    ∃ M : SortedModel e6Frame, e6Sys₁.SatisfiesConstraints M ∧ e6Sys₂.SatisfiesConstraints M ∧
      ¬ e6Sys₂.mainSequent.ValidInModel M := by
  have h1 : ∀ M : SortedModel e6Frame,
      e6Sys₁.SatisfiesConstraints M → e6Sys₁.mainSequent.ValidInModel M := fun _ _ x _ z _ _ hR ↦
    False.elim (hR z (fun _ hw _ ↦ False.elim hw) rfl)
  let M : SortedModel e6Frame := { valOne := fun | 1 => Set.univ | _ => ∅, valDual := fun _ ↦ ∅ }
  exact ⟨h1, M, SortedSequent.ofSequent_satisfiesConstraints e6Sys₁.mainSequent M,
    SortedSequent.ofSequent_satisfiesConstraints e6Sys₂.mainSequent M,
    fun hv ↦ hv (by trivial : (0 : Fin 2) ∈ M.valOne 1)⟩

theorem e6_not_equiv : ¬ InequalitySystem.Equiv e6Frame e6Sys₁ e6Sys₂ := by
  obtain ⟨h1, M, hc₁, hc₂, h2⟩ := e6_sys_countermodel
  exact fun h ↦ h2 ((h M hc₁ hc₂).mp (h1 M hc₁))

theorem e6_not_frameEquiv : ¬ InequalitySystem.FrameEquiv e6Frame e6Sys₁ e6Sys₂ := by
  obtain ⟨h1, _, _, hc₂, h2⟩ := e6_sys_countermodel
  exact fun h ↦ h2 (((InequalitySystem.frameEquiv_iff e6Frame e6Sys₁ e6Sys₂).mp h).mp h1 _ hc₂)

theorem e6_repaired_backward (M : SortedModel e6Frame) :
    e6Sys₂.mainSequent.ValidInModel M → e6Sys₁.mainSequent.ValidInModel M :=
  fun h ↦ r8_backward M (.var .one 0) (.var .one 1) 2 h

end ErratumE6

section ErratumE7

/-! ### E7: Unsoundness of `(R9)` (`ζ'' ∩ ⊞ P ≤ ξ ↦ ζ ∩ ⊞ P ≤ ξ`) on Example `(K1)` -/

/-- Extended sorted frame on `(Fin 3, Fin 3, ≠)` falsifying `(R9)` on Example `(K1)`. -/
@[reducible] def e7Frame : SortedFrame.{0} :=
  { Z₁ := Fin 3, Z₂ := Fin 3, nonempty_one := ⟨0⟩, nonempty_dual := ⟨0⟩, I := (· ≠ ·),
    RDia := fun x z ↦ x ≠ 2 ∧ z ≠ 2, RBox := fun y _ ↦ y = 2,
    RNeg := fun _ _ ↦ False, TImp := fun _ _ _ ↦ False }

theorem e7Frame_isExtendedFrame : e7Frame.IsExtendedFrame := by
  obtain ⟨hQ, hS, hM⟩ := ne_fin3_base e7Frame rfl rfl (fun _ _ ↦ Iff.rfl)
  refine ⟨hQ, hS, ⟨fun y ↦ ?_, fun x ↦ ?_,
    fun _ ↦ isGaloisOne_of_all _ fun _ _ h ↦ False.elim h,
    ⟨fun _ _ ↦ isGaloisOne_of_all _ fun _ _ h ↦ False.elim h,
     fun _ _ ↦ isGaloisDual_of_all _ fun _ _ h ↦ False.elim h⟩⟩, hM⟩
  · have hsec : {z : Fin 3 | e7Frame.RDia' y z} = {2} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun hz ↦ by_contra fun hzne ↦ ?_, fun h _ hx ↦ False.elim (hx.2 h)⟩
      rcases fin3_cases y with rfl | rfl | rfl
      exacts [(hz 1 ⟨by decide, hzne⟩) (by decide), (hz 0 ⟨by decide, hzne⟩) (by decide),
        (hz 0 ⟨by decide, hzne⟩) (by decide)]
    rw [hsec]; exact isGaloisOne_iff.mpr (ne_fin3_closureOne_singleton 2)
  · by_cases hx : x = 2
    · subst hx; exact isGaloisDual_of_all _ fun _ y hy heq ↦ by subst hy; exact heq rfl
    · have hsec : {v : Fin 3 | e7Frame.RBox' x v} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ hv ↦ (hv 2 rfl) hx
      rw [hsec]
      refine isGaloisDual_iff.mpr (Set.Subset.antisymm (fun y hy ↦ ?_) (subset_closureDual ∅))
      rcases fin3_cases y with rfl | rfl | rfl
      exacts [False.elim ((mem_closureDual_iff.mp hy) 1 (fun _ h _ ↦ h) (by decide)),
        False.elim ((mem_closureDual_iff.mp hy) 0 (fun _ h _ ↦ h) (by decide)),
        False.elim ((mem_closureDual_iff.mp hy) 0 (fun _ h _ ↦ h) (by decide))]

/-- Example `(K1)` pre-`(R9)` inequality system `(◇| P₀)'' ∩ ⊟ P₁ ≤₁ (◇| (P₀ ∩ P₁))''`. -/
def e7Sys₁ : InequalitySystem .one :=
  { stb := [(.one, 0), (.one, 1)], cvc := [],
    ant := .inter (.closure (.diaVert (.var .one 0))) (.boxMinus (.var .one 1)),
    cons := .closure (.diaVert (.inter (.var .one 0) (.var .one 1))) }

/-- Example `(K1)` post-`(R9)` inequality system `(◇| P₀) ∩ ⊟ P₁ ≤₁ (◇| (P₀ ∩ P₁))''`. -/
def e7Sys₂ : InequalitySystem .one :=
  { stb := [(.one, 0), (.one, 1)], cvc := [],
    ant := .inter (.diaVert (.var .one 0)) (.boxMinus (.var .one 1)),
    cons := .closure (.diaVert (.inter (.var .one 0) (.var .one 1))) }

theorem e7_paperReductionStep : PaperReductionStep e7Sys₁ e7Sys₂ :=
  PaperReductionStep.r9_one [(.one, 0), (.one, 1)] [] (.diaVert (.var .one 0))
    (.closure (.diaVert (.inter (.var .one 0) (.var .one 1)))) 1 rfl rfl

private lemma e7_rbox_double_iff (x z : Fin 3) : e7Frame.RBox'' x z ↔ x ≠ 2 := by
  constructor
  · intro h hx; subst hx; rcases fin3_cases z with rfl | rfl | rfl
    exacts [h 1 (fun _ hy heq ↦ by subst hy; exact heq rfl) (by decide),
      h 0 (fun _ hy heq ↦ by subst hy; exact heq rfl) (by decide),
      h 0 (fun _ hy heq ↦ by subst hy; exact heq rfl) (by decide)]
  · intro hx _ hv; exact False.elim (hv 2 rfl hx)

theorem e7_sys2_valid :
    ∀ M : SortedModel e7Frame,
      e7Sys₂.SatisfiesConstraints M → e7Sys₂.mainSequent.ValidInModel M := by
  intro M _ x hx
  change x ∈ e7Frame.diaVert (M.valOne 0) ∩ e7Frame.boxMinus (M.valOne 1) at hx
  obtain ⟨⟨z, hRD, hz0⟩, hbox⟩ := hx; rw [SortedFrame.mem_boxMinus_iff] at hbox
  change x ∈ closureOne e7Frame.I (e7Frame.diaVert (M.valOne 0 ∩ M.valOne 1))
  exact subset_closureOne _ ⟨z, hRD, hz0, hbox z ((e7_rbox_double_iff x z).mpr hRD.1)⟩

private def e7Model : SortedModel e7Frame :=
  { valOne := fun | 0 => {0} | 1 => {2} | _ => ∅, valDual := fun _ ↦ ∅ }

private lemma e7Model_satisfies :
    e7Sys₁.SatisfiesConstraints e7Model ∧ e7Sys₂.SatisfiesConstraints e7Model := by
  have hc : ∀ p ∈ ([(.one, 0), (.one, 1)] : List (FrameSort × ℕ)),
      closureAt e7Frame.I p.1 (e7Model.valAt p.1 p.2) ⊆ e7Model.valAt p.1 p.2 := by
    intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
    · exact (ne_fin3_closureOne_singleton 0).subset
    · rcases List.mem_cons.mp hp' with rfl | hp''
      · exact (ne_fin3_closureOne_singleton 2).subset
      · cases hp''
  exact ⟨(InequalitySystem.satisfiesConstraints_iff _ _).mpr ⟨hc, fun _ h ↦ by cases h⟩,
    (InequalitySystem.satisfiesConstraints_iff _ _).mpr ⟨hc, fun _ h ↦ by cases h⟩⟩

private lemma e7Model_sys1_invalid : ¬ e7Sys₁.mainSequent.ValidInModel e7Model := by
  intro hv; rw [SortedSequent.validInModel_iff] at hv
  have hant : (2 : Fin 3) ∈ e7Sys₁.ant.evalSet e7Model := by
    change (2 : Fin 3) ∈
      closureOne e7Frame.I (e7Frame.diaVert (e7Model.valOne 0)) ∩
        e7Frame.boxMinus (e7Model.valOne 1)
    have hcl : closureOne e7Frame.I (e7Frame.diaVert (e7Model.valOne 0)) = Set.univ :=
      ne_fin3_closureOne_of_two (by decide : (0 : Fin 3) ≠ 1)
        ⟨0, ⟨by decide, by decide⟩, rfl⟩ ⟨0, ⟨by decide, by decide⟩, rfl⟩
    have hbox : (2 : Fin 3) ∈ e7Frame.boxMinus (e7Model.valOne 1) := by
      rw [SortedFrame.mem_boxMinus_iff]
      intro z hz; exact absurd rfl ((e7_rbox_double_iff 2 z).mp hz)
    rw [hcl]; exact ⟨trivial, hbox⟩
  have hcons : (2 : Fin 3) ∈ e7Sys₁.cons.evalSet e7Model := hv hant
  change (2 : Fin 3) ∈ closureOne e7Frame.I (e7Frame.diaVert (e7Model.valOne 0 ∩ e7Model.valOne 1))
    at hcons
  have hinter : e7Model.valOne 0 ∩ e7Model.valOne 1 = (∅ : Set (Fin 3)) := by
    ext x; change x ∈ ({0} : Set (Fin 3)) ∩ {2} ↔ x ∈ (∅ : Set (Fin 3))
    exact ⟨fun hx ↦ absurd (hx.1.symm.trans hx.2) (by decide), False.elim⟩
  rw [hinter, SortedFrame.diaVert_empty, mem_closureOne_iff] at hcons
  exact hcons 1 (fun _ h _ ↦ h) (by decide)

theorem e7_sys1_invalid :
    ¬ (∀ M : SortedModel e7Frame,
      e7Sys₁.SatisfiesConstraints M → e7Sys₁.mainSequent.ValidInModel M) :=
  fun h ↦ e7Model_sys1_invalid (h e7Model e7Model_satisfies.1)

theorem e7_not_equiv : ¬ InequalitySystem.Equiv e7Frame e7Sys₁ e7Sys₂ :=
  (not_equiv_and_frameEquiv_of_s2_valid e7Model e7Model_satisfies.1 e7Model_satisfies.2
    e7_sys2_valid e7Model_sys1_invalid).1

theorem e7_not_frameEquiv : ¬ InequalitySystem.FrameEquiv e7Frame e7Sys₁ e7Sys₂ :=
  (not_equiv_and_frameEquiv_of_s2_valid e7Model e7Model_satisfies.1 e7Model_satisfies.2
    e7_sys2_valid e7Model_sys1_invalid).2

theorem e7_repaired_forward (M : SortedModel e7Frame) :
    e7Sys₁.mainSequent.ValidInModel M → e7Sys₂.mainSequent.ValidInModel M :=
  fun h ↦ r9_forward M (.diaVert (.var .one 0)) (.boxMinus (.var .one 1))
    (.closure (.diaVert (.inter (.var .one 0) (.var .one 1)))) h

theorem e7_repaired_equiv_of_isGalois (M : SortedModel e7Frame)
    (hζ : IsGaloisOne e7Frame.I (e7Frame.diaVert (M.valOne 0))) :
    e7Sys₁.mainSequent.ValidInModel M ↔ e7Sys₂.mainSequent.ValidInModel M :=
  r9_equiv_of_isGalois M (.diaVert (.var .one 0)) (.boxMinus (.var .one 1))
    (.closure (.diaVert (.inter (.var .one 0) (.var .one 1)))) hζ

end ErratumE7

end Papers.arxiv_2503_12523
