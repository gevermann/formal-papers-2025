module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Adams, Jean-Philippe Bernardy,
   Lorenzo Perticone, Jeremy Pope, "A Graded Modal Type Theory for Pulse Schedules",
   arXiv:2510.03130, https://arxiv.org/abs/2510.03130. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03130.CommutingSubst
public import Papers.arxiv_2510_03130.CommutingSubstPair
public import Papers.arxiv_2510_03130.CommutingSubstBox
public import Papers.arxiv_2510_03130.Model

/-!
# The Syntactic Symmetric Monoidal Category for PSTT (`main.tex:491-511`)

This module constructs the syntactic symmetric monoidal category `Syntax` of Pulse Schedule Type
Theory (`main.tex:493-511`):

- General substitution invariance of judgemental equality `DefEq.subst_mid` / `DefEq.subst` (derived
  directly from `DefEq.mkLetBox_cong` and `DefEq.beta_box`) and locally nameless α-renaming lemmas.
- `SyntaxPreHom`, `syntaxSetoid`, `SyntaxHom`, and the explicit equivalence
  `syntaxHomEquivPairQuot` with the α-conversion and `DefEq` quotient of typed pairs
  `(x :^0 A ⊢ t : B)` (`main.tex:496-499`).
- `syntaxCat`, `syntaxMon`, and `syntaxSym` implementing the symmetric monoidal category structure
  on `Ty chip` (`main.tex:500-511`).

## Main definitions

- `SyntaxHom`: morphisms `A ⟶ B` in the syntactic category.
- `SyntaxPairPreHom`, `SyntaxPairHom`, `syntaxHomEquivPairQuot`: explicit pair-quotient model of
  morphisms (`main.tex:496-499`) and its canonical bijection with `SyntaxHom`.
- `syntaxCat`, `syntaxMon`, `syntaxSym`: category, monoidal category, and symmetric monoidal
  category structures on `Ty chip`.

## Main results

- `DefEq.subst_mid`, `DefEq.subst`: substitution of a well-typed term into a judgemental equality.
- `SyntaxHom.mkPair_alpha`, `SyntaxHom.mkPair_defEq`: α-equivalence and `DefEq` invariance on
  pair representatives.
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory MonoidalCategory

universe u

variable {chip : QuantumChip.{u}}

/-! ### Locally nameless α-renaming and substitution into `DefEq` -/

lemma Term.subst_subst_fvar_fresh {x x' : Var} {t s : Term chip} (hx' : x' ∉ Term.fvSet t) :
    Term.subst (Term.subst t x (.fvar x')) x' s = Term.subst t x s := by
  induction t with
  | bvar _ | unit => rfl
  | fvar z =>
    by_cases hzx : z = x
    · subst hzx; simp
    · have hzx' : z ≠ x' := Ne.symm (by simpa using hx')
      simp [hzx, hzx']
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
    simp [Finset.mem_union, not_or] at hx'
    simp [ih₁ hx'.1, ih₂ hx'.2]
  | gate _ _ ih =>
    simp only [fvSet_gate, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hx'
    simp only [Term.subst_gate]; congr 1; funext i; exact ih i (hx' i)
  | box _ _ ih => simp [ih hx']

lemma Term.closeRec_subst_fvar {k : ℕ} {x y : Var} {t : Term chip} (hy : y ∉ Term.fvSet t) :
    Term.closeRec k y (Term.subst t x (.fvar y)) = Term.closeRec k x t := by
  induction t generalizing k with
  | bvar _ | unit => rfl
  | fvar z =>
    by_cases hzx : z = x
    · subst hzx; simp
    · have hzy : z ≠ y := Ne.symm (by simpa using hy)
      simp [hzx, hzy]
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
    simp [Finset.mem_union, not_or] at hy
    simp [ih₁ hy.1, ih₂ hy.2]
  | gate _ _ ih =>
    simp only [fvSet_gate, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hy
    simp only [Term.closeRec_gate, Term.subst_gate]; congr 1; funext i; exact ih i (hy i)
  | box _ _ ih => simp [ih hy]

lemma Term.mkLetBox_alpha {d : ℤ} {x x' : Var} {s t : Term chip} (hx' : x' ∉ Term.fvSet t) :
    Term.mkLetBox d x' s (Term.subst t x (.fvar x')) = Term.mkLetBox d x s t := by
  simp only [Term.mkLetBox_eq, Term.closeRec_subst_fvar hx']

lemma Term.mkLetPair_alpha_left {x x' y : Var} {s t : Term chip} (hx' : x' ∉ Term.fvSet t) :
    Term.mkLetPair x' y s (Term.subst t x (.fvar x')) = Term.mkLetPair x y s t := by
  simp only [Term.mkLetPair_eq, Term.closeRec_subst_fvar hx']

lemma Term.mkLetPair_alpha_right {x y y' : Var} (hxy' : x ≠ y') (hxy : x ≠ y) {s t : Term chip}
    (hy' : y' ∉ Term.fvSet t) :
    Term.mkLetPair x y' s (Term.subst t y (.fvar y')) = Term.mkLetPair x y s t := by
  simp only [Term.mkLetPair_eq]
  have hy'_c : y' ∉ Term.fvSet (Term.closeRec 0 x t) :=
    fun h ↦ hy' (Term.fvSet_closeRec_subset 0 x t h)
  have hcomm : Term.closeRec 0 x (Term.subst t y (.fvar y')) =
      Term.subst (Term.closeRec 0 x t) y (.fvar y') := by
    rw [Term.subst_closeRec (Ne.symm hxy) (by simp [hxy'])]
  rw [hcomm, Term.closeRec_subst_fvar hy'_c]

lemma Term.mkLetPair_eta_eq {x y : Var} (hxy : x ≠ y) (t : Term chip) :
    Term.mkLetPair x y t (.pair (.fvar x) (.fvar y)) = .letPair t (.pair (.bvar 0) (.bvar 1)) := by
  simp [Term.mkLetPair_eq, Ne.symm hxy]

lemma Term.mkLetBox_eta_eq (d : ℤ) (x : Var) (t : Term chip) :
    Term.mkLetBox d x t (.box d (.fvar x)) = .letBox d t (.box d (.bvar 0)) := by
  simp [Term.mkLetBox_eq]

lemma HasType.rename_single {x y : Var} {d : ℤ} {A B : Ty chip} {t : Term chip}
    (ht : HasType chip [(x, d, A)] t B) :
    HasType chip [(y, d, A)] (Term.subst t x (.fvar y)) B := by
  by_cases hxy : y = x
  · subst hxy; simpa [Term.subst_self] using ht
  · have hy : y ∉ Term.fvSet t := by
      rw [ht.fvSet_eq_ctxVarSet]; simp [hxy]
    have hren := ht.rename (Equiv.swap x y)
    rw [Term.rename_swap_eq_subst hy] at hren
    simpa using hren

lemma DefEq.rename_single {x y : Var} {d : ℤ} {A B : Ty chip} {s t : Term chip}
    (h : DefEq chip [(x, d, A)] s t B) :
    DefEq chip [(y, d, A)] (Term.subst s x (.fvar y)) (Term.subst t x (.fvar y)) B := by
  by_cases hxy : y = x
  · subst hxy; simpa [Term.subst_self] using h
  · have hys : y ∉ Term.fvSet s := by
      rw [h.hasType_left.fvSet_eq_ctxVarSet]; simp [hxy]
    have hyt : y ∉ Term.fvSet t := by
      rw [h.hasType_right.fvSet_eq_ctxVarSet]; simp [hxy]
    have hren := h.rename (Equiv.swap x y)
    rw [Term.rename_swap_eq_subst hys, Term.rename_swap_eq_subst hyt] at hren
    simpa using hren

lemma HasType.subst_single {A B C : Ty chip} {s t : Term chip}
    (hs : HasType chip [(0, 0, A)] s B) (ht : HasType chip [(0, 0, B)] t C) :
    HasType chip [(0, 0, A)] (Term.subst t 0 s) C := by
  simpa using HasType.subst hs ht (by simp [ctxValid_cons_iff])

lemma DefEq.functionality_single {A B C : Ty chip} {s₁ s₂ t : Term chip}
    (hs : DefEq chip [(0, 0, A)] s₁ s₂ B) (ht : HasType chip [(0, 0, B)] t C) :
    DefEq chip [(0, 0, A)] (Term.subst t 0 s₁) (Term.subst t 0 s₂) C := by
  simpa using DefEq.functionality hs ht (by simp [ctxValid_cons_iff])

/-- Substitution of a well-typed term into a judgemental equality (middle-context form), derived
directly from `DefEq.mkLetBox_cong` and `DefEq.beta_box`. -/
theorem DefEq.subst_mid {Γ Δ₁ Δ₂ : Ctx chip} {x : Var} {d : ℤ} {A B : Ty chip}
    {s t₁ t₂ : Term chip}
    (hs : HasType chip Γ s A) (ht : DefEq chip (Δ₁ ++ (x, d, A) :: Δ₂) t₁ t₂ B)
    (hv : CtxValid (Δ₁ ++ shiftCtx d Γ ++ Δ₂)) :
    DefEq chip (Δ₁ ++ shiftCtx d Γ ++ Δ₂) (Term.subst t₁ x s) (Term.subst t₂ x s) B := by
  have ht_front : DefEq chip ((x, d, A) :: (Δ₁ ++ Δ₂)) t₁ t₂ B := ht.perm List.perm_middle
  have hxΔ : x ∉ ctxVars (Δ₁ ++ Δ₂) := (ctxValid_cons_iff.mp ht_front.hasType_left.ctxValid).1
  let S : Finset Var := ctxVarSet Γ ∪ ctxVarSet (Δ₁ ++ Δ₂) ∪ {x}
  let x' : Var := freshVar S
  have hx' : x' ∉ S := freshVar_notMem S
  have hx'Δ : x' ∉ ctxVars (Δ₁ ++ Δ₂) := fun h ↦
    hx' (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr h)))
  have hx'x : x' ≠ x := fun h ↦ hx' (by simp [S, h])
  let σ : Equiv.Perm Var := Equiv.swap x x'
  have hσΔ : renameCtx σ (Δ₁ ++ Δ₂) = Δ₁ ++ Δ₂ :=
    renameCtx_eq_self fun w hw ↦
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ hxΔ (h ▸ hw)) (fun h ↦ hx'Δ (h ▸ hw))
  have hx'_t₁ : x' ∉ Term.fvSet t₁ := by
    rw [ht_front.hasType_left.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
    simp only [ctxVars_cons, List.mem_cons, not_or]
    exact ⟨hx'x, hx'Δ⟩
  have hx'_t₂ : x' ∉ Term.fvSet t₂ := by
    rw [ht_front.hasType_right.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
    simp only [ctxVars_cons, List.mem_cons, not_or]
    exact ⟨hx'x, hx'Δ⟩
  have ht' : DefEq chip ((x', d, A) :: (Δ₁ ++ Δ₂))
      (Term.subst t₁ x (.fvar x')) (Term.subst t₂ x (.fvar x')) B := by
    have hren := ht_front.rename σ
    rw [renameCtx_cons, Equiv.swap_apply_left, hσΔ,
      Term.rename_swap_eq_subst hx'_t₁, Term.rename_swap_eq_subst hx'_t₂] at hren
    exact hren
  have hperm : (shiftCtx d Γ ++ (Δ₁ ++ Δ₂)).Perm (Δ₁ ++ shiftCtx d Γ ++ Δ₂) := by
    simpa [List.append_assoc] using
      (List.perm_append_comm (l₁ := shiftCtx d Γ) (l₂ := Δ₁)).append_right Δ₂
  have hv_front : CtxValid (shiftCtx d Γ ++ (Δ₁ ++ Δ₂)) := ctxValid_of_perm hperm.symm hv
  have hbox : HasType chip Γ (.box 0 s) (.box 0 A) := by
    simpa [shiftCtx_zero] using HasType.box 0 hs
  have hcong : DefEq chip (shiftCtx d Γ ++ (Δ₁ ++ Δ₂))
      (Term.mkLetBox 0 x' (.box 0 s) (Term.subst t₁ x (.fvar x')))
      (Term.mkLetBox 0 x' (.box 0 s) (Term.subst t₂ x (.fvar x'))) B := by
    simpa [sub_zero] using DefEq.mkLetBox_cong 0 d (DefEq.refl hbox) ht' (by simpa using hv_front)
  have hb₁ : DefEq chip (shiftCtx d Γ ++ (Δ₁ ++ Δ₂))
      (Term.mkLetBox 0 x' (.box 0 s) (Term.subst t₁ x (.fvar x')))
      (Term.subst (Term.subst t₁ x (.fvar x')) x' s) B :=
    DefEq.beta_box 0 d x' hs ht'.hasType_left hv_front
  have hb₂ : DefEq chip (shiftCtx d Γ ++ (Δ₁ ++ Δ₂))
      (Term.mkLetBox 0 x' (.box 0 s) (Term.subst t₂ x (.fvar x')))
      (Term.subst (Term.subst t₂ x (.fvar x')) x' s) B :=
    DefEq.beta_box 0 d x' hs ht'.hasType_right hv_front
  rw [Term.subst_subst_fvar_fresh hx'_t₁] at hb₁
  rw [Term.subst_subst_fvar_fresh hx'_t₂] at hb₂
  exact (hb₁.symm.trans (hcong.trans hb₂)).perm hperm

/-- Substitution of a well-typed term into a judgemental equality (front-context form). -/
theorem DefEq.subst {Γ Δ : Ctx chip} {x : Var} {d : ℤ} {A B : Ty chip} {s t₁ t₂ : Term chip}
    (hs : HasType chip Γ s A) (ht : DefEq chip ((x, d, A) :: Δ) t₁ t₂ B)
    (hv : CtxValid (shiftCtx d Γ ++ Δ)) :
    DefEq chip (shiftCtx d Γ ++ Δ) (Term.subst t₁ x s) (Term.subst t₂ x s) B :=
  DefEq.subst_mid (Δ₁ := []) hs ht hv

lemma DefEq.subst_single {A B C : Ty chip} {s t₁ t₂ : Term chip}
    (hs : HasType chip [(0, 0, A)] s B) (ht : DefEq chip [(0, 0, B)] t₁ t₂ C) :
    DefEq chip [(0, 0, A)] (Term.subst t₁ 0 s) (Term.subst t₂ 0 s) C := by
  simpa using DefEq.subst hs ht (by simp [ctxValid_cons_iff])

lemma DefEq.eta_pair_mk {Γ : Ctx chip} {t : Term chip} {A B : Ty chip} {x y : Var}
    (hxy : x ≠ y) (ht : HasType chip Γ t (.tensor A B)) :
    DefEq chip Γ (Term.mkLetPair x y t (.pair (.fvar x) (.fvar y))) t (.tensor A B) := by
  rw [Term.mkLetPair_eta_eq hxy]
  exact DefEq.eta_pair ht

lemma DefEq.eta_box_mk {Γ : Ctx chip} {t : Term chip} {A : Ty chip} (d : ℤ) (x : Var)
    (ht : HasType chip Γ t (.box d A)) :
    DefEq chip Γ (Term.mkLetBox d x t (.box d (.fvar x))) t (.box d A) := by
  rw [Term.mkLetBox_eta_eq]
  exact DefEq.eta_box d ht

lemma DefEq.subst_letUnit_single {Γ Δ : Ctx chip} {s t u : Term chip} {A B : Ty chip}
    {y : Var} (d : ℤ) (hs : HasType chip Γ s .unit) (ht : HasType chip Δ t A)
    (hu : HasType chip [(y, 0, A)] u B) (hv : CtxValid (shiftCtx d Γ ++ Δ)) :
    DefEq chip (shiftCtx d Γ ++ Δ)
      (Term.subst u y (.letUnit s t)) (.letUnit s (Term.subst u y t)) B := by
  simpa [shiftCtx_zero] using DefEq.subst_letUnit d 0 hs ht hu (by simpa [shiftCtx_zero] using hv)

lemma DefEq.subst_letPair_single {Γ Δ : Ctx chip} {s t u : Term chip} {A B C D : Ty chip}
    {x y z : Var} (d : ℤ) (hxy : x ≠ y)
    (hs : HasType chip Γ s (.tensor A B))
    (ht : HasType chip ((x, d, A) :: (y, d, B) :: Δ) t C)
    (hu : HasType chip [(z, 0, C)] u D)
    (hv : CtxValid (shiftCtx d Γ ++ Δ)) :
    DefEq chip (shiftCtx d Γ ++ Δ)
      (Term.subst u z (Term.mkLetPair x y s t))
      (Term.mkLetPair x y s (Term.subst u z t)) D := by
  simpa [shiftCtx_zero] using
    DefEq.subst_letPair d 0 hxy hs ht hu (by simp) (by simp)
      (by simpa [shiftCtx_zero] using hv)

lemma DefEq.subst_letBox_single {Γ Δ : Ctx chip} {s t u : Term chip} {A B C : Ty chip}
    {x y : Var} (d e : ℤ)
    (hs : HasType chip Γ s (.box d A))
    (ht : HasType chip ((x, e, A) :: Δ) t B)
    (hu : HasType chip [(y, 0, B)] u C)
    (hv : CtxValid (shiftCtx (e - d) Γ ++ Δ)) :
    DefEq chip (shiftCtx (e - d) Γ ++ Δ)
      (Term.subst u y (Term.mkLetBox d x s t))
      (Term.mkLetBox d x s (Term.subst u y t)) C := by
  simpa [shiftCtx_zero] using
    DefEq.subst_letBox d e 0 hs ht hu (by simp) (by simpa [shiftCtx_zero] using hv)

/-! ### Morphisms of the syntactic category (`main.tex:493-499`) -/

/-- Pre-morphisms `A ⟶ B` normalized to the canonical input variable `0 :^0 A`. -/
@[expose] def SyntaxPreHom (chip : QuantumChip.{u}) (A B : Ty chip) : Type u :=
  { t : Term chip // HasType chip [(0, 0, A)] t B }

/-- Setoid identifying pre-morphisms up to judgemental equality `0 :^0 A ⊢ s = t : B`. -/
@[expose] def syntaxSetoid (chip : QuantumChip.{u}) (A B : Ty chip) :
    Setoid (SyntaxPreHom chip A B) where
  r s t := DefEq chip [(0, 0, A)] s.1 t.1 B
  iseqv :=
    { refl := fun s ↦ DefEq.refl s.2
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

/-- Morphisms `A ⟶ B` in the syntactic category (`main.tex:496-499`). -/
@[expose] def SyntaxHom (chip : QuantumChip.{u}) (A B : Ty chip) : Type u :=
  Quotient (syntaxSetoid chip A B)

namespace SyntaxHom

/-- Construct a syntactic morphism from a canonical term `0 :^0 A ⊢ t : B`. -/
@[expose] def mk {A B : Ty chip} (t : Term chip) (ht : HasType chip [(0, 0, A)] t B) :
    SyntaxHom chip A B :=
  Quotient.mk (syntaxSetoid chip A B) ⟨t, ht⟩

/-- Construct a syntactic morphism from an arbitrary typed pair `(x :^0 A ⊢ t : B)`
(`main.tex:496`). -/
@[expose] def mkPair {A B : Ty chip} (x : Var) (t : Term chip)
    (ht : HasType chip [(x, 0, A)] t B) : SyntaxHom chip A B :=
  mk (Term.subst t x (.fvar 0)) ht.rename_single

lemma sound {A B : Ty chip} {s t : Term chip}
    {hs : HasType chip [(0, 0, A)] s B} {ht : HasType chip [(0, 0, A)] t B}
    (h : DefEq chip [(0, 0, A)] s t B) : mk s hs = mk t ht :=
  Quotient.sound h

lemma exact {A B : Ty chip} {s t : Term chip}
    {hs : HasType chip [(0, 0, A)] s B} {ht : HasType chip [(0, 0, A)] t B}
    (h : mk s hs = mk t ht) : DefEq chip [(0, 0, A)] s t B :=
  Quotient.exact h

lemma mk_eq_iff {A B : Ty chip} {s t : Term chip}
    {hs : HasType chip [(0, 0, A)] s B} {ht : HasType chip [(0, 0, A)] t B} :
    mk s hs = mk t ht ↔ DefEq chip [(0, 0, A)] s t B :=
  ⟨exact, sound⟩

lemma mkPair_zero {A B : Ty chip} (t : Term chip) (ht : HasType chip [(0, 0, A)] t B) :
    mkPair 0 t ht = mk t ht := by
  simp only [mkPair]
  exact sound (by simpa [Term.subst_self] using DefEq.refl ht)

/-- α-conversion invariance on pair representatives (`main.tex:497`). -/
theorem mkPair_alpha {A B : Ty chip} {x y : Var} {t : Term chip}
    (ht : HasType chip [(x, 0, A)] t B) :
    mkPair x t ht = mkPair y (Term.subst t x (.fvar y)) ht.rename_single := by
  apply sound
  by_cases hxy : y = x
  · subst hxy
    simpa [Term.subst_self] using DefEq.refl ht.rename_single
  · have hy : y ∉ Term.fvSet t := by
      rw [ht.fvSet_eq_ctxVarSet]; simp [hxy]
    rw [Term.subst_subst_fvar_fresh hy]
    exact DefEq.refl ht.rename_single

/-- Definitional equality invariance on pair representatives (`main.tex:498-499`). -/
theorem mkPair_defEq {A B : Ty chip} {x : Var} {s t : Term chip}
    (h : DefEq chip [(x, 0, A)] s t B) :
    mkPair x s h.hasType_left = mkPair x t h.hasType_right :=
  sound h.rename_single

/-- Identity morphism `(0 :^0 A ⊢ 0 : A)` (`main.tex:500`). -/
@[expose] def id (A : Ty chip) : SyntaxHom chip A A :=
  mk (.fvar 0) (HasType.var 0 A)

/-- Composition of syntactic morphisms by substitution (`main.tex:501-502`). -/
@[expose] def comp {A B C : Ty chip} (f : SyntaxHom chip A B) (g : SyntaxHom chip B C) :
    SyntaxHom chip A C :=
  Quotient.liftOn₂ f g
    (fun s t ↦ mk (Term.subst t.1 0 s.1) (HasType.subst_single s.2 t.2))
    fun _s₁ t₁ s₂ _t₂ hs ht ↦ sound <|
      (DefEq.functionality_single hs t₁.2).trans (DefEq.subst_single s₂.2 ht)

lemma comp_mk {A B C : Ty chip} {s t : Term chip}
    (hs : HasType chip [(0, 0, A)] s B) (ht : HasType chip [(0, 0, B)] t C) :
    comp (mk s hs) (mk t ht) = mk (Term.subst t 0 s) (HasType.subst_single hs ht) :=
  rfl

lemma id_comp {A B : Ty chip} (f : SyntaxHom chip A B) : comp (id A) f = f := by
  refine Quotient.inductionOn f fun ⟨t, ht⟩ ↦ ?_
  apply sound
  simpa [Term.subst_self] using DefEq.refl ht

lemma comp_id {A B : Ty chip} (f : SyntaxHom chip A B) : comp f (id B) = f := by
  refine Quotient.inductionOn f fun ⟨s, hs⟩ ↦ ?_
  exact sound (DefEq.refl hs)

lemma comp_assoc {A B C D : Ty chip}
    (f : SyntaxHom chip A B) (g : SyntaxHom chip B C) (h : SyntaxHom chip C D) :
    comp (comp f g) h = comp f (comp g h) := by
  refine Quotient.inductionOn₃ f g h fun ⟨r, hr⟩ ⟨s, hs⟩ ⟨t, ht⟩ ↦ ?_
  apply sound
  change DefEq chip [(0, 0, A)]
    (Term.subst t 0 (Term.subst s 0 r)) (Term.subst (Term.subst t 0 s) 0 r) D
  rw [Term.subst_subst_self]
  exact DefEq.refl (HasType.subst_single (HasType.subst_single hr hs) ht)

end SyntaxHom

/-- Unquotiented typed pair `(x :^0 A ⊢ t : B)` directly matching `main.tex:496`. -/
@[ext] structure SyntaxPairPreHom (chip : QuantumChip.{u}) (A B : Ty chip) : Type u where
  /-- Input variable name `x`. -/
  var : Var
  /-- Body term `t`. -/
  term : Term chip
  /-- Typing witness `x :^0 A ⊢ t : B`. -/
  hasType : HasType chip [(var, 0, A)] term B

/-- Equivalence relation on typed pairs `(x, t)` generated by α-conversion and `DefEq`
(`main.tex:497-499`). -/
@[expose] def syntaxPairSetoid (chip : QuantumChip.{u}) (A B : Ty chip) :
    Setoid (SyntaxPairPreHom chip A B) where
  r p q :=
    DefEq chip [(0, 0, A)] (Term.subst p.term p.var (.fvar 0))
      (Term.subst q.term q.var (.fvar 0)) B
  iseqv :=
    { refl := fun p ↦ DefEq.refl p.hasType.rename_single
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

/-- Quotient of typed pairs `(x :^0 A ⊢ t : B)` by α-conversion and judgemental equality
(`main.tex:496-499`). -/
@[expose] def SyntaxPairHom (chip : QuantumChip.{u}) (A B : Ty chip) : Type u :=
  Quotient (syntaxPairSetoid chip A B)

/-- Canonical bijection between canonical-variable `SyntaxHom` and arbitrary-variable
`SyntaxPairHom` (`main.tex:496-499`). -/
def syntaxHomEquivPairQuot (chip : QuantumChip.{u}) (A B : Ty chip) :
    SyntaxHom chip A B ≃ SyntaxPairHom chip A B where
  toFun := Quotient.lift
    (fun s ↦ Quotient.mk (syntaxPairSetoid chip A B) ⟨0, s.1, s.2⟩)
    fun _ _ (h : DefEq chip [(0, 0, A)] _ _ B) ↦ Quotient.sound (by
      change DefEq chip [(0, 0, A)] _ _ B
      simpa [Term.subst_self] using h)
  invFun := Quotient.lift
    (fun p ↦ SyntaxHom.mkPair p.var p.term p.hasType)
    fun _ _ h ↦ SyntaxHom.sound h
  left_inv f := Quotient.inductionOn f fun ⟨s, hs⟩ ↦
    SyntaxHom.sound (by simpa [Term.subst_self] using DefEq.refl hs)
  right_inv f := Quotient.inductionOn f fun ⟨x, t, ht⟩ ↦
    Quotient.sound (by
      change DefEq chip [(0, 0, A)] (Term.subst (Term.subst t x (.fvar 0)) 0 (.fvar 0))
        (Term.subst t x (.fvar 0)) B
      simpa [Term.subst_self] using DefEq.refl (ht.rename_single (y := 0)))

/-! ### Category structure on `Ty chip` (`main.tex:495-502`) -/

/-- Category structure on types of `chip` with morphisms `SyntaxHom` (`main.tex:495-502`). -/
@[instance_reducible, expose] def syntaxCat (chip : QuantumChip.{u}) : Category.{u} (Ty chip) where
  Hom := SyntaxHom chip
  id := SyntaxHom.id
  comp := SyntaxHom.comp
  id_comp := SyntaxHom.id_comp
  comp_id := SyntaxHom.comp_id
  assoc := SyntaxHom.comp_assoc

attribute [local instance] syntaxCat

/-! ### Reusable syntactic coherence and small-list permutation helpers -/

lemma hasType_mkLetPair0 {Γ Δ : Ctx chip} {s t : Term chip} {A B C : Ty chip}
    {x y : Var} (hxy : x ≠ y)
    (hs : HasType chip Γ s (.tensor A B))
    (ht : HasType chip ((x, 0, A) :: (y, 0, B) :: Δ) t C)
    (hv : CtxValid (Γ ++ Δ)) :
    HasType chip (Γ ++ Δ) (Term.mkLetPair x y s t) C := by
  simpa [shiftCtx_zero] using HasType.mkLetPair 0 hxy hs ht (by simpa [shiftCtx_zero] using hv)

lemma defEq_mkLetPair0_cong {Γ Δ : Ctx chip} {s₁ s₂ t₁ t₂ : Term chip} {A B C : Ty chip}
    {x y : Var} (hxy : x ≠ y)
    (hs : DefEq chip Γ s₁ s₂ (.tensor A B))
    (ht : DefEq chip ((x, 0, A) :: (y, 0, B) :: Δ) t₁ t₂ C)
    (hv : CtxValid (Γ ++ Δ)) :
    DefEq chip (Γ ++ Δ) (Term.mkLetPair x y s₁ t₁) (Term.mkLetPair x y s₂ t₂) C := by
  simpa [shiftCtx_zero] using
    DefEq.mkLetPair_cong 0 hxy hs ht (by simpa [shiftCtx_zero] using hv)

lemma defEq_beta_pair0 {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B C : Ty chip}
    (x y : Var) (hxy : x ≠ y) (hyΓ : y ∉ ctxVars Γ)
    (hs : HasType chip Γ s A) (ht : HasType chip Δ t B)
    (hu : HasType chip ((x, 0, A) :: (y, 0, B) :: Θ) u C)
    (hv : CtxValid (Γ ++ Δ ++ Θ)) :
    DefEq chip (Γ ++ Δ ++ Θ)
      (Term.mkLetPair x y (.pair s t) u) (Term.subst (Term.subst u x s) y t) C := by
  simpa [shiftCtx_zero] using
    DefEq.beta_pair 0 x y hxy hyΓ hs ht hu (by simpa [shiftCtx_zero] using hv)

lemma defEq_letUnit0_cong {Γ Δ : Ctx chip} {s₁ s₂ t₁ t₂ : Term chip} {A : Ty chip}
    (hs : DefEq chip Γ s₁ s₂ .unit) (ht : DefEq chip Δ t₁ t₂ A) (hv : CtxValid (Γ ++ Δ)) :
    DefEq chip (Γ ++ Δ) (.letUnit s₁ t₁) (.letUnit s₂ t₂) A := by
  simpa [shiftCtx_zero] using DefEq.letUnit_cong 0 hs ht (by simpa [shiftCtx_zero] using hv)

lemma hasType_letUnit0 {Γ Δ : Ctx chip} {s t : Term chip} {A : Ty chip}
    (hs : HasType chip Γ s .unit) (ht : HasType chip Δ t A) (hv : CtxValid (Γ ++ Δ)) :
    HasType chip (Γ ++ Δ) (.letUnit s t) A := by
  simpa [shiftCtx_zero] using HasType.letUnit 0 hs ht (by simpa [shiftCtx_zero] using hv)

lemma perm_swap2 (a b : CtxEntry chip) : [a, b].Perm [b, a] :=
  List.Perm.swap b a []

lemma perm_rot3_l (a b c : CtxEntry chip) : [a, b, c].Perm [b, c, a] :=
  (List.Perm.swap b a [c]).trans (List.Perm.cons b (List.Perm.swap c a []))

lemma perm_rot3_r (a b c : CtxEntry chip) : [a, b, c].Perm [c, a, b] :=
  (perm_rot3_l c a b).symm

lemma perm_swap23 (a b c : CtxEntry chip) : [a, b, c].Perm [a, c, b] :=
  List.Perm.cons a (List.Perm.swap c b [])

lemma perm_swap12_3 (a b c : CtxEntry chip) : [a, b, c].Perm [b, a, c] :=
  List.Perm.swap b a [c]

lemma perm_4_rot1 (a b c d : CtxEntry chip) : [a, b, c, d].Perm [b, c, a, d] :=
  (List.Perm.swap b a [c, d]).trans (List.Perm.cons b (List.Perm.swap c a [d]))

lemma perm_4_3412 (a b c d : CtxEntry chip) : [a, b, c, d].Perm [c, d, a, b] :=
  (List.perm_append_comm (l₁ := [a, b]) (l₂ := [c, d]))

lemma perm_4_2314 (a b c d : CtxEntry chip) : [a, b, c, d].Perm [b, a, c, d] :=
  List.Perm.swap b a [c, d]

/-! ### Tensor product, associator, unitors, and braiding (`main.tex:503-511`) -/

/-- Tensor product term `let (1, 2) = 0 in (s[0:=1], t[0:=2])` (`main.tex:504`). -/
@[expose] def syntaxTensorTerm (s t : Term chip) : Term chip :=
  Term.mkLetPair 1 2 (.fvar 0) (.pair (Term.subst s 0 (.fvar 1)) (Term.subst t 0 (.fvar 2)))

lemma syntaxTensorTerm_eq (s t : Term chip) :
    syntaxTensorTerm s t =
      Term.mkLetPair 1 2 (.fvar 0) (.pair (Term.subst s 0 (.fvar 1)) (Term.subst t 0 (.fvar 2))) :=
  rfl

lemma hasType_syntaxTensorTerm {A B C D : Ty chip} {s t : Term chip}
    (hs : HasType chip [(0, 0, A)] s B) (ht : HasType chip [(0, 0, C)] t D) :
    HasType chip [(0, 0, .tensor A C)] (syntaxTensorTerm s t) (.tensor B D) :=
  hasType_mkLetPair0 (by decide) (HasType.var 0 (.tensor A C))
    (HasType.pair hs.rename_single ht.rename_single
      (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff])

lemma syntaxTensorTerm_alpha {A B C D : Ty chip} {s t : Term chip}
    (hs : HasType chip [(0, 0, A)] s B) (ht : HasType chip [(0, 0, C)] t D)
    {a b : Var} (hab : a ≠ b) (ha2 : a ≠ 2) :
    syntaxTensorTerm s t =
      Term.mkLetPair a b (.fvar 0)
        (.pair (Term.subst s 0 (.fvar a)) (Term.subst t 0 (.fvar b))) := by
  have hs1 := hs.rename_single (y := 1)
  have ht2 := ht.rename_single (y := 2)
  have hsa := hs.rename_single (y := a)
  by_cases ha1 : a = 1
  · subst ha1
    by_cases hb2 : b = 2
    · subst hb2; rfl
    · have hb_s1 : b ∉ Term.fvSet (Term.subst s 0 (.fvar 1)) := by
        rw [hs1.fvSet_eq_ctxVarSet]; simp [hab.symm]
      have hb_t2 : b ∉ Term.fvSet (Term.subst t 0 (.fvar 2)) := by
        rw [ht2.fvSet_eq_ctxVarSet]; simp [hb2]
      unfold syntaxTensorTerm
      rw [← Term.mkLetPair_alpha_right (y' := b) hab (by decide)
        (by simp [hb_s1, hb_t2])]
      congr 1; simp only [Term.subst_pair]
      congr 1
      · exact Term.subst_eq_of_notMem (x := 2)
          (by rw [hs1.fvSet_eq_ctxVarSet]; simp)
      · exact Term.subst_subst_fvar_fresh (x := 0) (x' := 2)
          (by rw [ht.fvSet_eq_ctxVarSet]; simp)
  · have ha_s1' : a ∉ Term.fvSet (Term.subst s 0 (.fvar 1)) := by
      rw [hs1.fvSet_eq_ctxVarSet]; simp [ha1]
    have ha_t2' : a ∉ Term.fvSet (Term.subst t 0 (.fvar 2)) := by
      rw [ht2.fvSet_eq_ctxVarSet]; simp [ha2]
    unfold syntaxTensorTerm
    rw [← Term.mkLetPair_alpha_left (x' := a) (by simp [ha_s1', ha_t2'])]
    have hsub1 : Term.subst (.pair (Term.subst s 0 (.fvar 1)) (Term.subst t 0 (.fvar 2))) 1
        (.fvar a) = .pair (Term.subst s 0 (.fvar a)) (Term.subst t 0 (.fvar 2)) := by
      simp only [Term.subst_pair]
      congr 1
      · exact Term.subst_subst_fvar_fresh (by rw [hs.fvSet_eq_ctxVarSet]; simp)
      · exact Term.subst_eq_of_notMem (by rw [ht2.fvSet_eq_ctxVarSet]; simp)
    rw [hsub1]
    by_cases hb2 : b = 2
    · subst hb2; rfl
    · have hb_sa : b ∉ Term.fvSet (Term.subst s 0 (.fvar a)) := by
        rw [hsa.fvSet_eq_ctxVarSet]; simp [hab.symm]
      have hb_t2 : b ∉ Term.fvSet (Term.subst t 0 (.fvar 2)) := by
        rw [ht2.fvSet_eq_ctxVarSet]; simp [hb2]
      rw [← Term.mkLetPair_alpha_right (y' := b) hab ha2 (by simp [hb_sa, hb_t2])]
      congr 1; simp only [Term.subst_pair]
      congr 1
      · exact Term.subst_eq_of_notMem (x := 2)
          (by rw [hsa.fvSet_eq_ctxVarSet]; simp [ha2.symm])
      · exact Term.subst_subst_fvar_fresh (x := 0) (x' := 2)
          (by rw [ht.fvSet_eq_ctxVarSet]; simp)

/-- Tensor product of morphisms in `Syntax` (`main.tex:503-504`). -/
@[expose] def syntaxTensorHom {A B C D : Ty chip}
    (f : SyntaxHom chip A B) (g : SyntaxHom chip C D) :
    SyntaxHom chip (.tensor A C) (.tensor B D) :=
  Quotient.liftOn₂ f g
    (fun s t ↦ SyntaxHom.mk (syntaxTensorTerm s.1 t.1) (hasType_syntaxTensorTerm s.2 t.2))
    fun _s₁ _t₁ _s₂ _t₂ hs ht ↦ SyntaxHom.sound <|
      defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 (.tensor A C)))
        (DefEq.pair_cong hs.rename_single ht.rename_single (by simp [ctxValid_cons_iff]))
        (by simp [ctxValid_cons_iff])

lemma syntaxTensorHom_mk {A B C D : Ty chip} {s t : Term chip}
    (hs : HasType chip [(0, 0, A)] s B) (ht : HasType chip [(0, 0, C)] t D) :
    syntaxTensorHom (SyntaxHom.mk s hs) (SyntaxHom.mk t ht) =
      SyntaxHom.mk (syntaxTensorTerm s t) (hasType_syntaxTensorTerm hs ht) :=
  rfl

lemma syntaxTensorHom_id (A B : Ty chip) :
    syntaxTensorHom (SyntaxHom.id A) (SyntaxHom.id B) = SyntaxHom.id (.tensor A B) := by
  apply SyntaxHom.sound
  exact DefEq.eta_pair_mk (by decide) (HasType.var 0 (.tensor A B))

lemma syntaxTensorHom_comp {A₁ B₁ C₁ A₂ B₂ C₂ : Ty chip}
    (f₁ : SyntaxHom chip A₁ B₁) (f₂ : SyntaxHom chip A₂ B₂)
    (g₁ : SyntaxHom chip B₁ C₁) (g₂ : SyntaxHom chip B₂ C₂) :
    SyntaxHom.comp (syntaxTensorHom f₁ f₂) (syntaxTensorHom g₁ g₂) =
      syntaxTensorHom (SyntaxHom.comp f₁ g₁) (SyntaxHom.comp f₂ g₂) := by
  refine Quotient.inductionOn₃ f₁ f₂ g₁ fun ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ ⟨t₁, ht₁⟩ ↦ ?_
  refine Quotient.inductionOn g₂ fun ⟨t₂, ht₂⟩ ↦ ?_
  apply SyntaxHom.sound
  have hs₁1 := hs₁.rename_single (y := 1)
  have hs₂2 := hs₂.rename_single (y := 2)
  have ht₁3 := ht₁.rename_single (y := 3)
  have ht₂4 := ht₂.rename_single (y := 4)
  have hpull : DefEq chip [(0, 0, .tensor A₁ A₂)]
      (Term.subst (syntaxTensorTerm t₁ t₂) 0 (syntaxTensorTerm s₁ s₂))
      (Term.mkLetPair 1 2 (.fvar 0)
        (Term.subst (syntaxTensorTerm t₁ t₂) 0
          (.pair (Term.subst s₁ 0 (.fvar 1)) (Term.subst s₂ 0 (.fvar 2))))) (.tensor C₁ C₂) :=
    DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 (.tensor A₁ A₂))
      (HasType.pair hs₁1 hs₂2 (by simp [ctxValid_cons_iff])) (hasType_syntaxTensorTerm ht₁ ht₂)
      (by simp [ctxValid_cons_iff])
  have hbody_sub : Term.subst (syntaxTensorTerm t₁ t₂) 0
      (.pair (Term.subst s₁ 0 (.fvar 1)) (Term.subst s₂ 0 (.fvar 2))) =
      Term.mkLetPair 3 4 (.pair (Term.subst s₁ 0 (.fvar 1)) (Term.subst s₂ 0 (.fvar 2)))
        (.pair (Term.subst t₁ 0 (.fvar 3)) (Term.subst t₂ 0 (.fvar 4))) := by
    rw [syntaxTensorTerm_alpha ht₁ ht₂ (a := 3) (b := 4) (by decide) (by decide),
      Term.subst_mkLetPair (by decide) (by decide)
        (by simp [hs₁1.fvSet_eq_ctxVarSet, hs₂2.fvSet_eq_ctxVarSet])
        (by simp [hs₁1.fvSet_eq_ctxVarSet, hs₂2.fvSet_eq_ctxVarSet])]
    simp only [Term.subst_fvar, ↓reduceIte, Term.subst_pair]
    congr 1
    refine congrArg₂ Term.pair ?_ ?_
    · exact Term.subst_eq_of_notMem (by rw [ht₁3.fvSet_eq_ctxVarSet]; simp)
    · exact Term.subst_eq_of_notMem (by rw [ht₂4.fvSet_eq_ctxVarSet]; simp)
  have hbeta : DefEq chip [(1, 0, A₁), (2, 0, A₂)]
      (Term.mkLetPair 3 4 (.pair (Term.subst s₁ 0 (.fvar 1)) (Term.subst s₂ 0 (.fvar 2)))
        (.pair (Term.subst t₁ 0 (.fvar 3)) (Term.subst t₂ 0 (.fvar 4))))
      (.pair (Term.subst (Term.subst t₁ 0 s₁) 0 (.fvar 1))
        (Term.subst (Term.subst t₂ 0 s₂) 0 (.fvar 2))) (.tensor C₁ C₂) := by
    have hb := defEq_beta_pair0 (Θ := []) 3 4 (by decide) (by simp)
      hs₁1 hs₂2 (HasType.pair ht₁3 ht₂4 (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff])
    have hrhs : Term.subst
        (Term.subst (.pair (Term.subst t₁ 0 (.fvar 3)) (Term.subst t₂ 0 (.fvar 4)))
          3 (Term.subst s₁ 0 (.fvar 1)))
        4 (Term.subst s₂ 0 (.fvar 2)) =
      .pair (Term.subst (Term.subst t₁ 0 s₁) 0 (.fvar 1))
        (Term.subst (Term.subst t₂ 0 s₂) 0 (.fvar 2)) := by
      simp only [Term.subst_pair]
      congr 1
      · rw [Term.subst_subst_fvar_fresh (by rw [ht₁.fvSet_eq_ctxVarSet]; simp),
          Term.subst_eq_of_notMem (x := 4) (Term.notMem_fvSet_subst
            (fun _ ↦ by rw [ht₁.fvSet_eq_ctxVarSet]; simp)
            (by rw [hs₁1.fvSet_eq_ctxVarSet]; simp)),
          Term.subst_subst_self]
      · rw [Term.subst_eq_of_notMem (x := 3) (by rw [ht₂4.fvSet_eq_ctxVarSet]; simp),
          Term.subst_subst_fvar_fresh (by rw [ht₂.fvSet_eq_ctxVarSet]; simp),
          Term.subst_subst_self]
    rw [hrhs] at hb
    exact hb
  rw [hbody_sub] at hpull
  exact hpull.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _)) hbeta
    (by simp [ctxValid_cons_iff]))

/-- Associator forward term `0 :^0 (A ⊗ B) ⊗ C ⊢ let (1,2)=0 in let (3,4)=1 in (3,(4,2))`. -/
@[expose] def syntaxAssocHomTerm (chip : QuantumChip.{u}) : Term chip :=
  Term.mkLetPair 1 2 (.fvar 0)
    (Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))))

lemma syntaxAssocHomTerm_eq (chip : QuantumChip.{u}) :
    syntaxAssocHomTerm chip =
      Term.mkLetPair 1 2 (.fvar 0)
        (Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2)))) := rfl

/-- Associator inverse term `0 :^0 A ⊗ (B ⊗ C) ⊢ let (1,2)=0 in let (3,4)=2 in ((1,3),4)`
(`main.tex:507`). -/
@[expose] def syntaxAssocInvTerm (chip : QuantumChip.{u}) : Term chip :=
  Term.mkLetPair 1 2 (.fvar 0)
    (Term.mkLetPair 3 4 (.fvar 2) (.pair (.pair (.fvar 1) (.fvar 3)) (.fvar 4)))

lemma syntaxAssocInvTerm_eq (chip : QuantumChip.{u}) :
    syntaxAssocInvTerm chip =
      Term.mkLetPair 1 2 (.fvar 0)
        (Term.mkLetPair 3 4 (.fvar 2) (.pair (.pair (.fvar 1) (.fvar 3)) (.fvar 4))) := rfl

lemma hasType_syntaxAssocHomTerm (A B C : Ty chip) :
    HasType chip [(0, 0, .tensor (.tensor A B) C)] (syntaxAssocHomTerm chip)
      (.tensor A (.tensor B C)) :=
  hasType_mkLetPair0 (by decide) (HasType.var 0 _)
    (hasType_mkLetPair0 (by decide) (HasType.var 1 _)
      (HasType.pair (HasType.var 3 A)
        (HasType.pair (HasType.var 4 B) (HasType.var 2 C) (by simp [ctxValid_cons_iff]))
        (by simp [ctxValid_cons_iff]))
      (by simp [ctxValid_cons_iff]))
    (by simp [ctxValid_cons_iff])

lemma hasType_syntaxAssocInvTerm (A B C : Ty chip) :
    HasType chip [(0, 0, .tensor A (.tensor B C))] (syntaxAssocInvTerm chip)
      (.tensor (.tensor A B) C) := by
  have hinner : HasType chip [(2, 0, .tensor B C), (1, 0, A)]
      (Term.mkLetPair 3 4 (.fvar 2) (.pair (.pair (.fvar 1) (.fvar 3)) (.fvar 4)))
      (.tensor (.tensor A B) C) :=
    hasType_mkLetPair0 (by decide) (HasType.var 2 _)
      ((HasType.pair (HasType.pair (HasType.var 1 A) (HasType.var 3 B)
        (by simp [ctxValid_cons_iff]))
        (HasType.var 4 C) (by simp [ctxValid_cons_iff])).perm (perm_rot3_l _ _ _))
      (by simp [ctxValid_cons_iff])
  exact hasType_mkLetPair0 (by decide) (HasType.var 0 _) (hinner.perm (perm_swap2 _ _))
    (by simp [ctxValid_cons_iff])

/-- Forward associator morphism `(A ⊗ B) ⊗ C ⟶ A ⊗ (B ⊗ C)` in the syntactic category
(`main.tex:507`). -/
@[expose] def syntaxAssocHom (A B C : Ty chip) :
    SyntaxHom chip (.tensor (.tensor A B) C) (.tensor A (.tensor B C)) :=
  SyntaxHom.mk (syntaxAssocHomTerm chip) (hasType_syntaxAssocHomTerm A B C)

/-- Inverse associator morphism `A ⊗ (B ⊗ C) ⟶ (A ⊗ B) ⊗ C` in the syntactic category
(`main.tex:507`). -/
@[expose] def syntaxAssocInv (A B C : Ty chip) :
    SyntaxHom chip (.tensor A (.tensor B C)) (.tensor (.tensor A B) C) :=
  SyntaxHom.mk (syntaxAssocInvTerm chip) (hasType_syntaxAssocInvTerm A B C)

/-- Left unitor forward term `0 :^0 1 ⊗ A ⊢ let (1,2)=0 in let * = 1 in 2`. -/
@[expose] def syntaxLeftUnitorHomTerm (chip : QuantumChip.{u}) : Term chip :=
  Term.mkLetPair 1 2 (.fvar 0) (.letUnit (.fvar 1) (.fvar 2))

lemma syntaxLeftUnitorHomTerm_eq (chip : QuantumChip.{u}) :
    syntaxLeftUnitorHomTerm chip =
      Term.mkLetPair 1 2 (.fvar 0) (.letUnit (.fvar 1) (.fvar 2)) := rfl

/-- Left unitor inverse term `0 :^0 A ⊢ (*, 0)` (`main.tex:509`). -/
@[expose] def syntaxLeftUnitorInvTerm (chip : QuantumChip.{u}) : Term chip :=
  .pair .unit (.fvar 0)

lemma syntaxLeftUnitorInvTerm_eq (chip : QuantumChip.{u}) :
    syntaxLeftUnitorInvTerm chip = .pair .unit (.fvar 0) := rfl

lemma hasType_syntaxLeftUnitorHomTerm (A : Ty chip) :
    HasType chip [(0, 0, .tensor .unit A)] (syntaxLeftUnitorHomTerm chip) A :=
  hasType_mkLetPair0 (by decide) (HasType.var 0 _)
    (hasType_letUnit0 (HasType.var 1 .unit) (HasType.var 2 A) (by simp [ctxValid_cons_iff]))
    (by simp [ctxValid_cons_iff])

lemma hasType_syntaxLeftUnitorInvTerm (A : Ty chip) :
    HasType chip [(0, 0, A)] (syntaxLeftUnitorInvTerm chip) (.tensor .unit A) :=
  HasType.pair HasType.unit (HasType.var 0 A) (by simp [ctxValid_cons_iff])

/-- Forward left unitor morphism `1 ⊗ A ⟶ A` in the syntactic category (`main.tex:509`). -/
@[expose] def syntaxLeftUnitorHom (A : Ty chip) : SyntaxHom chip (.tensor .unit A) A :=
  SyntaxHom.mk (syntaxLeftUnitorHomTerm chip) (hasType_syntaxLeftUnitorHomTerm A)

/-- Inverse left unitor morphism `A ⟶ 1 ⊗ A` in the syntactic category (`main.tex:509`). -/
@[expose] def syntaxLeftUnitorInv (A : Ty chip) : SyntaxHom chip A (.tensor .unit A) :=
  SyntaxHom.mk (syntaxLeftUnitorInvTerm chip) (hasType_syntaxLeftUnitorInvTerm A)

/-- Right unitor forward term `0 :^0 A ⊗ 1 ⊢ let (1,2)=0 in let * = 2 in 1`. -/
@[expose] def syntaxRightUnitorHomTerm (chip : QuantumChip.{u}) : Term chip :=
  Term.mkLetPair 1 2 (.fvar 0) (.letUnit (.fvar 2) (.fvar 1))

lemma syntaxRightUnitorHomTerm_eq (chip : QuantumChip.{u}) :
    syntaxRightUnitorHomTerm chip =
      Term.mkLetPair 1 2 (.fvar 0) (.letUnit (.fvar 2) (.fvar 1)) := rfl

/-- Right unitor inverse term `0 :^0 A ⊢ (0, *)` (`main.tex:511`). -/
@[expose] def syntaxRightUnitorInvTerm (chip : QuantumChip.{u}) : Term chip :=
  .pair (.fvar 0) .unit

lemma syntaxRightUnitorInvTerm_eq (chip : QuantumChip.{u}) :
    syntaxRightUnitorInvTerm chip = .pair (.fvar 0) .unit := rfl

lemma hasType_syntaxRightUnitorHomTerm (A : Ty chip) :
    HasType chip [(0, 0, .tensor A .unit)] (syntaxRightUnitorHomTerm chip) A :=
  hasType_mkLetPair0 (by decide) (HasType.var 0 _)
    ((hasType_letUnit0 (HasType.var 2 .unit) (HasType.var 1 A) (by simp [ctxValid_cons_iff])).perm
      (perm_swap2 _ _))
    (by simp [ctxValid_cons_iff])

lemma hasType_syntaxRightUnitorInvTerm (A : Ty chip) :
    HasType chip [(0, 0, A)] (syntaxRightUnitorInvTerm chip) (.tensor A .unit) :=
  HasType.pair (HasType.var 0 A) HasType.unit (by simp [ctxValid_cons_iff])

/-- Forward right unitor morphism `A ⊗ 1 ⟶ A` in the syntactic category (`main.tex:511`). -/
@[expose] def syntaxRightUnitorHom (A : Ty chip) : SyntaxHom chip (.tensor A .unit) A :=
  SyntaxHom.mk (syntaxRightUnitorHomTerm chip) (hasType_syntaxRightUnitorHomTerm A)

/-- Inverse right unitor morphism `A ⟶ A ⊗ 1` in the syntactic category (`main.tex:511`). -/
@[expose] def syntaxRightUnitorInv (A : Ty chip) : SyntaxHom chip A (.tensor A .unit) :=
  SyntaxHom.mk (syntaxRightUnitorInvTerm chip) (hasType_syntaxRightUnitorInvTerm A)

/-- Symmetry/braiding term `0 :^0 A ⊗ B ⊢ let (1,2)=0 in (2, 1)`. -/
@[expose] def syntaxBraidingTerm (chip : QuantumChip.{u}) : Term chip :=
  Term.mkLetPair 1 2 (.fvar 0) (.pair (.fvar 2) (.fvar 1))

lemma syntaxBraidingTerm_eq (chip : QuantumChip.{u}) :
    syntaxBraidingTerm chip = Term.mkLetPair 1 2 (.fvar 0) (.pair (.fvar 2) (.fvar 1)) := rfl

lemma hasType_syntaxBraidingTerm (A B : Ty chip) :
    HasType chip [(0, 0, .tensor A B)] (syntaxBraidingTerm chip) (.tensor B A) :=
  hasType_mkLetPair0 (by decide) (HasType.var 0 _)
    ((HasType.pair (HasType.var 2 B) (HasType.var 1 A)
      (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
    (by simp [ctxValid_cons_iff])

/-- Symmetric braiding morphism `A ⊗ B ⟶ B ⊗ A` in the syntactic category. -/
@[expose] def syntaxBraidingHom (A B : Ty chip) :
    SyntaxHom chip (.tensor A B) (.tensor B A) :=
  SyntaxHom.mk (syntaxBraidingTerm chip) (hasType_syntaxBraidingTerm A B)

/-! ### Alpha-renaming helpers for closed structural terms -/

lemma syntaxAssocInvTerm_alpha :
    syntaxAssocInvTerm chip =
      Term.mkLetPair 5 6 (.fvar 0)
        (Term.mkLetPair 7 8 (.fvar 6) (.pair (.pair (.fvar 5) (.fvar 7)) (.fvar 8))) := by
  simp [syntaxAssocInvTerm, Term.mkLetPair_eq]

lemma syntaxAssocHomTerm_alpha :
    syntaxAssocHomTerm chip =
      Term.mkLetPair 5 6 (.fvar 0)
        (Term.mkLetPair 7 8 (.fvar 5) (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 6)))) := by
  simp [syntaxAssocHomTerm, Term.mkLetPair_eq]

lemma syntaxBraidingTerm_alpha (a b : Var) (hab : a ≠ b) :
    syntaxBraidingTerm chip =
      Term.mkLetPair a b (.fvar 0) (.pair (.fvar b) (.fvar a)) := by
  simp [syntaxBraidingTerm, Term.mkLetPair_eq, Ne.symm hab]

lemma syntaxLeftUnitorHomTerm_alpha (a b : Var) (hab : a ≠ b) :
    syntaxLeftUnitorHomTerm chip =
      Term.mkLetPair a b (.fvar 0) (.letUnit (.fvar a) (.fvar b)) := by
  simp [syntaxLeftUnitorHomTerm, Term.mkLetPair_eq, Ne.symm hab]

lemma syntaxRightUnitorHomTerm_alpha (a b : Var) (hab : a ≠ b) :
    syntaxRightUnitorHomTerm chip =
      Term.mkLetPair a b (.fvar 0) (.letUnit (.fvar b) (.fvar a)) := by
  simp [syntaxRightUnitorHomTerm, Term.mkLetPair_eq, Ne.symm hab]

/-! ### Monoidal and symmetric coherence laws -/

lemma syntaxAssoc_hom_inv_id (A B C : Ty chip) :
    SyntaxHom.comp (syntaxAssocHom A B C) (syntaxAssocInv A B C) =
      SyntaxHom.id (.tensor (.tensor A B) C) := by
  apply SyntaxHom.sound
  have h1 : DefEq chip [(0, 0, .tensor (.tensor A B) C)]
      (Term.subst (syntaxAssocInvTerm chip) 0 (syntaxAssocHomTerm chip))
      (Term.mkLetPair 1 2 (.fvar 0)
        (Term.subst (syntaxAssocInvTerm chip) 0
          (Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))))))
      (.tensor (.tensor A B) C) :=
    DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
      (hasType_mkLetPair0 (by decide) (HasType.var 1 _)
        (HasType.pair (HasType.var 3 A)
          (HasType.pair (HasType.var 4 B) (HasType.var 2 C) (by simp [ctxValid_cons_iff]))
          (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff]))
      (hasType_syntaxAssocInvTerm A B C) (by simp [ctxValid_cons_iff])
  have h2 : DefEq chip [(1, 0, .tensor A B), (2, 0, C)]
      (Term.subst (syntaxAssocInvTerm chip) 0
        (Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2)))))
      (Term.mkLetPair 3 4 (.fvar 1)
        (Term.subst (syntaxAssocInvTerm chip) 0 (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2)))))
      (.tensor (.tensor A B) C) :=
    DefEq.subst_letPair_single 0 (by decide) (HasType.var 1 _)
      (HasType.pair (HasType.var 3 A)
        (HasType.pair (HasType.var 4 B) (HasType.var 2 C) (by simp [ctxValid_cons_iff]))
        (by simp [ctxValid_cons_iff]))
      (hasType_syntaxAssocInvTerm A B C) (by simp [ctxValid_cons_iff])
  have h3 : DefEq chip [(3, 0, A), (4, 0, B), (2, 0, C)]
      (Term.subst (syntaxAssocInvTerm chip) 0 (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))))
      (.pair (.pair (.fvar 3) (.fvar 4)) (.fvar 2)) (.tensor (.tensor A B) C) := by
    rw [syntaxAssocInvTerm_alpha]
    have hsub : Term.subst (chip := chip)
        (Term.mkLetPair 5 6 (.fvar 0)
          (Term.mkLetPair 7 8 (.fvar 6) (.pair (.pair (.fvar 5) (.fvar 7)) (.fvar 8))))
        0 (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))) =
        Term.mkLetPair 5 6 (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2)))
          (Term.mkLetPair 7 8 (.fvar 6) (.pair (.pair (.fvar 5) (.fvar 7)) (.fvar 8))) := by
      simp [Term.mkLetPair_eq]
    rw [hsub]
    have hb1 := defEq_beta_pair0 (Θ := []) 5 6 (by decide) (by simp)
      (HasType.var 3 A) (HasType.pair (HasType.var 4 B) (HasType.var 2 C)
        (by simp [ctxValid_cons_iff]))
      ((hasType_mkLetPair0 (by decide) (HasType.var 6 _)
        ((HasType.pair (HasType.pair (HasType.var 5 A) (HasType.var 7 B)
          (by simp [ctxValid_cons_iff]))
          (HasType.var 8 C) (by simp [ctxValid_cons_iff])).perm (perm_rot3_l _ _ _))
        (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
      (by simp [ctxValid_cons_iff])
    have hsub2 : Term.subst (chip := chip)
        (Term.subst (Term.mkLetPair 7 8 (.fvar 6) (.pair (.pair (.fvar 5) (.fvar 7)) (.fvar 8)))
          5 (.fvar 3)) 6 (.pair (.fvar 4) (.fvar 2)) =
        Term.mkLetPair 7 8 (.pair (.fvar 4) (.fvar 2))
          (.pair (.pair (.fvar 3) (.fvar 7)) (.fvar 8)) := by
      simp [Term.mkLetPair_eq]
    rw [hsub2] at hb1
    have hb2 := (defEq_beta_pair0 (Θ := [(3, 0, A)]) 7 8 (by decide) (by simp)
      (HasType.var 4 B) (HasType.var 2 C)
      ((HasType.pair (HasType.pair (HasType.var 3 A) (HasType.var 7 B)
        (by simp [ctxValid_cons_iff]))
        (HasType.var 8 C) (by simp [ctxValid_cons_iff])).perm (perm_rot3_l _ _ _))
      (by simp [ctxValid_cons_iff])).perm (perm_rot3_r _ _ _)
    have hsub3 : Term.subst (chip := chip)
        (Term.subst (.pair (.pair (.fvar 3) (.fvar 7)) (.fvar 8)) 7 (.fvar 4)) 8 (.fvar 2) =
        .pair (.pair (.fvar 3) (.fvar 4)) (.fvar 2) := by
      simp
    rw [hsub3] at hb2
    exact hb1.trans hb2
  have h4 : DefEq chip [(1, 0, .tensor A B), (2, 0, C)]
      (Term.mkLetPair 3 4 (.fvar 1) (.pair (.pair (.fvar 3) (.fvar 4)) (.fvar 2)))
      (.pair (.fvar 1) (.fvar 2)) (.tensor (.tensor A B) C) := by
    have hcp : DefEq chip [(1, 0, .tensor A B), (2, 0, C)]
        (Term.mkLetPair 3 4 (.fvar 1) (.pair (.pair (.fvar 3) (.fvar 4)) (.fvar 2)))
        (.pair (Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 3) (.fvar 4))) (.fvar 2))
        (.tensor (.tensor A B) C) := by
      simpa [shiftCtx_zero] using DefEq.comm_pair_pair_l 0 3 4 (by decide)
        (HasType.var 1 (.tensor A B))
        (HasType.pair (HasType.var 3 A) (HasType.var 4 B) (by simp [ctxValid_cons_iff]))
        (HasType.var 2 C) (by simp) (by simp) (by simp [ctxValid_cons_iff])
    exact hcp.trans (DefEq.pair_cong (DefEq.eta_pair_mk (by decide) (HasType.var 1 _))
      (DefEq.refl (HasType.var 2 C)) (by simp [ctxValid_cons_iff]))
  have h5 := defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
    (h2.trans ((defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 1 _)) h3
      (by simp [ctxValid_cons_iff])).trans h4)) (by simp [ctxValid_cons_iff])
  exact h1.trans (h5.trans (DefEq.eta_pair_mk (by decide) (HasType.var 0 _)))

lemma syntaxAssoc_inv_hom_id (A B C : Ty chip) :
    SyntaxHom.comp (syntaxAssocInv A B C) (syntaxAssocHom A B C) =
      SyntaxHom.id (.tensor A (.tensor B C)) := by
  apply SyntaxHom.sound
  have h1 : DefEq chip [(0, 0, .tensor A (.tensor B C))]
      (Term.subst (syntaxAssocHomTerm chip) 0 (syntaxAssocInvTerm chip))
      (Term.mkLetPair 1 2 (.fvar 0)
        (Term.subst (syntaxAssocHomTerm chip) 0
          (Term.mkLetPair 3 4 (.fvar 2) (.pair (.pair (.fvar 1) (.fvar 3)) (.fvar 4)))))
      (.tensor A (.tensor B C)) :=
    DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
      ((hasType_mkLetPair0 (by decide) (HasType.var 2 _)
        ((HasType.pair (HasType.pair (HasType.var 1 A) (HasType.var 3 B)
          (by simp [ctxValid_cons_iff]))
          (HasType.var 4 C) (by simp [ctxValid_cons_iff])).perm (perm_rot3_l _ _ _))
        (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _))
      (hasType_syntaxAssocHomTerm A B C) (by simp [ctxValid_cons_iff])
  have h2 : DefEq chip [(1, 0, A), (2, 0, .tensor B C)]
      (Term.subst (syntaxAssocHomTerm chip) 0
        (Term.mkLetPair 3 4 (.fvar 2) (.pair (.pair (.fvar 1) (.fvar 3)) (.fvar 4))))
      (Term.mkLetPair 3 4 (.fvar 2)
        (Term.subst (syntaxAssocHomTerm chip) 0 (.pair (.pair (.fvar 1) (.fvar 3)) (.fvar 4))))
      (.tensor A (.tensor B C)) :=
    (DefEq.subst_letPair_single 0 (by decide) (HasType.var 2 _)
      ((HasType.pair (HasType.pair (HasType.var 1 A) (HasType.var 3 B)
        (by simp [ctxValid_cons_iff]))
        (HasType.var 4 C) (by simp [ctxValid_cons_iff])).perm (perm_rot3_l _ _ _))
      (hasType_syntaxAssocHomTerm A B C) (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _)
  have h3 : DefEq chip [(3, 0, B), (4, 0, C), (1, 0, A)]
      (Term.subst (syntaxAssocHomTerm chip) 0 (.pair (.pair (.fvar 1) (.fvar 3)) (.fvar 4)))
      (.pair (.fvar 1) (.pair (.fvar 3) (.fvar 4))) (.tensor A (.tensor B C)) := by
    rw [syntaxAssocHomTerm_alpha]
    have hsub : Term.subst (chip := chip)
        (Term.mkLetPair 5 6 (.fvar 0)
          (Term.mkLetPair 7 8 (.fvar 5) (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 6)))))
        0 (.pair (.pair (.fvar 1) (.fvar 3)) (.fvar 4)) =
        Term.mkLetPair 5 6 (.pair (.pair (.fvar 1) (.fvar 3)) (.fvar 4))
          (Term.mkLetPair 7 8 (.fvar 5) (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 6)))) := by
      simp [Term.mkLetPair_eq]
    rw [hsub]
    have hb1 := (defEq_beta_pair0 (Θ := []) 5 6 (by decide) (by simp)
      (HasType.pair (HasType.var 1 A) (HasType.var 3 B)
        (by simp [ctxValid_cons_iff])) (HasType.var 4 C)
      (hasType_mkLetPair0 (by decide) (HasType.var 5 _)
        (HasType.pair (HasType.var 7 A)
          (HasType.pair (HasType.var 8 B) (HasType.var 6 C) (by simp [ctxValid_cons_iff]))
          (by simp [ctxValid_cons_iff])) (by simp [ctxValid_cons_iff]))
      (by simp [ctxValid_cons_iff])).perm (perm_rot3_l _ _ _)
    have hsub2 : Term.subst (chip := chip)
        (Term.subst (Term.mkLetPair 7 8 (.fvar 5) (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 6))))
          5 (.pair (.fvar 1) (.fvar 3))) 6 (.fvar 4) =
        Term.mkLetPair 7 8 (.pair (.fvar 1) (.fvar 3))
          (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 4))) := by
      simp [Term.mkLetPair_eq]
    rw [hsub2] at hb1
    have hb2 := (defEq_beta_pair0 (Θ := [(4, 0, C)]) 7 8 (by decide) (by simp)
      (HasType.var 1 A) (HasType.var 3 B)
      (HasType.pair (HasType.var 7 A)
        (HasType.pair (HasType.var 8 B) (HasType.var 4 C) (by simp [ctxValid_cons_iff]))
        (by simp [ctxValid_cons_iff]))
      (by simp [ctxValid_cons_iff])).perm (perm_rot3_l _ _ _)
    have hsub3 : Term.subst (chip := chip)
        (Term.subst (.pair (.fvar 7) (.pair (.fvar 8) (.fvar 4))) 7 (.fvar 1)) 8 (.fvar 3) =
        .pair (.fvar 1) (.pair (.fvar 3) (.fvar 4)) := by
      simp
    rw [hsub3] at hb2
    exact hb1.trans hb2
  have h4 : DefEq chip [(1, 0, A), (2, 0, .tensor B C)]
      (Term.mkLetPair 3 4 (.fvar 2) (.pair (.fvar 1) (.pair (.fvar 3) (.fvar 4))))
      (.pair (.fvar 1) (.fvar 2)) (.tensor A (.tensor B C)) := by
    have hcp : DefEq chip [(1, 0, A), (2, 0, .tensor B C)]
        (Term.mkLetPair 3 4 (.fvar 2) (.pair (.fvar 1) (.pair (.fvar 3) (.fvar 4))))
        (.pair (.fvar 1) (Term.mkLetPair 3 4 (.fvar 2) (.pair (.fvar 3) (.fvar 4))))
        (.tensor A (.tensor B C)) := by
      have h0 := DefEq.comm_pair_pair_r 0 3 4 (by decide)
        (HasType.var 2 (.tensor B C)) (HasType.var 1 A)
        (HasType.pair (HasType.var 3 B) (HasType.var 4 C) (by simp [ctxValid_cons_iff]))
        (by simp) (by simp) (by simp [ctxValid_cons_iff])
      simpa [shiftCtx_zero] using h0.perm (perm_swap2 _ _)
    exact hcp.trans (DefEq.pair_cong (DefEq.refl (HasType.var 1 A))
      (DefEq.eta_pair_mk (by decide) (HasType.var 2 _)) (by simp [ctxValid_cons_iff]))
  have h5 := defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
    (h2.trans (((defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 2 _)) h3
      (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _)).trans h4)) (by simp [ctxValid_cons_iff])
  exact h1.trans (h5.trans (DefEq.eta_pair_mk (by decide) (HasType.var 0 _)))

lemma syntaxLeftUnitor_hom_inv_id (A : Ty chip) :
    SyntaxHom.comp (syntaxLeftUnitorHom A) (syntaxLeftUnitorInv A) =
      SyntaxHom.id (.tensor .unit A) := by
  apply SyntaxHom.sound
  have h1 : DefEq chip [(0, 0, .tensor .unit A)]
      (Term.subst (syntaxLeftUnitorInvTerm chip) 0 (syntaxLeftUnitorHomTerm chip))
      (Term.mkLetPair 1 2 (.fvar 0)
        (Term.subst (syntaxLeftUnitorInvTerm chip) 0 (.letUnit (.fvar 1) (.fvar 2))))
      (.tensor .unit A) :=
    DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
      (hasType_letUnit0 (HasType.var 1 .unit) (HasType.var 2 A) (by simp [ctxValid_cons_iff]))
      (hasType_syntaxLeftUnitorInvTerm A) (by simp [ctxValid_cons_iff])
  have h2 : DefEq chip [(1, 0, .unit), (2, 0, A)]
      (Term.subst (syntaxLeftUnitorInvTerm chip) 0 (.letUnit (.fvar 1) (.fvar 2)))
      (.letUnit (.fvar 1) (.pair .unit (.fvar 2))) (.tensor .unit A) := by
    simpa [syntaxLeftUnitorInvTerm] using
      DefEq.subst_letUnit_single 0 (HasType.var 1 .unit) (HasType.var 2 A)
        (hasType_syntaxLeftUnitorInvTerm A) (by simp [ctxValid_cons_iff])
  have h3 : DefEq chip [(1, 0, .unit), (2, 0, A)]
      (.letUnit (.fvar 1) (.pair .unit (.fvar 2)))
      (.pair (.fvar 1) (.fvar 2)) (.tensor .unit A) := by
    have hc : DefEq chip [(1, 0, .unit), (2, 0, A)]
        (.letUnit (.fvar 1) (.pair .unit (.fvar 2)))
        (.pair (.letUnit (.fvar 1) .unit) (.fvar 2)) (.tensor .unit A) := by
      simpa [shiftCtx_zero] using DefEq.comm_unit_pair_l 0 (HasType.var 1 .unit)
        HasType.unit (HasType.var 2 A) (by simp [ctxValid_cons_iff])
    exact hc.trans (DefEq.pair_cong (DefEq.eta_unit (HasType.var 1 .unit))
      (DefEq.refl (HasType.var 2 A)) (by simp [ctxValid_cons_iff]))
  exact h1.trans ((defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
    (h2.trans h3)
      (by simp [ctxValid_cons_iff])).trans (DefEq.eta_pair_mk (by decide) (HasType.var 0 _)))

lemma syntaxLeftUnitor_inv_hom_id (A : Ty chip) :
    SyntaxHom.comp (syntaxLeftUnitorInv A) (syntaxLeftUnitorHom A) = SyntaxHom.id A := by
  apply SyntaxHom.sound
  have hsub : Term.subst (syntaxLeftUnitorHomTerm chip) 0 (syntaxLeftUnitorInvTerm chip) =
      Term.mkLetPair 1 2 (.pair .unit (.fvar 0)) (.letUnit (.fvar 1) (.fvar 2)) := by
    simp [syntaxLeftUnitorHomTerm, syntaxLeftUnitorInvTerm, Term.mkLetPair_eq]
  rw [hsub]
  have hb := defEq_beta_pair0 (Θ := []) 1 2 (by decide) (by simp)
    HasType.unit (HasType.var 0 A)
    (hasType_letUnit0 (HasType.var 1 .unit) (HasType.var 2 A) (by simp [ctxValid_cons_iff]))
    (by simp [ctxValid_cons_iff])
  have hsub2 : Term.subst (chip := chip)
      (Term.subst (.letUnit (.fvar 1) (.fvar 2)) 1 .unit) 2 (.fvar 0) =
      .letUnit .unit (.fvar 0) := by
    simp
  rw [hsub2] at hb
  exact hb.trans (DefEq.beta_unit (HasType.var 0 A))

lemma syntaxRightUnitor_hom_inv_id (A : Ty chip) :
    SyntaxHom.comp (syntaxRightUnitorHom A) (syntaxRightUnitorInv A) =
      SyntaxHom.id (.tensor A .unit) := by
  apply SyntaxHom.sound
  have h1 : DefEq chip [(0, 0, .tensor A .unit)]
      (Term.subst (syntaxRightUnitorInvTerm chip) 0 (syntaxRightUnitorHomTerm chip))
      (Term.mkLetPair 1 2 (.fvar 0)
        (Term.subst (syntaxRightUnitorInvTerm chip) 0 (.letUnit (.fvar 2) (.fvar 1))))
      (.tensor A .unit) :=
    DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
      ((hasType_letUnit0 (HasType.var 2 .unit) (HasType.var 1 A) (by simp [ctxValid_cons_iff])).perm
        (perm_swap2 _ _))
      (hasType_syntaxRightUnitorInvTerm A) (by simp [ctxValid_cons_iff])
  have h2 : DefEq chip [(1, 0, A), (2, 0, .unit)]
      (Term.subst (syntaxRightUnitorInvTerm chip) 0 (.letUnit (.fvar 2) (.fvar 1)))
      (.letUnit (.fvar 2) (.pair (.fvar 1) .unit)) (.tensor A .unit) := by
    have h0 := DefEq.subst_letUnit_single 0 (HasType.var 2 .unit) (HasType.var 1 A)
      (hasType_syntaxRightUnitorInvTerm A) (by simp [ctxValid_cons_iff])
    simpa [syntaxRightUnitorInvTerm] using h0.perm (perm_swap2 _ _)
  have h3 : DefEq chip [(1, 0, A), (2, 0, .unit)]
      (.letUnit (.fvar 2) (.pair (.fvar 1) .unit))
      (.pair (.fvar 1) (.fvar 2)) (.tensor A .unit) := by
    have hc : DefEq chip [(1, 0, A), (2, 0, .unit)]
        (.letUnit (.fvar 2) (.pair (.fvar 1) .unit))
        (.pair (.fvar 1) (.letUnit (.fvar 2) .unit)) (.tensor A .unit) := by
      have h0 := DefEq.comm_unit_pair_r 0 (HasType.var 2 .unit)
        (HasType.var 1 A) HasType.unit (by simp [ctxValid_cons_iff])
      simpa [shiftCtx_zero] using h0.perm (perm_swap2 _ _)
    exact hc.trans (DefEq.pair_cong (DefEq.refl (HasType.var 1 A))
      (DefEq.eta_unit (HasType.var 2 .unit)) (by simp [ctxValid_cons_iff]))
  exact h1.trans ((defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
    (h2.trans h3)
      (by simp [ctxValid_cons_iff])).trans (DefEq.eta_pair_mk (by decide) (HasType.var 0 _)))

lemma syntaxRightUnitor_inv_hom_id (A : Ty chip) :
    SyntaxHom.comp (syntaxRightUnitorInv A) (syntaxRightUnitorHom A) = SyntaxHom.id A := by
  apply SyntaxHom.sound
  have hsub : Term.subst (syntaxRightUnitorHomTerm chip) 0 (syntaxRightUnitorInvTerm chip) =
      Term.mkLetPair 1 2 (.pair (.fvar 0) .unit) (.letUnit (.fvar 2) (.fvar 1)) := by
    simp [syntaxRightUnitorHomTerm, syntaxRightUnitorInvTerm, Term.mkLetPair_eq]
  rw [hsub]
  have hb := defEq_beta_pair0 (Θ := []) 1 2 (by decide) (by simp)
    (HasType.var 0 A) HasType.unit
    ((hasType_letUnit0 (HasType.var 2 .unit) (HasType.var 1 A) (by simp [ctxValid_cons_iff])).perm
      (perm_swap2 _ _))
    (by simp [ctxValid_cons_iff])
  have hsub2 : Term.subst (chip := chip)
      (Term.subst (.letUnit (.fvar 2) (.fvar 1)) 1 (.fvar 0)) 2 .unit =
      .letUnit .unit (.fvar 0) := by
    simp
  rw [hsub2] at hb
  exact hb.trans (DefEq.beta_unit (HasType.var 0 A))

lemma syntaxLeftUnitor_naturality {A B : Ty chip} (f : SyntaxHom chip A B) :
    SyntaxHom.comp (syntaxTensorHom (SyntaxHom.id .unit) f) (syntaxLeftUnitorHom B) =
      SyntaxHom.comp (syntaxLeftUnitorHom A) f := by
  refine Quotient.inductionOn f fun ⟨t, ht⟩ ↦ ?_
  apply SyntaxHom.sound
  have ht2 := ht.rename_single (y := 2)
  have hL1 : DefEq chip [(0, 0, .tensor .unit A)]
      (Term.subst (syntaxLeftUnitorHomTerm chip) 0 (syntaxTensorTerm (.fvar 0) t))
      (Term.mkLetPair 1 2 (.fvar 0)
        (Term.subst (syntaxLeftUnitorHomTerm chip) 0
          (.pair (.fvar 1) (Term.subst t 0 (.fvar 2))))) B :=
    DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
      (HasType.pair (HasType.var 1 .unit) ht2 (by simp [ctxValid_cons_iff]))
      (hasType_syntaxLeftUnitorHomTerm B) (by simp [ctxValid_cons_iff])
  have hL2 : DefEq chip [(1, 0, .unit), (2, 0, A)]
      (Term.subst (syntaxLeftUnitorHomTerm chip) 0 (.pair (.fvar 1) (Term.subst t 0 (.fvar 2))))
      (.letUnit (.fvar 1) (Term.subst t 0 (.fvar 2))) B := by
    rw [syntaxLeftUnitorHomTerm_alpha 3 4 (by decide)]
    rw [Term.subst_mkLetPair (by decide) (by decide)
      (by simp [ht2.fvSet_eq_ctxVarSet])
      (by simp [ht2.fvSet_eq_ctxVarSet])]
    simp only [Term.subst_letUnit, Term.subst_fvar, ↓reduceIte, show (3 : Var) ≠ 0 by decide,
      show (4 : Var) ≠ 0 by decide]
    have hb := defEq_beta_pair0 (Θ := []) 3 4 (by decide) (by simp)
      (HasType.var 1 .unit) ht2
      (hasType_letUnit0 (HasType.var 3 .unit) (HasType.var 4 B) (by simp [ctxValid_cons_iff]))
      (by simp [ctxValid_cons_iff])
    have hsub : Term.subst (chip := chip) (Term.subst (.letUnit (.fvar 3) (.fvar 4)) 3 (.fvar 1)) 4
        (Term.subst t 0 (.fvar 2)) = .letUnit (.fvar 1) (Term.subst t 0 (.fvar 2)) := by
      simp
    rw [hsub] at hb
    exact hb
  have hR1 : DefEq chip [(0, 0, .tensor .unit A)]
      (Term.subst t 0 (syntaxLeftUnitorHomTerm chip))
      (Term.mkLetPair 1 2 (.fvar 0) (Term.subst t 0 (.letUnit (.fvar 1) (.fvar 2)))) B :=
    DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
      (hasType_letUnit0 (HasType.var 1 .unit) (HasType.var 2 A) (by simp [ctxValid_cons_iff]))
      ht (by simp [ctxValid_cons_iff])
  have hR2 : DefEq chip [(1, 0, .unit), (2, 0, A)]
      (Term.subst t 0 (.letUnit (.fvar 1) (.fvar 2)))
      (.letUnit (.fvar 1) (Term.subst t 0 (.fvar 2))) B :=
    DefEq.subst_letUnit_single 0 (HasType.var 1 .unit) (HasType.var 2 A) ht
      (by simp [ctxValid_cons_iff])
  exact (hL1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
    hL2 (by simp [ctxValid_cons_iff]))).trans
    (hR1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
      hR2 (by simp [ctxValid_cons_iff]))).symm

lemma syntaxRightUnitor_naturality {A B : Ty chip} (f : SyntaxHom chip A B) :
    SyntaxHom.comp (syntaxTensorHom f (SyntaxHom.id .unit)) (syntaxRightUnitorHom B) =
      SyntaxHom.comp (syntaxRightUnitorHom A) f := by
  refine Quotient.inductionOn f fun ⟨t, ht⟩ ↦ ?_
  apply SyntaxHom.sound
  have ht1 := ht.rename_single (y := 1)
  have hL1 : DefEq chip [(0, 0, .tensor A .unit)]
      (Term.subst (syntaxRightUnitorHomTerm chip) 0 (syntaxTensorTerm t (.fvar 0)))
      (Term.mkLetPair 1 2 (.fvar 0)
        (Term.subst (syntaxRightUnitorHomTerm chip) 0
          (.pair (Term.subst t 0 (.fvar 1)) (.fvar 2)))) B :=
    DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
      (HasType.pair ht1 (HasType.var 2 .unit) (by simp [ctxValid_cons_iff]))
      (hasType_syntaxRightUnitorHomTerm B) (by simp [ctxValid_cons_iff])
  have hL2 : DefEq chip [(1, 0, A), (2, 0, .unit)]
      (Term.subst (syntaxRightUnitorHomTerm chip) 0 (.pair (Term.subst t 0 (.fvar 1)) (.fvar 2)))
      (.letUnit (.fvar 2) (Term.subst t 0 (.fvar 1))) B := by
    rw [syntaxRightUnitorHomTerm_alpha 3 4 (by decide)]
    rw [Term.subst_mkLetPair (by decide) (by decide)
      (by simp [ht1.fvSet_eq_ctxVarSet])
      (by simp [ht1.fvSet_eq_ctxVarSet])]
    simp only [Term.subst_letUnit, Term.subst_fvar, ↓reduceIte, show (3 : Var) ≠ 0 by decide,
      show (4 : Var) ≠ 0 by decide]
    have hb := defEq_beta_pair0 (Θ := []) 3 4 (by decide) (by simp)
      ht1 (HasType.var 2 .unit)
      ((hasType_letUnit0 (HasType.var 4 .unit) (HasType.var 3 B) (by simp [ctxValid_cons_iff])).perm
        (perm_swap2 _ _)) (by simp [ctxValid_cons_iff])
    have hsub : Term.subst (chip := chip)
        (Term.subst (.letUnit (.fvar 4) (.fvar 3)) 3 (Term.subst t 0 (.fvar 1)))
        4 (.fvar 2) = .letUnit (.fvar 2) (Term.subst t 0 (.fvar 1)) := by
      simp only [Term.subst_letUnit, Term.subst_fvar, ↓reduceIte, show (4 : Var) ≠ 3 by decide]
      congr 1
      exact Term.subst_eq_of_notMem (by rw [ht1.fvSet_eq_ctxVarSet]; simp)
    rw [hsub] at hb
    exact hb
  have hR1 : DefEq chip [(0, 0, .tensor A .unit)]
      (Term.subst t 0 (syntaxRightUnitorHomTerm chip))
      (Term.mkLetPair 1 2 (.fvar 0) (Term.subst t 0 (.letUnit (.fvar 2) (.fvar 1)))) B :=
    DefEq.subst_letPair_single 0 (by decide) (HasType.var 0 _)
      ((hasType_letUnit0 (HasType.var 2 .unit) (HasType.var 1 A) (by simp [ctxValid_cons_iff])).perm
        (perm_swap2 _ _))
      ht (by simp [ctxValid_cons_iff])
  have hR2 : DefEq chip [(1, 0, A), (2, 0, .unit)]
      (Term.subst t 0 (.letUnit (.fvar 2) (.fvar 1)))
      (.letUnit (.fvar 2) (Term.subst t 0 (.fvar 1))) B :=
    (DefEq.subst_letUnit_single 0 (HasType.var 2 .unit) (HasType.var 1 A) ht
      (by simp [ctxValid_cons_iff])).perm (perm_swap2 _ _)
  exact (hL1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
    hL2 (by simp [ctxValid_cons_iff]))).trans
    (hR1.trans (defEq_mkLetPair0_cong (by decide) (DefEq.refl (HasType.var 0 _))
      hR2 (by simp [ctxValid_cons_iff]))).symm


end Papers.arxiv_2510_03130
