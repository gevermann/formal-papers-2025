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

public import Papers.arxiv_2510_03130.Syntax
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.Linarith

/-!
# Typing Derivations, Free-Variable Linearity, and Substitution for PSTT

This module formalizes Figure 1 typing derivations (`Deriv`, `HasType`), Proposition 1
(free-variable linearity), qubit conservation, Proposition 2 (graded substitution), and
type uniqueness for Pulse Schedule Type Theory (`arXiv:2510.03130`).

## Main definitions

- `Deriv`: proof-relevant typing derivations `Γ ⊢ t : A` (Figure 1, `main.tex:92-146`).
- `HasType`: typing judgements `Γ ⊢ t : A`.

## Main results

- `HasType.fvMultiset_eq_ctxVars`: Proposition 1 (`main.tex:247-249`).
- `HasType.subst` and `HasType.subst_mid`: Proposition 2 (`main.tex:255-262`).
- `HasType.ctxQubits_eq_tyQubits`: qubit conservation.
- `HasType.type_unique`: uniqueness of synthesized types.
-/

public section

namespace Papers.arxiv_2510_03130

universe u

variable {chip : QuantumChip.{u}}

/-- Proof-relevant typing derivations `Γ ⊢ t : A` for PSTT (Figure 1, `main.tex:92-146`). -/
inductive Deriv (chip : QuantumChip.{u}) : Ctx chip → Term chip → Ty chip → Type u
  | exchange {Γ₁ Γ₂ : Ctx chip} {x y : Var} {d e : ℤ} {A B C : Ty chip} {t : Term chip} :
      Deriv chip (Γ₁ ++ (x, d, A) :: (y, e, B) :: Γ₂) t C →
      Deriv chip (Γ₁ ++ (y, e, B) :: (x, d, A) :: Γ₂) t C
  | var (x : Var) (A : Ty chip) :
      Deriv chip [(x, 0, A)] (.fvar x) A
  | unit :
      Deriv chip [] .unit .unit
  | letUnit {Γ Δ : Ctx chip} {s t : Term chip} {A : Ty chip} (d : ℤ) :
      Deriv chip Γ s .unit →
      Deriv chip Δ t A →
      CtxValid (shiftCtx d Γ ++ Δ) →
      Deriv chip (shiftCtx d Γ ++ Δ) (.letUnit s t) A
  | gate (g : chip.G) (Γs : Fin (chip.arity g) → Ctx chip)
      (ts : Fin (chip.arity g) → Term chip) :
      (∀ i, Deriv chip (Γs i) (ts i) (.qubit (chip.qubits g i))) →
      CtxValid (concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Γs i)) →
      Deriv chip (concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Γs i))
        (.gate g ts) (gateOutTy g)
  | pair {Γ Δ : Ctx chip} {s t : Term chip} {A B : Ty chip} :
      Deriv chip Γ s A →
      Deriv chip Δ t B →
      CtxValid (Γ ++ Δ) →
      Deriv chip (Γ ++ Δ) (.pair s t) (.tensor A B)
  | letPair {Γ Δ : Ctx chip} {s t : Term chip} {A B C : Ty chip} (d : ℤ)
      (x y : Var) (hxy : x ≠ y)
      (hx : x ∉ Term.fvSet t) (hy : y ∉ Term.fvSet t)
      (hxΔ : x ∉ ctxVars Δ) (hyΔ : y ∉ ctxVars Δ) :
      Deriv chip Γ s (.tensor A B) →
      Deriv chip ((x, d, A) :: (y, d, B) :: Δ) (Term.open2 t (.fvar x) (.fvar y)) C →
      CtxValid (shiftCtx d Γ ++ Δ) →
      Deriv chip (shiftCtx d Γ ++ Δ) (.letPair s t) C
  | box {Γ : Ctx chip} {t : Term chip} {A : Ty chip} (d : ℤ) :
      Deriv chip Γ t A →
      Deriv chip (shiftCtx d Γ) (.box d t) (.box d A)
  | letBox {Γ Δ : Ctx chip} {s t : Term chip} {A B : Ty chip} (d e : ℤ)
      (x : Var) (hx : x ∉ Term.fvSet t) (hxΔ : x ∉ ctxVars Δ) :
      Deriv chip Γ s (.box d A) →
      Deriv chip ((x, e, A) :: Δ) (Term.open1 t (.fvar x)) B →
      CtxValid (shiftCtx (e - d) Γ ++ Δ) →
      Deriv chip (shiftCtx (e - d) Γ ++ Δ) (.letBox d s t) B

/-- Typing judgement `Γ ⊢ t : A` (`main.tex:77`, Figure 1). -/
@[expose] public def HasType (chip : QuantumChip.{u})
    (Γ : Ctx chip) (t : Term chip) (A : Ty chip) : Prop :=
  Nonempty (Deriv chip Γ t A)

namespace Deriv

/-- Height/size of a typing derivation (invariant under variable permutation). -/
@[expose] public def size {Γ : Ctx chip} {t : Term chip} {A : Ty chip} :
    Deriv chip Γ t A → ℕ
  | .exchange D => D.size + 1
  | .var _ _ => 1
  | .unit => 1
  | .letUnit _ Ds Dt _ => Ds.size + Dt.size + 1
  | .gate _ _ _ Ds _ => (∑ i, (Ds i).size) + 1
  | .pair Ds Dt _ => Ds.size + Dt.size + 1
  | .letPair _ _ _ _ _ _ _ _ Ds Dt _ => Ds.size + Dt.size + 1
  | .box _ Dt => Dt.size + 1
  | .letBox _ _ _ _ _ Ds Dt _ => Ds.size + Dt.size + 1

@[simp] lemma size_exchange {Γ Δ : Ctx chip} {e₁ e₂ : CtxEntry chip} {t : Term chip} {A : Ty chip}
    (D : Deriv chip (Γ ++ e₁ :: e₂ :: Δ) t A) : (Deriv.exchange D).size = D.size + 1 := rfl
@[simp] lemma size_var (x : Var) (A : Ty chip) : (Deriv.var (chip := chip) x A).size = 1 := rfl
@[simp] lemma size_unit : (Deriv.unit (chip := chip)).size = 1 := rfl
@[simp] lemma size_letUnit {Γ Δ : Ctx chip} {s t : Term chip} {A : Ty chip} (d : ℤ)
    (Ds : Deriv chip Γ s .unit) (Dt : Deriv chip Δ t A) (hv : CtxValid (shiftCtx d Γ ++ Δ)) :
    (Deriv.letUnit d Ds Dt hv).size = Ds.size + Dt.size + 1 := rfl
@[simp] lemma size_gate (g : chip.G) (Γs : Fin (chip.arity g) → Ctx chip)
    (ts : Fin (chip.arity g) → Term chip)
    (Ds : ∀ i, Deriv chip (Γs i) (ts i) (.qubit (chip.qubits g i)))
    (hv : CtxValid (concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Γs i))) :
    (Deriv.gate g Γs ts Ds hv).size = (∑ i, (Ds i).size) + 1 := rfl
@[simp] lemma size_pair {Γ Δ : Ctx chip} {s t : Term chip} {A B : Ty chip}
    (Ds : Deriv chip Γ s A) (Dt : Deriv chip Δ t B) (hv : CtxValid (Γ ++ Δ)) :
    (Deriv.pair Ds Dt hv).size = Ds.size + Dt.size + 1 := rfl
@[simp] lemma size_letPair {Γ Δ : Ctx chip} {s t : Term chip} {A B C : Ty chip}
    (d : ℤ) (x y : Var) (hxy : x ≠ y) (hx : x ∉ Term.fvSet t) (hy : y ∉ Term.fvSet t)
    (hxΔ : x ∉ ctxVars Δ) (hyΔ : y ∉ ctxVars Δ)
    (Ds : Deriv chip Γ s (.tensor A B))
    (Dt : Deriv chip ((x, d, A) :: (y, d, B) :: Δ) (Term.open2 t (.fvar x) (.fvar y)) C)
    (hv : CtxValid (shiftCtx d Γ ++ Δ)) :
    (Deriv.letPair d x y hxy hx hy hxΔ hyΔ Ds Dt hv).size = Ds.size + Dt.size + 1 := rfl
@[simp] lemma size_box {Γ : Ctx chip} {t : Term chip} {A : Ty chip} (d : ℤ)
    (Dt : Deriv chip Γ t A) : (Deriv.box d Dt).size = Dt.size + 1 := rfl
@[simp] lemma size_letBox {Γ Δ : Ctx chip} {s t : Term chip} {A B : Ty chip}
    (d e : ℤ) (x : Var) (hx : x ∉ Term.fvSet t) (hxΔ : x ∉ ctxVars Δ)
    (Ds : Deriv chip Γ s (.box d A))
    (Dt : Deriv chip ((x, e, A) :: Δ) (Term.open1 t (.fvar x)) B)
    (hv : CtxValid (shiftCtx (e - d) Γ ++ Δ)) :
    (Deriv.letBox d e x hx hxΔ Ds Dt hv).size = Ds.size + Dt.size + 1 := rfl

/-- Every derivable typing judgement has a well-formed context (distinct variable names). -/
lemma ctxValid {Γ : Ctx chip} {t : Term chip} {A : Ty chip} (D : Deriv chip Γ t A) :
    CtxValid Γ := by
  induction D with
  | exchange _ ih =>
    apply ctxValid_of_perm _ ih
    exact List.Perm.append_left _ (List.Perm.swap _ _ _)
  | var x A => simp [ctxValid_cons_iff]
  | unit => simp
  | letUnit _ _ _ hv => exact hv
  | gate _ _ _ _ hv => exact hv
  | pair _ _ hv => exact hv
  | letPair _ _ _ _ _ _ _ _ _ _ hv => exact hv
  | box d _ ih => exact (ctxValid_shiftCtx_iff d _).mpr ih
  | letBox _ _ _ _ _ _ _ hv => exact hv

/-- Every typable term is locally closed (`Term.LC`). -/
lemma lc {Γ : Ctx chip} {t : Term chip} {A : Ty chip} (D : Deriv chip Γ t A) :
    Term.LC t := by
  induction D with
  | exchange _ ih => exact ih
  | var _ _ => trivial
  | unit => trivial
  | letUnit _ _ _ _ ihs iht => exact ⟨ihs, iht⟩
  | gate _ _ _ _ _ ih => exact ih
  | pair _ _ _ ihs iht => exact ⟨ihs, iht⟩
  | letPair _ x y _ _ _ _ _ _ _ _ ihs iht =>
    refine ⟨ihs, ?_⟩
    have h1 : Term.LCAt 1 (Term.openRec 1 (.fvar y) _) := Term.lcAt_of_openRec iht
    exact Term.lcAt_of_openRec h1
  | box _ _ ih => exact ih
  | letBox _ _ _ _ _ _ _ _ ihs iht => exact ⟨ihs, Term.lcAt_of_openRec iht⟩

/-- Cast the context of a derivation along an equality. -/
@[expose] public def castCtx {Γ Γ' : Ctx chip} {t : Term chip} {A : Ty chip}
    (h : Γ = Γ') (D : Deriv chip Γ t A) : Deriv chip Γ' t A :=
  h ▸ D

/-- Cast the term of a derivation along an equality. -/
@[expose] public def castTerm {Γ : Ctx chip} {t t' : Term chip} {A : Ty chip}
    (h : t = t') (D : Deriv chip Γ t A) : Deriv chip Γ t' A :=
  h ▸ D

@[simp]
lemma size_castCtx {Γ Γ' : Ctx chip} {t : Term chip} {A : Ty chip}
    (h : Γ = Γ') (D : Deriv chip Γ t A) : (D.castCtx h).size = D.size := by
  subst h; rfl

@[simp]
lemma size_castTerm {Γ : Ctx chip} {t t' : Term chip} {A : Ty chip}
    (h : t = t') (D : Deriv chip Γ t A) : (D.castTerm h).size = D.size := by
  subst h; rfl

/-- Equivariance of typing derivations under bijective variable renamings `σ : Equiv.Perm Var`. -/
def rename (σ : Equiv.Perm Var) {Γ : Ctx chip} {t : Term chip} {A : Ty chip} :
    Deriv chip Γ t A → Deriv chip (renameCtx σ Γ) (Term.rename σ t) A
  | @exchange _ Γ₁ Γ₂ x y d e A B _ _ D =>
    let D' : Deriv chip (renameCtx σ Γ₁ ++ (σ x, d, A) :: (σ y, e, B) :: renameCtx σ Γ₂)
        (Term.rename σ _) _ :=
      (D.rename σ).castCtx (by simp [renameCtx_append, renameCtx_cons])
    (Deriv.exchange D').castCtx (by simp [renameCtx_append, renameCtx_cons])
  | .var x A => Deriv.var (σ x) A
  | .unit => .unit
  | .letUnit d Ds Dt hv =>
    let hv' : CtxValid (shiftCtx d (renameCtx σ _) ++ renameCtx σ _) := by
      simpa [renameCtx_append, renameCtx_shiftCtx] using
        ctxValid_renameCtx_of_injective σ.injective hv
    (Deriv.letUnit d (Ds.rename σ) (Dt.rename σ) hv').castCtx
      (by simp [renameCtx_append, renameCtx_shiftCtx])
  | .gate g Γs ts Ds hv =>
    let hv' : CtxValid (concatCtx fun i ↦
        shiftCtx (-(chip.duration g : ℤ)) (renameCtx σ (Γs i))) := by
      simpa [renameCtx_concatCtx, renameCtx_shiftCtx] using
        ctxValid_renameCtx_of_injective σ.injective hv
    (Deriv.gate g (fun i ↦ renameCtx σ (Γs i)) (fun i ↦ Term.rename σ (ts i))
      (fun i ↦ (Ds i).rename σ) hv').castCtx
      (by simp [renameCtx_concatCtx, renameCtx_shiftCtx])
  | .pair Ds Dt hv =>
    let hv' : CtxValid (renameCtx σ _ ++ renameCtx σ _) := by
      simpa [renameCtx_append] using ctxValid_renameCtx_of_injective σ.injective hv
    (Deriv.pair (Ds.rename σ) (Dt.rename σ) hv').castCtx (by simp [renameCtx_append])
  | .letPair d x y hxy hx hy hxΔ hyΔ Ds Dt hv =>
    let hxy' : σ x ≠ σ y := fun h ↦ hxy (σ.injective h)
    let hx' : σ x ∉ Term.fvSet (Term.rename σ _) :=
      Term.notMem_fvSet_rename_of_injective σ.injective hx
    let hy' : σ y ∉ Term.fvSet (Term.rename σ _) :=
      Term.notMem_fvSet_rename_of_injective σ.injective hy
    let hxΔ' : σ x ∉ ctxVars (renameCtx σ _) := by
      rw [ctxVars_renameCtx, List.mem_map]
      rintro ⟨z, hz, heq⟩; exact hxΔ (σ.injective heq ▸ hz)
    let hyΔ' : σ y ∉ ctxVars (renameCtx σ _) := by
      rw [ctxVars_renameCtx, List.mem_map]
      rintro ⟨z, hz, heq⟩; exact hyΔ (σ.injective heq ▸ hz)
    let hv' : CtxValid (shiftCtx d (renameCtx σ _) ++ renameCtx σ _) := by
      simpa [renameCtx_append, renameCtx_shiftCtx] using
        ctxValid_renameCtx_of_injective σ.injective hv
    let Dt' : Deriv chip ((σ x, d, _) :: (σ y, d, _) :: renameCtx σ _)
        (Term.open2 (Term.rename σ _) (.fvar (σ x)) (.fvar (σ y))) _ :=
      (Dt.rename σ).castTerm (by simp [Term.rename_open2])
    (Deriv.letPair d (σ x) (σ y) hxy' hx' hy' hxΔ' hyΔ' (Ds.rename σ) Dt' hv').castCtx
      (by simp [renameCtx_append, renameCtx_shiftCtx])
  | .box d Dt =>
    (Deriv.box d (Dt.rename σ)).castCtx (by simp [renameCtx_shiftCtx])
  | .letBox d e x hx hxΔ Ds Dt hv =>
    let hx' : σ x ∉ Term.fvSet (Term.rename σ _) :=
      Term.notMem_fvSet_rename_of_injective σ.injective hx
    let hxΔ' : σ x ∉ ctxVars (renameCtx σ _) := by
      rw [ctxVars_renameCtx, List.mem_map]
      rintro ⟨z, hz, heq⟩; exact hxΔ (σ.injective heq ▸ hz)
    let hv' : CtxValid (shiftCtx (e - d) (renameCtx σ _) ++ renameCtx σ _) := by
      simpa [renameCtx_append, renameCtx_shiftCtx] using
        ctxValid_renameCtx_of_injective σ.injective hv
    let Dt' : Deriv chip ((σ x, e, _) :: renameCtx σ _)
        (Term.open1 (Term.rename σ _) (.fvar (σ x))) _ :=
      (Dt.rename σ).castTerm (by simp [Term.rename_open1])
    (Deriv.letBox d e (σ x) hx' hxΔ' (Ds.rename σ) Dt' hv').castCtx
      (by simp [renameCtx_append, renameCtx_shiftCtx])

lemma size_rename (σ : Equiv.Perm Var) {Γ : Ctx chip} {t : Term chip} {A : Ty chip}
    (D : Deriv chip Γ t A) : (D.rename σ).size = D.size := by
  induction D with
  | exchange _ ih =>
    dsimp only [rename]
    rw [size_castCtx, size, size_castCtx, ih]
    rfl
  | var _ _ => rfl
  | unit => rfl
  | letUnit _ _ _ _ ihs iht =>
    dsimp only [rename, Term.rename_letUnit]
    rw [size_castCtx, size, ihs, iht]
    rfl
  | gate _ _ _ _ _ ih =>
    dsimp only [rename, Term.rename_gate]
    rw [size_castCtx, size]
    simp [size, ih]
  | pair _ _ _ ihs iht =>
    dsimp only [rename, Term.rename_pair]
    rw [size_castCtx, size, ihs, iht]
    rfl
  | letPair _ _ _ _ _ _ _ _ _ _ _ ihs iht =>
    dsimp only [rename, Term.rename_letPair]
    rw [size_castCtx, size, size]
    exact congrArg (· + 1) (congrArg₂ (· + ·) ihs ((size_castTerm _ _).trans iht))
  | box _ _ ih =>
    dsimp only [rename, Term.rename_box]
    rw [size_castCtx, size, ih]
    rfl
  | letBox _ _ _ _ _ _ _ _ ihs iht =>
    dsimp only [rename, Term.rename_letBox]
    rw [size_castCtx, size, size]
    exact congrArg (· + 1) (congrArg₂ (· + ·) ihs ((size_castTerm _ _).trans iht))

/-- Proposition 1 (`main.tex:247-249`, derivation form): if `Γ ⊢ t : A`, the multiset of free
variable occurrences in `t` is equal to the multiset of variables in `Γ` (so every variable in
`Γ` occurs free in `t` with multiplicity 1, and no other variable occurs free in `t`). -/
theorem fvMultiset_eq_ctxVars {Γ : Ctx chip} {t : Term chip} {A : Ty chip}
    (D : Deriv chip Γ t A) : Term.fvMultiset t = (ctxVars Γ : Multiset Var) := by
  induction D with
  | exchange _ ih =>
    rw [ih]
    exact Multiset.coe_eq_coe.mpr
      ((List.Perm.append_left _ (List.Perm.swap _ _ _)).map Prod.fst)
  | var x _ => simp
  | unit => simp
  | letUnit d _ _ _ ihs iht =>
    simp [ctxVars_append, ctxVars_shiftCtx, ihs, iht]
  | gate g Γs ts _ _ ih =>
    simp only [Term.fvMultiset_gate, ctxVars_concatCtx_coe, ctxVars_shiftCtx]
    exact Finset.sum_congr rfl fun i _ ↦ ih i
  | pair _ _ _ ihs iht =>
    simp [ctxVars_append, ihs, iht]
  | @letPair Γ Δ s t A B C d x y hxy hx hy hxΔ hyΔ _ _ _ ihs iht =>
    have hopen : Term.fvMultiset (Term.open2 t (.fvar x) (.fvar y)) =
        Term.fvMultiset t + Multiset.replicate (Term.bvarCount 1 t) y +
          Multiset.replicate (Term.bvarCount 0 t) x := by
      rw [Term.open2_eq]
      rw [Term.fvMultiset_openRec_fvar, Term.fvMultiset_openRec_fvar,
        Term.bvarCount_openRec_ne (by omega)]
    rw [hopen] at iht
    simp only [ctxVars_cons, ← Multiset.cons_coe] at iht
    have hx_not_fv : x ∉ Term.fvMultiset t := by rwa [Term.mem_fvMultiset_iff]
    have hy_not_fv : y ∉ Term.fvMultiset t := by rwa [Term.mem_fvMultiset_iff]
    have hx_not_Δ : x ∉ (ctxVars Δ : Multiset Var) := by simpa using hxΔ
    have hy_not_Δ : y ∉ (ctxVars Δ : Multiset Var) := by simpa using hyΔ
    have hcx : Multiset.count x (Term.fvMultiset t +
        Multiset.replicate (Term.bvarCount 1 t) y +
        Multiset.replicate (Term.bvarCount 0 t) x) =
        Multiset.count x (x ::ₘ y ::ₘ (ctxVars Δ : Multiset Var)) :=
      congrArg (Multiset.count x) iht
    have hb0 : Term.bvarCount 0 t = 1 := by
      simp only [Multiset.count_add, Multiset.count_eq_zero.mpr hx_not_fv, Multiset.count_replicate,
        Ne.symm hxy, ↓reduceIte, zero_add, Multiset.count_cons, Multiset.coe_count,
        hxy, List.count_eq_zero.mpr hxΔ] at hcx
      exact hcx
    have hcy : Multiset.count y (Term.fvMultiset t +
        Multiset.replicate (Term.bvarCount 1 t) y +
        Multiset.replicate (Term.bvarCount 0 t) x) =
        Multiset.count y (x ::ₘ y ::ₘ (ctxVars Δ : Multiset Var)) :=
      congrArg (Multiset.count y) iht
    have hb1 : Term.bvarCount 1 t = 1 := by
      simp only [Multiset.count_add, Multiset.count_eq_zero.mpr hy_not_fv, Multiset.count_replicate,
        hxy, ↓reduceIte, zero_add, add_zero, Multiset.count_cons, Multiset.coe_count,
        Ne.symm hxy, List.count_eq_zero.mpr hyΔ] at hcy
      exact hcy
    rw [hb0, hb1, Multiset.replicate_one, Multiset.replicate_one] at iht
    have hfv_t : Term.fvMultiset t = (ctxVars Δ : Multiset Var) := by
      have h1 : ({x} : Multiset Var) + ({y} + Term.fvMultiset t) =
          {x} + ({y} + (ctxVars Δ : Multiset Var)) := by
        simpa [Multiset.singleton_add, add_comm, add_left_comm, add_assoc] using iht
      exact add_left_cancel (add_left_cancel h1)
    simp [ctxVars_append, ctxVars_shiftCtx, ihs, hfv_t]
  | box _ _ ih =>
    simp [ctxVars_shiftCtx, ih]
  | @letBox Γ Δ s t A B d e x hx hxΔ _ _ _ ihs iht =>
    rw [Term.open1_eq, Term.fvMultiset_openRec_fvar] at iht
    simp only [ctxVars_cons, ← Multiset.cons_coe] at iht
    have hx_not_fv : x ∉ Term.fvMultiset t := by rwa [Term.mem_fvMultiset_iff]
    have hcx : Multiset.count x (Term.fvMultiset t +
        Multiset.replicate (Term.bvarCount 0 t) x) =
        Multiset.count x (x ::ₘ (ctxVars Δ : Multiset Var)) :=
      congrArg (Multiset.count x) iht
    have hb0 : Term.bvarCount 0 t = 1 := by
      simp only [Multiset.count_add, Multiset.count_eq_zero.mpr hx_not_fv, Multiset.count_replicate,
        ↓reduceIte, zero_add, Multiset.count_cons, Multiset.coe_count,
        List.count_eq_zero.mpr hxΔ] at hcx
      exact hcx
    rw [hb0, Multiset.replicate_one] at iht
    have hfv_t : Term.fvMultiset t = (ctxVars Δ : Multiset Var) := by
      have h1 : ({x} : Multiset Var) + Term.fvMultiset t = {x} + (ctxVars Δ : Multiset Var) := by
        simpa [Multiset.singleton_add, add_comm] using iht
      exact add_left_cancel h1
    simp [ctxVars_append, ctxVars_shiftCtx, ihs, hfv_t]

lemma fvSet_eq_ctxVarSet {Γ : Ctx chip} {t : Term chip} {A : Ty chip}
    (D : Deriv chip Γ t A) : Term.fvSet t = ctxVarSet Γ := by
  ext x
  rw [← Term.mem_fvMultiset_iff, D.fvMultiset_eq_ctxVars, mem_ctxVarSet_iff, Multiset.mem_coe]

/-- Qubit conservation: every derivable judgement `Γ ⊢ t : A` preserves the multiset of qubits. -/
lemma ctxQubits_eq_tyQubits {Γ : Ctx chip} {t : Term chip} {A : Ty chip}
    (D : Deriv chip Γ t A) : ctxQubits Γ = tyQubits A := by
  induction D with
  | exchange _ ih =>
    rw [← ih]
    exact ctxQubits_of_perm (List.Perm.append_left _ (List.Perm.swap _ _ _))
  | var _ _ => simp
  | unit => simp
  | letUnit _ _ _ _ ihs iht =>
    simp [ctxQubits_append, ctxQubits_shiftCtx, ihs, iht]
  | gate g Γs _ _ _ ih =>
    rw [ctxQubits_concatCtx, tyQubits_gateOutTy]
    have hsum : ∑ i : Fin (chip.arity g), ctxQubits (shiftCtx (-(chip.duration g : ℤ)) (Γs i)) =
        ∑ i : Fin (chip.arity g), ({chip.qubits g i} : Multiset chip.Q) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [ctxQubits_shiftCtx, ih i]
      rfl
    rw [hsum]
    have hfin : ∀ {n : ℕ} (f : Fin n → chip.Q),
        ∑ i : Fin n, ({f i} : Multiset chip.Q) = (List.ofFn f : Multiset chip.Q) := by
      intro n f
      induction n with
      | zero => simp
      | succ m ihm => simp [Fin.sum_univ_succ, List.ofFn_succ, ihm]
    exact hfin (chip.qubits g)
  | pair _ _ _ ihs iht => simp [ctxQubits_append, ihs, iht]
  | letPair _ _ _ _ _ _ _ _ _ _ _ ihs iht =>
    simp [ctxQubits_append, ctxQubits_shiftCtx, ihs] at iht ⊢
    simpa [ctxQubits_cons, add_assoc] using iht
  | box _ _ ih => simpa [ctxQubits_shiftCtx] using ih
  | letBox _ _ _ _ _ _ _ _ ihs iht =>
    simp [ctxQubits_append, ctxQubits_shiftCtx, ihs] at iht ⊢
    simpa [ctxQubits_cons] using iht

end Deriv

namespace HasType

lemma ctxValid {Γ : Ctx chip} {t : Term chip} {A : Ty chip} (h : HasType chip Γ t A) :
    CtxValid Γ :=
  h.elim Deriv.ctxValid

lemma lc {Γ : Ctx chip} {t : Term chip} {A : Ty chip} (h : HasType chip Γ t A) :
    Term.LC t :=
  h.elim Deriv.lc

lemma exchange {Γ₁ Γ₂ : Ctx chip} {x y : Var} {d e : ℤ} {A B C : Ty chip} {t : Term chip}
    (h : HasType chip (Γ₁ ++ (x, d, A) :: (y, e, B) :: Γ₂) t C) :
    HasType chip (Γ₁ ++ (y, e, B) :: (x, d, A) :: Γ₂) t C :=
  h.map Deriv.exchange

lemma permAppendLeft {Γ Δ : Ctx chip} (hp : Γ.Perm Δ) :
    ∀ {Γ₁ : Ctx chip} {t : Term chip} {A : Ty chip},
      HasType chip (Γ₁ ++ Γ) t A → HasType chip (Γ₁ ++ Δ) t A := by
  induction hp with
  | nil => intro _ _ _ h; exact h
  | @cons a l₁ l₂ _ ih =>
    intro Γ₁ t A h
    have h' : HasType chip ((Γ₁ ++ [a]) ++ l₁) t A := by simpa [List.append_assoc] using h
    simpa [List.append_assoc] using ih h'
  | swap x y l =>
    intro Γ₁ t A h
    exact HasType.exchange h
  | trans _ _ ih₁ ih₂ =>
    intro Γ₁ t A h
    exact ih₂ (ih₁ h)

lemma perm {Γ Δ : Ctx chip} {t : Term chip} {A : Ty chip}
    (hp : Γ.Perm Δ) (h : HasType chip Γ t A) : HasType chip Δ t A :=
  permAppendLeft (Γ₁ := []) hp h

lemma var (x : Var) (A : Ty chip) : HasType chip [(x, 0, A)] (.fvar x) A :=
  ⟨Deriv.var x A⟩

lemma unit : HasType chip [] .unit .unit :=
  ⟨Deriv.unit⟩

lemma letUnit {Γ Δ : Ctx chip} {s t : Term chip} {A : Ty chip} (d : ℤ)
    (hs : HasType chip Γ s .unit) (ht : HasType chip Δ t A)
    (hv : CtxValid (shiftCtx d Γ ++ Δ)) :
    HasType chip (shiftCtx d Γ ++ Δ) (.letUnit s t) A :=
  hs.elim fun Ds ↦ ht.elim fun Dt ↦ ⟨Deriv.letUnit d Ds Dt hv⟩

lemma gate (g : chip.G) (Γs : Fin (chip.arity g) → Ctx chip)
    (ts : Fin (chip.arity g) → Term chip)
    (h : ∀ i, HasType chip (Γs i) (ts i) (.qubit (chip.qubits g i)))
    (hv : CtxValid (concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Γs i))) :
    HasType chip (concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Γs i))
      (.gate g ts) (gateOutTy g) :=
  ⟨Deriv.gate g Γs ts (fun i ↦ Classical.choice (h i)) hv⟩

lemma pair {Γ Δ : Ctx chip} {s t : Term chip} {A B : Ty chip}
    (hs : HasType chip Γ s A) (ht : HasType chip Δ t B) (hv : CtxValid (Γ ++ Δ)) :
    HasType chip (Γ ++ Δ) (.pair s t) (.tensor A B) :=
  hs.elim fun Ds ↦ ht.elim fun Dt ↦ ⟨Deriv.pair Ds Dt hv⟩

lemma letPair {Γ Δ : Ctx chip} {s t : Term chip} {A B C : Ty chip} (d : ℤ)
    (x y : Var) (hxy : x ≠ y)
    (hx : x ∉ Term.fvSet t) (hy : y ∉ Term.fvSet t)
    (hxΔ : x ∉ ctxVars Δ) (hyΔ : y ∉ ctxVars Δ)
    (hs : HasType chip Γ s (.tensor A B))
    (ht : HasType chip ((x, d, A) :: (y, d, B) :: Δ) (Term.open2 t (.fvar x) (.fvar y)) C)
    (hv : CtxValid (shiftCtx d Γ ++ Δ)) :
    HasType chip (shiftCtx d Γ ++ Δ) (.letPair s t) C :=
  hs.elim fun Ds ↦ ht.elim fun Dt ↦ ⟨Deriv.letPair d x y hxy hx hy hxΔ hyΔ Ds Dt hv⟩

lemma box {Γ : Ctx chip} {t : Term chip} {A : Ty chip} (d : ℤ)
    (ht : HasType chip Γ t A) : HasType chip (shiftCtx d Γ) (.box d t) (.box d A) :=
  ht.map (Deriv.box d)

lemma letBox {Γ Δ : Ctx chip} {s t : Term chip} {A B : Ty chip} (d e : ℤ)
    (x : Var) (hx : x ∉ Term.fvSet t) (hxΔ : x ∉ ctxVars Δ)
    (hs : HasType chip Γ s (.box d A))
    (ht : HasType chip ((x, e, A) :: Δ) (Term.open1 t (.fvar x)) B)
    (hv : CtxValid (shiftCtx (e - d) Γ ++ Δ)) :
    HasType chip (shiftCtx (e - d) Γ ++ Δ) (.letBox d s t) B :=
  hs.elim fun Ds ↦ ht.elim fun Dt ↦ ⟨Deriv.letBox d e x hx hxΔ Ds Dt hv⟩

lemma rename (σ : Equiv.Perm Var) {Γ : Ctx chip} {t : Term chip} {A : Ty chip}
    (h : HasType chip Γ t A) : HasType chip (renameCtx σ Γ) (Term.rename σ t) A :=
  h.map (Deriv.rename σ)

/-- Proposition 1 (`main.tex:247-249`): if `Γ ⊢ t : A`, the multiset of free variables of `t`
equals the multiset of variables in `Γ` (every variable in `Γ` occurs free exactly once). -/
theorem fvMultiset_eq_ctxVars {Γ : Ctx chip} {t : Term chip} {A : Ty chip}
    (h : HasType chip Γ t A) : Term.fvMultiset t = (ctxVars Γ : Multiset Var) :=
  h.elim Deriv.fvMultiset_eq_ctxVars

/-- Set form of Proposition 1 (`main.tex:247-249`): the free variables of `t` are exactly
the variables declared in `Γ`. -/
theorem fvSet_eq_ctxVarSet {Γ : Ctx chip} {t : Term chip} {A : Ty chip}
    (h : HasType chip Γ t A) : Term.fvSet t = ctxVarSet Γ :=
  h.elim Deriv.fvSet_eq_ctxVarSet

/-- Every variable in `Γ` occurs free with multiplicity `1` in `t`, and no other variable does. -/
theorem fvCount_eq_one_iff {Γ : Ctx chip} {t : Term chip} {A : Ty chip}
    (h : HasType chip Γ t A) (x : Var) :
    Multiset.count x (Term.fvMultiset t) = if x ∈ ctxVars Γ then 1 else 0 := by
  rw [h.fvMultiset_eq_ctxVars, Multiset.coe_count]
  by_cases hx : x ∈ ctxVars Γ
  · simp [hx, List.Nodup.count h.ctxValid]
  · simp [hx, List.count_eq_zero.mpr hx]

/-- Qubit conservation for `HasType`. -/
theorem ctxQubits_eq_tyQubits {Γ : Ctx chip} {t : Term chip} {A : Ty chip}
    (h : HasType chip Γ t A) : ctxQubits Γ = tyQubits A :=
  h.elim Deriv.ctxQubits_eq_tyQubits

lemma mkLetPair {Γ Δ : Ctx chip} {s t : Term chip} {A B C : Ty chip} (d : ℤ)
    {x y : Var} (hxy : x ≠ y)
    (hs : HasType chip Γ s (.tensor A B))
    (ht : HasType chip ((x, d, A) :: (y, d, B) :: Δ) t C)
    (hv : CtxValid (shiftCtx d Γ ++ Δ)) :
    HasType chip (shiftCtx d Γ ++ Δ) (Term.mkLetPair x y s t) C := by
  have hxΔ : x ∉ ctxVars Δ := by
    have hv' := ht.ctxValid
    rw [ctxValid_cons_iff, ctxVars_cons, List.mem_cons, not_or] at hv'
    exact hv'.1.2
  have hyΔ : y ∉ ctxVars Δ := by
    have hv' := ht.ctxValid
    rw [ctxValid_cons_iff, ctxValid_cons_iff] at hv'
    exact hv'.2.1
  have hx : x ∉ Term.fvSet (Term.closeRec 1 y (Term.closeRec 0 x t)) :=
    fun h ↦ Term.notMem_fvSet_closeRec 0 x t (Term.fvSet_closeRec_subset 1 y _ h)
  have hy : y ∉ Term.fvSet (Term.closeRec 1 y (Term.closeRec 0 x t)) :=
    Term.notMem_fvSet_closeRec 1 y _
  refine HasType.letPair d x y hxy hx hy hxΔ hyΔ hs ?_ hv
  rwa [Term.open2_close2_self ht.lc]

lemma mkLetBox {Γ Δ : Ctx chip} {s t : Term chip} {A B : Ty chip} (d e : ℤ)
    {x : Var} (hs : HasType chip Γ s (.box d A))
    (ht : HasType chip ((x, e, A) :: Δ) t B)
    (hv : CtxValid (shiftCtx (e - d) Γ ++ Δ)) :
    HasType chip (shiftCtx (e - d) Γ ++ Δ) (Term.mkLetBox d x s t) B := by
  have hxΔ : x ∉ ctxVars Δ := (ctxValid_cons_iff.mp ht.ctxValid).1
  have hx : x ∉ Term.fvSet (Term.closeRec 0 x t) := Term.notMem_fvSet_closeRec 0 x t
  refine HasType.letBox d e x hx hxΔ hs ?_ hv
  rw [Term.open1_eq, Term.openRec_closeRec_self ht.lc]
  exact ht

private lemma split_shiftCtx {d : ℤ} {Γ Δ₁ Δ₂ : Ctx chip} {x : Var} {e : ℤ} {A : Ty chip}
    (h : shiftCtx d Γ = Δ₁ ++ (x, e, A) :: Δ₂) :
    ∃ Γ₁ Γ₂ : Ctx chip,
      Γ = Γ₁ ++ (x, e - d, A) :: Γ₂ ∧
      shiftCtx d Γ₁ = Δ₁ ∧ shiftCtx d Γ₂ = Δ₂ := by
  have hlen : Γ.length = (Δ₁ ++ (x, e, A) :: Δ₂).length := by
    simpa using congrArg List.length h
  have htake : shiftCtx d (Γ.take Δ₁.length) = Δ₁ := by
    have := congrArg (List.take Δ₁.length) h
    simpa [shiftCtx_take] using this
  have hdrop : shiftCtx d (Γ.drop Δ₁.length) = (x, e, A) :: Δ₂ := by
    have := congrArg (List.drop Δ₁.length) h
    simpa [shiftCtx_drop] using this
  cases hd : Γ.drop Δ₁.length with
  | nil => simp [hd] at hdrop
  | cons p Γ₂ =>
    rcases p with ⟨x', e', A'⟩
    simp only [hd, shiftCtx_cons, List.cons.injEq, Prod.mk.injEq] at hdrop
    rcases hdrop with ⟨⟨rfl, he, rfl⟩, hΓ₂⟩
    have he' : e' = e - d := by omega
    subst he'
    refine ⟨Γ.take Δ₁.length, Γ₂, ?_, htake, hΓ₂⟩
    rw [← hd, List.take_append_drop]

private lemma split_append_entry {Γ Δ Δ₁ Δ₂ : Ctx chip} {e : CtxEntry chip}
    (h : Γ ++ Δ = Δ₁ ++ e :: Δ₂) :
    (∃ Γ₂, Γ = Δ₁ ++ e :: Γ₂ ∧ Δ₂ = Γ₂ ++ Δ) ∨
    (∃ Δ₁', Δ₁ = Γ ++ Δ₁' ∧ Δ = Δ₁' ++ e :: Δ₂) := by
  rcases List.append_eq_append_iff.mp h with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · exact Or.inr ⟨as, h1, h2⟩
  · cases bs with
    | nil =>
      simp only [List.append_nil] at h1
      simp only [List.nil_append] at h2
      exact Or.inr ⟨[], by simpa using h1.symm, h2.symm⟩
    | cons b bs' =>
      simp only [List.cons_append, List.cons.injEq] at h2
      rcases h2 with ⟨rfl, rfl⟩
      exact Or.inl ⟨bs', h1, rfl⟩

private lemma subst_mid_aux :
    ∀ (n : ℕ) {Γ Δ₁ Δ₂ : Ctx chip} {x : Var} {d : ℤ} {A B : Ty chip} {s t : Term chip},
      Deriv chip Γ s A →
      ∀ (Dt : Deriv chip (Δ₁ ++ (x, d, A) :: Δ₂) t B),
      Dt.size ≤ n →
      CtxValid (Δ₁ ++ shiftCtx d Γ ++ Δ₂) →
      HasType chip (Δ₁ ++ shiftCtx d Γ ++ Δ₂) (Term.subst t x s) B := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Γ Δ₁ Δ₂ x d A B s t Ds Dt hsz hv
    generalize hctx : Δ₁ ++ (x, d, A) :: Δ₂ = Θ at Dt
    cases Dt with
    | @exchange Γ₁ Γ₂ y z dy dz Ay Az _ _ D' =>
      have hsz' : D'.size < n := by simp only [Deriv.size] at hsz; omega
      have hperm_Θ : (Γ₁ ++ (y, dy, Ay) :: (z, dz, Az) :: Γ₂).Perm
          (Δ₁ ++ (x, d, A) :: Δ₂) := by
        rw [hctx]
        exact List.Perm.append_left _ (List.Perm.swap _ _ _)
      have hmem : (x, d, A) ∈ Γ₁ ++ (y, dy, Ay) :: (z, dz, Az) :: Γ₂ :=
        hperm_Θ.symm.mem_iff.mp (by simp)
      rcases List.append_of_mem hmem with ⟨L₁, L₂, hL⟩
      have hperm_rest : (L₁ ++ L₂).Perm (Δ₁ ++ Δ₂) := by
        have h1 : ((x, d, A) :: (L₁ ++ L₂)).Perm ((x, d, A) :: (Δ₁ ++ Δ₂)) := by
          have ha : (L₁ ++ (x, d, A) :: L₂).Perm ((x, d, A) :: (L₁ ++ L₂)) :=
            List.perm_middle
          have hb : (Δ₁ ++ (x, d, A) :: Δ₂).Perm ((x, d, A) :: (Δ₁ ++ Δ₂)) :=
            List.perm_middle
          exact ha.symm.trans (hL ▸ hperm_Θ.trans hb)
        exact h1.cons_inv
      have hperm_sub : (L₁ ++ shiftCtx d Γ ++ L₂).Perm (Δ₁ ++ shiftCtx d Γ ++ Δ₂) := by
        have ha : (L₁ ++ shiftCtx d Γ ++ L₂).Perm (shiftCtx d Γ ++ (L₁ ++ L₂)) := by
          simpa [List.append_assoc] using
            (List.perm_append_comm (l₁ := L₁) (l₂ := shiftCtx d Γ)).append_right L₂
        have hb : (Δ₁ ++ shiftCtx d Γ ++ Δ₂).Perm (shiftCtx d Γ ++ (Δ₁ ++ Δ₂)) := by
          simpa [List.append_assoc] using
            (List.perm_append_comm (l₁ := Δ₁) (l₂ := shiftCtx d Γ)).append_right Δ₂
        exact ha.trans ((hperm_rest.append_left _).trans hb.symm)
      have hv' : CtxValid (L₁ ++ shiftCtx d Γ ++ L₂) :=
        ctxValid_of_perm hperm_sub.symm hv
      let D'' := D'.castCtx hL
      have hsz'' : D''.size < n := by simpa only [D'', Deriv.size_castCtx] using hsz'
      exact (ih D''.size hsz'' Ds D'' le_rfl hv').perm hperm_sub
    | var y A' =>
      cases Δ₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hctx
        rcases hctx with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
        rw [List.nil_append, List.append_nil, shiftCtx_zero]
        simp only [Term.subst_fvar, ↓reduceIte]
        exact ⟨Ds⟩
      | cons a l =>
        simp only [List.cons_append, List.cons.injEq] at hctx
        have hlen := congrArg List.length hctx.2
        simp at hlen
    | unit =>
      cases Δ₁ <;> simp at hctx
    | @letUnit Γs Δt s' t' _ d' Ds' Dt' hv_let =>
      have hsz_s : Ds'.size < n := by simp only [Deriv.size] at hsz; omega
      have hsz_t : Dt'.size < n := by simp only [Deriv.size] at hsz; omega
      rcases split_append_entry hctx.symm with ⟨Γ₂, hΓs, rfl⟩ | ⟨Δ₁', rfl, hΔt⟩
      · rcases split_shiftCtx hΓs with ⟨L₁, L₂, rfl, rfl, rfl⟩
        have hx_not_t : x ∉ Term.fvSet t' := by
          rw [Dt'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          have hdisj := (ctxValid_append_iff.mp hv_let).2.2 x
          exact hdisj (by simp [hΓs])
        have hv_sub : CtxValid (L₁ ++ shiftCtx (d - d') Γ ++ L₂) := by
          have hv1 : CtxValid (shiftCtx d' L₁ ++ shiftCtx d Γ ++ shiftCtx d' L₂) :=
            ctxValid_append_left (Δ := Δt) (by simpa only [← List.append_assoc] using hv)
          have hshift : shiftCtx d' (L₁ ++ shiftCtx (d - d') Γ ++ L₂) =
              shiftCtx d' L₁ ++ shiftCtx d Γ ++ shiftCtx d' L₂ := by
            simp only [shiftCtx_append, shiftCtx_add]
            congr 2; congr 1; omega
          exact (ctxValid_shiftCtx_iff d' _).mp (hshift ▸ hv1)
        have ih_s := ih Ds'.size hsz_s Ds Ds' le_rfl hv_sub
        have hshift_eq : shiftCtx d' (L₁ ++ shiftCtx (d - d') Γ ++ L₂) ++ Δt =
            shiftCtx d' L₁ ++ shiftCtx d Γ ++ (shiftCtx d' L₂ ++ Δt) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]
          congr 2; congr 1; omega
        rw [Term.subst_letUnit, Term.subst_eq_of_notMem hx_not_t]
        rw [← hshift_eq] at hv ⊢
        exact HasType.letUnit d' ih_s ⟨Dt'⟩ hv
      · have hx_not_s : x ∉ Term.fvSet s' := by
          rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hx
          have hdisj := (ctxValid_append_iff.mp hv_let).2.2 x (by simpa using hx)
          exact hdisj (by simp [hΔt])
        have hv_t : CtxValid (Δ₁' ++ shiftCtx d Γ ++ Δ₂) := by
          have := ctxValid_append_right (Γ := shiftCtx d' Γs)
            (by simpa [List.append_assoc] using hv)
          simpa [List.append_assoc] using this
        let Dt'' := Dt'.castCtx hΔt
        have hsz_t' : Dt''.size < n := by simpa [Dt''] using hsz_t
        have ih_t := ih Dt''.size hsz_t' Ds Dt'' le_rfl hv_t
        rw [Term.subst_letUnit, Term.subst_eq_of_notMem hx_not_s]
        simpa [List.append_assoc] using HasType.letUnit d' ⟨Ds'⟩ ih_t (by
          simpa [List.append_assoc] using hv)
    | @gate g Γs ts Ds' hv_gate =>
      rcases split_concatCtx hctx.symm with ⟨i₀, L₁, L₂, hi₀, hupd⟩
      rcases split_shiftCtx hi₀ with ⟨M₁, M₂, hΓi₀, hM₁, hM₂⟩
      have hsz_i₀ : (Ds' i₀).size < n := by
        simp only [Deriv.size] at hsz
        have hle : (Ds' i₀).size ≤ ∑ i, (Ds' i).size :=
          Finset.single_le_sum (f := fun i ↦ (Ds' i).size) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i₀)
        omega
      let dg : ℤ := -(chip.duration g : ℤ)
      let Γs' : Fin (chip.arity g) → Ctx chip :=
        Function.update Γs i₀ (M₁ ++ shiftCtx (d - dg) Γ ++ M₂)
      have hconcat_eq : (concatCtx fun i ↦ shiftCtx dg (Γs' i)) =
          Δ₁ ++ shiftCtx d Γ ++ Δ₂ := by
        have hfun : (fun i ↦ shiftCtx dg (Γs' i)) =
            Function.update (fun i ↦ shiftCtx dg (Γs i)) i₀ (L₁ ++ shiftCtx d Γ ++ L₂) := by
          funext i
          by_cases hi : i = i₀
          · subst hi
            simp only [Γs', Function.update_self, shiftCtx_append, shiftCtx_add]
            rw [hM₁, hM₂]
            congr 2; congr 1; omega
          · simp [Γs', Function.update_of_ne hi]
        rw [hfun]
        exact hupd (shiftCtx d Γ)
      have hv_i₀ : CtxValid (M₁ ++ shiftCtx (d - dg) Γ ++ M₂) := by
        have hv_all : CtxValid (concatCtx fun i ↦ shiftCtx dg (Γs' i)) := hconcat_eq ▸ hv
        have hsub : CtxValid (shiftCtx dg (Γs' i₀)) := by
          have hnodup : (ctxVars (concatCtx fun i ↦ shiftCtx dg (Γs' i))).Nodup := hv_all
          rw [ctxVars_concatCtx, List.nodup_flatten] at hnodup
          exact hnodup.1 (ctxVars (shiftCtx dg (Γs' i₀)))
            (List.mem_ofFn.mpr ⟨i₀, rfl⟩)
        rw [ctxValid_shiftCtx_iff] at hsub
        simpa [Γs'] using hsub
      let Ds_i₀ : Deriv chip (M₁ ++ (x, d - dg, A) :: M₂) (ts i₀) (.qubit (chip.qubits g i₀)) :=
        (Ds' i₀).castCtx hΓi₀
      have hsz_i₀' : Ds_i₀.size < n := by
        simpa only [Ds_i₀, Deriv.size_castCtx] using hsz_i₀
      have ih_i₀ : HasType chip (M₁ ++ shiftCtx (d - dg) Γ ++ M₂)
          (Term.subst (ts i₀) x s) (.qubit (chip.qubits g i₀)) :=
        ih Ds_i₀.size hsz_i₀' Ds Ds_i₀ le_rfl hv_i₀
      have hts_eq : (fun i ↦ Term.subst (ts i) x s) =
          Function.update ts i₀ (Term.subst (ts i₀) x s) := by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp
        · simp only [Function.update_of_ne hi]
          apply Term.subst_eq_of_notMem
          rw [(Ds' i).fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hxi
          have hnodup : (ctxVars (concatCtx fun j ↦ shiftCtx dg (Γs j))).Nodup := hv_gate
          rw [ctxVars_concatCtx, List.nodup_flatten] at hnodup
          have hpw := hnodup.2
          have hdisj : List.Disjoint (ctxVars (shiftCtx dg (Γs i)))
              (ctxVars (shiftCtx dg (Γs i₀))) := by
            rw [List.pairwise_iff_get] at hpw
            by_cases hlt : i.val < i₀.val
            · have hget := hpw ⟨i.val, by simp⟩ ⟨i₀.val, by simp⟩ (by simpa using hlt)
              simpa [List.get_ofFn] using hget
            · have hgt : i₀.val < i.val := by omega
              have hget := hpw ⟨i₀.val, by simp⟩ ⟨i.val, by simp⟩ (by simpa using hgt)
              exact (by simpa [List.get_ofFn] using hget : List.Disjoint _ _).symm
          have hx_in_i : x ∈ ctxVars (shiftCtx dg (Γs i)) := by simpa using hxi
          have hx_in_i₀ : x ∈ ctxVars (shiftCtx dg (Γs i₀)) := by
            rw [hi₀]; simp
          exact hdisj hx_in_i hx_in_i₀
      rw [Term.subst_gate, hts_eq, ← hconcat_eq]
      apply HasType.gate g Γs' (Function.update ts i₀ (Term.subst (ts i₀) x s))
      · intro i
        by_cases hi : i = i₀
        · subst hi; simpa [Γs'] using ih_i₀
        · simp only [Γs', Function.update_of_ne hi]; exact ⟨Ds' i⟩
      · exact hconcat_eq ▸ hv
    | @pair Γs Δt s' t' As Bt Ds' Dt' hv_pair =>
      have hsz_s : Ds'.size < n := by simp only [Deriv.size] at hsz; omega
      have hsz_t : Dt'.size < n := by simp only [Deriv.size] at hsz; omega
      rcases split_append_entry hctx.symm with ⟨Γ₂, rfl, rfl⟩ | ⟨Δ₁', rfl, rfl⟩
      · have hx_not_t : x ∉ Term.fvSet t' := by
          rw [Dt'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          exact (ctxValid_append_iff.mp hv_pair).2.2 x (by simp)
        have hv_s : CtxValid (Δ₁ ++ shiftCtx d Γ ++ Γ₂) :=
          ctxValid_append_left (Δ := Δt) (by simpa only [← List.append_assoc] using hv)
        have ih_s := ih Ds'.size hsz_s Ds Ds' le_rfl hv_s
        rw [Term.subst_pair, Term.subst_eq_of_notMem hx_not_t]
        simpa [List.append_assoc] using HasType.pair ih_s ⟨Dt'⟩ (by
          simpa [List.append_assoc] using hv)
      · have hx_not_s : x ∉ Term.fvSet s' := by
          rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hx
          exact (ctxValid_append_iff.mp hv_pair).2.2 x hx (by simp)
        have hv_t : CtxValid (Δ₁' ++ shiftCtx d Γ ++ Δ₂) := by
          have := ctxValid_append_right (Γ := Γs) (by simpa [List.append_assoc] using hv)
          simpa [List.append_assoc] using this
        have ih_t := ih Dt'.size hsz_t Ds Dt' le_rfl hv_t
        rw [Term.subst_pair, Term.subst_eq_of_notMem hx_not_s]
        simpa [List.append_assoc] using HasType.pair ⟨Ds'⟩ ih_t (by
          simpa [List.append_assoc] using hv)
    | @letPair Γs Δt s' t' A' B' C' d' y z hyz hy hz hyΔ hzΔ Ds' Dt' hv_lp =>
      have hsz_s : Ds'.size < n := by simp only [Deriv.size] at hsz; omega
      have hsz_t : Dt'.size < n := by simp only [Deriv.size] at hsz; omega
      rcases split_append_entry hctx.symm with ⟨Γ₂, hΓs, rfl⟩ | ⟨Δ₁', rfl, hΔt⟩
      · rcases split_shiftCtx hΓs with ⟨L₁, L₂, rfl, rfl, rfl⟩
        have hx_not_t : x ∉ Term.fvSet t' := by
          intro hxt
          have hmem : x ∈ Term.fvSet (Term.open2 t' (.fvar y) (.fvar z)) := by
            rw [← Term.mem_fvMultiset_iff] at hxt ⊢
            rw [Term.open2_eq]
            rw [Term.fvMultiset_openRec_fvar, Term.fvMultiset_openRec_fvar]
            exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hxt)))
          rw [Dt'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff] at hmem
          simp only [ctxVars_cons, List.mem_cons] at hmem
          have hx_in_Γs : x ∈ ctxVars (shiftCtx d' (L₁ ++ (x, d - d', A) :: L₂)) := by
            rw [hΓs]; simp
          have hx_not_Δt : x ∉ ctxVars Δt := (ctxValid_append_iff.mp hv_lp).2.2 x hx_in_Γs
          rcases hmem with rfl | rfl | hxΔt
          · exact hy hxt
          · exact hz hxt
          · exact hx_not_Δt hxΔt
        have hv_sub : CtxValid (L₁ ++ shiftCtx (d - d') Γ ++ L₂) := by
          have hv1 : CtxValid (shiftCtx d' L₁ ++ shiftCtx d Γ ++ shiftCtx d' L₂) :=
            ctxValid_append_left (Δ := Δt) (by simpa only [← List.append_assoc] using hv)
          have hshift : shiftCtx d' (L₁ ++ shiftCtx (d - d') Γ ++ L₂) =
              shiftCtx d' L₁ ++ shiftCtx d Γ ++ shiftCtx d' L₂ := by
            simp only [shiftCtx_append, shiftCtx_add]; congr 2; congr 1; omega
          exact (ctxValid_shiftCtx_iff d' _).mp (hshift ▸ hv1)
        have ih_s := ih Ds'.size hsz_s Ds Ds' le_rfl hv_sub
        have hshift_eq : shiftCtx d' (L₁ ++ shiftCtx (d - d') Γ ++ L₂) ++ Δt =
            shiftCtx d' L₁ ++ shiftCtx d Γ ++ (shiftCtx d' L₂ ++ Δt) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]
          congr 2; congr 1; omega
        rw [Term.subst_letPair, Term.subst_eq_of_notMem hx_not_t]
        rw [← hshift_eq] at hv ⊢
        exact HasType.letPair d' y z hyz hy hz hyΔ hzΔ ih_s ⟨Dt'⟩ hv
      · have hx_not_s : x ∉ Term.fvSet s' := by
          rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hx
          exact (ctxValid_append_iff.mp hv_lp).2.2 x (by simpa using hx) (by simp [hΔt])
        -- Pick two fresh binders `y', z'` avoiding all variables in scope
        let avoid : Finset Var :=
          Term.fvSet t' ∪ ctxVarSet Δt ∪ ctxVarSet Γ ∪ {x, y, z} ∪
            ctxVarSet (Δ₁' ++ shiftCtx d Γ ++ Δ₂)
        let y' : Var := freshVar avoid
        have hy'_not : y' ∉ avoid := freshVar_notMem avoid
        let z' : Var := freshVar (insert y' avoid)
        have hz'_not : z' ∉ insert y' avoid := freshVar_notMem (insert y' avoid)
        have hy'z' : y' ≠ z' := fun heq ↦ hz'_not (by simp [heq])
        have hy'_ne_y : y' ≠ y := fun heq ↦ hy'_not (by simp [avoid, heq])
        have hy'_ne_z : y' ≠ z := fun heq ↦ hy'_not (by simp [avoid, heq])
        have hz'_ne_y : z' ≠ y := fun heq ↦ hz'_not (by simp [avoid, heq])
        have hz'_ne_z : z' ≠ z := fun heq ↦ hz'_not (by simp [avoid, heq])
        have hy'_ne_x : y' ≠ x := fun heq ↦ hy'_not (by simp [avoid, heq])
        have hz'_ne_x : z' ≠ x := fun heq ↦ hz'_not (by simp [avoid, heq])
        let σ : Equiv.Perm Var := (Equiv.swap y y').trans (Equiv.swap z z')
        have hσ_y : σ y = y' := by
          simp [σ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hy'_ne_z hy'z']
        have hσ_z : σ z = z' := by
          simp [σ, Equiv.swap_apply_of_ne_of_ne hyz.symm hy'_ne_z.symm, Equiv.swap_apply_left]
        have hσ_fix : ∀ w, w ≠ y → w ≠ z → w ≠ y' → w ≠ z' → σ w = w := by
          intro w hwy hwz hwy' hwz'
          simp [σ, Equiv.swap_apply_of_ne_of_ne hwy hwy', Equiv.swap_apply_of_ne_of_ne hwz hwz']
        have hσ_t' : Term.rename σ t' = t' := by
          apply Term.rename_eq_self
          intro w hw
          exact hσ_fix w (fun h ↦ hy (h ▸ hw)) (fun h ↦ hz (h ▸ hw))
            (fun h ↦ hy'_not (by simp [avoid, h ▸ hw]))
            (fun h ↦ hz'_not (by simp [avoid, h ▸ hw]))
        have hσ_Δt : renameCtx σ Δt = Δt := by
          apply renameCtx_eq_self
          intro w hw
          exact hσ_fix w (fun h ↦ hyΔ (h ▸ hw)) (fun h ↦ hzΔ (h ▸ hw))
            (fun h ↦ hy'_not (by simp [avoid, h ▸ hw]))
            (fun h ↦ hz'_not (by simp [avoid, h ▸ hw]))
        let Dt_ren : Deriv chip (((y', d', A') :: (z', d', B') :: Δ₁') ++ (x, d, A) :: Δ₂)
            (Term.open2 t' (.fvar y') (.fvar z')) B :=
          ((Dt'.rename σ).castCtx (by
            rw [renameCtx_cons, renameCtx_cons, hσ_y, hσ_z, hσ_Δt, hΔt]; rfl)).castTerm
            (by rw [Term.rename_open2, Term.rename_fvar, Term.rename_fvar, hσ_y, hσ_z, hσ_t'])
        have hsz_ren : Dt_ren.size < n := by
          simpa only [Dt_ren, Deriv.size_castTerm, Deriv.size_castCtx,
            Deriv.size_rename] using hsz_t
        have hy'_not_sub : y' ∉ ctxVars (Δ₁' ++ shiftCtx d Γ ++ Δ₂) := fun h ↦
          hy'_not (Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr h))
        have hz'_not_sub : z' ∉ ctxVars (Δ₁' ++ shiftCtx d Γ ++ Δ₂) := fun h ↦
          hz'_not (Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr h)))
        have hv_t_new : CtxValid (((y', d', A') :: (z', d', B') :: Δ₁') ++ shiftCtx d Γ ++ Δ₂) := by
          have hv_sub : CtxValid (Δ₁' ++ shiftCtx d Γ ++ Δ₂) := by
            have := ctxValid_append_right (Γ := shiftCtx d' Γs)
              (by simpa [List.append_assoc] using hv)
            simpa [List.append_assoc] using this
          simp only [List.cons_append]
          rw [ctxValid_cons_iff, ctxValid_cons_iff]
          exact ⟨by simpa [ctxVars_cons, hy'z'] using hy'_not_sub, hz'_not_sub, hv_sub⟩
        have ih_t := ih Dt_ren.size hsz_ren Ds Dt_ren le_rfl hv_t_new
        have hsub_open : Term.subst (Term.open2 t' (.fvar y') (.fvar z')) x s =
            Term.open2 (Term.subst t' x s) (.fvar y') (.fvar z') :=
          Term.subst_open2_var hy'_ne_x.symm hz'_ne_x.symm Ds.lc
        rw [hsub_open] at ih_t
        have hy'_not_sub_t : y' ∉ Term.fvSet (Term.subst t' x s) :=
          Term.notMem_fvSet_subst (fun _ ↦ fun h ↦ hy'_not (by simp [avoid, h]))
            (by rw [Ds.fvSet_eq_ctxVarSet]; exact fun h ↦ hy'_not (by simp [avoid, h]))
        have hz'_not_sub_t : z' ∉ Term.fvSet (Term.subst t' x s) :=
          Term.notMem_fvSet_subst (fun _ ↦ fun h ↦ hz'_not (by simp [avoid, h]))
            (by rw [Ds.fvSet_eq_ctxVarSet]; exact fun h ↦ hz'_not (by simp [avoid, h]))
        rw [Term.subst_letPair, Term.subst_eq_of_notMem hx_not_s]
        simpa [List.append_assoc] using
          HasType.letPair d' y' z' hy'z' hy'_not_sub_t hz'_not_sub_t
            hy'_not_sub hz'_not_sub ⟨Ds'⟩ (by simpa [List.append_assoc] using ih_t)
            (by simpa [List.append_assoc] using hv)
    | @box Γ' t' A' d' Dt' =>
      have hsz' : Dt'.size < n := by simp only [Deriv.size] at hsz; omega
      rcases split_shiftCtx hctx.symm with ⟨L₁, L₂, rfl, rfl, rfl⟩
      have hv' : CtxValid (L₁ ++ shiftCtx (d - d') Γ ++ L₂) := by
        have hshift : shiftCtx d' (L₁ ++ shiftCtx (d - d') Γ ++ L₂) =
            shiftCtx d' L₁ ++ shiftCtx d Γ ++ shiftCtx d' L₂ := by
          simp only [shiftCtx_append, shiftCtx_add]; congr 2; congr 1; omega
        exact (ctxValid_shiftCtx_iff d' _).mp (hshift ▸ hv)
      have ih_t := ih Dt'.size hsz' Ds Dt' le_rfl hv'
      have hres := HasType.box d' ih_t
      have hshift : shiftCtx d' (L₁ ++ shiftCtx (d - d') Γ ++ L₂) =
          shiftCtx d' L₁ ++ shiftCtx d Γ ++ shiftCtx d' L₂ := by
        simp only [shiftCtx_append, shiftCtx_add]; congr 2; congr 1; omega
      rw [hshift] at hres
      exact hres
    | @letBox Γs Δt s' t' A' B' d' e' y hy hyΔ Ds' Dt' hv_lb =>
      have hsz_s : Ds'.size < n := by simp only [Deriv.size] at hsz; omega
      have hsz_t : Dt'.size < n := by simp only [Deriv.size] at hsz; omega
      rcases split_append_entry hctx.symm with ⟨Γ₂, hΓs, rfl⟩ | ⟨Δ₁', rfl, hΔt⟩
      · rcases split_shiftCtx hΓs with ⟨L₁, L₂, rfl, rfl, rfl⟩
        have hx_not_t : x ∉ Term.fvSet t' := by
          intro hxt
          have hmem : x ∈ Term.fvSet (Term.open1 t' (.fvar y)) := by
            rw [← Term.mem_fvMultiset_iff] at hxt ⊢
            rw [Term.open1_eq, Term.fvMultiset_openRec_fvar]
            exact Multiset.mem_add.mpr (Or.inl hxt)
          rw [Dt'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff] at hmem
          simp only [ctxVars_cons, List.mem_cons] at hmem
          have hx_in_Γs : x ∈ ctxVars (shiftCtx (e' - d') (L₁ ++ (x, d - (e' - d'), A) :: L₂)) := by
            rw [hΓs]; simp
          have hx_not_Δt : x ∉ ctxVars Δt := (ctxValid_append_iff.mp hv_lb).2.2 x hx_in_Γs
          rcases hmem with rfl | hxΔt
          · exact hy hxt
          · exact hx_not_Δt hxΔt
        have hv_sub : CtxValid (L₁ ++ shiftCtx (d - (e' - d')) Γ ++ L₂) := by
          have hv1 : CtxValid (shiftCtx (e' - d') L₁ ++ shiftCtx d Γ ++ shiftCtx (e' - d') L₂) :=
            ctxValid_append_left (Δ := Δt) (by simpa only [← List.append_assoc] using hv)
          have hshift : shiftCtx (e' - d') (L₁ ++ shiftCtx (d - (e' - d')) Γ ++ L₂) =
              shiftCtx (e' - d') L₁ ++ shiftCtx d Γ ++ shiftCtx (e' - d') L₂ := by
            simp only [shiftCtx_append, shiftCtx_add]; congr 2; congr 1; omega
          exact (ctxValid_shiftCtx_iff (e' - d') _).mp (hshift ▸ hv1)
        have ih_s := ih Ds'.size hsz_s Ds Ds' le_rfl hv_sub
        have hshift_eq : shiftCtx (e' - d') (L₁ ++ shiftCtx (d - (e' - d')) Γ ++ L₂) ++ Δt =
            shiftCtx (e' - d') L₁ ++ shiftCtx d Γ ++ (shiftCtx (e' - d') L₂ ++ Δt) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]
          congr 2; congr 1; omega
        rw [Term.subst_letBox, Term.subst_eq_of_notMem hx_not_t]
        rw [← hshift_eq] at hv ⊢
        exact HasType.letBox d' e' y hy hyΔ ih_s ⟨Dt'⟩ hv
      · have hx_not_s : x ∉ Term.fvSet s' := by
          rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hx
          exact (ctxValid_append_iff.mp hv_lb).2.2 x (by simpa using hx) (by simp [hΔt])
        let avoid : Finset Var :=
          Term.fvSet t' ∪ ctxVarSet Δt ∪ ctxVarSet Γ ∪ {x, y} ∪
            ctxVarSet (Δ₁' ++ shiftCtx d Γ ++ Δ₂)
        let y' : Var := freshVar avoid
        have hy'_not : y' ∉ avoid := freshVar_notMem avoid
        have hy'_ne_y : y' ≠ y := fun heq ↦ hy'_not (by simp [avoid, heq])
        have hy'_ne_x : y' ≠ x := fun heq ↦ hy'_not (by simp [avoid, heq])
        let σ : Equiv.Perm Var := Equiv.swap y y'
        have hσ_y : σ y = y' := Equiv.swap_apply_left y y'
        have hσ_t' : Term.rename σ t' = t' := by
          apply Term.rename_eq_self
          intro w hw
          exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hy (h ▸ hw))
            (fun h ↦ hy'_not (by simp [avoid, h ▸ hw]))
        have hσ_Δt : renameCtx σ Δt = Δt := by
          apply renameCtx_eq_self
          intro w hw
          exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hyΔ (h ▸ hw))
            (fun h ↦ hy'_not (by simp [avoid, h ▸ hw]))
        let Dt_ren : Deriv chip (((y', e', A') :: Δ₁') ++ (x, d, A) :: Δ₂)
            (Term.open1 t' (.fvar y')) B :=
          ((Dt'.rename σ).castCtx (by
            rw [renameCtx_cons, hσ_y, hσ_Δt, hΔt]; rfl)).castTerm
            (by rw [Term.rename_open1, Term.rename_fvar, hσ_y, hσ_t'])
        have hsz_ren : Dt_ren.size < n := by
          simpa only [Dt_ren, Deriv.size_castTerm, Deriv.size_castCtx,
            Deriv.size_rename] using hsz_t
        have hy'_not_sub : y' ∉ ctxVars (Δ₁' ++ shiftCtx d Γ ++ Δ₂) := fun h ↦
          hy'_not (Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr h))
        have hv_t_new : CtxValid (((y', e', A') :: Δ₁') ++ shiftCtx d Γ ++ Δ₂) := by
          have hv_sub : CtxValid (Δ₁' ++ shiftCtx d Γ ++ Δ₂) := by
            have := ctxValid_append_right (Γ := shiftCtx (e' - d') Γs)
              (by simpa [List.append_assoc] using hv)
            simpa [List.append_assoc] using this
          simp only [List.cons_append]
          exact ctxValid_cons_iff.mpr ⟨hy'_not_sub, hv_sub⟩
        have ih_t := ih Dt_ren.size hsz_ren Ds Dt_ren le_rfl hv_t_new
        have hsub_open : Term.subst (Term.open1 t' (.fvar y')) x s =
            Term.open1 (Term.subst t' x s) (.fvar y') :=
          Term.subst_open1_var hy'_ne_x.symm Ds.lc
        rw [hsub_open] at ih_t
        have hy'_not_sub_t : y' ∉ Term.fvSet (Term.subst t' x s) :=
          Term.notMem_fvSet_subst (fun _ ↦ fun h ↦ hy'_not (by simp [avoid, h]))
            (by rw [Ds.fvSet_eq_ctxVarSet]; exact fun h ↦ hy'_not (by simp [avoid, h]))
        rw [Term.subst_letBox, Term.subst_eq_of_notMem hx_not_s]
        simpa [List.append_assoc] using
          HasType.letBox d' e' y' hy'_not_sub_t hy'_not_sub ⟨Ds'⟩
            (by simpa [List.append_assoc] using ih_t)
            (by simpa [List.append_assoc] using hv)

/-- Generalized Substitution (Proposition 2 proof form, `main.tex:265-270`):
if `Γ ⊢ s : A` and `Δ₁, x :^d A, Δ₂ ⊢ t : B`, then `Δ₁, d + Γ, Δ₂ ⊢ t[x := s] : B`. -/
theorem subst_mid {Γ Δ₁ Δ₂ : Ctx chip} {x : Var} {d : ℤ} {A B : Ty chip} {s t : Term chip}
    (hs : HasType chip Γ s A) (ht : HasType chip (Δ₁ ++ (x, d, A) :: Δ₂) t B)
    (hv : CtxValid (Δ₁ ++ shiftCtx d Γ ++ Δ₂)) :
    HasType chip (Δ₁ ++ shiftCtx d Γ ++ Δ₂) (Term.subst t x s) B :=
  hs.elim fun Ds ↦ ht.elim fun Dt ↦ subst_mid_aux Dt.size Ds Dt le_rfl hv

/-- Proposition 2 (Substitution, `main.tex:255-262`):
if `Γ ⊢ s : A` and `x :^d A, Δ ⊢ t : B`, then `d + Γ, Δ ⊢ t[x := s] : B`. -/
theorem subst {Γ Δ : Ctx chip} {x : Var} {d : ℤ} {A B : Ty chip} {s t : Term chip}
    (hs : HasType chip Γ s A) (ht : HasType chip ((x, d, A) :: Δ) t B)
    (hv : CtxValid (shiftCtx d Γ ++ Δ)) :
    HasType chip (shiftCtx d Γ ++ Δ) (Term.subst t x s) B :=
  subst_mid (Δ₁ := []) hs ht hv

/-- Two contexts agree on variable types (ignoring grades and entry order). -/
@[expose] public def CtxSameTypes (Γ₁ Γ₂ : Ctx chip) : Prop :=
  ∀ x A, (∃ d, (x, d, A) ∈ Γ₁) ↔ (∃ d, (x, d, A) ∈ Γ₂)

private lemma ctxSameTypes_split_left {Γs₁ Δt₁ Γs₂ Δt₂ Γ₂ : Ctx chip} {d₁ d₂ : ℤ}
    (hsame : CtxSameTypes (shiftCtx d₁ Γs₁ ++ Δt₁) Γ₂)
    (hp : Γ₂.Perm (shiftCtx d₂ Γs₂ ++ Δt₂))
    (hv₁ : CtxValid (shiftCtx d₁ Γs₁ ++ Δt₁)) (hv₂ : CtxValid (shiftCtx d₂ Γs₂ ++ Δt₂))
    (hfv : ctxVarSet Γs₁ = ctxVarSet Γs₂) : CtxSameTypes Γs₁ Γs₂ := by
  intro v T
  constructor
  · rintro ⟨d, hd⟩
    have hv_in : v ∈ ctxVars (shiftCtx d₂ Γs₂) := by
      rw [ctxVars_shiftCtx, ← mem_ctxVarSet_iff, ← hfv, mem_ctxVarSet_iff]
      exact List.mem_map.mpr ⟨(v, d, T), hd, rfl⟩
    have hmem1 : (v, d₁ + d, T) ∈ shiftCtx d₁ Γs₁ ++ Δt₁ :=
      List.mem_append_left _ (List.mem_map.mpr ⟨(v, d, T), hd, rfl⟩)
    rcases (hsame v T).mp ⟨d₁ + d, hmem1⟩ with ⟨d', hd'⟩
    rcases List.mem_append.mp (hp.mem_iff.mp hd') with hL | hR
    · rcases List.mem_map.mp hL with ⟨⟨v', e', T'⟩, hm, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, _, rfl⟩
      exact ⟨e', hm⟩
    · exact False.elim ((ctxValid_append_iff.mp hv₂).2.2 v hv_in
        (List.mem_map.mpr ⟨(v, d', T), hR, rfl⟩))
  · rintro ⟨d, hd⟩
    have hv_in : v ∈ ctxVars (shiftCtx d₁ Γs₁) := by
      rw [ctxVars_shiftCtx, ← mem_ctxVarSet_iff, hfv, mem_ctxVarSet_iff]
      exact List.mem_map.mpr ⟨(v, d, T), hd, rfl⟩
    have hmem2 : (v, d₂ + d, T) ∈ shiftCtx d₂ Γs₂ ++ Δt₂ :=
      List.mem_append_left _ (List.mem_map.mpr ⟨(v, d, T), hd, rfl⟩)
    rcases (hsame v T).mpr ⟨d₂ + d, hp.symm.mem_iff.mp hmem2⟩ with ⟨d', hd'⟩
    rcases List.mem_append.mp hd' with hL | hR
    · rcases List.mem_map.mp hL with ⟨⟨v', e', T'⟩, hm, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, _, rfl⟩
      exact ⟨e', hm⟩
    · exact False.elim ((ctxValid_append_iff.mp hv₁).2.2 v hv_in
        (List.mem_map.mpr ⟨(v, d', T), hR, rfl⟩))

private lemma ctxSameTypes_split_right {Γs₁ Δt₁ Γs₂ Δt₂ Γ₂ : Ctx chip} {d₁ d₂ : ℤ}
    (hsame : CtxSameTypes (shiftCtx d₁ Γs₁ ++ Δt₁) Γ₂)
    (hp : Γ₂.Perm (shiftCtx d₂ Γs₂ ++ Δt₂))
    (hv₁ : CtxValid (shiftCtx d₁ Γs₁ ++ Δt₁)) (hv₂ : CtxValid (shiftCtx d₂ Γs₂ ++ Δt₂))
    (hfv : ctxVarSet Δt₁ = ctxVarSet Δt₂) : CtxSameTypes Δt₁ Δt₂ := by
  intro v T
  constructor
  · rintro ⟨d, hd⟩
    have hv_in : v ∈ ctxVars Δt₂ := by
      rw [← mem_ctxVarSet_iff, ← hfv, mem_ctxVarSet_iff]
      exact List.mem_map.mpr ⟨(v, d, T), hd, rfl⟩
    rcases (hsame v T).mp ⟨d, List.mem_append_right _ hd⟩ with ⟨d', hd'⟩
    rcases List.mem_append.mp (hp.mem_iff.mp hd') with hL | hR
    · exact False.elim ((ctxValid_append_iff.mp hv₂).2.2 v
        (List.mem_map.mpr ⟨(v, d', T), hL, rfl⟩) hv_in)
    · exact ⟨d', hR⟩
  · rintro ⟨d, hd⟩
    have hv_in : v ∈ ctxVars Δt₁ := by
      rw [← mem_ctxVarSet_iff, hfv, mem_ctxVarSet_iff]
      exact List.mem_map.mpr ⟨(v, d, T), hd, rfl⟩
    rcases (hsame v T).mpr ⟨d, hp.symm.mem_iff.mp (List.mem_append_right _ hd)⟩ with ⟨d', hd'⟩
    rcases List.mem_append.mp hd' with hL | hR
    · exact False.elim ((ctxValid_append_iff.mp hv₁).2.2 v
        (List.mem_map.mpr ⟨(v, d', T), hL, rfl⟩) hv_in)
    · exact ⟨d', hR⟩

/-- Uniqueness of synthesized types: if `Γ₁ ⊢ t : A` and `Γ₂ ⊢ t : B` where `Γ₁` and `Γ₂` assign
the same types to free variables (even with different grades or ordering), then `A = B`. -/
theorem type_unique {Γ₁ Γ₂ : Ctx chip} {t : Term chip} {A B : Ty chip}
    (h₁ : HasType chip Γ₁ t A) (h₂ : HasType chip Γ₂ t B)
    (hsame : CtxSameTypes Γ₁ Γ₂) : A = B := by
  rcases h₁ with ⟨D₁⟩
  induction D₁ generalizing Γ₂ B with
  | @exchange Γ₁ Γ₃ y z dy dz Ay Az _ _ _ ih =>
    apply ih h₂
    intro x T
    have hp : ∀ e : CtxEntry chip,
        e ∈ Γ₁ ++ (y, dy, Ay) :: (z, dz, Az) :: Γ₃ ↔
        e ∈ Γ₁ ++ (z, dz, Az) :: (y, dy, Ay) :: Γ₃ :=
      fun _ ↦ (List.Perm.append_left Γ₁ (List.Perm.swap (z, dz, Az) (y, dy, Ay) Γ₃)).mem_iff
    exact (exists_congr fun d ↦ hp (x, d, T)).trans (hsame x T)
  | var x A =>
    rcases h₂ with ⟨D₂⟩
    have hmem : ∃ d, (x, d, A) ∈ Γ₂ := (hsame x A).mp ⟨0, by simp⟩
    have hdom : ∀ {Γ : Ctx chip} {T : Ty chip},
        Deriv chip Γ (.fvar x) T → ∀ d' A', (x, d', A') ∈ Γ → A' = T := by
      intro Γ T D
      generalize ht : Term.fvar x = u at D
      induction D with
      | exchange _ ihD =>
        intro d' A' hm
        exact ihD ht d' A' ((List.Perm.append_left _ (List.Perm.swap _ _ _)).mem_iff.mpr hm)
      | var y T' =>
        injection ht with hxy; subst hxy
        intro d' A' hm
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        exact hm.2.2
      | _ => cases ht
    rcases hmem with ⟨d, hd⟩
    exact hdom D₂ d A hd
  | unit =>
    rcases h₂ with ⟨D₂⟩
    have hunit : ∀ {Γ : Ctx chip} {T : Ty chip}, Deriv chip Γ .unit T → T = .unit := by
      intro Γ T D
      generalize ht : (Term.unit : Term chip) = u at D
      induction D with
      | exchange _ ihD => exact ihD ht
      | unit => rfl
      | _ => cases ht
    exact (hunit D₂).symm
  | @letUnit Γs₁ Δt₁ s t A d₁ Ds₁ Dt₁ hv₁ _ iht =>
    rcases h₂ with ⟨D₂⟩
    have hinv : ∀ {Γ : Ctx chip} {T : Ty chip}, Deriv chip Γ (.letUnit s t) T →
        ∃ Γs₂ Δt₂ d₂, Γ.Perm (shiftCtx d₂ Γs₂ ++ Δt₂) ∧
          HasType chip Γs₂ s .unit ∧ HasType chip Δt₂ t T := by
      intro Γ T D
      generalize hu : Term.letUnit s t = u at D
      induction D with
      | exchange _ ihD =>
        rcases ihD hu with ⟨Γs₂, Δt₂, d₂, hp, hs₂, ht₂⟩
        exact ⟨Γs₂, Δt₂, d₂,
          (List.Perm.append_left _ (List.Perm.swap _ _ _)).symm.trans hp, hs₂, ht₂⟩
      | letUnit d₂ Ds₂ Dt₂ _ =>
        injection hu with hs_eq ht_eq; subst hs_eq; subst ht_eq
        exact ⟨_, _, d₂, List.Perm.refl _, ⟨Ds₂⟩, ⟨Dt₂⟩⟩
      | _ => cases hu
    rcases hinv D₂ with ⟨Γs₂, Δt₂, d₂, hp, _, ht₂⟩
    have hv₂ : CtxValid (shiftCtx d₂ Γs₂ ++ Δt₂) := ctxValid_of_perm hp D₂.ctxValid
    have hfv_eq : ctxVarSet Δt₁ = ctxVarSet Δt₂ := by
      rw [← Dt₁.fvSet_eq_ctxVarSet, ht₂.fvSet_eq_ctxVarSet]
    exact iht ht₂ (ctxSameTypes_split_right hsame hp hv₁ hv₂ hfv_eq)
  | gate g _ _ _ _ =>
    rcases h₂ with ⟨D₂⟩
    have hgate : ∀ {Γ : Ctx chip} {ts : Fin (chip.arity g) → Term chip} {T : Ty chip},
        Deriv chip Γ (.gate g ts) T → T = gateOutTy g := by
      intro Γ ts T D
      generalize hu : Term.gate g ts = u at D
      induction D with
      | exchange _ ihD => exact ihD hu
      | gate g' _ _ _ _ => cases hu; rfl
      | _ => cases hu
    exact (hgate D₂).symm
  | @pair Γs₁ Δt₁ s t As₁ Bt₁ Ds₁ Dt₁ hv₁ ihs iht =>
    rcases h₂ with ⟨D₂⟩
    have hinv : ∀ {Γ : Ctx chip} {T : Ty chip}, Deriv chip Γ (.pair s t) T →
        ∃ Γs₂ Δt₂ As₂ Bt₂, T = .tensor As₂ Bt₂ ∧ Γ.Perm (Γs₂ ++ Δt₂) ∧
          HasType chip Γs₂ s As₂ ∧ HasType chip Δt₂ t Bt₂ := by
      intro Γ T D
      generalize hu : Term.pair s t = u at D
      induction D with
      | exchange _ ihD =>
        rcases ihD hu with ⟨Γs₂, Δt₂, As₂, Bt₂, rfl, hp, hs₂, ht₂⟩
        exact ⟨Γs₂, Δt₂, As₂, Bt₂, rfl,
          (List.Perm.append_left _ (List.Perm.swap _ _ _)).symm.trans hp, hs₂, ht₂⟩
      | pair Ds₂ Dt₂ _ =>
        injection hu with hs_eq ht_eq; subst hs_eq; subst ht_eq
        exact ⟨_, _, _, _, rfl, List.Perm.refl _, ⟨Ds₂⟩, ⟨Dt₂⟩⟩
      | _ => cases hu
    rcases hinv D₂ with ⟨Γs₂, Δt₂, As₂, Bt₂, rfl, hp, hs₂, ht₂⟩
    have hv₂ : CtxValid (Γs₂ ++ Δt₂) := ctxValid_of_perm hp D₂.ctxValid
    have hfv_s : ctxVarSet Γs₁ = ctxVarSet Γs₂ := by
      rw [← Ds₁.fvSet_eq_ctxVarSet, hs₂.fvSet_eq_ctxVarSet]
    have hfv_t : ctxVarSet Δt₁ = ctxVarSet Δt₂ := by
      rw [← Dt₁.fvSet_eq_ctxVarSet, ht₂.fvSet_eq_ctxVarSet]
    have hsame_s := ctxSameTypes_split_left (d₁ := 0) (d₂ := 0)
      (by simpa using hsame) (by simpa using hp) (by simpa using hv₁) (by simpa using hv₂) hfv_s
    have hsame_t := ctxSameTypes_split_right (d₁ := 0) (d₂ := 0)
      (by simpa using hsame) (by simpa using hp) (by simpa using hv₁) (by simpa using hv₂) hfv_t
    rw [ihs hs₂ hsame_s, iht ht₂ hsame_t]
  | @letPair Γs₁ Δt₁ s t A₁ B₁ C₁ d₁ x₁ y₁ hxy₁ hx₁ hy₁ hxΔ₁ hyΔ₁ Ds₁ Dt₁ hv₁ ihs iht =>
    rcases h₂ with ⟨D₂⟩
    have hinv : ∀ {Γ : Ctx chip} {T : Ty chip}, Deriv chip Γ (.letPair s t) T →
        ∃ Γs₂ Δt₂ A₂ B₂ d₂ x₂ y₂,
          x₂ ≠ y₂ ∧ x₂ ∉ Term.fvSet t ∧ y₂ ∉ Term.fvSet t ∧
          x₂ ∉ ctxVars Δt₂ ∧ y₂ ∉ ctxVars Δt₂ ∧
          Γ.Perm (shiftCtx d₂ Γs₂ ++ Δt₂) ∧
          HasType chip Γs₂ s (.tensor A₂ B₂) ∧
          HasType chip ((x₂, d₂, A₂) :: (y₂, d₂, B₂) :: Δt₂)
            (Term.open2 t (.fvar x₂) (.fvar y₂)) T := by
      intro Γ T D
      generalize hu : Term.letPair s t = u at D
      induction D with
      | exchange _ ihD =>
        rcases ihD hu with ⟨Γs₂, Δt₂, A₂, B₂, d₂, x₂, y₂, h1, h2, h3, h4, h5, hp, hs₂, ht₂⟩
        exact ⟨Γs₂, Δt₂, A₂, B₂, d₂, x₂, y₂, h1, h2, h3, h4, h5,
          (List.Perm.append_left _ (List.Perm.swap _ _ _)).symm.trans hp, hs₂, ht₂⟩
      | letPair d₂ x₂ y₂ h1 h2 h3 h4 h5 Ds₂ Dt₂ _ =>
        injection hu with hs_eq ht_eq; subst hs_eq; subst ht_eq
        exact ⟨_, _, _, _, d₂, x₂, y₂, h1, h2, h3, h4, h5, List.Perm.refl _, ⟨Ds₂⟩, ⟨Dt₂⟩⟩
      | _ => cases hu
    rcases hinv D₂ with ⟨Γs₂, Δt₂, A₂, B₂, d₂, x₂, y₂, hxy₂, hx₂, hy₂, hxΔ₂, hyΔ₂, hp, hs₂, ht₂⟩
    have hv₂ : CtxValid (shiftCtx d₂ Γs₂ ++ Δt₂) := ctxValid_of_perm hp D₂.ctxValid
    have hfv_s : ctxVarSet Γs₁ = ctxVarSet Γs₂ := by
      rw [← Ds₁.fvSet_eq_ctxVarSet, hs₂.fvSet_eq_ctxVarSet]
    have hAB : Ty.tensor A₁ B₁ = Ty.tensor A₂ B₂ :=
      ihs hs₂ (ctxSameTypes_split_left hsame hp hv₁ hv₂ hfv_s)
    injection hAB with hA hB
    subst hA; subst hB
    have hfv_t : ctxVarSet Δt₁ = ctxVarSet Δt₂ := by
      have hfv_t1 : Term.fvSet t = ctxVarSet Δt₁ := by
        ext v
        have hm1 : v ∈ Term.fvSet (Term.open2 t (.fvar x₁) (.fvar y₁)) ↔
            v ∈ ctxVarSet ((x₁, d₁, A₁) :: (y₁, d₁, B₁) :: Δt₁) := by
          rw [Dt₁.fvSet_eq_ctxVarSet]
        by_cases hvx : v = x₁
        · subst hvx; simp [hx₁, hxΔ₁]
        · by_cases hvy : v = y₁
          · subst hvy; simp [hy₁, hyΔ₁]
          · simp only [← Term.mem_fvMultiset_iff, Term.open2_eq, Term.fvMultiset_openRec_fvar,
              Multiset.mem_add, Multiset.mem_replicate, mem_ctxVarSet_iff, ctxVars_cons,
              List.mem_cons, hvx, hvy, false_or, and_false, or_false] at hm1 ⊢
            exact hm1
      have hfv_t2 : Term.fvSet t = ctxVarSet Δt₂ := by
        ext v
        have hm2 : v ∈ Term.fvSet (Term.open2 t (.fvar x₂) (.fvar y₂)) ↔
            v ∈ ctxVarSet ((x₂, d₂, A₁) :: (y₂, d₂, B₁) :: Δt₂) := by
          rw [ht₂.fvSet_eq_ctxVarSet]
        by_cases hvx : v = x₂
        · subst hvx; simp [hx₂, hxΔ₂]
        · by_cases hvy : v = y₂
          · subst hvy; simp [hy₂, hyΔ₂]
          · simp only [← Term.mem_fvMultiset_iff, Term.open2_eq, Term.fvMultiset_openRec_fvar,
              Multiset.mem_add, Multiset.mem_replicate, mem_ctxVarSet_iff, ctxVars_cons,
              List.mem_cons, hvx, hvy, false_or, and_false, or_false] at hm2 ⊢
            exact hm2
      rw [← hfv_t1, hfv_t2]
    have hx₁Δ₂ : x₁ ∉ ctxVars Δt₂ := by
      rw [← mem_ctxVarSet_iff, ← hfv_t, mem_ctxVarSet_iff]; exact hxΔ₁
    have hy₁Δ₂ : y₁ ∉ ctxVars Δt₂ := by
      rw [← mem_ctxVarSet_iff, ← hfv_t, mem_ctxVarSet_iff]; exact hyΔ₁
    let avoid : Finset Var := Term.fvSet t ∪ ctxVarSet Δt₂ ∪ {x₁, y₁, x₂, y₂}
    let w₁ : Var := freshVar avoid
    have hw₁ : w₁ ∉ avoid := freshVar_notMem avoid
    let w₂ : Var := freshVar (insert w₁ avoid)
    have hw₂ : w₂ ∉ insert w₁ avoid := freshVar_notMem (insert w₁ avoid)
    have hw12 : w₁ ≠ w₂ := fun h ↦ hw₂ (by simp [h])
    let σ₁ : Equiv.Perm Var := (Equiv.swap x₂ w₁).trans (Equiv.swap y₂ w₂)
    let σ₂ : Equiv.Perm Var := (Equiv.swap w₁ x₁).trans (Equiv.swap w₂ y₁)
    let σ : Equiv.Perm Var := σ₁.trans σ₂
    have hσ_x₂ : σ x₂ = x₁ := by
      have hw₁_ne_y₂ : w₁ ≠ y₂ := fun h ↦ hw₁ (by simp [avoid, h])
      have hx₁_ne_w₂ : x₁ ≠ w₂ := fun h ↦ hw₂ (by simp [avoid, h])
      simp [σ, σ₁, σ₂, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hw₁_ne_y₂ hw12,
        Equiv.swap_apply_of_ne_of_ne hx₁_ne_w₂ hxy₁]
    have hσ_y₂ : σ y₂ = y₁ := by
      have hy₂_ne_w₁ : y₂ ≠ w₁ := fun h ↦ hw₁ (by simp [avoid, h])
      have hw₂_ne_x₁ : w₂ ≠ x₁ := fun h ↦ hw₂ (by simp [avoid, h])
      simp [σ, σ₁, σ₂, Equiv.swap_apply_of_ne_of_ne hxy₂.symm hy₂_ne_w₁, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hw12.symm hw₂_ne_x₁]
    have hσ_fix : ∀ v, v ∉ ({x₁, y₁, x₂, y₂, w₁, w₂} : Finset Var) → σ v = v := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rcases hv with ⟨h1, h2, h3, h4, h5, h6⟩
      simp [σ, σ₁, σ₂, Equiv.swap_apply_of_ne_of_ne h3 h5, Equiv.swap_apply_of_ne_of_ne h4 h6,
        Equiv.swap_apply_of_ne_of_ne h5 h1, Equiv.swap_apply_of_ne_of_ne h6 h2]
    have hσ_t : Term.rename σ t = t := by
      apply Term.rename_eq_self
      intro v hv
      apply hσ_fix
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hx₁ (h ▸ hv), fun h ↦ hy₁ (h ▸ hv), fun h ↦ hx₂ (h ▸ hv),
        fun h ↦ hy₂ (h ▸ hv), fun h ↦ hw₁ (by simp [avoid, h ▸ hv]),
        fun h ↦ hw₂ (by simp [avoid, h ▸ hv])⟩
    have hσ_Δt₂ : renameCtx σ Δt₂ = Δt₂ := by
      apply renameCtx_eq_self
      intro v hv
      apply hσ_fix
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hx₁Δ₂ (h ▸ hv), fun h ↦ hy₁Δ₂ (h ▸ hv), fun h ↦ hxΔ₂ (h ▸ hv),
        fun h ↦ hyΔ₂ (h ▸ hv), fun h ↦ hw₁ (by simp [avoid, h ▸ hv]),
        fun h ↦ hw₂ (by simp [avoid, h ▸ hv])⟩
    have ht₂' : HasType chip ((x₁, d₂, A₁) :: (y₁, d₂, B₁) :: Δt₂)
        (Term.open2 t (.fvar x₁) (.fvar y₁)) B := by
      have hr := ht₂.rename σ
      simpa [renameCtx_cons, hσ_x₂, hσ_y₂, hσ_Δt₂, Term.rename_open2, hσ_t] using hr
    have hsame_Δ := ctxSameTypes_split_right hsame hp hv₁ hv₂ hfv_t
    apply iht ht₂'
    intro v T
    by_cases hvx : v = x₁
    · subst hvx
      have h1 : ∀ d', (v, d', T) ∉ Δt₁ := fun d' hm ↦
        hxΔ₁ (List.mem_map.mpr ⟨(v, d', T), hm, rfl⟩)
      have h2 : ∀ d', (v, d', T) ∉ Δt₂ := fun d' hm ↦
        hx₁Δ₂ (List.mem_map.mpr ⟨(v, d', T), hm, rfl⟩)
      simp [h1, h2, hxy₁]
    · by_cases hvy : v = y₁
      · subst hvy
        have h1 : ∀ d', (v, d', T) ∉ Δt₁ := fun d' hm ↦
          hyΔ₁ (List.mem_map.mpr ⟨(v, d', T), hm, rfl⟩)
        have h2 : ∀ d', (v, d', T) ∉ Δt₂ := fun d' hm ↦
          hy₁Δ₂ (List.mem_map.mpr ⟨(v, d', T), hm, rfl⟩)
        simp [h1, h2, Ne.symm hxy₁]
      · simpa [List.mem_cons, hvx, hvy] using hsame_Δ v T
  | @box Γ₁' t A₁ d Dt₁ ih =>
    rcases h₂ with ⟨D₂⟩
    have hinv : ∀ {Γ : Ctx chip} {T : Ty chip}, Deriv chip Γ (.box d t) T →
        ∃ Γ₂' A₂, T = .box d A₂ ∧ Γ.Perm (shiftCtx d Γ₂') ∧ HasType chip Γ₂' t A₂ := by
      intro Γ T D
      generalize hu : Term.box d t = u at D
      induction D with
      | exchange _ ihD =>
        rcases ihD hu with ⟨Γ₂', A₂, rfl, hp, ht₂⟩
        exact ⟨Γ₂', A₂, rfl,
          (List.Perm.append_left _ (List.Perm.swap _ _ _)).symm.trans hp, ht₂⟩
      | box _ Dt₂ =>
        injection hu with hd ht_eq; subst hd; subst ht_eq
        exact ⟨_, _, rfl, List.Perm.refl _, ⟨Dt₂⟩⟩
      | _ => cases hu
    rcases hinv D₂ with ⟨Γ₂', A₂, rfl, hp, ht₂⟩
    have hsame' : CtxSameTypes Γ₁' Γ₂' := by
      intro v T
      constructor
      · rintro ⟨e, he⟩
        have h1 : (v, d + e, T) ∈ shiftCtx d Γ₁' := List.mem_map.mpr ⟨(v, e, T), he, rfl⟩
        rcases (hsame v T).mp ⟨d + e, h1⟩ with ⟨e', he'⟩
        rcases List.mem_map.mp (hp.mem_iff.mp he') with ⟨⟨v', e'', T'⟩, hm, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, _, rfl⟩
        exact ⟨e'', hm⟩
      · rintro ⟨e, he⟩
        have h2 : (v, d + e, T) ∈ shiftCtx d Γ₂' := List.mem_map.mpr ⟨(v, e, T), he, rfl⟩
        rcases (hsame v T).mpr ⟨d + e, hp.symm.mem_iff.mp h2⟩ with ⟨e', he'⟩
        rcases List.mem_map.mp he' with ⟨⟨v', e'', T'⟩, hm, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, _, rfl⟩
        exact ⟨e'', hm⟩
    rw [ih ht₂ hsame']
  | @letBox Γs₁ Δt₁ s t A₁ B₁ d e₁ x₁ hx₁ hxΔ₁ Ds₁ Dt₁ hv₁ ihs iht =>
    rcases h₂ with ⟨D₂⟩
    have hinv : ∀ {Γ : Ctx chip} {T : Ty chip}, Deriv chip Γ (.letBox d s t) T →
        ∃ Γs₂ Δt₂ A₂ e₂ x₂,
          x₂ ∉ Term.fvSet t ∧ x₂ ∉ ctxVars Δt₂ ∧
          Γ.Perm (shiftCtx (e₂ - d) Γs₂ ++ Δt₂) ∧
          HasType chip Γs₂ s (.box d A₂) ∧
          HasType chip ((x₂, e₂, A₂) :: Δt₂) (Term.open1 t (.fvar x₂)) T := by
      intro Γ T D
      generalize hu : Term.letBox d s t = u at D
      induction D with
      | exchange _ ihD =>
        rcases ihD hu with ⟨Γs₂, Δt₂, A₂, e₂, x₂, h1, h2, hp, hs₂, ht₂⟩
        exact ⟨Γs₂, Δt₂, A₂, e₂, x₂, h1, h2,
          (List.Perm.append_left _ (List.Perm.swap _ _ _)).symm.trans hp, hs₂, ht₂⟩
      | letBox _ e₂ x₂ h1 h2 Ds₂ Dt₂ _ =>
        injection hu with hd hs_eq ht_eq; subst hd; subst hs_eq; subst ht_eq
        exact ⟨_, _, _, e₂, x₂, h1, h2, List.Perm.refl _, ⟨Ds₂⟩, ⟨Dt₂⟩⟩
      | _ => cases hu
    rcases hinv D₂ with ⟨Γs₂, Δt₂, A₂, e₂, x₂, hx₂, hxΔ₂, hp, hs₂, ht₂⟩
    have hv₂ : CtxValid (shiftCtx (e₂ - d) Γs₂ ++ Δt₂) := ctxValid_of_perm hp D₂.ctxValid
    have hfv_s : ctxVarSet Γs₁ = ctxVarSet Γs₂ := by
      rw [← Ds₁.fvSet_eq_ctxVarSet, hs₂.fvSet_eq_ctxVarSet]
    have hA : Ty.box d A₁ = Ty.box d A₂ :=
      ihs hs₂ (ctxSameTypes_split_left hsame hp hv₁ hv₂ hfv_s)
    injection hA with _ hAeq
    subst hAeq
    have hfv_t : ctxVarSet Δt₁ = ctxVarSet Δt₂ := by
      have hfv_t1 : Term.fvSet t = ctxVarSet Δt₁ := by
        ext v
        have hm1 : v ∈ Term.fvSet (Term.open1 t (.fvar x₁)) ↔
            v ∈ ctxVarSet ((x₁, e₁, A₁) :: Δt₁) := by
          rw [Dt₁.fvSet_eq_ctxVarSet]
        by_cases hvx : v = x₁
        · subst hvx; simp [hx₁, hxΔ₁]
        · simp only [← Term.mem_fvMultiset_iff, Term.open1_eq, Term.fvMultiset_openRec_fvar,
            Multiset.mem_add, Multiset.mem_replicate, mem_ctxVarSet_iff, ctxVars_cons,
            List.mem_cons, hvx, false_or, and_false, or_false] at hm1 ⊢
          exact hm1
      have hfv_t2 : Term.fvSet t = ctxVarSet Δt₂ := by
        ext v
        have hm2 : v ∈ Term.fvSet (Term.open1 t (.fvar x₂)) ↔
            v ∈ ctxVarSet ((x₂, e₂, A₁) :: Δt₂) := by
          rw [ht₂.fvSet_eq_ctxVarSet]
        by_cases hvx : v = x₂
        · subst hvx; simp [hx₂, hxΔ₂]
        · simp only [← Term.mem_fvMultiset_iff, Term.open1_eq, Term.fvMultiset_openRec_fvar,
            Multiset.mem_add, Multiset.mem_replicate, mem_ctxVarSet_iff, ctxVars_cons,
            List.mem_cons, hvx, false_or, and_false, or_false] at hm2 ⊢
          exact hm2
      rw [← hfv_t1, hfv_t2]
    have hx₁Δ₂ : x₁ ∉ ctxVars Δt₂ := by
      rw [← mem_ctxVarSet_iff, ← hfv_t, mem_ctxVarSet_iff]; exact hxΔ₁
    let σ : Equiv.Perm Var := Equiv.swap x₂ x₁
    have hσ_t : Term.rename σ t = t := by
      apply Term.rename_eq_self
      intro v hv
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx₂ (h ▸ hv)) (fun h ↦ hx₁ (h ▸ hv))
    have hσ_Δt₂ : renameCtx σ Δt₂ = Δt₂ := by
      apply renameCtx_eq_self
      intro v hv
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hxΔ₂ (h ▸ hv)) (fun h ↦ hx₁Δ₂ (h ▸ hv))
    have ht₂' : HasType chip ((x₁, e₂, A₁) :: Δt₂) (Term.open1 t (.fvar x₁)) B := by
      have hr := ht₂.rename σ
      simpa [σ, renameCtx_cons, Equiv.swap_apply_left, hσ_Δt₂, Term.rename_open1, hσ_t] using hr
    have hsame_Δ := ctxSameTypes_split_right hsame hp hv₁ hv₂ hfv_t
    apply iht ht₂'
    intro v T
    by_cases hvx : v = x₁
    · subst hvx
      have h1 : ∀ g', (v, g', T) ∉ Δt₁ := fun g' hm ↦
        hxΔ₁ (List.mem_map.mpr ⟨(v, g', T), hm, rfl⟩)
      have h2 : ∀ g', (v, g', T) ∉ Δt₂ := fun g' hm ↦
        hx₁Δ₂ (List.mem_map.mpr ⟨(v, g', T), hm, rfl⟩)
      simp [h1, h2]
    · simpa [List.mem_cons, hvx] using hsame_Δ v T

end HasType

end Papers.arxiv_2510_03130

