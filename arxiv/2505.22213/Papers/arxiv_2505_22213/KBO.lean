module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márton Hajdu, Laura Kovács, Andrei
   Voronkov, "Partial Redundancy in Saturation", arXiv:2505.22213,
   https://arxiv.org/abs/2505.22213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22213.Completeness

import TauCeti.ModelTheory.Term.Substitution

/-!
# Example Signature and Constant-Weight Knuth–Bendix Order (`main.tex:681`)

This module defines the first-order signature `Σ_ex = {f/2, h/2, g/1, a/0, b/0}` used throughout
Section 6 of `arXiv:2505.22213` (`main.tex:681`), together with the constant-weight Knuth–Bendix
order (weight `1` for every function symbol, precedence `f ≫ g ≫ h ≫ a ≫ b`) proved to be a
`SimplificationOrder` and packaged into `kboStruct : RedundancyStructure langEx`.

## Main definitions

- `ExConst`, `ExBin`, `langEx`: signature `{f/2, h/2, g/1, a/0, b/0}` with binary ordering relation.
- `gA_ex`, `gB_ex`, `gG`, `gF`, `gH` and `tA_ex`, `tB_ex`, `tG`, `tF`, `tH`, `tVar`: ground and
  non-ground term constructors.
- `kboWeight`, `kboPrec`, `kboGt`, `kboOrd`, `kboStruct`: constant-weight KBO simplification order
  and extended term algebra `T_R(Σ_ex)`.

## Main results

- `kboWeight_pos`, `kboWeight_fill_add`, `kboWeight_fill_gt_of_ne_hole`: weight arithmetic over
  terms and one-hole contexts.
- `kboOrd_gt_gF_swap`, `kboOrd_gt_gH_swap`: order characterizations for commuting `f` and `h`.
- `kboOrd_example2_orientation`: `g(h(x, y)) ≻ f(g(y), y) → x ≻ y` under `kboOrd`
  (`main.tex:867`).
-/

public section

namespace Papers.arxiv_2505_22213

open FirstOrder Language

/-! ### Signature `Σ_ex = {f/2, h/2, g/1, a/0, b/0}` -/

/-- Constants `a, b` of the Section 6 example signature (`main.tex:681`). -/
inductive ExConst : Type
  | a | b
  deriving DecidableEq

/-- Binary function symbols `f, h` of the Section 6 example signature (`main.tex:681`). -/
inductive ExBin : Type
  | f | h
  deriving DecidableEq

/-- First-order language `{f/2, h/2, g/1, a/0, b/0}` with one binary ordering relation. -/
@[expose] def langEx : Language.{0, 0} where
  Functions
    | 0 => ExConst
    | 1 => Unit
    | 2 => ExBin
    | _ + 3 => PEmpty
  Relations
    | 2 => Unit
    | _ => PEmpty

instance instNonemptyLangExConstants : Nonempty langEx.Constants := ⟨ExConst.a⟩

/-- Argument tuple of length 1. -/
@[expose] def arg1 {α : Type*} (s : α) : Fin 1 → α
  | ⟨0, _⟩ => s

/-- Argument tuple of length 2. -/
@[expose] def arg2 {α : Type*} (s t : α) : Fin 2 → α
  | ⟨0, _⟩ => s
  | ⟨1, _⟩ => t

/-- Ground constant `a`. -/
@[expose] def gA_ex : GroundTerm langEx := Term.func (l := 0) ExConst.a Fin.elim0

/-- Ground constant `b`. -/
@[expose] def gB_ex : GroundTerm langEx := Term.func (l := 0) ExConst.b Fin.elim0

/-- Ground unary term `g(s)`. -/
@[expose] def gG (s : GroundTerm langEx) : GroundTerm langEx :=
  Term.func (l := 1) () (arg1 s)

/-- Ground binary term `f(s, t)`. -/
@[expose] def gF (s t : GroundTerm langEx) : GroundTerm langEx :=
  Term.func (l := 2) ExBin.f (arg2 s t)

/-- Ground binary term `h(s, t)`. -/
@[expose] def gH (s t : GroundTerm langEx) : GroundTerm langEx :=
  Term.func (l := 2) ExBin.h (arg2 s t)

/-- Term constant `a` in `langEx.Term ℕ`. -/
@[expose] def tA_ex : langEx.Term ℕ := ofGroundTerm gA_ex

/-- Term constant `b` in `langEx.Term ℕ`. -/
@[expose] def tB_ex : langEx.Term ℕ := ofGroundTerm gB_ex

/-- Unary term `g(s)` in `langEx.Term ℕ`. -/
@[expose] def tG (s : langEx.Term ℕ) : langEx.Term ℕ :=
  Term.func (l := 1) () (arg1 s)

/-- Binary term `f(s, t)` in `langEx.Term ℕ`. -/
@[expose] def tF (s t : langEx.Term ℕ) : langEx.Term ℕ :=
  Term.func (l := 2) ExBin.f (arg2 s t)

/-- Binary term `h(s, t)` in `langEx.Term ℕ`. -/
@[expose] def tH (s t : langEx.Term ℕ) : langEx.Term ℕ :=
  Term.func (l := 2) ExBin.h (arg2 s t)

/-- Variable `n` in `langEx.Term ℕ`. -/
@[expose] def tVar (n : ℕ) : langEx.Term ℕ := Term.var n

/-- Unary context `g(c)`. -/
@[expose] def ctxG {α : Type*} (c : TermContext langEx α) : TermContext langEx α :=
  TermContext.func (n := 1) () 0 (arg1 (Term.func (l := 0) ExConst.a Fin.elim0)) c

/-- Binary left context `f(c, t)`. -/
@[expose] def ctxFL {α : Type*} (c : TermContext langEx α) (t : langEx.Term α) :
    TermContext langEx α :=
  TermContext.func (n := 2) ExBin.f 0 (arg2 t t) c

private lemma arg1_eta {α : Type*} (ts : Fin 1 → α) : ts = arg1 (ts 0) := by
  funext ⟨i, hi⟩; match i with | 0 => rfl

private lemma arg2_eta {α : Type*} (ts : Fin 2 → α) : ts = arg2 (ts 0) (ts 1) := by
  funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl

/-- Exhaustive constructor decomposition of a ground term over `langEx`. -/
theorem groundTerm_langEx_cases (t : GroundTerm langEx) :
    t = gA_ex ∨ t = gB_ex ∨ (∃ s, t = gG s) ∨
      (∃ s u, t = gF s u) ∨ (∃ s u, t = gH s u) := by
  cases t with
  | var e => exact Empty.elim e
  | func f ts =>
    rename_i n
    match n with
    | 0 =>
      have hts : ts = Fin.elim0 := by funext i; exact Fin.elim0 i
      subst hts
      cases f
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    | 1 =>
      cases f
      exact Or.inr (Or.inr (Or.inl ⟨ts 0, by rw [gG, ← arg1_eta ts]⟩))
    | 2 =>
      cases f
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ts 0, ts 1, by rw [gF, ← arg2_eta ts]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ts 0, ts 1, by rw [gH, ← arg2_eta ts]⟩)))
    | _ + 3 => exact PEmpty.elim f

/-- Grounding `tA_ex` yields `gA_ex`. -/
@[simp] theorem tA_ex_subst_ground (ρ : ℕ → GroundTerm langEx) : tA_ex.subst ρ = gA_ex :=
  ofGroundTerm_subst_ground gA_ex ρ

/-- Grounding `tB_ex` yields `gB_ex`. -/
@[simp] theorem tB_ex_subst_ground (ρ : ℕ → GroundTerm langEx) : tB_ex.subst ρ = gB_ex :=
  ofGroundTerm_subst_ground gB_ex ρ

/-- Substituting into `tA_ex` leaves it unchanged. -/
@[simp] theorem tA_ex_subst (σ : ℕ → langEx.Term ℕ) : tA_ex.subst σ = tA_ex :=
  ofGroundTerm_subst gA_ex σ

/-- Substituting into `tB_ex` leaves it unchanged. -/
@[simp] theorem tB_ex_subst (σ : ℕ → langEx.Term ℕ) : tB_ex.subst σ = tB_ex :=
  ofGroundTerm_subst gB_ex σ

/-- Grounding `tG s` yields `gG (s.subst ρ)`. -/
@[simp] theorem tG_subst_ground (s : langEx.Term ℕ) (ρ : ℕ → GroundTerm langEx) :
    (tG s).subst ρ = gG (s.subst ρ) := by
  simp only [tG, gG, Term.subst]
  congr 1; funext ⟨i, hi⟩; match i with | 0 => rfl

/-- Grounding `tF s u` yields `gF (s.subst ρ) (u.subst ρ)`. -/
@[simp] theorem tF_subst_ground (s u : langEx.Term ℕ) (ρ : ℕ → GroundTerm langEx) :
    (tF s u).subst ρ = gF (s.subst ρ) (u.subst ρ) := by
  simp only [tF, gF, Term.subst]
  congr 1; funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl

/-- Grounding `tH s u` yields `gH (s.subst ρ) (u.subst ρ)`. -/
@[simp] theorem tH_subst_ground (s u : langEx.Term ℕ) (ρ : ℕ → GroundTerm langEx) :
    (tH s u).subst ρ = gH (s.subst ρ) (u.subst ρ) := by
  simp only [tH, gH, Term.subst]
  congr 1; funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl

/-- Substituting into `tG s`. -/
@[simp] theorem tG_subst (s : langEx.Term ℕ) (σ : ℕ → langEx.Term ℕ) :
    (tG s).subst σ = tG (s.subst σ) := by
  simp only [tG, Term.subst]
  congr 1; funext ⟨i, hi⟩; match i with | 0 => rfl

/-- Substituting into `tF s u`. -/
@[simp] theorem tF_subst (s u : langEx.Term ℕ) (σ : ℕ → langEx.Term ℕ) :
    (tF s u).subst σ = tF (s.subst σ) (u.subst σ) := by
  simp only [tF, Term.subst]
  congr 1; funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl

/-- Substituting into `tH s u`. -/
@[simp] theorem tH_subst (s u : langEx.Term ℕ) (σ : ℕ → langEx.Term ℕ) :
    (tH s u).subst σ = tH (s.subst σ) (u.subst σ) := by
  simp only [tH, Term.subst]
  congr 1; funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl

/-- Filling `ctxG .hole` gives `tG`. -/
@[simp] theorem ctxG_hole_fill (s : langEx.Term ℕ) : (ctxG TermContext.hole).fill s = tG s := by
  change Term.func (L := langEx) (l := 1) () _ = Term.func (L := langEx) (l := 1) () _
  congr 1; funext ⟨i, hi⟩; match i with | 0 => rfl

/-- Filling ground `ctxG .hole` gives `gG`. -/
@[simp] theorem ctxG_hole_fill_ground (s : GroundTerm langEx) :
    (ctxG TermContext.hole).fill s = gG s := by
  change Term.func (L := langEx) (l := 1) () _ = Term.func (L := langEx) (l := 1) () _
  congr 1; funext ⟨i, hi⟩; match i with | 0 => rfl

/-- Filling `ctxFL .hole t` gives `tF s t`. -/
@[simp] theorem ctxFL_hole_fill (s t : langEx.Term ℕ) :
    (ctxFL TermContext.hole t).fill s = tF s t := by
  change Term.func (L := langEx) (l := 2) ExBin.f _ = Term.func (L := langEx) (l := 2) ExBin.f _
  congr 1; funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl

/-- Filling relabeled `ctxFL .hole t` gives `tF s (t.relabel π)`. -/
@[simp] theorem ctxFL_relabel_fill (π : Equiv.Perm ℕ) (s t : langEx.Term ℕ) :
    ((ctxFL TermContext.hole t).relabel π).fill s = tF s (t.relabel π) := by
  change Term.func (L := langEx) (l := 2) ExBin.f _ = Term.func (L := langEx) (l := 2) ExBin.f _
  congr 1; funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl

/-- Relabeling `tA_ex` leaves it unchanged. -/
@[simp] theorem tA_ex_relabel (π : Equiv.Perm ℕ) : tA_ex.relabel π = tA_ex :=
  ofGroundTerm_relabel gA_ex π

/-- Relabeling `tB_ex` leaves it unchanged. -/
@[simp] theorem tB_ex_relabel (π : Equiv.Perm ℕ) : tB_ex.relabel π = tB_ex :=
  ofGroundTerm_relabel gB_ex π

/-- Relabeling `tG s`. -/
@[simp] theorem tG_relabel (s : langEx.Term ℕ) (π : Equiv.Perm ℕ) :
    (tG s).relabel π = tG (s.relabel π) := by
  simp only [tG, Term.relabel]
  congr 1; funext ⟨i, hi⟩; match i with | 0 => rfl

/-- Relabeling `tF s u`. -/
@[simp] theorem tF_relabel (s u : langEx.Term ℕ) (π : Equiv.Perm ℕ) :
    (tF s u).relabel π = tF (s.relabel π) (u.relabel π) := by
  simp only [tF, Term.relabel]
  congr 1; funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl

/-- Relabeling `tH s u`. -/
@[simp] theorem tH_relabel (s u : langEx.Term ℕ) (π : Equiv.Perm ℕ) :
    (tH s u).relabel π = tH (s.relabel π) (u.relabel π) := by
  simp only [tH, Term.relabel]
  congr 1; funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl

/-- Substituting into `tVar n` applies `σ n`. -/
@[simp] theorem tVar_subst (n : ℕ) (σ : ℕ → langEx.Term ℕ) : (tVar n).subst σ = σ n := rfl

/-- Grounding `tVar n` applies `ρ n`. -/
@[simp] theorem tVar_subst_ground (n : ℕ) (ρ : ℕ → GroundTerm langEx) :
    (tVar n).subst ρ = ρ n := rfl

/-- Relabeling `tVar n` gives `tVar (π n)`. -/
@[simp] theorem tVar_relabel (n : ℕ) (π : Equiv.Perm ℕ) :
    (tVar n).relabel π = tVar (π n) := rfl

/-- Filling the relabeled unary context `ctxG .hole` gives `tG`. -/
@[simp] theorem ctxG_relabel_fill (π : Equiv.Perm ℕ) (s : langEx.Term ℕ) :
    (TermContext.relabel π (ctxG TermContext.hole)).fill s = tG s := by
  change Term.func (L := langEx) (l := 1) () _ = Term.func (L := langEx) (l := 1) () _
  congr 1; funext ⟨i, hi⟩; match i with | 0 => rfl

theorem tVar_eq_var (n : ℕ) : tVar n = Term.var n := rfl

theorem tG_realize {M : Type*} [langEx.Structure M] (v : ℕ → M) (s : langEx.Term ℕ) :
    (tG s).realize v =
      Structure.funMap (L := langEx) (n := 1) () (fun _ : Fin 1 ↦ s.realize v) := by
  simp only [tG, Term.realize]
  congr 1; funext ⟨i, hi⟩; match i with | 0 => rfl

theorem tA_ex_realize {M : Type*} [langEx.Structure M] (v : ℕ → M) :
    tA_ex.realize v = Structure.funMap (L := langEx) (n := 0) ExConst.a Fin.elim0 := by
  change Structure.funMap (L := langEx) (n := 0) ExConst.a _ =
    Structure.funMap (L := langEx) (n := 0) ExConst.a Fin.elim0
  congr 1; funext i; exact Fin.elim0 i

@[simp] theorem not_hasFreeVarTerm_tA_ex (x : ℕ) : ¬ HasFreeVarTerm x tA_ex := by
  rw [hasFreeVarTerm_iff_mem_varFinset, tA_ex, varFinset_ofGroundTerm]
  exact Finset.notMem_empty x

@[simp] theorem not_hasFreeVarTerm_tB_ex (x : ℕ) : ¬ HasFreeVarTerm x tB_ex := by
  rw [hasFreeVarTerm_iff_mem_varFinset, tB_ex, varFinset_ofGroundTerm]
  exact Finset.notMem_empty x

@[simp] theorem hasFreeVarTerm_tVar_iff (x n : ℕ) : HasFreeVarTerm x (tVar n) ↔ x = n :=
  Iff.rfl

theorem hasFreeVarTerm_tG_iff (x : ℕ) (s : langEx.Term ℕ) :
    HasFreeVarTerm x (tG s) ↔ HasFreeVarTerm x s := by
  change (∃ i : Fin 1, HasFreeVarTerm x (arg1 s i)) ↔ HasFreeVarTerm x s
  exact ⟨fun ⟨⟨i, hi⟩, h⟩ ↦ match i, hi, h with | 0, _, h => h, fun h ↦ ⟨0, h⟩⟩

theorem hasFreeVarTerm_tF_iff (x : ℕ) (s t : langEx.Term ℕ) :
    HasFreeVarTerm x (tF s t) ↔ HasFreeVarTerm x s ∨ HasFreeVarTerm x t := by
  change (∃ i : Fin 2, HasFreeVarTerm x (arg2 s t i)) ↔ HasFreeVarTerm x s ∨ HasFreeVarTerm x t
  constructor
  · rintro ⟨⟨i, hi⟩, h⟩
    match i, hi, h with
    | 0, _, h => exact Or.inl h
    | 1, _, h => exact Or.inr h
  · rintro (hs | ht)
    · exact ⟨0, hs⟩
    · exact ⟨1, ht⟩

theorem hasFreeVarTerm_tH_iff (x : ℕ) (s t : langEx.Term ℕ) :
    HasFreeVarTerm x (tH s t) ↔ HasFreeVarTerm x s ∨ HasFreeVarTerm x t := by
  change (∃ i : Fin 2, HasFreeVarTerm x (arg2 s t i)) ↔ HasFreeVarTerm x s ∨ HasFreeVarTerm x t
  constructor
  · rintro ⟨⟨i, hi⟩, h⟩
    match i, hi, h with
    | 0, _, h => exact Or.inl h
    | 1, _, h => exact Or.inr h
  · rintro (hs | ht)
    · exact ⟨0, hs⟩
    · exact ⟨1, ht⟩

/-! ### Constant-weight Knuth–Bendix order (`f ≫ g ≫ h ≫ a ≫ b`, weight `1`) -/

/-- Constant-weight function assigning weight `1` to every function symbol in `langEx`. -/
@[expose] def kboWeight : GroundTerm langEx → ℕ
  | .var e => Empty.elim e
  | .func (l := 0) _ _ => 1
  | .func (l := 1) _ ts => 1 + kboWeight (ts 0)
  | .func (l := 2) _ ts => 1 + kboWeight (ts 0) + kboWeight (ts 1)
  | .func (l := _ + 3) f _ => PEmpty.elim f

/-- Precedence rank `b ↦ 0, a ↦ 1, h ↦ 2, g ↦ 3, f ↦ 4` encoding `f ≫ g ≫ h ≫ a ≫ b`. -/
@[expose] def kboPrec : GroundTerm langEx → ℕ
  | .var e => Empty.elim e
  | .func (l := 0) ExConst.b _ => 0
  | .func (l := 0) ExConst.a _ => 1
  | .func (l := 2) ExBin.h _ => 2
  | .func (l := 1) () _ => 3
  | .func (l := 2) ExBin.f _ => 4
  | .func (l := _ + 3) f _ => PEmpty.elim f

@[simp] theorem kboWeight_gA : kboWeight gA_ex = 1 := rfl
@[simp] theorem kboWeight_gB : kboWeight gB_ex = 1 := rfl
@[simp] theorem kboWeight_gG (s : GroundTerm langEx) : kboWeight (gG s) = 1 + kboWeight s := rfl
@[simp] theorem kboWeight_gF (s t : GroundTerm langEx) :
    kboWeight (gF s t) = 1 + kboWeight s + kboWeight t := rfl
@[simp] theorem kboWeight_gH (s t : GroundTerm langEx) :
    kboWeight (gH s t) = 1 + kboWeight s + kboWeight t := rfl

@[simp] theorem kboPrec_gB : kboPrec gB_ex = 0 := rfl
@[simp] theorem kboPrec_gA : kboPrec gA_ex = 1 := rfl
@[simp] theorem kboPrec_gH (s t : GroundTerm langEx) : kboPrec (gH s t) = 2 := rfl
@[simp] theorem kboPrec_gG (s : GroundTerm langEx) : kboPrec (gG s) = 3 := rfl
@[simp] theorem kboPrec_gF (s t : GroundTerm langEx) : kboPrec (gF s t) = 4 := rfl

/-- Every ground term over `langEx` has weight at least `1`. -/
theorem kboWeight_pos : ∀ s : GroundTerm langEx, 1 ≤ kboWeight s
  | .var e => Empty.elim e
  | .func (l := 0) _ _ => Nat.le_refl 1
  | .func (l := 1) _ _ => Nat.le_add_right 1 _
  | .func (l := 2) _ _ => by simp only [kboWeight]; omega
  | .func (l := _ + 3) f _ => PEmpty.elim f

private lemma fin1_eq_zero (i : Fin 1) : i = 0 := Fin.eq_zero i

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨val, hval⟩
  match val with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

/-- Filling the same context preserves weight differences. -/
theorem kboWeight_fill_add (ctx : TermContext langEx Empty) (s t : GroundTerm langEx) :
    kboWeight (ctx.fill s) + kboWeight t = kboWeight (ctx.fill t) + kboWeight s := by
  induction ctx with
  | hole => exact Nat.add_comm _ _
  | func f i args c ih =>
    rename_i n
    match n with
    | 0 => exact Fin.elim0 i
    | 1 =>
      rw [fin1_eq_zero i]
      simp only [TermContext.fill_func, kboWeight, ↓reduceIte]
      omega
    | 2 =>
      rcases fin2_cases i with rfl | rfl
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [TermContext.fill_func, kboWeight, ↓reduceIte, h10]
        omega
      · have h01 : (0 : Fin 2) ≠ 1 := by decide
        simp only [TermContext.fill_func, kboWeight, ↓reduceIte, h01]
        omega
    | _ + 3 => exact PEmpty.elim f

/-- Any non-trivial context strictly increases `kboWeight`. -/
theorem kboWeight_fill_gt_of_ne_hole (ctx : TermContext langEx Empty) (s : GroundTerm langEx)
    (hne : ctx ≠ .hole) : kboWeight s < kboWeight (ctx.fill s) := by
  induction ctx with
  | hole => exact False.elim (hne rfl)
  | func f i args c ih =>
    rename_i n
    have hge : kboWeight s ≤ kboWeight (c.fill s) := by
      by_cases hc : c = .hole
      · subst hc; exact Nat.le_refl _
      · exact Nat.le_of_lt (ih hc)
    match n with
    | 0 => exact Fin.elim0 i
    | 1 =>
      rw [fin1_eq_zero i]
      simp only [TermContext.fill_func, kboWeight, ↓reduceIte]
      omega
    | 2 =>
      rcases fin2_cases i with rfl | rfl
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [TermContext.fill_func, kboWeight, ↓reduceIte, h10]
        have := kboWeight_pos (args 1)
        omega
      · have h01 : (0 : Fin 2) ≠ 1 := by decide
        simp only [TermContext.fill_func, kboWeight, ↓reduceIte, h01]
        have := kboWeight_pos (args 0)
        omega
    | _ + 3 => exact PEmpty.elim f

/-- Strict constant-weight KBO comparison `s ≻ t` on `GroundTerm langEx`: compare `kboWeight`,
then head precedence `kboPrec`, then arguments lexicographically left-to-right. -/
def kboGt (s t : GroundTerm langEx) : Prop :=
  kboWeight t < kboWeight s ∨
  (kboWeight s = kboWeight t ∧
    (kboPrec t < kboPrec s ∨
      (kboPrec s = kboPrec t ∧
        match s, t with
        | .func (l := 1) () ts₁, .func (l := 1) () ts₂ =>
          kboGt (ts₁ 0) (ts₂ 0)
        | .func (l := 2) f₁ ts₁, .func (l := 2) f₂ ts₂ =>
          f₁ = f₂ ∧ (kboGt (ts₁ 0) (ts₂ 0) ∨ (ts₁ 0 = ts₂ 0 ∧ kboGt (ts₁ 1) (ts₂ 1)))
        | _, _ => False)))
termination_by kboWeight s
decreasing_by
  · simp only [kboWeight]; omega
  · simp only [kboWeight]; have := kboWeight_pos (ts₁ 1); omega
  · simp only [kboWeight]; have := kboWeight_pos (ts₁ 0); omega

private lemma kboGt_unfold (s t : GroundTerm langEx) :
    kboGt s t ↔
      kboWeight t < kboWeight s ∨
      (kboWeight s = kboWeight t ∧
        (kboPrec t < kboPrec s ∨
          (kboPrec s = kboPrec t ∧
            match s, t with
            | .func (l := 1) () ts₁, .func (l := 1) () ts₂ =>
              kboGt (ts₁ 0) (ts₂ 0)
            | .func (l := 2) f₁ ts₁, .func (l := 2) f₂ ts₂ =>
              f₁ = f₂ ∧ (kboGt (ts₁ 0) (ts₂ 0) ∨ (ts₁ 0 = ts₂ 0 ∧ kboGt (ts₁ 1) (ts₂ 1)))
            | _, _ => False))) := by
  rw [kboGt.eq_def]

private lemma kboGt_irrefl : ∀ s : GroundTerm langEx, ¬ kboGt s s := by
  intro s
  induction hW : kboWeight s using Nat.strong_induction_on generalizing s with
  | _ W ih =>
    intro h
    rw [kboGt_unfold] at h
    rcases h with hlt | ⟨_, hplt | ⟨_, hlex⟩⟩
    · exact Nat.lt_irrefl _ hlt
    · exact Nat.lt_irrefl _ hplt
    · rcases groundTerm_langEx_cases s with rfl | rfl | ⟨u, rfl⟩ | ⟨u, v, rfl⟩ | ⟨u, v, rfl⟩
      · exact hlex
      · exact hlex
      · exact ih (kboWeight u) (by simp [← hW]) u rfl hlex
      · rcases hlex.2 with hu | ⟨_, hv⟩
        · exact ih (kboWeight u) (by simp only [← hW, kboWeight_gF]; have := kboWeight_pos v; omega)
            u rfl hu
        · exact ih (kboWeight v) (by simp only [← hW, kboWeight_gF]; have := kboWeight_pos u; omega)
            v rfl hv
      · rcases hlex.2 with hu | ⟨_, hv⟩
        · exact ih (kboWeight u) (by simp only [← hW, kboWeight_gH]; have := kboWeight_pos v; omega)
            u rfl hu
        · exact ih (kboWeight v) (by simp only [← hW, kboWeight_gH]; have := kboWeight_pos u; omega)
            v rfl hv

private lemma kboGt_trans : ∀ {s t u : GroundTerm langEx}, kboGt s t → kboGt t u → kboGt s u := by
  intro s
  induction hW : kboWeight s using Nat.strong_induction_on generalizing s with
  | _ W ih =>
    intro t u hst htu
    rw [kboGt_unfold] at hst htu ⊢
    rcases hst with h1 | ⟨hw1, hp1 | ⟨hpe1, hl1⟩⟩
    · rcases htu with h2 | ⟨hw2, _⟩
      · exact Or.inl (Nat.lt_trans h2 h1)
      · exact Or.inl (hw2 ▸ h1)
    · rcases htu with h2 | ⟨hw2, hp2 | ⟨hpe2, hl2⟩⟩
      · exact Or.inl (hw1 ▸ h2)
      · exact Or.inr ⟨hw1.trans hw2, Or.inl (Nat.lt_trans hp2 hp1)⟩
      · exact Or.inr ⟨hw1.trans hw2, Or.inl (hpe2 ▸ hp1)⟩
    · rcases htu with h2 | ⟨hw2, hp2 | ⟨hpe2, hl2⟩⟩
      · exact Or.inl (hw1 ▸ h2)
      · exact Or.inr ⟨hw1.trans hw2, Or.inl (hpe1 ▸ hp2)⟩
      · refine Or.inr ⟨hw1.trans hw2, Or.inr ⟨hpe1.trans hpe2, ?_⟩⟩
        rcases groundTerm_langEx_cases s with rfl | rfl | ⟨s₁, rfl⟩ |
            ⟨s₁, s₂, rfl⟩ | ⟨s₁, s₂, rfl⟩ <;>
          rcases groundTerm_langEx_cases t with rfl | rfl | ⟨t₁, rfl⟩ |
            ⟨t₁, t₂, rfl⟩ | ⟨t₁, t₂, rfl⟩ <;>
          rcases groundTerm_langEx_cases u with rfl | rfl | ⟨u₁, rfl⟩ |
            ⟨u₁, u₂, rfl⟩ | ⟨u₁, u₂, rfl⟩
        all_goals
          simp at hpe1 hpe2
        · exact False.elim hl1
        · exact False.elim hl1
        · exact ih (kboWeight s₁) (by simp [← hW]) rfl hl1 hl2
        · dsimp only [gF, arg2] at hl1 hl2 ⊢
          refine ⟨rfl, ?_⟩
          rcases hl1.2 with hs1 | ⟨rfl, hs2⟩ <;> rcases hl2.2 with ht1 | ⟨rfl, ht2⟩
          · exact Or.inl (ih (kboWeight s₁)
              (by simp only [← hW, kboWeight_gF]; have := kboWeight_pos s₂; omega) rfl hs1 ht1)
          · exact Or.inl hs1
          · exact Or.inl ht1
          · exact Or.inr ⟨rfl, ih (kboWeight s₂)
              (by simp only [← hW, kboWeight_gF]; have := kboWeight_pos s₁; omega) rfl hs2 ht2⟩
        · dsimp only [gH, arg2] at hl1 hl2 ⊢
          refine ⟨rfl, ?_⟩
          rcases hl1.2 with hs1 | ⟨rfl, hs2⟩ <;> rcases hl2.2 with ht1 | ⟨rfl, ht2⟩
          · exact Or.inl (ih (kboWeight s₁)
              (by simp only [← hW, kboWeight_gH]; have := kboWeight_pos s₂; omega) rfl hs1 ht1)
          · exact Or.inl hs1
          · exact Or.inl ht1
          · exact Or.inr ⟨rfl, ih (kboWeight s₂)
              (by simp only [← hW, kboWeight_gH]; have := kboWeight_pos s₁; omega) rfl hs2 ht2⟩

private lemma kboGt_total : ∀ s t : GroundTerm langEx, s = t ∨ kboGt s t ∨ kboGt t s := by
  intro s
  induction hW : kboWeight s using Nat.strong_induction_on generalizing s with
  | _ W ih =>
    intro t
    rcases Nat.lt_trichotomy (kboWeight s) (kboWeight t) with hlt | hweq | hgt
    · exact Or.inr (Or.inr (by rw [kboGt_unfold]; exact Or.inl hlt))
    · rcases Nat.lt_trichotomy (kboPrec s) (kboPrec t) with hplt | hpeq | hpgt
      · exact Or.inr (Or.inr (by rw [kboGt_unfold]; exact Or.inr ⟨hweq.symm, Or.inl hplt⟩))
      · rcases groundTerm_langEx_cases s with rfl | rfl | ⟨s₁, rfl⟩ |
            ⟨s₁, s₂, rfl⟩ | ⟨s₁, s₂, rfl⟩ <;>
          rcases groundTerm_langEx_cases t with rfl | rfl | ⟨t₁, rfl⟩ |
            ⟨t₁, t₂, rfl⟩ | ⟨t₁, t₂, rfl⟩
        all_goals
          simp at hpeq
        · exact Or.inl rfl
        · exact Or.inl rfl
        · rcases ih (kboWeight s₁) (by simp [← hW]) s₁ rfl t₁ with rfl | h1 | h2
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (by rw [kboGt_unfold]; exact Or.inr ⟨hweq, Or.inr ⟨rfl, h1⟩⟩))
          · exact Or.inr (Or.inr (by rw [kboGt_unfold]; exact Or.inr ⟨hweq.symm, Or.inr ⟨rfl, h2⟩⟩))
        · rcases ih (kboWeight s₁)
              (by simp only [← hW, kboWeight_gF]; have := kboWeight_pos s₂; omega) s₁ rfl t₁ with
            rfl | h1 | h2
          · rcases ih (kboWeight s₂)
                (by simp only [← hW, kboWeight_gF]; have := kboWeight_pos s₁; omega) s₂ rfl t₂ with
              rfl | h3 | h4
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (by
                rw [kboGt_unfold]; exact Or.inr ⟨hweq, Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, h3⟩⟩⟩))
            · exact Or.inr (Or.inr (by
                rw [kboGt_unfold]; exact Or.inr ⟨hweq.symm, Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, h4⟩⟩⟩))
          · exact Or.inr (Or.inl (by
              rw [kboGt_unfold]; exact Or.inr ⟨hweq, Or.inr ⟨rfl, rfl, Or.inl h1⟩⟩))
          · exact Or.inr (Or.inr (by
              rw [kboGt_unfold]; exact Or.inr ⟨hweq.symm, Or.inr ⟨rfl, rfl, Or.inl h2⟩⟩))
        · rcases ih (kboWeight s₁)
              (by simp only [← hW, kboWeight_gH]; have := kboWeight_pos s₂; omega) s₁ rfl t₁ with
            rfl | h1 | h2
          · rcases ih (kboWeight s₂)
                (by simp only [← hW, kboWeight_gH]; have := kboWeight_pos s₁; omega) s₂ rfl t₂ with
              rfl | h3 | h4
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (by
                rw [kboGt_unfold]; exact Or.inr ⟨hweq, Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, h3⟩⟩⟩))
            · exact Or.inr (Or.inr (by
                rw [kboGt_unfold]; exact Or.inr ⟨hweq.symm, Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, h4⟩⟩⟩))
          · exact Or.inr (Or.inl (by
              rw [kboGt_unfold]; exact Or.inr ⟨hweq, Or.inr ⟨rfl, rfl, Or.inl h1⟩⟩))
          · exact Or.inr (Or.inr (by
              rw [kboGt_unfold]; exact Or.inr ⟨hweq.symm, Or.inr ⟨rfl, rfl, Or.inl h2⟩⟩))
      · exact Or.inr (Or.inl (by rw [kboGt_unfold]; exact Or.inr ⟨hweq, Or.inl hpgt⟩))
    · exact Or.inr (Or.inl (by rw [kboGt_unfold]; exact Or.inl hgt))

private lemma kboGt_wf : WellFounded (fun t s : GroundTerm langEx ↦ kboGt s t) := by
  let lt := fun t s : GroundTerm langEx ↦ kboGt s t
  have hmain : ∀ W : ℕ, ∀ s : GroundTerm langEx, kboWeight s = W → Acc lt s := by
    intro W
    induction W using Nat.strong_induction_on with
    | _ W ihW =>
      have hprec : ∀ p : ℕ, ∀ s : GroundTerm langEx,
          kboWeight s = W → kboPrec s ≤ p → Acc lt s := by
        intro p
        induction p with
        | zero =>
          intro s hW hp
          refine Acc.intro s fun t hgt ↦ ?_
          rw [show lt t s ↔ kboGt s t from Iff.rfl, kboGt_unfold] at hgt
          rcases hgt with hlt | ⟨hweq, hplt | ⟨_, hlex⟩⟩
          · exact ihW (kboWeight t) (hW ▸ hlt) t rfl
          · omega
          · rcases groundTerm_langEx_cases s with rfl | rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
            all_goals simp at hp
            exact False.elim (by
              rcases groundTerm_langEx_cases t with rfl | rfl | ⟨_, rfl⟩ |
                ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hlex)
        | succ p ihp =>
          intro s hW hp
          rcases Nat.eq_or_lt_of_le hp with hpeq | hplt
          · rcases groundTerm_langEx_cases s with rfl | rfl | ⟨u, rfl⟩ |
                ⟨u, v, rfl⟩ | ⟨u, v, rfl⟩
            · refine Acc.intro gA_ex fun t hgt ↦ ?_
              rw [show lt t gA_ex ↔ kboGt gA_ex t from Iff.rfl, kboGt_unfold] at hgt
              rcases hgt with hlt | ⟨hweq, hp' | ⟨_, hlex⟩⟩
              · exact ihW (kboWeight t) (hW ▸ hlt) t rfl
              · exact ihp t (hweq ▸ hW) (by simp at hpeq hp'; omega)
              · exact False.elim (by
                  rcases groundTerm_langEx_cases t with rfl | rfl | ⟨_, rfl⟩ |
                    ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hlex)
            · simp at hpeq
            · have hu_acc : Acc lt u := ihW (kboWeight u) (by simp [← hW]) u rfl
              have hG : ∀ x : GroundTerm langEx, Acc lt x →
                  kboWeight (gG x) = W → Acc lt (gG x) := by
                intro x hacc
                induction hacc with
                | intro x _ ihx =>
                  intro hWx
                  refine Acc.intro (gG x) fun t hgt ↦ ?_
                  rw [show lt t (gG x) ↔ kboGt (gG x) t from Iff.rfl, kboGt_unfold] at hgt
                  rcases hgt with hlt | ⟨hweq, hp' | ⟨hpe, hlex⟩⟩
                  · exact ihW (kboWeight t) (hWx ▸ hlt) t rfl
                  · exact ihp t (hweq ▸ hWx) (by simp at hpeq hp'; omega)
                  · rcases groundTerm_langEx_cases t with rfl | rfl | ⟨y, rfl⟩ |
                        ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
                    all_goals simp at hpe
                    exact ihx y hlex (hweq ▸ hWx)
              exact hG u hu_acc hW
            · have hF : ∀ x : GroundTerm langEx, Acc lt x →
                  ∀ y : GroundTerm langEx, Acc lt y → kboWeight (gF x y) = W → Acc lt (gF x y) := by
                intro x hx
                induction hx with
                | intro x _ ihx =>
                  intro y hy
                  induction hy with
                  | intro y _ ihy =>
                    intro hWxy
                    refine Acc.intro (gF x y) fun t hgt ↦ ?_
                    rw [show lt t (gF x y) ↔ kboGt (gF x y) t from Iff.rfl, kboGt_unfold] at hgt
                    rcases hgt with hlt | ⟨hweq, hp' | ⟨hpe, hlex⟩⟩
                    · exact ihW (kboWeight t) (hWxy ▸ hlt) t rfl
                    · exact ihp t (hweq ▸ hWxy) (by simp at hpeq hp'; omega)
                    · rcases groundTerm_langEx_cases t with rfl | rfl | ⟨_, rfl⟩ |
                          ⟨x', y', rfl⟩ | ⟨_, _, rfl⟩
                      all_goals simp at hpe
                      dsimp only [gF, arg2] at hlex
                      rcases hlex.2 with hx' | ⟨rfl, hy'⟩
                      · have hy'_acc : Acc lt y' := ihW (kboWeight y')
                          (by
                            have h1 : kboWeight (gF x' y') = W := hweq ▸ hWxy
                            simp only [kboWeight_gF] at h1
                            have := kboWeight_pos x'; omega) y' rfl
                        exact ihx x' hx' y' hy'_acc (hweq ▸ hWxy)
                      · exact ihy y' hy' (hweq ▸ hWxy)
              exact hF u
                (ihW (kboWeight u)
                  (by simp only [← hW, kboWeight_gF]; have := kboWeight_pos v; omega) u rfl)
                v (ihW (kboWeight v)
                  (by simp only [← hW, kboWeight_gF]; have := kboWeight_pos u; omega) v rfl)
                hW
            · have hH : ∀ x : GroundTerm langEx, Acc lt x →
                  ∀ y : GroundTerm langEx, Acc lt y → kboWeight (gH x y) = W → Acc lt (gH x y) := by
                intro x hx
                induction hx with
                | intro x _ ihx =>
                  intro y hy
                  induction hy with
                  | intro y _ ihy =>
                    intro hWxy
                    refine Acc.intro (gH x y) fun t hgt ↦ ?_
                    rw [show lt t (gH x y) ↔ kboGt (gH x y) t from Iff.rfl, kboGt_unfold] at hgt
                    rcases hgt with hlt | ⟨hweq, hp' | ⟨hpe, hlex⟩⟩
                    · exact ihW (kboWeight t) (hWxy ▸ hlt) t rfl
                    · exact ihp t (hweq ▸ hWxy) (by simp at hpeq hp'; omega)
                    · rcases groundTerm_langEx_cases t with rfl | rfl | ⟨_, rfl⟩ |
                          ⟨_, _, rfl⟩ | ⟨x', y', rfl⟩
                      all_goals simp at hpe
                      dsimp only [gH, arg2] at hlex
                      rcases hlex.2 with hx' | ⟨rfl, hy'⟩
                      · have hy'_acc : Acc lt y' := ihW (kboWeight y')
                          (by
                            have h1 : kboWeight (gH x' y') = W := hweq ▸ hWxy
                            simp only [kboWeight_gH] at h1
                            have := kboWeight_pos x'; omega) y' rfl
                        exact ihx x' hx' y' hy'_acc (hweq ▸ hWxy)
                      · exact ihy y' hy' (hweq ▸ hWxy)
              exact hH u
                (ihW (kboWeight u)
                  (by simp only [← hW, kboWeight_gH]; have := kboWeight_pos v; omega) u rfl)
                v (ihW (kboWeight v)
                  (by simp only [← hW, kboWeight_gH]; have := kboWeight_pos u; omega) v rfl)
                hW
          · exact ihp s hW (Nat.lt_succ_iff.mp hplt)
      intro s hW
      exact hprec (kboPrec s) s hW (Nat.le_refl _)
  exact ⟨fun s ↦ hmain (kboWeight s) s rfl⟩

private lemma kboGt_context_mono (ctx : TermContext langEx Empty) {s t : GroundTerm langEx}
    (h : kboGt s t) : kboGt (ctx.fill s) (ctx.fill t) := by
  induction ctx with
  | hole => exact h
  | func f i args c ih =>
    rename_i n
    have hw := kboWeight_fill_add (TermContext.func f i args c) s t
    rcases Nat.lt_or_eq_of_le (show kboWeight t ≤ kboWeight s by
        rw [kboGt_unfold] at h
        rcases h with hlt | ⟨heq, _⟩
        · exact Nat.le_of_lt hlt
        · omega) with hlt | hweq
    · rw [kboGt_unfold]; exact Or.inl (by omega)
    · have hweq_fill : kboWeight ((TermContext.func f i args c).fill s) =
          kboWeight ((TermContext.func f i args c).fill t) := by omega
      match n with
      | 0 => exact Fin.elim0 i
      | 1 =>
        cases f
        have hi0 : i = 0 := fin1_eq_zero i
        subst hi0
        rw [kboGt_unfold]
        refine Or.inr ⟨hweq_fill, Or.inr ⟨rfl, ?_⟩⟩
        change kboGt (if (0 : Fin 1) = 0 then c.fill s else args 0)
          (if (0 : Fin 1) = 0 then c.fill t else args 0)
        simpa using ih
      | 2 =>
        rcases fin2_cases i with rfl | rfl
        · rw [kboGt_unfold]
          have hprec_eq : kboPrec ((TermContext.func f 0 args c).fill s) =
              kboPrec ((TermContext.func f 0 args c).fill t) := by cases f <;> rfl
          refine Or.inr ⟨hweq_fill, Or.inr ⟨hprec_eq, rfl, Or.inl ?_⟩⟩
          simpa using ih
        · rw [kboGt_unfold]
          have hprec_eq : kboPrec ((TermContext.func f 1 args c).fill s) =
              kboPrec ((TermContext.func f 1 args c).fill t) := by cases f <;> rfl
          have h01 : (0 : Fin 2) ≠ 1 := by decide
          refine Or.inr ⟨hweq_fill, Or.inr ⟨hprec_eq, rfl, Or.inr ⟨?_, ?_⟩⟩⟩
          · simp [h01]
          · simpa using ih
      | _ + 3 => exact PEmpty.elim f

/-- Constant-weight Knuth–Bendix order (`f ≫ g ≫ h ≫ a ≫ b`, constant weight `1`) as a
`SimplificationOrder` on `langEx` (`main.tex:681`). -/
def kboOrd : SimplificationOrder langEx where
  gt := kboGt
  irrefl := kboGt_irrefl
  trans := kboGt_trans
  total := kboGt_total
  wf := kboGt_wf
  subterm ctx s hne := by
    rw [kboGt_unfold]
    exact Or.inl (kboWeight_fill_gt_of_ne_hole ctx s hne)
  context_mono := kboGt_context_mono

/-- Extended term algebra `T_R(Σ_ex)` interpreting the binary ordering relation as `kboOrd.gt`. -/
@[expose] def kboStruct : RedundancyStructure langEx where
  struct :=
    { funMap := fun f ts ↦ Term.func f ts
      RelMap := fun {n} R xs ↦
        match n, R with
        | 2, () => kboOrd.gt (xs 0) (xs 1)
        | 0, r | 1, r | _ + 3, r => PEmpty.elim r }
  isTermAlgebra _ _ := rfl
  ord := kboOrd
  gtRel := ()
  relMap_gtRel _ _ := Iff.rfl

/-- The simplification order of `kboStruct` is `kboOrd`. -/
@[simp] theorem kboStruct_ord : kboStruct.ord = kboOrd := rfl

/-! ### KBO comparison lemmas for Section 6 examples -/

/-- Weight strictly dominates in `kboOrd`. -/
theorem kboOrd_gt_of_weight_lt {s t : GroundTerm langEx} (h : kboWeight t < kboWeight s) :
    kboOrd.gt s t := by
  change kboGt s t; rw [kboGt_unfold]; exact Or.inl h

/-- Equal weights compare by head precedence in `kboOrd`. -/
theorem kboOrd_gt_of_weight_eq_prec_lt {s t : GroundTerm langEx}
    (hw : kboWeight s = kboWeight t) (hp : kboPrec t < kboPrec s) : kboOrd.gt s t := by
  change kboGt s t; rw [kboGt_unfold]; exact Or.inr ⟨hw, Or.inl hp⟩

/-- `a ≻ b` in `kboOrd`. -/
theorem kboOrd_gt_gA_gB : kboOrd.gt gA_ex gB_ex :=
  kboOrd_gt_of_weight_eq_prec_lt rfl (by decide)

/-- `kboOrd.gt s t` implies `kboWeight t ≤ kboWeight s`. -/
theorem kboWeight_le_of_kboGt {s t : GroundTerm langEx} (h : kboOrd.gt s t) :
    kboWeight t ≤ kboWeight s := by
  change kboGt s t at h
  rw [kboGt_unfold] at h
  rcases h with hlt | ⟨heq, _⟩
  · exact Nat.le_of_lt hlt
  · omega

/-- Commuting binary `h`: `h(s, t) ≻ h(t, s) ↔ s ≻ t`. -/
theorem kboOrd_gt_gH_swap (s t : GroundTerm langEx) :
    kboOrd.gt (gH s t) (gH t s) ↔ kboOrd.gt s t := by
  change kboGt (gH s t) (gH t s) ↔ kboGt s t
  rw [kboGt_unfold]
  have hweq : kboWeight (gH s t) = kboWeight (gH t s) := by simp [kboWeight_gH]; omega
  constructor
  · rintro (hlt | ⟨_, hp | ⟨_, hl⟩⟩)
    · omega
    · simp at hp
    · rcases hl.2 with h1 | ⟨heq, h2⟩
      · exact h1
      · have hst : s = t := heq
        subst hst
        exact False.elim (kboGt_irrefl s h2)
  · intro h
    exact Or.inr ⟨hweq, Or.inr ⟨rfl, rfl, Or.inl h⟩⟩

/-- Commuting binary `f`: `f(s, t) ≻ f(t, s) ↔ s ≻ t`. -/
theorem kboOrd_gt_gF_swap (s t : GroundTerm langEx) :
    kboOrd.gt (gF s t) (gF t s) ↔ kboOrd.gt s t := by
  change kboGt (gF s t) (gF t s) ↔ kboGt s t
  rw [kboGt_unfold]
  have hweq : kboWeight (gF s t) = kboWeight (gF t s) := by simp [kboWeight_gF]; omega
  constructor
  · rintro (hlt | ⟨_, hp | ⟨_, hl⟩⟩)
    · omega
    · simp at hp
    · rcases hl.2 with h1 | ⟨heq, h2⟩
      · exact h1
      · have hst : s = t := heq
        subst hst
        exact False.elim (kboGt_irrefl s h2)
  · intro h
    exact Or.inr ⟨hweq, Or.inr ⟨rfl, rfl, Or.inl h⟩⟩

/-- Example 2 KBO orientation lemma (`main.tex:867`): under constant-weight KBO with `f ≫ g`,
`g(h(x, y)) ≻ f(g(y), y)` implies `x ≻ y` for every ground instantiation. -/
theorem kboOrd_example2_orientation (x y : GroundTerm langEx)
    (h : kboOrd.gt (gG (gH x y)) (gF (gG y) y)) : kboOrd.gt x y := by
  change kboGt (gG (gH x y)) (gF (gG y) y) at h
  rw [kboGt_unfold] at h
  rcases h with hlt | ⟨_, hp | ⟨hpe, _⟩⟩
  · simp only [kboWeight_gG, kboWeight_gH, kboWeight_gF] at hlt
    exact kboOrd_gt_of_weight_lt (by omega)
  · simp at hp
  · simp at hpe

end Papers.arxiv_2505_22213

end
