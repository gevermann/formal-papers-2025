module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Kappé, "On Propositional Program
   Equivalence (extended abstract)", arXiv:2507.07480, https://arxiv.org/abs/2507.07480.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07480.GKATOperational

import Mathlib.Tactic.Basic

/-!
# GKAT Axiomatizations, Soundness, and Syntactic Program Equivalences

This module formalizes the GKAT axiomatizations from Sections 3.2 and 3.4 of
`arXiv:2507.07480`:

- `GKATBisimBase`: Figure 4 without right-annihilation `e · 0 ≡ 0` (the common bisimilarity-sound
  core, with the repaired associativity law `(e +_b f) +_c g ≡ e +_{b · c} (f +_c g)`,
  `main.tex:395-418, 576`).
- `GKATEquivBase`: Full Figure 4 including `e · 0 ≡ 0` (`main.tex:395-418`).
- `GKATEquivUFP`: Figure 4 plus the 1-variable unique fixed point rule `UFP` (`main.tex:451`).
- `GKATLeLFP`: Inequational GKAT preorder with the least fixed point rule `LFP`
  (`main.tex:454-456`).
- `GKATBisimEquivUA` and `GKATEquivUA`: Multi-variable unique solutions systems `UA` without and
  with `e · 0 ≡ 0` (`main.tex:463-465, 575-577`).

## Main results

- `gkatBisimEquivUA_sound`: Soundness of `GKATBisimEquivUA` for `GKATBisimilar`.
- `gkatEquivUA_sound`, `gkatEquivUFP_sound`, `gkatEquivBase_sound`, `gkatLeLFP_sound`: Soundness
  for guarded-string language semantics (`main.tex:427, 451, 456, 464`).
- `unguarded_ufp_unsound`: Counterexample showing unguarded UFP fails at `e = f = g = b = 1`
  (`main.tex:433-435`).
- `gkat_loop_post_guard`, `gkat_inf_loop_eq_zero`: Syntactic derivations of `e^(b) ≡ e^(b) · b̄`
  and `e^(1) ≡ 0` (`main.tex:567`).
- `tripleLoop_gkatEquivUFP_singleLoop`: Purely syntactic GKAT proof (with 1-variable UFP) of the
  Figure 1 tree-traversal equivalence (`main.tex:140, 143, 363`).
-/

public section

namespace Papers.arxiv_2507_07480

universe u v

/-! ## Boolean test equivalence and guarded multi-variable systems -/

/-- Boolean-algebraic equivalence of Boolean test expressions `b ≡ c` (holding at every atom). -/
def BExpEquiv {T : Type u} (b c : BExp T) : Prop :=
  ∀ α : Atom T, b.evalAtom α ↔ c.evalAtom α

/-- Characterization of `BExpEquiv`. -/
theorem bExpEquiv_iff {T : Type u} {b c : BExp T} :
    BExpEquiv b c ↔ ∀ α : Atom T, b.evalAtom α ↔ c.evalAtom α := Iff.rfl

/-- Reflexivity of `BExpEquiv`. -/
theorem bExpEquiv_refl {T : Type u} (b : BExp T) : BExpEquiv b b :=
  fun _ ↦ Iff.rfl

/-- Symmetry of `BExpEquiv`. -/
theorem bExpEquiv_symm {T : Type u} {b c : BExp T} (h : BExpEquiv b c) : BExpEquiv c b :=
  fun α ↦ (h α).symm

/-- Transitivity of `BExpEquiv`. -/
theorem bExpEquiv_trans {T : Type u} {b c d : BExp T}
    (h₁ : BExpEquiv b c) (h₂ : BExpEquiv c d) : BExpEquiv b d :=
  fun α ↦ (h₁ α).trans (h₂ α)

/-- Mapping along `ft : T₁ → T₂` preserves `BExpEquiv`. -/
theorem bExpEquiv_map {T₁ : Type u} {T₂ : Type v} (ft : T₁ → T₂) {b c : BExp T₁}
    (h : BExpEquiv b c) : BExpEquiv (b.map ft) (c.map ft) := by
  have heval : ∀ (d : BExp T₁) (α : Atom T₂),
      (d.map ft).evalAtom α ↔ d.evalAtom (ft ⁻¹' α) := by
    intro d α
    induction d with
    | zero => simp
    | one => simp
    | prim t => simp
    | or d₁ d₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | and d₁ d₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | not d ih => simp [ih]
  intro α
  rw [heval b α, heval c α]
  exact h (ft ⁻¹' α)

/-- Guarded right-hand side of an equation in `n` unknowns over GKAT expressions
(`main.tex:463-465`). -/
inductive GuardedRHS (T : Type u) (A : Type v) (n : ℕ) : Type (max u v) where
  /-- Constant (unknown-free) GKAT expression `f`. -/
  | const : GExp T A → GuardedRHS T A n
  /-- Left-guarded variable occurrence `e · x_j`. -/
  | seqVar : GExp T A → Fin n → GuardedRHS T A n
  /-- Guarded conditional branch `r₁ +_b r₂`. -/
  | ite : BExp T → GuardedRHS T A n → GuardedRHS T A n → GuardedRHS T A n

/-- Productivity (Salomaa guardedness) side condition on a `GuardedRHS`: every variable
coefficient `e` satisfies `E(e) ≡ 0` (`main.tex:451, 463-464`). -/
def GuardedRHS.IsProductive {T : Type u} {A : Type v} {n : ℕ} : GuardedRHS T A n → Prop
  | .const _ => True
  | .seqVar e _ => BExpEquiv (skipTest e) .zero
  | .ite _ r₁ r₂ => r₁.IsProductive ∧ r₂.IsProductive

/-- Substitution of a vector of GKAT expressions `x : Fin n → GExp T A` into a `GuardedRHS`. -/
def GuardedRHS.subst {T : Type u} {A : Type v} {n : ℕ}
    (x : Fin n → GExp T A) : GuardedRHS T A n → GExp T A
  | .const c => c
  | .seqVar e j => .seq e (x j)
  | .ite b r₁ r₂ => .ite b (r₁.subst x) (r₂.subst x)

@[simp] theorem GuardedRHS.subst_const {T : Type u} {A : Type v} {n : ℕ}
    (x : Fin n → GExp T A) (c : GExp T A) :
    (GuardedRHS.const c).subst x = c := by rfl

@[simp] theorem GuardedRHS.subst_seqVar {T : Type u} {A : Type v} {n : ℕ}
    (x : Fin n → GExp T A) (e : GExp T A) (j : Fin n) :
    (GuardedRHS.seqVar e j).subst x = .seq e (x j) := by rfl

@[simp] theorem GuardedRHS.subst_ite {T : Type u} {A : Type v} {n : ℕ}
    (x : Fin n → GExp T A) (b : BExp T) (r₁ r₂ : GuardedRHS T A n) :
    (GuardedRHS.ite b r₁ r₂).subst x = .ite b (r₁.subst x) (r₂.subst x) := by rfl

@[simp] theorem GuardedRHS.isProductive_const {T : Type u} {A : Type v} {n : ℕ} (c : GExp T A) :
    (GuardedRHS.const (n := n) c).IsProductive ↔ True := Iff.rfl

@[simp] theorem GuardedRHS.isProductive_seqVar {T : Type u} {A : Type v} {n : ℕ}
    (e : GExp T A) (j : Fin n) :
    (GuardedRHS.seqVar e j).IsProductive ↔ BExpEquiv (skipTest e) .zero := Iff.rfl

@[simp] theorem GuardedRHS.isProductive_ite {T : Type u} {A : Type v} {n : ℕ}
    (b : BExp T) (r₁ r₂ : GuardedRHS T A n) :
    (GuardedRHS.ite b r₁ r₂).IsProductive ↔ r₁.IsProductive ∧ r₂.IsProductive := Iff.rfl

/-- Mapping primitive tests and actions across a `GuardedRHS`. -/
def GuardedRHS.map {T₁ T₂ : Type*} {A₁ A₂ : Type*} {n : ℕ}
    (ft : T₁ → T₂) (fa : A₁ → A₂) : GuardedRHS T₁ A₁ n → GuardedRHS T₂ A₂ n
  | .const c => .const (c.map ft fa)
  | .seqVar e j => .seqVar (e.map ft fa) j
  | .ite b r₁ r₂ => .ite (b.map ft) (r₁.map ft fa) (r₂.map ft fa)

/-- `GExp.map` commutes with `skipTest`. -/
theorem skipTest_map {T₁ T₂ : Type*} {A₁ A₂ : Type*}
    (ft : T₁ → T₂) (fa : A₁ → A₂) (e : GExp T₁ A₁) :
    skipTest (e.map ft fa) = (skipTest e).map ft := by
  induction e with
  | test b => simp
  | act p => simp
  | ite b e f ihe ihf => simp [ihe, ihf]
  | seq e f ihe ihf => simp [ihe, ihf]
  | loop b e _ => simp

/-- `GuardedRHS.map` preserves productivity. -/
theorem GuardedRHS.isProductive_map {T₁ T₂ : Type*} {A₁ A₂ : Type*} {n : ℕ}
    (ft : T₁ → T₂) (fa : A₁ → A₂) {r : GuardedRHS T₁ A₁ n} (h : r.IsProductive) :
    (r.map ft fa).IsProductive := by
  induction r with
  | const _ => trivial
  | seqVar e j =>
    simp only [GuardedRHS.map, GuardedRHS.isProductive_seqVar, skipTest_map]
    simpa [BExp.map_zero] using bExpEquiv_map ft h
  | ite b r₁ r₂ ih₁ ih₂ =>
    exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- `GuardedRHS.map` commutes with `GuardedRHS.subst`. -/
theorem GuardedRHS.map_subst {T₁ T₂ : Type*} {A₁ A₂ : Type*} {n : ℕ}
    (ft : T₁ → T₂) (fa : A₁ → A₂) (x : Fin n → GExp T₁ A₁) (r : GuardedRHS T₁ A₁ n) :
    (r.subst x).map ft fa = (r.map ft fa).subst (fun i ↦ (x i).map ft fa) := by
  induction r with
  | const c => simp [GuardedRHS.map]
  | seqVar e j => simp [GuardedRHS.map]
  | ite b r₁ r₂ ih₁ ih₂ =>
    simp only [GuardedRHS.subst_ite, GuardedRHS.map, GExp.map_ite]
    rw [ih₁, ih₂]

/-! ## GKAT proof systems (`main.tex:395-465, 575-577`) -/

/-- Bisimilarity-sound base GKAT axioms (`Figure 4` without right-annihilation `e · 0 ≡ 0`, with
the repaired associativity law `(e +_b f) +_c g ≡ e +_{b · c} (f +_c g)`). -/
inductive GKATBisimBase {T : Type u} {A : Type v} : GExp T A → GExp T A → Prop where
  | refl (e : GExp T A) : GKATBisimBase e e
  | symm {e f : GExp T A} : GKATBisimBase e f → GKATBisimBase f e
  | trans {e f g : GExp T A} : GKATBisimBase e f → GKATBisimBase f g → GKATBisimBase e g
  | ite_congr {b b' : BExp T} {e e' f f' : GExp T A} :
      BExpEquiv b b' → GKATBisimBase e e' → GKATBisimBase f f' →
      GKATBisimBase (.ite b e f) (.ite b' e' f')
  | seq_congr {e e' f f' : GExp T A} :
      GKATBisimBase e e' → GKATBisimBase f f' → GKATBisimBase (.seq e f) (.seq e' f')
  | loop_congr {b b' : BExp T} {e e' : GExp T A} :
      BExpEquiv b b' → GKATBisimBase e e' → GKATBisimBase (.loop b e) (.loop b' e')
  | test_congr {b c : BExp T} : BExpEquiv b c → GKATBisimBase (.test b) (.test c)
  | test_and (b c : BExp T) : GKATBisimBase (.test (b.and c)) (.seq (.test b) (.test c))
  | test_or (b c : BExp T) : GKATBisimBase (.test (b.or c)) (.ite b (.test .one) (.test c))
  | ite_idem (b : BExp T) (e : GExp T A) : GKATBisimBase (.ite b e e) e
  | ite_skew_comm (b : BExp T) (e f : GExp T A) : GKATBisimBase (.ite b e f) (.ite b.not f e)
  | ite_skew_assoc (b c : BExp T) (e f g : GExp T A) :
      GKATBisimBase (.ite c (.ite b e f) g) (.ite (b.and c) e (.ite c f g))
  | ite_guard (b : BExp T) (e f : GExp T A) :
      GKATBisimBase (.ite b e f) (.ite b (.seq (.test b) e) f)
  | ite_right_distrib (b : BExp T) (e f g : GExp T A) :
      GKATBisimBase (.ite b (.seq e g) (.seq f g)) (.seq (.ite b e f) g)
  | seq_assoc (e f g : GExp T A) : GKATBisimBase (.seq (.seq e f) g) (.seq e (.seq f g))
  | zero_seq (e : GExp T A) : GKATBisimBase (.seq (.test .zero) e) (.test .zero)
  | one_seq (e : GExp T A) : GKATBisimBase (.seq (.test .one) e) e
  | seq_one (e : GExp T A) : GKATBisimBase (.seq e (.test .one)) e
  | loop_unroll (b : BExp T) (e : GExp T A) :
      GKATBisimBase (.loop b e) (.ite b (.seq e (.loop b e)) (.test .one))
  | loop_tighten (b c : BExp T) (e : GExp T A) :
      GKATBisimBase (.loop b (.seq (.test c) e)) (.loop b (.ite c e (.test .one)))

/-- Bisimilarity GKAT equivalence `GKATBisimEquivUA`: `GKATBisimBase` (Figure 4 without
`e · 0 ≡ 0`) plus the multi-variable unique solutions axiom scheme `UA` (`main.tex:575-577`). -/
inductive GKATBisimEquivUA {T : Type u} {A : Type v} : GExp T A → GExp T A → Prop where
  | of_base {e f : GExp T A} : GKATBisimBase e f → GKATBisimEquivUA e f
  | symm {e f : GExp T A} : GKATBisimEquivUA e f → GKATBisimEquivUA f e
  | trans {e f g : GExp T A} :
      GKATBisimEquivUA e f → GKATBisimEquivUA f g → GKATBisimEquivUA e g
  | ite_congr {b b' : BExp T} {e e' f f' : GExp T A} :
      BExpEquiv b b' → GKATBisimEquivUA e e' → GKATBisimEquivUA f f' →
      GKATBisimEquivUA (.ite b e f) (.ite b' e' f')
  | seq_congr {e e' f f' : GExp T A} :
      GKATBisimEquivUA e e' → GKATBisimEquivUA f f' →
      GKATBisimEquivUA (.seq e f) (.seq e' f')
  | loop_congr {b b' : BExp T} {e e' : GExp T A} :
      BExpEquiv b b' → GKATBisimEquivUA e e' →
      GKATBisimEquivUA (.loop b e) (.loop b' e')
  | ua {n : ℕ} (sys : Fin n → GuardedRHS T A n) (x y : Fin n → GExp T A) :
      (∀ i, (sys i).IsProductive) →
      (∀ i, GKATBisimEquivUA (x i) ((sys i).subst x)) →
      (∀ i, GKATBisimEquivUA (y i) ((sys i).subst y)) →
      ∀ i, GKATBisimEquivUA (x i) (y i)

/-- Full Figure 4 equational GKAT axioms (`main.tex:395-418`, adding right-annihilation
`e · 0 ≡ 0` to `GKATBisimBase`). -/
inductive GKATEquivBase {T : Type u} {A : Type v} : GExp T A → GExp T A → Prop where
  | of_bisim {e f : GExp T A} : GKATBisimBase e f → GKATEquivBase e f
  | seq_zero (e : GExp T A) : GKATEquivBase (.seq e (.test .zero)) (.test .zero)
  | symm {e f : GExp T A} : GKATEquivBase e f → GKATEquivBase f e
  | trans {e f g : GExp T A} : GKATEquivBase e f → GKATEquivBase f g → GKATEquivBase e g
  | ite_congr {b b' : BExp T} {e e' f f' : GExp T A} :
      BExpEquiv b b' → GKATEquivBase e e' → GKATEquivBase f f' →
      GKATEquivBase (.ite b e f) (.ite b' e' f')
  | seq_congr {e e' f f' : GExp T A} :
      GKATEquivBase e e' → GKATEquivBase f f' → GKATEquivBase (.seq e f) (.seq e' f')
  | loop_congr {b b' : BExp T} {e e' : GExp T A} :
      BExpEquiv b b' → GKATEquivBase e e' → GKATEquivBase (.loop b e) (.loop b' e')

/-- GKAT equational system with the 1-variable unique fixed point rule `UFP` (`main.tex:451`):
if `g ≡ e · g +_b f` and `E(e) ≡ 0`, then `g ≡ e^(b) · f`. -/
inductive GKATEquivUFP {T : Type u} {A : Type v} : GExp T A → GExp T A → Prop where
  | of_base {e f : GExp T A} : GKATEquivBase e f → GKATEquivUFP e f
  | symm {e f : GExp T A} : GKATEquivUFP e f → GKATEquivUFP f e
  | trans {e f g : GExp T A} : GKATEquivUFP e f → GKATEquivUFP f g → GKATEquivUFP e g
  | ite_congr {b b' : BExp T} {e e' f f' : GExp T A} :
      BExpEquiv b b' → GKATEquivUFP e e' → GKATEquivUFP f f' →
      GKATEquivUFP (.ite b e f) (.ite b' e' f')
  | seq_congr {e e' f f' : GExp T A} :
      GKATEquivUFP e e' → GKATEquivUFP f f' → GKATEquivUFP (.seq e f) (.seq e' f')
  | loop_congr {b b' : BExp T} {e e' : GExp T A} :
      BExpEquiv b b' → GKATEquivUFP e e' → GKATEquivUFP (.loop b e) (.loop b' e')
  | ufp {b : BExp T} {e f g : GExp T A} :
      GKATEquivUFP g (.ite b (.seq e g) f) →
      BExpEquiv (skipTest e) .zero →
      GKATEquivUFP g (.seq (.loop b e) f)

/-- Inequational GKAT preorder `e ≦ f` with the least fixed point rule `LFP` (`main.tex:454-456`):
if `e · g +_b f ≦ g`, then `e^(b) · f ≦ g`. -/
inductive GKATLeLFP {T : Type u} {A : Type v} : GExp T A → GExp T A → Prop where
  | of_base {e f : GExp T A} : GKATEquivBase e f → GKATLeLFP e f
  | trans {e f g : GExp T A} : GKATLeLFP e f → GKATLeLFP f g → GKATLeLFP e g
  | ite_mono {b b' : BExp T} {e e' f f' : GExp T A} :
      BExpEquiv b b' → GKATLeLFP e e' → GKATLeLFP f f' →
      GKATLeLFP (.ite b e f) (.ite b' e' f')
  | seq_mono {e e' f f' : GExp T A} :
      GKATLeLFP e e' → GKATLeLFP f f' → GKATLeLFP (.seq e f) (.seq e' f')
  | loop_mono {b b' : BExp T} {e e' : GExp T A} :
      BExpEquiv b b' → GKATLeLFP e e' → GKATLeLFP (.loop b e) (.loop b' e')
  | lfp {b : BExp T} {e f g : GExp T A} :
      GKATLeLFP (.ite b (.seq e g) f) g →
      GKATLeLFP (.seq (.loop b e) f) g

/-- Full language-equivalence GKAT axiomatization `GKATEquivUA`: Figure 4 (including
`e · 0 ≡ 0`) plus the multi-variable unique solutions axiom scheme `UA` (`main.tex:463-465`). -/
inductive GKATEquivUA {T : Type u} {A : Type v} : GExp T A → GExp T A → Prop where
  | of_base {e f : GExp T A} : GKATEquivBase e f → GKATEquivUA e f
  | symm {e f : GExp T A} : GKATEquivUA e f → GKATEquivUA f e
  | trans {e f g : GExp T A} : GKATEquivUA e f → GKATEquivUA f g → GKATEquivUA e g
  | ite_congr {b b' : BExp T} {e e' f f' : GExp T A} :
      BExpEquiv b b' → GKATEquivUA e e' → GKATEquivUA f f' →
      GKATEquivUA (.ite b e f) (.ite b' e' f')
  | seq_congr {e e' f f' : GExp T A} :
      GKATEquivUA e e' → GKATEquivUA f f' → GKATEquivUA (.seq e f) (.seq e' f')
  | loop_congr {b b' : BExp T} {e e' : GExp T A} :
      BExpEquiv b b' → GKATEquivUA e e' → GKATEquivUA (.loop b e) (.loop b' e')
  | ua {n : ℕ} (sys : Fin n → GuardedRHS T A n) (x y : Fin n → GExp T A) :
      (∀ i, (sys i).IsProductive) →
      (∀ i, GKATEquivUA (x i) ((sys i).subst x)) →
      (∀ i, GKATEquivUA (y i) ((sys i).subst y)) →
      ∀ i, GKATEquivUA (x i) (y i)

/-! ## Inclusion embeddings and alphabet functoriality -/

/-- Every `GKATBisimEquivUA` proof embeds into `GKATEquivUA`. -/
theorem gkatBisimEquivUA_to_ua {T : Type u} {A : Type v} {e f : GExp T A}
    (h : GKATBisimEquivUA e f) : GKATEquivUA e f := by
  induction h with
  | of_base hb => exact .of_base (.of_bisim hb)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | ite_congr hb _ _ ih₁ ih₂ => exact .ite_congr hb ih₁ ih₂
  | seq_congr _ _ ih₁ ih₂ => exact .seq_congr ih₁ ih₂
  | loop_congr hb _ ih => exact .loop_congr hb ih
  | ua sys x y hprod _ _ i ihx ihy => exact .ua sys x y hprod ihx ihy i

/-- `GKATEquivUFP` embeds into `GKATEquivUA` (1-variable `UFP` is an instance of `UA`). -/
theorem gkatEquivUFP_to_ua {T : Type u} {A : Type v} {e f : GExp T A}
    (h : GKATEquivUFP e f) : GKATEquivUA e f := by
  induction h with
  | of_base hb => exact .of_base hb
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | ite_congr hb _ _ ih₁ ih₂ => exact .ite_congr hb ih₁ ih₂
  | seq_congr _ _ ih₁ ih₂ => exact .seq_congr ih₁ ih₂
  | loop_congr hb _ ih => exact .loop_congr hb ih
  | @ufp b e f g _ hprod ih =>
    let sys : Fin 1 → GuardedRHS T A 1 := fun _ ↦ .ite b (.seqVar e 0) (.const f)
    have hsys_prod : ∀ i, (sys i).IsProductive := fun _ ↦ ⟨hprod, trivial⟩
    have hloop_sol : GKATEquivUA (.seq (.loop b e) f)
        (.ite b (.seq e (.seq (.loop b e) f)) f) := by
      refine .trans (.seq_congr (.of_base (.of_bisim (.loop_unroll b e)))
        (.of_base (.of_bisim (.refl f)))) ?_
      refine .trans (.symm (.of_base (.of_bisim
        (.ite_right_distrib b (.seq e (.loop b e)) (.test .one) f)))) ?_
      exact .ite_congr (bExpEquiv_refl b) (.of_base (.of_bisim (.seq_assoc e (.loop b e) f)))
        (.of_base (.of_bisim (.one_seq f)))
    exact .ua sys (fun _ ↦ g) (fun _ ↦ .seq (.loop b e) f) hsys_prod
      (fun _ ↦ ih) (fun _ ↦ hloop_sol) 0

/-- Alphabet mapping functoriality for `GKATBisimBase`. -/
theorem GKATBisimBase.map {T₁ T₂ : Type*} {A₁ A₂ : Type*}
    (ft : T₁ → T₂) (fa : A₁ → A₂) {e f : GExp T₁ A₁}
    (h : GKATBisimBase e f) : GKATBisimBase (e.map ft fa) (f.map ft fa) := by
  induction h with
  | refl e => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | ite_congr hb _ _ ih₁ ih₂ =>
    simpa only [GExp.map_ite] using GKATBisimBase.ite_congr (bExpEquiv_map ft hb) ih₁ ih₂
  | seq_congr _ _ ih₁ ih₂ =>
    simpa only [GExp.map_seq] using GKATBisimBase.seq_congr ih₁ ih₂
  | loop_congr hb _ ih =>
    simpa only [GExp.map_loop] using GKATBisimBase.loop_congr (bExpEquiv_map ft hb) ih
  | test_congr hb =>
    simpa only [GExp.map_test] using GKATBisimBase.test_congr (bExpEquiv_map ft hb)
  | test_and b c =>
    simpa only [GExp.map_test, GExp.map_seq, BExp.map_and] using
      GKATBisimBase.test_and (b.map ft) (c.map ft)
  | test_or b c =>
    simpa only [GExp.map_test, GExp.map_ite, BExp.map_or, BExp.map_one] using
      GKATBisimBase.test_or (b.map ft) (c.map ft)
  | ite_idem b e =>
    simpa only [GExp.map_ite] using GKATBisimBase.ite_idem (b.map ft) (e.map ft fa)
  | ite_skew_comm b e f =>
    simpa only [GExp.map_ite, BExp.map_not] using
      GKATBisimBase.ite_skew_comm (b.map ft) (e.map ft fa) (f.map ft fa)
  | ite_skew_assoc b c e f g =>
    simpa only [GExp.map_ite, BExp.map_and] using
      GKATBisimBase.ite_skew_assoc (b.map ft) (c.map ft) (e.map ft fa) (f.map ft fa) (g.map ft fa)
  | ite_guard b e f =>
    simpa only [GExp.map_ite, GExp.map_seq, GExp.map_test] using
      GKATBisimBase.ite_guard (b.map ft) (e.map ft fa) (f.map ft fa)
  | ite_right_distrib b e f g =>
    simpa only [GExp.map_ite, GExp.map_seq] using
      GKATBisimBase.ite_right_distrib (b.map ft) (e.map ft fa) (f.map ft fa) (g.map ft fa)
  | seq_assoc e f g =>
    simpa only [GExp.map_seq] using
      GKATBisimBase.seq_assoc (e.map ft fa) (f.map ft fa) (g.map ft fa)
  | zero_seq e =>
    simpa only [GExp.map_seq, GExp.map_test, BExp.map_zero] using
      GKATBisimBase.zero_seq (e.map ft fa)
  | one_seq e =>
    simpa only [GExp.map_seq, GExp.map_test, BExp.map_one] using
      GKATBisimBase.one_seq (e.map ft fa)
  | seq_one e =>
    simpa only [GExp.map_seq, GExp.map_test, BExp.map_one] using
      GKATBisimBase.seq_one (e.map ft fa)
  | loop_unroll b e =>
    simpa only [GExp.map_loop, GExp.map_ite, GExp.map_seq, GExp.map_test, BExp.map_one] using
      GKATBisimBase.loop_unroll (b.map ft) (e.map ft fa)
  | loop_tighten b c e =>
    simpa only [GExp.map_loop, GExp.map_ite, GExp.map_seq, GExp.map_test, BExp.map_one] using
      GKATBisimBase.loop_tighten (b.map ft) (c.map ft) (e.map ft fa)

/-- Alphabet mapping functoriality for `GKATBisimEquivUA`. -/
theorem GKATBisimEquivUA.map {T₁ T₂ : Type*} {A₁ A₂ : Type*}
    (ft : T₁ → T₂) (fa : A₁ → A₂) {e f : GExp T₁ A₁}
    (h : GKATBisimEquivUA e f) : GKATBisimEquivUA (e.map ft fa) (f.map ft fa) := by
  induction h with
  | of_base hb => exact .of_base (hb.map ft fa)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | ite_congr hb _ _ ih₁ ih₂ =>
    simpa only [GExp.map_ite] using GKATBisimEquivUA.ite_congr (bExpEquiv_map ft hb) ih₁ ih₂
  | seq_congr _ _ ih₁ ih₂ =>
    simpa only [GExp.map_seq] using GKATBisimEquivUA.seq_congr ih₁ ih₂
  | loop_congr hb _ ih =>
    simpa only [GExp.map_loop] using GKATBisimEquivUA.loop_congr (bExpEquiv_map ft hb) ih
  | ua sys x y hprod _ _ i ihx ihy =>
    refine .ua (fun j ↦ (sys j).map ft fa) (fun j ↦ (x j).map ft fa) (fun j ↦ (y j).map ft fa)
      (fun j ↦ GuardedRHS.isProductive_map ft fa (hprod j))
      (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [← GuardedRHS.map_subst]; exact ihx j
    · rw [← GuardedRHS.map_subst]; exact ihy j

/-- Alphabet mapping functoriality for `GKATEquivBase`. -/
theorem GKATEquivBase.map {T₁ T₂ : Type*} {A₁ A₂ : Type*}
    (ft : T₁ → T₂) (fa : A₁ → A₂) {e f : GExp T₁ A₁}
    (h : GKATEquivBase e f) : GKATEquivBase (e.map ft fa) (f.map ft fa) := by
  induction h with
  | of_bisim hb => exact .of_bisim (hb.map ft fa)
  | seq_zero e =>
    simpa only [GExp.map_seq, GExp.map_test, BExp.map_zero] using
      GKATEquivBase.seq_zero (e.map ft fa)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | ite_congr hb _ _ ih₁ ih₂ =>
    simpa only [GExp.map_ite] using GKATEquivBase.ite_congr (bExpEquiv_map ft hb) ih₁ ih₂
  | seq_congr _ _ ih₁ ih₂ =>
    simpa only [GExp.map_seq] using GKATEquivBase.seq_congr ih₁ ih₂
  | loop_congr hb _ ih =>
    simpa only [GExp.map_loop] using GKATEquivBase.loop_congr (bExpEquiv_map ft hb) ih

/-- Alphabet mapping functoriality for `GKATEquivUA`. -/
theorem GKATEquivUA.map {T₁ T₂ : Type*} {A₁ A₂ : Type*}
    (ft : T₁ → T₂) (fa : A₁ → A₂) {e f : GExp T₁ A₁}
    (h : GKATEquivUA e f) : GKATEquivUA (e.map ft fa) (f.map ft fa) := by
  induction h with
  | of_base hb => exact .of_base (hb.map ft fa)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | ite_congr hb _ _ ih₁ ih₂ =>
    simpa only [GExp.map_ite] using GKATEquivUA.ite_congr (bExpEquiv_map ft hb) ih₁ ih₂
  | seq_congr _ _ ih₁ ih₂ =>
    simpa only [GExp.map_seq] using GKATEquivUA.seq_congr ih₁ ih₂
  | loop_congr hb _ ih =>
    simpa only [GExp.map_loop] using GKATEquivUA.loop_congr (bExpEquiv_map ft hb) ih
  | ua sys x y hprod _ _ i ihx ihy =>
    refine .ua (fun j ↦ (sys j).map ft fa) (fun j ↦ (x j).map ft fa) (fun j ↦ (y j).map ft fa)
      (fun j ↦ GuardedRHS.isProductive_map ft fa (hprod j))
      (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [← GuardedRHS.map_subst]; exact ihx j
    · rw [← GuardedRHS.map_subst]; exact ihy j

/-! ## Soundness of `GKATBisimBase` and `GKATBisimEquivUA` for GKAT bisimilarity -/

private theorem gkatBisimilar_ite_congr {T : Type u} {A : Type v}
    {b b' : BExp T} {e e' f f' : GExp T A}
    (hb : BExpEquiv b b') (he : GKATBisimilar e e') (hf : GKATBisimilar f f') :
    GKATBisimilar (.ite b e f) (.ite b' e' f') := by
  rw [gkatBisimilar_iff_exists_isGKATBisim]
  refine ⟨fun u v ↦ (u = .ite b e f ∧ v = .ite b' e' f') ∨ GKATBisimilar u v,
    Or.inl ⟨rfl, rfl⟩, isGKATBisim_iff.mpr fun u v huv ↦ ?_⟩
  rcases huv with ⟨rfl, rfl⟩ | hbis
  · have he_bis := (gkatBisimilar_iff_exists_isGKATBisim e e').mp he
    have hf_bis := (gkatBisimilar_iff_exists_isGKATBisim f f').mp hf
    refine ⟨fun α ↦ ?_, fun α p u' hst ↦ ?_, fun α p v' hst ↦ ?_⟩
    · simp only [gkatAccept_ite, hb α]
      rcases he_bis with ⟨Re, hRe, hRe_b⟩
      rcases hf_bis with ⟨Rf, hRf, hRf_b⟩
      exact or_congr (and_congr_right fun _ ↦ ((isGKATBisim_iff.mp hRe_b) e e' hRe).1 α)
        (and_congr_right fun _ ↦ ((isGKATBisim_iff.mp hRf_b) f f' hRf).1 α)
    · cases hst with
      | ite_left hst' hba =>
        rcases he_bis with ⟨Re, hRe, hRe_b⟩
        rcases ((isGKATBisim_iff.mp hRe_b) e e' hRe).2.1 α p u' hst' with ⟨v', hv', hr'⟩
        exact ⟨v', .ite_left hv' ((hb α).mp hba),
          Or.inr ((gkatBisimilar_iff_exists_isGKATBisim u' v').mpr ⟨Re, hr', hRe_b⟩)⟩
      | ite_right hst' hnba =>
        rcases hf_bis with ⟨Rf, hRf, hRf_b⟩
        rcases ((isGKATBisim_iff.mp hRf_b) f f' hRf).2.1 α p u' hst' with ⟨v', hv', hr'⟩
        exact ⟨v', .ite_right hv' (fun h ↦ hnba ((hb α).mpr h)),
          Or.inr ((gkatBisimilar_iff_exists_isGKATBisim u' v').mpr ⟨Rf, hr', hRf_b⟩)⟩
    · cases hst with
      | ite_left hst' hba =>
        rcases he_bis with ⟨Re, hRe, hRe_b⟩
        rcases ((isGKATBisim_iff.mp hRe_b) e e' hRe).2.2 α p v' hst' with ⟨u', hu', hr'⟩
        exact ⟨u', .ite_left hu' ((hb α).mpr hba),
          Or.inr ((gkatBisimilar_iff_exists_isGKATBisim u' v').mpr ⟨Re, hr', hRe_b⟩)⟩
      | ite_right hst' hnba =>
        rcases hf_bis with ⟨Rf, hRf, hRf_b⟩
        rcases ((isGKATBisim_iff.mp hRf_b) f f' hRf).2.2 α p v' hst' with ⟨u', hu', hr'⟩
        exact ⟨u', .ite_right hu' (fun h ↦ hnba ((hb α).mp h)),
          Or.inr ((gkatBisimilar_iff_exists_isGKATBisim u' v').mpr ⟨Rf, hr', hRf_b⟩)⟩
  · rcases (gkatBisimilar_iff_exists_isGKATBisim u v).mp hbis with ⟨R, hR, hRb⟩
    refine ⟨((isGKATBisim_iff.mp hRb) u v hR).1, fun α p u' hst ↦ ?_, fun α p v' hst ↦ ?_⟩
    · rcases ((isGKATBisim_iff.mp hRb) u v hR).2.1 α p u' hst with ⟨v', hv', hr'⟩
      exact ⟨v', hv', Or.inr ((gkatBisimilar_iff_exists_isGKATBisim u' v').mpr ⟨R, hr', hRb⟩)⟩
    · rcases ((isGKATBisim_iff.mp hRb) u v hR).2.2 α p v' hst with ⟨u', hu', hr'⟩
      exact ⟨u', hu', Or.inr ((gkatBisimilar_iff_exists_isGKATBisim u' v').mpr ⟨R, hr', hRb⟩)⟩

private theorem gkatBisimilar_seq_congr {T : Type u} {A : Type v}
    {e e' f f' : GExp T A} (he : GKATBisimilar e e') (hf : GKATBisimilar f f') :
    GKATBisimilar (.seq e f) (.seq e' f') := by
  rw [gkatBisimilar_iff_exists_isGKATBisim]
  let R : GExp T A → GExp T A → Prop := fun u v ↦
    GKATBisimilar u v ∨ ∃ u₁ v₁, GKATBisimilar u₁ v₁ ∧ u = .seq u₁ f ∧ v = .seq v₁ f'
  refine ⟨R, Or.inr ⟨e, e', he, rfl, rfl⟩, isGKATBisim_iff.mpr fun u v huv ↦ ?_⟩
  rcases huv with hbis | ⟨u₁, v₁, h₁, rfl, rfl⟩
  · rcases (gkatBisimilar_iff_exists_isGKATBisim u v).mp hbis with ⟨S, hS, hSb⟩
    refine ⟨((isGKATBisim_iff.mp hSb) u v hS).1, fun α p u' hst ↦ ?_, fun α p v' hst ↦ ?_⟩
    · rcases ((isGKATBisim_iff.mp hSb) u v hS).2.1 α p u' hst with ⟨v', hv', hs'⟩
      exact ⟨v', hv', Or.inl ((gkatBisimilar_iff_exists_isGKATBisim u' v').mpr ⟨S, hs', hSb⟩)⟩
    · rcases ((isGKATBisim_iff.mp hSb) u v hS).2.2 α p v' hst with ⟨u', hu', hs'⟩
      exact ⟨u', hu', Or.inl ((gkatBisimilar_iff_exists_isGKATBisim u' v').mpr ⟨S, hs', hSb⟩)⟩
  · rcases (gkatBisimilar_iff_exists_isGKATBisim u₁ v₁).mp h₁ with ⟨S₁, hS₁, hSb₁⟩
    rcases (gkatBisimilar_iff_exists_isGKATBisim f f').mp hf with ⟨S₂, hS₂, hSb₂⟩
    refine ⟨fun α ↦ ?_, fun α p u' hst ↦ ?_, fun α p v' hst ↦ ?_⟩
    · simp only [gkatAccept_seq]
      exact and_congr (((isGKATBisim_iff.mp hSb₁) u₁ v₁ hS₁).1 α)
        (((isGKATBisim_iff.mp hSb₂) f f' hS₂).1 α)
    · cases hst with
      | seq_left hst' =>
        rcases ((isGKATBisim_iff.mp hSb₁) u₁ v₁ hS₁).2.1 α p _ hst' with ⟨v₁', hv₁', hs'⟩
        exact ⟨.seq v₁' f', .seq_left hv₁', Or.inr ⟨_, v₁',
          (gkatBisimilar_iff_exists_isGKATBisim _ v₁').mpr ⟨S₁, hs', hSb₁⟩, rfl, rfl⟩⟩
      | seq_right hacc hst' =>
        have hv₁_acc := (((isGKATBisim_iff.mp hSb₁) u₁ v₁ hS₁).1 α).mp hacc
        rcases ((isGKATBisim_iff.mp hSb₂) f f' hS₂).2.1 α p u' hst' with ⟨v', hv', hs'⟩
        exact ⟨v', .seq_right hv₁_acc hv',
          Or.inl ((gkatBisimilar_iff_exists_isGKATBisim u' v').mpr ⟨S₂, hs', hSb₂⟩)⟩
    · cases hst with
      | seq_left hst' =>
        rcases ((isGKATBisim_iff.mp hSb₁) u₁ v₁ hS₁).2.2 α p _ hst' with ⟨u₁', hu₁', hs'⟩
        exact ⟨.seq u₁' f, .seq_left hu₁', Or.inr ⟨u₁', _,
          (gkatBisimilar_iff_exists_isGKATBisim u₁' _).mpr ⟨S₁, hs', hSb₁⟩, rfl, rfl⟩⟩
      | seq_right hacc hst' =>
        have hu₁_acc := (((isGKATBisim_iff.mp hSb₁) u₁ v₁ hS₁).1 α).mpr hacc
        rcases ((isGKATBisim_iff.mp hSb₂) f f' hS₂).2.2 α p v' hst' with ⟨u', hu', hs'⟩
        exact ⟨u', .seq_right hu₁_acc hu',
          Or.inl ((gkatBisimilar_iff_exists_isGKATBisim u' v').mpr ⟨S₂, hs', hSb₂⟩)⟩

private theorem gkatBisimilar_loop_congr {T : Type u} {A : Type v}
    {b b' : BExp T} {e e' : GExp T A}
    (hb : BExpEquiv b b') (he : GKATBisimilar e e') :
    GKATBisimilar (.loop b e) (.loop b' e') := by
  rw [gkatBisimilar_iff_exists_isGKATBisim]
  let L := GExp.loop b e
  let L' := GExp.loop b' e'
  let R : GExp T A → GExp T A → Prop := fun u v ↦
    (u = L ∧ v = L') ∨ ∃ u₁ v₁, GKATBisimilar u₁ v₁ ∧ u = .seq u₁ L ∧ v = .seq v₁ L'
  refine ⟨R, Or.inl ⟨rfl, rfl⟩, isGKATBisim_iff.mpr fun u v huv ↦ ?_⟩
  rcases (gkatBisimilar_iff_exists_isGKATBisim e e').mp he with ⟨Se, hSe, hSeb⟩
  rcases huv with ⟨rfl, rfl⟩ | ⟨u₁, v₁, h₁, rfl, rfl⟩
  · refine ⟨fun α ↦ ?_, fun α p u' hst ↦ ?_, fun α p v' hst ↦ ?_⟩
    · simp [L, L', hb α]
    · dsimp only [L] at hst
      cases hst with
      | loop hst' hba =>
        rcases ((isGKATBisim_iff.mp hSeb) e e' hSe).2.1 α p _ hst' with ⟨v₁', hv₁', hs'⟩
        exact ⟨.seq v₁' L', .loop hv₁' ((hb α).mp hba), Or.inr ⟨_, v₁',
          (gkatBisimilar_iff_exists_isGKATBisim _ v₁').mpr ⟨Se, hs', hSeb⟩, rfl, rfl⟩⟩
    · dsimp only [L'] at hst
      cases hst with
      | loop hst' hba =>
        rcases ((isGKATBisim_iff.mp hSeb) e e' hSe).2.2 α p _ hst' with ⟨u₁', hu₁', hs'⟩
        exact ⟨.seq u₁' L, .loop hu₁' ((hb α).mpr hba), Or.inr ⟨u₁', _,
          (gkatBisimilar_iff_exists_isGKATBisim u₁' _).mpr ⟨Se, hs', hSeb⟩, rfl, rfl⟩⟩
  · rcases (gkatBisimilar_iff_exists_isGKATBisim u₁ v₁).mp h₁ with ⟨S₁, hS₁, hSb₁⟩
    refine ⟨fun α ↦ ?_, fun α p u' hst ↦ ?_, fun α p v' hst ↦ ?_⟩
    · simp only [gkatAccept_seq, gkatAccept_loop, L, L', hb α]
      exact and_congr_left fun _ ↦ ((isGKATBisim_iff.mp hSb₁) u₁ v₁ hS₁).1 α
    · cases hst with
      | seq_left hst' =>
        rcases ((isGKATBisim_iff.mp hSb₁) u₁ v₁ hS₁).2.1 α p _ hst' with ⟨v₁', hv₁', hs'⟩
        exact ⟨.seq v₁' L', .seq_left hv₁', Or.inr ⟨_, v₁',
          (gkatBisimilar_iff_exists_isGKATBisim _ v₁').mpr ⟨S₁, hs', hSb₁⟩, rfl, rfl⟩⟩
      | seq_right hacc hL =>
        have hv₁_acc := (((isGKATBisim_iff.mp hSb₁) u₁ v₁ hS₁).1 α).mp hacc
        dsimp only [L] at hL
        cases hL with
        | loop hst' hba =>
          rcases ((isGKATBisim_iff.mp hSeb) e e' hSe).2.1 α p _ hst' with ⟨v₁', hv₁', hs'⟩
          exact ⟨.seq v₁' L', .seq_right hv₁_acc (.loop hv₁' ((hb α).mp hba)), Or.inr ⟨_, v₁',
            (gkatBisimilar_iff_exists_isGKATBisim _ v₁').mpr ⟨Se, hs', hSeb⟩, rfl, rfl⟩⟩
    · cases hst with
      | seq_left hst' =>
        rcases ((isGKATBisim_iff.mp hSb₁) u₁ v₁ hS₁).2.2 α p _ hst' with ⟨u₁', hu₁', hs'⟩
        exact ⟨.seq u₁' L, .seq_left hu₁', Or.inr ⟨u₁', _,
          (gkatBisimilar_iff_exists_isGKATBisim u₁' _).mpr ⟨S₁, hs', hSb₁⟩, rfl, rfl⟩⟩
      | seq_right hacc hL =>
        have hu₁_acc := (((isGKATBisim_iff.mp hSb₁) u₁ v₁ hS₁).1 α).mpr hacc
        dsimp only [L'] at hL
        cases hL with
        | loop hst' hba =>
          rcases ((isGKATBisim_iff.mp hSeb) e e' hSe).2.2 α p _ hst' with ⟨u₁', hu₁', hs'⟩
          exact ⟨.seq u₁' L, .seq_right hu₁_acc (.loop hu₁' ((hb α).mpr hba)), Or.inr ⟨u₁', _,
            (gkatBisimilar_iff_exists_isGKATBisim u₁' _).mpr ⟨Se, hs', hSeb⟩, rfl, rfl⟩⟩

private theorem gkatBisimilar_of_same_behavior {T : Type u} {A : Type v} (e f : GExp T A)
    (hacc : ∀ α, GKATAccept e α ↔ GKATAccept f α)
    (hstep : ∀ α p u, GKATStep e α p u ↔ GKATStep f α p u) :
    GKATBisimilar e f := by
  rw [gkatBisimilar_iff_exists_isGKATBisim]
  refine ⟨fun u v ↦ (u = e ∧ v = f) ∨ u = v, Or.inl ⟨rfl, rfl⟩,
    isGKATBisim_iff.mpr fun u v huv ↦ ?_⟩
  rcases huv with ⟨rfl, rfl⟩ | rfl
  · exact ⟨hacc, fun α p u' h ↦ ⟨u', (hstep α p u').mp h, Or.inr rfl⟩,
      fun α p v' h ↦ ⟨v', (hstep α p v').mpr h, Or.inr rfl⟩⟩
  · exact ⟨fun _ ↦ Iff.rfl, fun _ _ u' h ↦ ⟨u', h, Or.inr rfl⟩,
      fun _ _ v' h ↦ ⟨v', h, Or.inr rfl⟩⟩

private inductive UABisimRel {T : Type u} {A : Type v} {n : ℕ}
    (x y : Fin n → GExp T A) : GExp T A → GExp T A → Prop where
  | bisim {u v : GExp T A} : GKATBisimilar u v → UABisimRel x y u v
  | sol (i : Fin n) : UABisimRel x y (x i) (y i)
  | seq (e : GExp T A) {u v : GExp T A} :
      UABisimRel x y u v → UABisimRel x y (.seq e u) (.seq e v)
  | trans_bisim {u u' v' v : GExp T A} :
      GKATBisimilar u u' → UABisimRel x y u' v' → GKATBisimilar v' v → UABisimRel x y u v

private theorem gkatBisimilar_ua {T : Type u} {A : Type v} {n : ℕ}
    (sys : Fin n → GuardedRHS T A n) (x y : Fin n → GExp T A)
    (hprod : ∀ i, (sys i).IsProductive)
    (hx : ∀ i, GKATBisimilar (x i) ((sys i).subst x))
    (hy : ∀ i, GKATBisimilar (y i) ((sys i).subst y)) :
    ∀ i, GKATBisimilar (x i) (y i) := by
  have hrhs_acc : ∀ (r : GuardedRHS T A n), r.IsProductive →
      ∀ α, GKATAccept (r.subst x) α ↔ GKATAccept (r.subst y) α := by
    intro r hr α
    induction r with
    | const c => exact Iff.rfl
    | seqVar e j =>
      simp only [GuardedRHS.subst_seqVar, gkatAccept_seq]
      have hne : ¬ GKATAccept e α :=
        fun h ↦ (BExp.evalAtom_zero α).mp ((hr α).mp ((gkatAccept_iff e α).mp h))
      simp [hne]
    | ite b r₁ r₂ ih₁ ih₂ =>
      simp only [GuardedRHS.subst_ite, gkatAccept_ite]
      exact or_congr (and_congr_right fun _ ↦ ih₁ hr.1) (and_congr_right fun _ ↦ ih₂ hr.2)
  have hrhs_fwd : ∀ (r : GuardedRHS T A n), r.IsProductive →
      ∀ α p u', GKATStep (r.subst x) α p u' →
        ∃ v', GKATStep (r.subst y) α p v' ∧ UABisimRel x y u' v' := by
    intro r hr α p u' hst
    induction r with
    | const c => exact ⟨u', hst, .bisim (gkatBisimilar_refl u')⟩
    | seqVar e j =>
      simp only [GuardedRHS.subst_seqVar] at hst ⊢
      cases hst with
      | seq_left he' => exact ⟨.seq _ (y j), .seq_left he', .seq _ (.sol j)⟩
      | seq_right hacc _ =>
        exact ((BExp.evalAtom_zero α).mp ((hr α).mp ((gkatAccept_iff e α).mp hacc))).elim
    | ite b r₁ r₂ ih₁ ih₂ =>
      simp only [GuardedRHS.subst_ite] at hst ⊢
      cases hst with
      | ite_left hst' hb =>
        rcases ih₁ hr.1 hst' with ⟨v', hv', hrel⟩
        exact ⟨v', .ite_left hv' hb, hrel⟩
      | ite_right hst' hnb =>
        rcases ih₂ hr.2 hst' with ⟨v', hv', hrel⟩
        exact ⟨v', .ite_right hv' hnb, hrel⟩
  have hrhs_bwd : ∀ (r : GuardedRHS T A n), r.IsProductive →
      ∀ α p v', GKATStep (r.subst y) α p v' →
        ∃ u', GKATStep (r.subst x) α p u' ∧ UABisimRel x y u' v' := by
    intro r hr α p v' hst
    induction r with
    | const c => exact ⟨v', hst, .bisim (gkatBisimilar_refl v')⟩
    | seqVar e j =>
      simp only [GuardedRHS.subst_seqVar] at hst ⊢
      cases hst with
      | seq_left he' => exact ⟨.seq _ (x j), .seq_left he', .seq _ (.sol j)⟩
      | seq_right hacc _ =>
        exact ((BExp.evalAtom_zero α).mp ((hr α).mp ((gkatAccept_iff e α).mp hacc))).elim
    | ite b r₁ r₂ ih₁ ih₂ =>
      simp only [GuardedRHS.subst_ite] at hst ⊢
      cases hst with
      | ite_left hst' hb =>
        rcases ih₁ hr.1 hst' with ⟨u', hu', hrel⟩
        exact ⟨u', .ite_left hu' hb, hrel⟩
      | ite_right hst' hnb =>
        rcases ih₂ hr.2 hst' with ⟨u', hu', hrel⟩
        exact ⟨u', .ite_right hu' hnb, hrel⟩
  have hbis_step : ∀ {u v : GExp T A}, GKATBisimilar u v →
      (∀ α, GKATAccept u α ↔ GKATAccept v α) ∧
      (∀ α p u', GKATStep u α p u' → ∃ v', GKATStep v α p v' ∧ GKATBisimilar u' v') ∧
      (∀ α p v', GKATStep v α p v' → ∃ u', GKATStep u α p u' ∧ GKATBisimilar u' v') := by
    intro u v h
    rcases (gkatBisimilar_iff_exists_isGKATBisim u v).mp h with ⟨S, hS, hSb⟩
    refine ⟨((isGKATBisim_iff.mp hSb) u v hS).1, fun α p u' hst ↦ ?_, fun α p v' hst ↦ ?_⟩
    · rcases ((isGKATBisim_iff.mp hSb) u v hS).2.1 α p u' hst with ⟨v', hv', hs'⟩
      exact ⟨v', hv', (gkatBisimilar_iff_exists_isGKATBisim u' v').mpr ⟨S, hs', hSb⟩⟩
    · rcases ((isGKATBisim_iff.mp hSb) u v hS).2.2 α p v' hst with ⟨u', hu', hs'⟩
      exact ⟨u', hu', (gkatBisimilar_iff_exists_isGKATBisim u' v').mpr ⟨S, hs', hSb⟩⟩
  have hR_bisim : IsGKATBisim (UABisimRel x y) := by
    rw [isGKATBisim_iff]
    intro u v hrel
    induction hrel with
    | bisim h =>
      obtain ⟨hacc, hfwd, hbwd⟩ := hbis_step h
      exact ⟨hacc, fun α p u' hst ↦
          let ⟨v', hv', hb'⟩ := hfwd α p u' hst; ⟨v', hv', .bisim hb'⟩,
        fun α p v' hst ↦
          let ⟨u', hu', hb'⟩ := hbwd α p v' hst; ⟨u', hu', .bisim hb'⟩⟩
    | sol i =>
      obtain ⟨haccx, hfwdx, hbwdx⟩ := hbis_step (hx i)
      obtain ⟨haccy, hfwdy, hbwdy⟩ := hbis_step (hy i)
      refine ⟨fun α ↦ (haccx α).trans ((hrhs_acc (sys i) (hprod i) α).trans (haccy α).symm),
        fun α p u' hst ↦ ?_, fun α p v' hst ↦ ?_⟩
      · rcases hfwdx α p u' hst with ⟨u₁, hu₁, hb₁⟩
        rcases hrhs_fwd (sys i) (hprod i) α p u₁ hu₁ with ⟨v₁, hv₁, hrel₁⟩
        rcases hbwdy α p v₁ hv₁ with ⟨v', hv', hb₂⟩
        exact ⟨v', hv', .trans_bisim hb₁ hrel₁ (gkatBisimilar_symm hb₂)⟩
      · rcases hfwdy α p v' hst with ⟨v₁, hv₁, hb₂⟩
        rcases hrhs_bwd (sys i) (hprod i) α p v₁ hv₁ with ⟨u₁, hu₁, hrel₁⟩
        rcases hbwdx α p u₁ hu₁ with ⟨u', hu', hb₁⟩
        exact ⟨u', hu', .trans_bisim hb₁ hrel₁ (gkatBisimilar_symm hb₂)⟩
    | seq e _ ih =>
      refine ⟨fun α ↦ by simp only [gkatAccept_seq]; exact and_congr_right fun _ ↦ ih.1 α,
        fun α p u' hst ↦ ?_, fun α p v' hst ↦ ?_⟩
      · cases hst with
        | seq_left he' => exact ⟨.seq _ _, .seq_left he', .seq _ ‹_›⟩
        | seq_right hacc hu' =>
          rcases ih.2.1 α p u' hu' with ⟨v', hv', hr'⟩
          exact ⟨v', .seq_right hacc hv', hr'⟩
      · cases hst with
        | seq_left he' => exact ⟨.seq _ _, .seq_left he', .seq _ ‹_›⟩
        | seq_right hacc hv' =>
          rcases ih.2.2 α p v' hv' with ⟨u', hu', hr'⟩
          exact ⟨u', .seq_right hacc hu', hr'⟩
    | trans_bisim h₁ _ h₂ ih =>
      obtain ⟨hacc₁, hfwd₁, hbwd₁⟩ := hbis_step h₁
      obtain ⟨hacc₂, hfwd₂, hbwd₂⟩ := hbis_step h₂
      refine ⟨fun α ↦ (hacc₁ α).trans ((ih.1 α).trans (hacc₂ α)),
        fun α p u₁ hst ↦ ?_, fun α p v₁ hst ↦ ?_⟩
      · rcases hfwd₁ α p u₁ hst with ⟨u₂, hu₂, hb₁⟩
        rcases ih.2.1 α p u₂ hu₂ with ⟨v₂, hv₂, hr'⟩
        rcases hfwd₂ α p v₂ hv₂ with ⟨v₁, hv₁, hb₂⟩
        exact ⟨v₁, hv₁, .trans_bisim hb₁ hr' hb₂⟩
      · rcases hbwd₂ α p v₁ hst with ⟨v₂, hv₂, hb₂⟩
        rcases ih.2.2 α p v₂ hv₂ with ⟨u₂, hu₂, hr'⟩
        rcases hbwd₁ α p u₂ hu₂ with ⟨u₁, hu₁, hb₁⟩
        exact ⟨u₁, hu₁, .trans_bisim hb₁ hr' hb₂⟩
  intro i
  exact (gkatBisimilar_iff_exists_isGKATBisim (x i) (y i)).mpr ⟨UABisimRel x y, .sol i, hR_bisim⟩

/-- Soundness of `GKATBisimBase` for GKAT bisimilarity. -/
theorem gkatBisimBase_sound {T : Type u} {A : Type v} {e f : GExp T A}
    (h : GKATBisimBase e f) : GKATBisimilar e f := by
  induction h with
  | refl e => exact gkatBisimilar_refl e
  | symm _ ih => exact gkatBisimilar_symm ih
  | trans _ _ ih₁ ih₂ => exact gkatBisimilar_trans ih₁ ih₂
  | ite_congr hb _ _ ih₁ ih₂ => exact gkatBisimilar_ite_congr hb ih₁ ih₂
  | seq_congr _ _ ih₁ ih₂ => exact gkatBisimilar_seq_congr ih₁ ih₂
  | loop_congr hb _ ih => exact gkatBisimilar_loop_congr hb ih
  | test_congr hb =>
    exact gkatBisimilar_of_same_behavior _ _ (fun α ↦ by simp [hb α])
      (fun _ _ _ ↦ ⟨fun h ↦ (by cases h), fun h ↦ (by cases h)⟩)
  | test_and b c =>
    exact gkatBisimilar_of_same_behavior _ _ (fun α ↦ by simp)
      (fun _ _ _ ↦ ⟨fun h ↦ (by cases h), fun h ↦ by
        cases h with | seq_left h₁ => cases h₁ | seq_right _ h₂ => cases h₂⟩)
  | test_or b c =>
    exact gkatBisimilar_of_same_behavior _ _ (fun α ↦ by simp; tauto)
      (fun _ _ _ ↦ ⟨fun h ↦ (by cases h), fun h ↦ by
        cases h with | ite_left h₁ _ => cases h₁ | ite_right h₂ _ => cases h₂⟩)
  | ite_idem b e =>
    exact gkatBisimilar_of_same_behavior _ _ (fun α ↦ by simp; tauto)
      (fun α p u ↦ ⟨fun h ↦ by
          cases h with | ite_left h' _ => exact h' | ite_right h' _ => exact h',
        fun h ↦ by
          by_cases hb : b.evalAtom α
          · exact .ite_left h hb
          · exact .ite_right h hb⟩)
  | ite_skew_comm b e f =>
    exact gkatBisimilar_of_same_behavior _ _ (fun α ↦ by simp; tauto)
      (fun α p u ↦ ⟨fun h ↦ by
          cases h with
          | ite_left h' hb => exact .ite_right h' (by simp [hb])
          | ite_right h' hnb => exact .ite_left h' (by simp [hnb]),
        fun h ↦ by
          cases h with
          | ite_left h' hnb => exact .ite_right h' (by simpa using hnb)
          | ite_right h' hnnb =>
            simp only [BExp.evalAtom_not, not_not] at hnnb
            exact .ite_left h' hnnb⟩)
  | ite_skew_assoc b c e f g =>
    exact gkatBisimilar_of_same_behavior _ _ (fun α ↦ by simp; tauto)
      (fun α p u ↦ ⟨fun h ↦ by
          cases h with
          | ite_left h₁ hc =>
            cases h₁ with
            | ite_left he hb => exact .ite_left he ((BExp.evalAtom_and b c α).mpr ⟨hb, hc⟩)
            | ite_right hf hnb =>
              exact .ite_right (.ite_left hf hc)
                (fun hbc ↦ hnb ((BExp.evalAtom_and b c α).mp hbc).1)
          | ite_right hg hnc =>
            exact .ite_right (.ite_right hg hnc)
              (fun hbc ↦ hnc ((BExp.evalAtom_and b c α).mp hbc).2),
        fun h ↦ by
          cases h with
          | ite_left he hbc =>
            exact .ite_left (.ite_left he ((BExp.evalAtom_and b c α).mp hbc).1)
              ((BExp.evalAtom_and b c α).mp hbc).2
          | ite_right h₁ hnbc =>
            cases h₁ with
            | ite_left hf hc =>
              exact .ite_left (.ite_right hf
                (fun hb ↦ hnbc ((BExp.evalAtom_and b c α).mpr ⟨hb, hc⟩))) hc
            | ite_right hg hnc => exact .ite_right hg hnc⟩)
  | ite_guard b e f =>
    exact gkatBisimilar_of_same_behavior _ _ (fun α ↦ by simp)
      (fun α p u ↦ ⟨fun h ↦ by
          cases h with
          | ite_left he hb => exact .ite_left (.seq_right ((gkatAccept_test b α).mpr hb) he) hb
          | ite_right hf hnb => exact .ite_right hf hnb,
        fun h ↦ by
          cases h with
          | ite_left h₁ hb =>
            cases h₁ with
            | seq_left h' => cases h'
            | seq_right _ he => exact .ite_left he hb
          | ite_right hf hnb => exact .ite_right hf hnb⟩)
  | ite_right_distrib b e f g =>
    exact gkatBisimilar_of_same_behavior _ _ (fun α ↦ by simp; tauto)
      (fun α p u ↦ ⟨fun h ↦ by
          cases h with
          | ite_left h₁ hb =>
            cases h₁ with
            | seq_left he => exact .seq_left (.ite_left he hb)
            | seq_right hacc hg =>
              exact .seq_right ((gkatAccept_ite b e f α).mpr (Or.inl ⟨hb, hacc⟩)) hg
          | ite_right h₁ hnb =>
            cases h₁ with
            | seq_left hf => exact .seq_left (.ite_right hf hnb)
            | seq_right hacc hg =>
              exact .seq_right ((gkatAccept_ite b e f α).mpr (Or.inr ⟨hnb, hacc⟩)) hg,
        fun h ↦ by
          cases h with
          | seq_left h₁ =>
            cases h₁ with
            | ite_left he hb => exact .ite_left (.seq_left he) hb
            | ite_right hf hnb => exact .ite_right (.seq_left hf) hnb
          | seq_right hacc hg =>
            rw [gkatAccept_ite] at hacc
            rcases hacc with ⟨hb, hae⟩ | ⟨hnb, haf⟩
            · exact .ite_left (.seq_right hae hg) hb
            · exact .ite_right (.seq_right haf hg) hnb⟩)
  | seq_assoc e f g =>
    rw [gkatBisimilar_iff_exists_isGKATBisim]
    refine ⟨fun u v ↦ u = v ∨ ∃ a, u = .seq (.seq a f) g ∧ v = .seq a (.seq f g),
      Or.inr ⟨e, rfl, rfl⟩, isGKATBisim_iff.mpr fun u v huv ↦ ?_⟩
    rcases huv with rfl | ⟨a, rfl, rfl⟩
    · exact ⟨fun _ ↦ Iff.rfl, fun _ _ w h ↦ ⟨w, h, Or.inl rfl⟩,
        fun _ _ w h ↦ ⟨w, h, Or.inl rfl⟩⟩
    · refine ⟨fun α ↦ by simp [and_assoc], fun α p u' hst ↦ ?_, fun α p v' hst ↦ ?_⟩
      · cases hst with
        | seq_left h₁ =>
          cases h₁ with
          | seq_left ha => exact ⟨.seq _ (.seq f g), .seq_left ha, Or.inr ⟨_, rfl, rfl⟩⟩
          | seq_right ha hf =>
            exact ⟨.seq _ g, .seq_right ha (.seq_left hf), Or.inl rfl⟩
        | seq_right hacc hg =>
          rw [gkatAccept_seq] at hacc
          exact ⟨u', .seq_right hacc.1 (.seq_right hacc.2 hg), Or.inl rfl⟩
      · cases hst with
        | seq_left ha => exact ⟨.seq (.seq _ f) g, .seq_left (.seq_left ha), Or.inr ⟨_, rfl, rfl⟩⟩
        | seq_right ha hfg =>
          cases hfg with
          | seq_left hf =>
            exact ⟨.seq _ g, .seq_left (.seq_right ha hf), Or.inl rfl⟩
          | seq_right hf hg =>
            exact ⟨v', .seq_right ((gkatAccept_seq a f α).mpr ⟨ha, hf⟩) hg, Or.inl rfl⟩
  | zero_seq e =>
    exact gkatBisimilar_of_same_behavior _ _ (fun α ↦ by simp)
      (fun _ _ _ ↦ ⟨fun h ↦ by
          cases h with
          | seq_left h₁ => cases h₁
          | seq_right hacc _ =>
            exact ((BExp.evalAtom_zero _).mp ((gkatAccept_test .zero _).mp hacc)).elim,
        fun h ↦ (by cases h)⟩)
  | one_seq e =>
    exact gkatBisimilar_of_same_behavior _ _ (fun α ↦ by simp)
      (fun α p u ↦ ⟨fun h ↦ by
          cases h with | seq_left h₁ => cases h₁ | seq_right _ he => exact he,
        fun h ↦ .seq_right ((gkatAccept_test .one α).mpr ((BExp.evalAtom_one α).mpr trivial)) h⟩)
  | seq_one e =>
    rw [gkatBisimilar_iff_exists_isGKATBisim]
    refine ⟨fun u v ↦ u = .seq v (.test .one), rfl, isGKATBisim_iff.mpr fun u v huv ↦ ?_⟩
    subst huv
    refine ⟨fun α ↦ by simp, fun α p u' hst ↦ ?_, fun α p v' hst ↦ ?_⟩
    · cases hst with
      | seq_left hv => exact ⟨_, hv, rfl⟩
      | seq_right _ h₁ => cases h₁
    · exact ⟨.seq v' (.test .one), .seq_left hst, rfl⟩
  | loop_unroll b e =>
    exact gkatBisimilar_of_same_behavior _ _ (fun α ↦ by simp)
      (fun α p u ↦ ⟨fun h ↦ by
          cases h with
          | loop he hb => exact .ite_left (.seq_left he) hb,
        fun h ↦ by
          cases h with
          | ite_left h₁ hb =>
            cases h₁ with
            | seq_left he => exact .loop he hb
            | seq_right ha hL =>
              cases hL with
              | loop he _ => exact (gkatAccept_not_step ha he).elim
          | ite_right h₁ _ => cases h₁⟩)
  | loop_tighten b c e =>
    rw [gkatBisimilar_iff_exists_isGKATBisim]
    let L₁ := GExp.loop b (.seq (.test c) e)
    let L₂ := GExp.loop b (.ite c e (.test .one))
    refine ⟨fun u v ↦ (u = L₁ ∧ v = L₂) ∨ ∃ a, u = .seq a L₁ ∧ v = .seq a L₂,
      Or.inl ⟨rfl, rfl⟩, isGKATBisim_iff.mpr fun u v huv ↦ ?_⟩
    have hloop_step : ∀ α p a, GKATStep L₁ α p (.seq a L₁) ↔ GKATStep L₂ α p (.seq a L₂) := by
      intro α p a
      constructor
      · intro h
        dsimp only [L₁] at h
        cases h with
        | loop hce hb =>
          cases hce with
          | seq_left hc => cases hc
          | seq_right hc he => exact .loop (.ite_left he ((gkatAccept_test c α).mp hc)) hb
      · intro h
        dsimp only [L₂] at h
        cases h with
        | loop hce hb =>
          cases hce with
          | ite_left he hc => exact .loop (.seq_right ((gkatAccept_test c α).mpr hc) he) hb
          | ite_right h₁ _ => cases h₁
    rcases huv with ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩
    · refine ⟨fun α ↦ by simp [L₁, L₂], fun α p u' hst ↦ ?_, fun α p v' hst ↦ ?_⟩
      · dsimp only [L₁] at hst
        cases hst with
        | loop hce hb =>
          exact ⟨.seq _ L₂, (hloop_step α p _).mp (.loop hce hb), Or.inr ⟨_, rfl, rfl⟩⟩
      · dsimp only [L₂] at hst
        cases hst with
        | loop hce hb =>
          exact ⟨.seq _ L₁, (hloop_step α p _).mpr (.loop hce hb), Or.inr ⟨_, rfl, rfl⟩⟩
    · refine ⟨fun α ↦ by simp [L₁, L₂], fun α p u' hst ↦ ?_, fun α p v' hst ↦ ?_⟩
      · cases hst with
        | seq_left ha => exact ⟨.seq _ L₂, .seq_left ha, Or.inr ⟨_, rfl, rfl⟩⟩
        | seq_right ha hL =>
          dsimp only [L₁] at hL
          cases hL with
          | loop hce hb =>
            exact ⟨.seq _ L₂, .seq_right ha ((hloop_step α p _).mp (.loop hce hb)),
              Or.inr ⟨_, rfl, rfl⟩⟩
      · cases hst with
        | seq_left ha => exact ⟨.seq _ L₁, .seq_left ha, Or.inr ⟨_, rfl, rfl⟩⟩
        | seq_right ha hL =>
          dsimp only [L₂] at hL
          cases hL with
          | loop hce hb =>
            exact ⟨.seq _ L₁, .seq_right ha ((hloop_step α p _).mpr (.loop hce hb)),
              Or.inr ⟨_, rfl, rfl⟩⟩

/-- **Soundness of `GKATBisimEquivUA` (`main.tex:575-576`)**: every equivalence provable from
Figure 4 without `e · 0 ≡ 0` plus `UA` holds up to GKAT bisimilarity. -/
theorem gkatBisimEquivUA_sound {T : Type u} {A : Type v} {e f : GExp T A}
    (h : GKATBisimEquivUA e f) : GKATBisimilar e f := by
  induction h with
  | of_base hb => exact gkatBisimBase_sound hb
  | symm _ ih => exact gkatBisimilar_symm ih
  | trans _ _ ih₁ ih₂ => exact gkatBisimilar_trans ih₁ ih₂
  | ite_congr hb _ _ ih₁ ih₂ => exact gkatBisimilar_ite_congr hb ih₁ ih₂
  | seq_congr _ _ ih₁ ih₂ => exact gkatBisimilar_seq_congr ih₁ ih₂
  | loop_congr hb _ ih => exact gkatBisimilar_loop_congr hb ih
  | ua sys x y hprod _ _ i ihx ihy => exact gkatBisimilar_ua sys x y hprod ihx ihy i

/-! ## Soundness of `GKATEquivBase`, `GKATEquivUFP`, `GKATLeLFP`, and `GKATEquivUA` -/

private theorem guardLangBExp_congr {T : Type u} {A : Type v} {b b' : BExp T}
    (hb : BExpEquiv b b') : (guardLangBExp b : GuardedLang T A) = guardLangBExp b' := by
  ext w
  simp only [mem_guardLangBExp]
  exact exists_congr fun α ↦ and_congr_left fun _ ↦ hb α

private theorem guardLangBExp_not_congr {T : Type u} {A : Type v} {b b' : BExp T}
    (hb : BExpEquiv b b') : (guardLangBExp b.not : GuardedLang T A) = guardLangBExp b'.not :=
  guardLangBExp_congr (fun α ↦ by simp [hb α])

/-- Soundness of Figure 4 (`GKATEquivBase`) with respect to guarded-string language semantics
(`main.tex:427`). -/
theorem gkatEquivBase_sound {T : Type u} {A : Type v} {e f : GExp T A}
    (h : GKATEquivBase e f) : gkatGuardLang e = gkatGuardLang f := by
  induction h with
  | of_bisim hb => exact gkatBisimilar_implies_guardLang_eq (gkatBisimBase_sound hb)
  | seq_zero e =>
    rw [gkatGuardLang_eq_guardLang_toKAT, gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_seq,
      GExp.toKAT_test, guardLang_mul, guardLang_test, guardLangBExp_zero, fusion_empty_right]
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | @ite_congr b b' _ _ _ _ hb _ _ ih₁ ih₂ =>
    rw [gkatGuardLang_eq_guardLang_toKAT, gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_ite,
      GExp.toKAT_ite, iteKAT_eq, iteKAT_eq, guardLang_add, guardLang_add, guardLang_mul,
      guardLang_mul, guardLang_mul, guardLang_mul, guardLang_test, guardLang_test, guardLang_test,
      guardLang_test, ← gkatGuardLang_eq_guardLang_toKAT, ← gkatGuardLang_eq_guardLang_toKAT,
      ← gkatGuardLang_eq_guardLang_toKAT, ← gkatGuardLang_eq_guardLang_toKAT, ih₁, ih₂,
      guardLangBExp_congr hb, guardLangBExp_not_congr hb]
  | seq_congr _ _ ih₁ ih₂ =>
    rw [gkatGuardLang_eq_guardLang_toKAT, gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_seq,
      GExp.toKAT_seq, guardLang_mul, guardLang_mul, ← gkatGuardLang_eq_guardLang_toKAT,
      ← gkatGuardLang_eq_guardLang_toKAT, ← gkatGuardLang_eq_guardLang_toKAT,
      ← gkatGuardLang_eq_guardLang_toKAT, ih₁, ih₂]
  | @loop_congr b b' _ _ hb _ ih =>
    rw [gkatGuardLang_eq_guardLang_toKAT, gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_loop,
      GExp.toKAT_loop, whileKAT_eq, whileKAT_eq, guardLang_mul, guardLang_mul, guardLang_star,
      guardLang_star, guardLang_mul, guardLang_mul, guardLang_test, guardLang_test, guardLang_test,
      guardLang_test, ← gkatGuardLang_eq_guardLang_toKAT, ← gkatGuardLang_eq_guardLang_toKAT, ih,
      guardLangBExp_congr hb, guardLangBExp_not_congr hb]

/-- **Soundness of `GKATEquivUA` (`main.tex:464-465`)**: every equivalence provable from Figure 4
plus the multi-variable unique solutions axiom scheme `UA` preserves guarded-string languages. -/
theorem gkatEquivUA_sound {T : Type u} {A : Type v} {e f : GExp T A}
    (h : GKATEquivUA e f) : gkatGuardLang e = gkatGuardLang f := by
  induction h with
  | of_base hb => exact gkatEquivBase_sound hb
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | @ite_congr b b' _ _ _ _ hb _ _ ih₁ ih₂ =>
    rw [gkatGuardLang_eq_guardLang_toKAT, gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_ite,
      GExp.toKAT_ite, iteKAT_eq, iteKAT_eq, guardLang_add, guardLang_add, guardLang_mul,
      guardLang_mul, guardLang_mul, guardLang_mul, guardLang_test, guardLang_test, guardLang_test,
      guardLang_test, ← gkatGuardLang_eq_guardLang_toKAT, ← gkatGuardLang_eq_guardLang_toKAT,
      ← gkatGuardLang_eq_guardLang_toKAT, ← gkatGuardLang_eq_guardLang_toKAT, ih₁, ih₂,
      guardLangBExp_congr hb, guardLangBExp_not_congr hb]
  | seq_congr _ _ ih₁ ih₂ =>
    rw [gkatGuardLang_eq_guardLang_toKAT, gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_seq,
      GExp.toKAT_seq, guardLang_mul, guardLang_mul, ← gkatGuardLang_eq_guardLang_toKAT,
      ← gkatGuardLang_eq_guardLang_toKAT, ← gkatGuardLang_eq_guardLang_toKAT,
      ← gkatGuardLang_eq_guardLang_toKAT, ih₁, ih₂]
  | @loop_congr b b' _ _ hb _ ih =>
    rw [gkatGuardLang_eq_guardLang_toKAT, gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_loop,
      GExp.toKAT_loop, whileKAT_eq, whileKAT_eq, guardLang_mul, guardLang_mul, guardLang_star,
      guardLang_star, guardLang_mul, guardLang_mul, guardLang_test, guardLang_test, guardLang_test,
      guardLang_test, ← gkatGuardLang_eq_guardLang_toKAT, ← gkatGuardLang_eq_guardLang_toKAT, ih,
      guardLangBExp_congr hb, guardLangBExp_not_congr hb]
  | ua sys x y hprod _ _ i ihx ihy =>
    have hlen : ∀ (m : ℕ) (w : GuardedString T A), w.length ≤ m →
        ∀ j, w ∈ gkatGuardLang (x j) ↔ w ∈ gkatGuardLang (y j) := by
      intro m
      induction m with
      | zero =>
        intro w hw j
        have htl : w.tail = [] := List.eq_nil_of_length_eq_zero (by
          rw [← GuardedString.length_eq_tail_length]; omega)
        have hsing : w = GuardedString.single w.head :=
          GuardedString.ext (by simp) (by simpa using htl)
        rw [hsing, ihx j, ihy j]
        have hrhs : ∀ (r : GuardedRHS T A _), r.IsProductive →
            (GuardedString.single w.head ∈ gkatGuardLang (r.subst x) ↔
              GuardedString.single w.head ∈ gkatGuardLang (r.subst y)) := by
          intro r hr
          induction r with
          | const c => exact Iff.rfl
          | seqVar e k =>
            simp only [GuardedRHS.subst_seqVar, mem_gkatGuardLang_single, gkatAccept_seq]
            have hne : ¬ GKATAccept e w.head := fun h ↦
              (BExp.evalAtom_zero w.head).mp ((hr w.head).mp ((gkatAccept_iff e w.head).mp h))
            simp [hne]
          | ite b r₁ r₂ ih₁ ih₂ =>
            simp only [GuardedRHS.subst_ite, mem_gkatGuardLang_single, gkatAccept_ite] at ih₁ ih₂ ⊢
            exact or_congr (and_congr_right fun _ ↦ ih₁ hr.1) (and_congr_right fun _ ↦ ih₂ hr.2)
        exact hrhs (sys j) (hprod j)
      | succ m ihm =>
        intro w hw j
        rw [ihx j, ihy j]
        have hrhs : ∀ (r : GuardedRHS T A _), r.IsProductive →
            (w ∈ gkatGuardLang (r.subst x) ↔ w ∈ gkatGuardLang (r.subst y)) := by
          intro r hr
          induction r with
          | const c => exact Iff.rfl
          | seqVar e k =>
            simp only [GuardedRHS.subst_seqVar]
            rw [gkatGuardLang_eq_guardLang_toKAT, gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_seq,
              GExp.toKAT_seq, guardLang_mul, guardLang_mul, mem_fusion, mem_fusion,
              ← gkatGuardLang_eq_guardLang_toKAT, ← gkatGuardLang_eq_guardLang_toKAT,
              ← gkatGuardLang_eq_guardLang_toKAT]
            refine exists_congr fun w₁ ↦ and_congr_right fun hw₁ ↦
              exists_congr fun w₂ ↦ ?_
            have hw₁_pos : 1 ≤ w₁.length := by
              by_contra h0
              have htl : w₁.tail = [] := List.eq_nil_of_length_eq_zero (by
                rw [← GuardedString.length_eq_tail_length]; omega)
              have hsing : w₁ = GuardedString.single w₁.head :=
                GuardedString.ext (by simp) (by simpa using htl)
              rw [hsing, mem_gkatGuardLang_single] at hw₁
              exact (BExp.evalAtom_zero w₁.head).mp
                ((hr w₁.head).mp ((gkatAccept_iff e w₁.head).mp hw₁))
            constructor
            · rintro ⟨hw₂, hlast, hcat⟩
              have hw₂_le : w₂.length ≤ m := by
                have hlen_eq := congrArg GuardedString.length hcat
                rw [GuardedString.length_concat] at hlen_eq
                omega
              exact ⟨(ihm w₂ hw₂_le k).mp hw₂, hlast, hcat⟩
            · rintro ⟨hw₂, hlast, hcat⟩
              have hw₂_le : w₂.length ≤ m := by
                have hlen_eq := congrArg GuardedString.length hcat
                rw [GuardedString.length_concat] at hlen_eq
                omega
              exact ⟨(ihm w₂ hw₂_le k).mpr hw₂, hlast, hcat⟩
          | ite b r₁ r₂ ih₁ ih₂ =>
            simp only [GuardedRHS.subst_ite]
            rw [gkatGuardLang_eq_guardLang_toKAT, gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_ite,
              GExp.toKAT_ite, iteKAT_eq, iteKAT_eq, guardLang_add, guardLang_add, guardLang_mul,
              guardLang_mul, guardLang_mul, guardLang_mul, guardLang_test, guardLang_test,
              Set.mem_union, Set.mem_union, mem_fusion_test_left, mem_fusion_test_left,
              mem_fusion_test_left, mem_fusion_test_left,
              ← gkatGuardLang_eq_guardLang_toKAT, ← gkatGuardLang_eq_guardLang_toKAT,
              ← gkatGuardLang_eq_guardLang_toKAT, ← gkatGuardLang_eq_guardLang_toKAT]
            exact or_congr (and_congr_right fun _ ↦ ih₁ hr.1) (and_congr_right fun _ ↦ ih₂ hr.2)
        exact hrhs (sys j) (hprod j)
    ext w
    exact hlen w.length w (le_refl _) i

/-- Soundness of `GKATEquivUFP` with respect to guarded-string language semantics
(`main.tex:451`). -/
theorem gkatEquivUFP_sound {T : Type u} {A : Type v} {e f : GExp T A}
    (h : GKATEquivUFP e f) : gkatGuardLang e = gkatGuardLang f :=
  gkatEquivUA_sound (gkatEquivUFP_to_ua h)

/-- Soundness of the inequational least fixed point system `GKATLeLFP` (`main.tex:454-456`):
`GKATLeLFP e f → gkatGuardLang e ⊆ gkatGuardLang f`. -/
theorem gkatLeLFP_sound {T : Type u} {A : Type v} {e f : GExp T A}
    (h : GKATLeLFP e f) : gkatGuardLang e ⊆ gkatGuardLang f := by
  induction h with
  | of_base hb => exact (gkatEquivBase_sound hb).subset
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | ite_mono hb _ _ ih₁ ih₂ =>
    intro w hw
    rw [gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_ite, iteKAT_eq, guardLang_add,
      guardLang_mul, guardLang_mul, guardLang_test, guardLang_test, Set.mem_union,
      mem_fusion_test_left, mem_fusion_test_left, BExp.evalAtom_not,
      ← gkatGuardLang_eq_guardLang_toKAT, ← gkatGuardLang_eq_guardLang_toKAT] at hw ⊢
    rcases hw with ⟨hba, he⟩ | ⟨hnba, hf⟩
    · exact Or.inl ⟨(hb _).mp hba, ih₁ he⟩
    · exact Or.inr ⟨fun h' ↦ hnba ((hb _).mpr h'), ih₂ hf⟩
  | seq_mono _ _ ih₁ ih₂ =>
    intro w hw
    rw [gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_seq, guardLang_mul, mem_fusion,
      ← gkatGuardLang_eq_guardLang_toKAT, ← gkatGuardLang_eq_guardLang_toKAT] at hw ⊢
    rcases hw with ⟨w₁, hw₁, w₂, hw₂, hlast, rfl⟩
    exact ⟨w₁, ih₁ hw₁, w₂, ih₂ hw₂, hlast, rfl⟩
  | loop_mono hb _ ih =>
    intro w hw
    rw [gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_loop, whileKAT_eq, guardLang_mul,
      guardLang_star, guardLang_mul, guardLang_test, guardLang_test, mem_fusion_test_right,
      mem_fusionStar, BExp.evalAtom_not, ← gkatGuardLang_eq_guardLang_toKAT] at hw ⊢
    rcases hw with ⟨⟨n, hn⟩, hnb⟩
    refine ⟨⟨n, ?_⟩, fun h' ↦ hnb ((hb _).mpr h')⟩
    clear hnb
    induction n generalizing w with
    | zero =>
      rw [fusionPow_zero] at hn ⊢
      exact hn
    | succ n ihn =>
      rw [fusionPow_succ, mem_fusion] at hn ⊢
      rcases hn with ⟨w₁, hw₁, w₂, hw₂, hlast, rfl⟩
      rw [mem_fusion_test_left] at hw₂
      exact ⟨w₁, ihn hw₁, w₂, (mem_fusion_test_left _ _ _).mpr ⟨(hb _).mp hw₂.1, ih hw₂.2⟩,
        hlast, rfl⟩
  | @lfp b e f g _ ih =>
    intro w hw
    rw [gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_seq, GExp.toKAT_loop, whileKAT_eq,
      guardLang_mul, guardLang_mul, guardLang_star, guardLang_mul, guardLang_test, guardLang_test,
      ← gkatGuardLang_eq_guardLang_toKAT, ← gkatGuardLang_eq_guardLang_toKAT, fusion_assoc] at hw
    rw [mem_fusion] at hw
    rcases hw with ⟨w₁, hw₁, w₂, hw₂, hlast, rfl⟩
    rw [mem_fusionStar] at hw₁
    rcases hw₁ with ⟨n, hn⟩
    have hstep : fusion (guardLangBExp b) (fusion (gkatGuardLang e) (gkatGuardLang g)) ⊆
        gkatGuardLang g := by
      intro u hu
      apply ih
      rw [gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_ite, iteKAT_eq, guardLang_add,
        guardLang_mul, guardLang_mul, guardLang_test, guardLang_test, Set.mem_union,
        GExp.toKAT_seq, guardLang_mul, ← gkatGuardLang_eq_guardLang_toKAT,
        ← gkatGuardLang_eq_guardLang_toKAT]
      exact Or.inl hu
    have hbase : fusion (guardLangBExp b.not) (gkatGuardLang f) ⊆ gkatGuardLang g := by
      intro u hu
      apply ih
      rw [gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_ite, iteKAT_eq, guardLang_add,
        guardLang_mul, guardLang_mul, guardLang_test, guardLang_test, Set.mem_union,
        ← gkatGuardLang_eq_guardLang_toKAT, ← gkatGuardLang_eq_guardLang_toKAT]
      exact Or.inr hu
    have hmem : w₁.concat w₂ ∈
        fusion (fusionPow (fusion (guardLangBExp b) (gkatGuardLang e)) n)
          (fusion (guardLangBExp b.not) (gkatGuardLang f)) :=
      mem_fusion.mpr ⟨w₁, hn, w₂, hw₂, hlast, rfl⟩
    generalize hw_eq : w₁.concat w₂ = u at hmem
    clear hw₂ hlast hw_eq hn w₁ w₂
    induction n generalizing u with
    | zero =>
      rw [fusionPow_zero, fusion_one_left] at hmem
      exact hbase hmem
    | succ n ihn =>
      rw [← fusionPow_comm, fusion_assoc, fusion_assoc] at hmem
      rcases mem_fusion.mp hmem with ⟨u₁, hu₁, u₂, hu₂, hlast', rfl⟩
      rcases mem_fusion.mp hu₂ with ⟨u₂₁, hu₂₁, u₂₂, hu₂₂, hlast'', rfl⟩
      exact hstep (mem_fusion.mpr ⟨u₁, hu₁, u₂₁.concat u₂₂,
        mem_fusion.mpr ⟨u₂₁, hu₂₁, u₂₂, ihn u₂₂ hu₂₂, hlast'', rfl⟩, hlast', rfl⟩)

/-! ## Unsoundness of unguarded UFP (`main.tex:433-435`) -/

/-- Counterexample to unguarded UFP (`main.tex:433-435`): taking `e = f = g = b = 1`, the premise
`1 ≡ 1 · 1 +_1 1` holds in `GKATEquivBase`, yet `1` and `1^(1) · 1` have distinct guarded
languages and distinct relational semantics (identity vs. empty relation on any nonempty state
space). -/
theorem unguarded_ufp_unsound {T : Type u} {A : Type v} :
    GKATEquivBase (.test .one : GExp T A)
      (.ite .one (.seq (.test .one) (.test .one)) (.test .one)) ∧
    gkatGuardLang (.test .one : GExp T A) ≠
      gkatGuardLang (.seq (.loop .one (.test .one)) (.test .one)) ∧
    ∀ {S : Type*} [Nonempty S] (I : RelInterp T A S),
      gkatRelSem I (.test .one) ≠
        gkatRelSem I (.seq (.loop .one (.test .one)) (.test .one)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact .of_bisim <| .trans (.symm (.ite_idem .one (.test .one)))
      (.ite_congr (bExpEquiv_refl .one) (.symm (.one_seq (.test .one))) (.refl _))
  · intro h
    have hmem : GuardedString.single (A := A) (∅ : Atom T) ∈
        gkatGuardLang (.test .one : GExp T A) := by
      rw [mem_gkatGuardLang_single, gkatAccept_test, BExp.evalAtom_one]; trivial
    rw [h, mem_gkatGuardLang_single, gkatAccept_seq, gkatAccept_loop, BExp.evalAtom_one] at hmem
    exact hmem.1 trivial
  · intro S hne I hrel
    rcases hne with ⟨s⟩
    have hmem : (s, s) ∈ gkatRelSem I (.test .one) := by
      rw [gkatRelSem_eq_relSem_toKAT, GExp.toKAT_test, relSem_test, mem_relSemBExp]
      exact ⟨rfl, (BExp.evalAtom_one _).mpr trivial⟩
    rw [hrel, gkatRelSem_eq_relSem_toKAT, GExp.toKAT_seq, GExp.toKAT_loop, whileKAT_eq,
      relSem_mul, relSem_mul, relSem_test] at hmem
    rcases hmem with ⟨t, ⟨u, _, hu⟩, _⟩
    rw [mem_relSemBExp, BExp.evalAtom_not, BExp.evalAtom_one] at hu
    exact hu.2 trivial

/-! ## Shared derived laws in `GKATBisimBase` -/

/-- `e +_0 f ≡ f` in `GKATBisimBase`. -/
theorem gkatBase_ite_zero {T : Type u} {A : Type v} (e f : GExp T A) :
    GKATBisimBase (.ite .zero e f) f :=
  .trans (.ite_guard .zero e f) <|
  .trans (.ite_congr (bExpEquiv_refl .zero) (.zero_seq e) (.refl f)) <|
  .trans (.ite_congr (bExpEquiv_refl .zero) (.symm (.zero_seq f)) (.refl f)) <|
  .trans (.symm (.ite_guard .zero f f)) (.ite_idem .zero f)

/-- `e +_1 f ≡ e` in `GKATBisimBase`. -/
theorem gkatBase_ite_one {T : Type u} {A : Type v} (e f : GExp T A) :
    GKATBisimBase (.ite .one e f) e :=
  .trans (.ite_skew_comm .one e f) <|
  .trans (.ite_congr (fun α ↦ by simp) (.refl f) (.refl e)) (gkatBase_ite_zero f e)

/-- `b · e ≡ e +_b 0` in `GKATBisimBase`. -/
theorem gkatBase_test_seq_eq_ite_zero {T : Type u} {A : Type v} (b : BExp T) (e : GExp T A) :
    GKATBisimBase (.seq (.test b) e) (.ite b e (.test .zero)) :=
  .trans (.seq_congr (.test_congr (fun α ↦ by simp)) (.refl e)) <|
  .trans (.seq_congr (.test_or b .zero) (.refl e)) <|
  .trans (.symm (.ite_right_distrib b (.test .one) (.test .zero) e)) <|
  .ite_congr (bExpEquiv_refl b) (.one_seq e) (.zero_seq e)

/-- Test absorption on the true branch in `GKATBisimBase`: if `c ≤ b`, then
`c · (e +_b f) ≡ c · e`. -/
theorem gkatBase_test_ite_left {T : Type u} {A : Type v} {b c : BExp T}
    (hcb : ∀ α, c.evalAtom α → b.evalAtom α) (e f : GExp T A) :
    GKATBisimBase (.seq (.test c) (.ite b e f)) (.seq (.test c) e) := by
  have hbc : BExpEquiv (b.and c) c := fun α ↦ by
    rw [BExp.evalAtom_and]
    exact ⟨fun h ↦ h.2, fun hc ↦ ⟨hcb α hc, hc⟩⟩
  refine .trans (gkatBase_test_seq_eq_ite_zero c (.ite b e f)) ?_
  refine .trans (.ite_skew_assoc b c e f (.test .zero)) ?_
  refine .trans (.ite_congr hbc (.refl e) (.refl _)) ?_
  refine .trans (.symm (.ite_congr (b := BExp.one.and c) (b' := c)
    (fun α ↦ by simp) (.refl e) (.refl _))) ?_
  refine .trans (.symm (.ite_skew_assoc .one c e f (.test .zero))) ?_
  refine .trans (.ite_congr (bExpEquiv_refl c) (gkatBase_ite_one e f) (.refl _)) ?_
  exact .symm (gkatBase_test_seq_eq_ite_zero c e)

/-- Test absorption on the false branch in `GKATBisimBase`: if `c ≤ b̄`, then
`c · (e +_b f) ≡ c · f`. -/
theorem gkatBase_test_ite_right {T : Type u} {A : Type v} {b c : BExp T}
    (hcb : ∀ α, c.evalAtom α → ¬ b.evalAtom α) (e f : GExp T A) :
    GKATBisimBase (.seq (.test c) (.ite b e f)) (.seq (.test c) f) :=
  .trans (.seq_congr (.refl _) (.ite_skew_comm b e f))
    (gkatBase_test_ite_left (fun α hc ↦ (BExp.evalAtom_not b α).mpr (hcb α hc)) f e)

/-- Case splitting on a Boolean test `b` in `GKATBisimBase`: `e ≡ b · e +_b b̄ · e`. -/
theorem gkatBase_split_test {T : Type u} {A : Type v} (b : BExp T) (e : GExp T A) :
    GKATBisimBase e (.ite b (.seq (.test b) e) (.seq (.test b.not) e)) :=
  .trans (.symm (.ite_idem b e)) <|
  .trans (.ite_guard b e e) <|
  .trans (.ite_skew_comm b (.seq (.test b) e) e) <|
  .trans (.ite_guard b.not e (.seq (.test b) e)) <|
  .trans (.ite_skew_comm b.not (.seq (.test b.not) e) (.seq (.test b) e)) <|
  .ite_congr (fun α ↦ by simp) (.refl _) (.refl _)

/-- Case-split extensionality in `GKATBisimBase`. -/
theorem gkatBase_of_test_split {T : Type u} {A : Type v} (b : BExp T) {e f : GExp T A}
    (ht : GKATBisimBase (.seq (.test b) e) (.seq (.test b) f))
    (hf : GKATBisimBase (.seq (.test b.not) e) (.seq (.test b.not) f)) :
    GKATBisimBase e f :=
  .trans (gkatBase_split_test b e) <|
  .trans (.ite_congr (bExpEquiv_refl b) ht hf) (.symm (gkatBase_split_test b f))

/-- Productivity peeling law in `GKATBisimBase`: every GKAT expression satisfies
`e ≡ e +_{E(e)̄} 1` (without using `e · 0 ≡ 0` or `UA`). -/
theorem gkatBase_eq_ite_skipTest {T : Type u} {A : Type v} (e : GExp T A) :
    GKATBisimBase e (.ite (skipTest e).not e (.test .one)) := by
  induction e with
  | test b =>
    simp only [skipTest_test]
    refine .trans (.symm (.ite_idem b (.test b))) ?_
    refine .trans (.ite_guard b (.test b) (.test b)) ?_
    refine .trans (.ite_congr (bExpEquiv_refl b)
      (.trans (.symm (.test_and b b))
        (.trans (.test_congr (b := b.and b) (c := b) (fun α ↦ by simp))
          (.symm (.seq_one (.test b))))) (.refl _)) ?_
    refine .trans (.symm (.ite_guard b (.test .one) (.test b))) ?_
    exact .ite_skew_comm b (.test .one) (.test b)
  | act p =>
    simp only [skipTest_act]
    exact .trans (.symm (gkatBase_ite_one (.act p) (.test .one)))
      (.ite_congr (fun α ↦ by simp) (.refl _) (.refl _))
  | ite b e f ihe ihf =>
    apply gkatBase_of_test_split b
    · apply gkatBase_of_test_split (skipTest e).not
      · have hle : ∀ α, ((skipTest e).not.and b).evalAtom α →
            (skipTest (.ite b e f)).not.evalAtom α := by
          intro α h; simp at h ⊢; tauto
        refine .trans (.symm (.seq_assoc _ _ _)) ?_
        refine .trans (.seq_congr (.symm (.test_and _ _)) (.refl _)) ?_
        refine .trans (.symm (gkatBase_test_ite_left hle (.ite b e f) (.test .one))) ?_
        exact .trans (.seq_congr (.test_and _ _) (.refl _)) (.seq_assoc _ _ _)
      · have hle : ∀ α, ((skipTest e).not.not.and b).evalAtom α →
            ¬ (skipTest (.ite b e f)).not.evalAtom α := by
          intro α h
          simp only [BExp.evalAtom_and, BExp.evalAtom_not, skipTest_ite, BExp.evalAtom_or,
            not_not] at h ⊢
          exact Or.inl ⟨h.2, h.1⟩
        have he_one : GKATBisimBase (.seq (.test (skipTest e).not.not) e)
            (.seq (.test (skipTest e).not.not) (.test .one)) :=
          .trans (.seq_congr (.refl _) ihe)
            (gkatBase_test_ite_right
              (fun α h ↦ by simp only [BExp.evalAtom_not, not_not] at h ⊢; exact h) e (.test .one))
        refine .trans (.symm (.seq_assoc _ _ _)) ?_
        refine .trans (.seq_congr (.symm (.test_and _ _)) (.refl _)) ?_
        refine .trans (gkatBase_test_ite_left (c := (skipTest e).not.not.and b)
          (fun α h ↦ ((BExp.evalAtom_and _ _ _).mp h).2) e f) ?_
        refine .trans (.seq_congr (.test_congr (b := (skipTest e).not.not.and b)
          (c := b.and (skipTest e).not.not) (fun α ↦ by simp [and_comm])) (.refl _)) ?_
        refine .trans (.seq_congr (.test_and _ _) (.refl _)) ?_
        refine .trans (.seq_assoc _ _ _) ?_
        refine .trans (.seq_congr (.refl _) he_one) ?_
        refine .trans (.symm (.seq_assoc _ _ _)) ?_
        refine .trans (.seq_congr (.trans (.symm (.test_and _ _))
          (.test_congr (b := b.and (skipTest e).not.not) (c := (skipTest e).not.not.and b)
            (fun α ↦ by simp [and_comm]))) (.refl _)) ?_
        refine .trans (.symm (gkatBase_test_ite_right hle (.ite b e f) (.test .one))) ?_
        exact .trans (.seq_congr (.test_and _ _) (.refl _)) (.seq_assoc _ _ _)
    · apply gkatBase_of_test_split (skipTest f).not
      · have hle : ∀ α, ((skipTest f).not.and b.not).evalAtom α →
            (skipTest (.ite b e f)).not.evalAtom α := by
          intro α h; simp at h ⊢; tauto
        refine .trans (.symm (.seq_assoc _ _ _)) ?_
        refine .trans (.seq_congr (.symm (.test_and _ _)) (.refl _)) ?_
        refine .trans (.symm (gkatBase_test_ite_left hle (.ite b e f) (.test .one))) ?_
        exact .trans (.seq_congr (.test_and _ _) (.refl _)) (.seq_assoc _ _ _)
      · have hle : ∀ α, ((skipTest f).not.not.and b.not).evalAtom α →
            ¬ (skipTest (.ite b e f)).not.evalAtom α := by
          intro α h
          simp only [BExp.evalAtom_and, BExp.evalAtom_not, skipTest_ite, BExp.evalAtom_or,
            not_not] at h ⊢
          exact Or.inr ⟨h.2, h.1⟩
        have hf_one : GKATBisimBase (.seq (.test (skipTest f).not.not) f)
            (.seq (.test (skipTest f).not.not) (.test .one)) :=
          .trans (.seq_congr (.refl _) ihf)
            (gkatBase_test_ite_right
              (fun α h ↦ by simp only [BExp.evalAtom_not, not_not] at h ⊢; exact h) f (.test .one))
        refine .trans (.symm (.seq_assoc _ _ _)) ?_
        refine .trans (.seq_congr (.symm (.test_and _ _)) (.refl _)) ?_
        refine .trans (gkatBase_test_ite_right (c := (skipTest f).not.not.and b.not)
          (fun α h ↦ (BExp.evalAtom_not _ _).mp ((BExp.evalAtom_and _ _ _).mp h).2) e f) ?_
        refine .trans (.seq_congr (.test_congr (b := (skipTest f).not.not.and b.not)
          (c := b.not.and (skipTest f).not.not) (fun α ↦ by simp [and_comm])) (.refl _)) ?_
        refine .trans (.seq_congr (.test_and _ _) (.refl _)) ?_
        refine .trans (.seq_assoc _ _ _) ?_
        refine .trans (.seq_congr (.refl _) hf_one) ?_
        refine .trans (.symm (.seq_assoc _ _ _)) ?_
        refine .trans (.seq_congr (.trans (.symm (.test_and _ _))
          (.test_congr (b := b.not.and (skipTest f).not.not) (c := (skipTest f).not.not.and b.not)
            (fun α ↦ by simp [and_comm]))) (.refl _)) ?_
        refine .trans (.symm (gkatBase_test_ite_right hle (.ite b e f) (.test .one))) ?_
        exact .trans (.seq_congr (.test_and _ _) (.refl _)) (.seq_assoc _ _ _)
  | seq e f ihe ihf =>
    apply gkatBase_of_test_split (skipTest e).not
    · have hle : ∀ α, (skipTest e).not.evalAtom α → (skipTest (.seq e f)).not.evalAtom α := by
        intro α h
        simp only [skipTest_seq, BExp.evalAtom_not, BExp.evalAtom_and, not_and] at h ⊢
        exact fun he _ ↦ h he
      exact .symm (gkatBase_test_ite_left hle (.seq e f) (.test .one))
    · have he_one : GKATBisimBase (.seq (.test (skipTest e).not.not) e)
          (.seq (.test (skipTest e).not.not) (.test .one)) :=
        .trans (.seq_congr (.refl _) ihe)
          (gkatBase_test_ite_right
            (fun α h ↦ by simp only [BExp.evalAtom_not, not_not] at h ⊢; exact h) e (.test .one))
      apply gkatBase_of_test_split (skipTest f).not
      · have hle : ∀ α, ((skipTest f).not.and (skipTest e).not.not).evalAtom α →
            (skipTest (.seq e f)).not.evalAtom α := by
          intro α h
          simp only [skipTest_seq, BExp.evalAtom_not, BExp.evalAtom_and, not_and] at h ⊢
          exact fun _ hf ↦ h.1 hf
        refine .trans (.symm (.seq_assoc _ _ _)) ?_
        refine .trans (.seq_congr (.symm (.test_and _ _)) (.refl _)) ?_
        refine .trans (.symm (gkatBase_test_ite_left hle (.seq e f) (.test .one))) ?_
        exact .trans (.seq_congr (.test_and _ _) (.refl _)) (.seq_assoc _ _ _)
      · have hle : ∀ α, ((skipTest f).not.not.and (skipTest e).not.not).evalAtom α →
            ¬ (skipTest (.seq e f)).not.evalAtom α := by
          intro α h
          simp only [skipTest_seq, BExp.evalAtom_not, BExp.evalAtom_and, not_and,
            not_imp, not_not] at h ⊢
          exact ⟨h.2, h.1⟩
        have hf_one : GKATBisimBase (.seq (.test (skipTest f).not.not) f)
            (.seq (.test (skipTest f).not.not) (.test .one)) :=
          .trans (.seq_congr (.refl _) ihf)
            (gkatBase_test_ite_right
              (fun α h ↦ by simp only [BExp.evalAtom_not, not_not] at h ⊢; exact h) f (.test .one))
        refine .trans (.seq_congr (.refl _) (.symm (.seq_assoc _ _ _))) ?_
        refine .trans (.seq_congr (.refl _) (.seq_congr he_one (.refl f))) ?_
        refine .trans (.seq_congr (.refl _) (.seq_assoc _ _ _)) ?_
        refine .trans (.seq_congr (.refl _) (.seq_congr (.refl _) (.one_seq f))) ?_
        refine .trans (.symm (.seq_assoc _ _ _)) ?_
        refine .trans (.seq_congr (.trans (.symm (.test_and _ _))
          (.trans (.test_congr (b := (skipTest f).not.not.and (skipTest e).not.not)
            (c := (skipTest e).not.not.and (skipTest f).not.not)
            (fun α ↦ by simp [and_comm])) (.test_and _ _))) (.refl f)) ?_
        refine .trans (.seq_assoc _ _ _) ?_
        refine .trans (.seq_congr (.refl _) hf_one) ?_
        refine .trans (.symm (.seq_assoc _ _ _)) ?_
        refine .trans (.seq_congr (.trans (.symm (.test_and _ _))
          (.test_congr (b := (skipTest e).not.not.and (skipTest f).not.not)
            (c := (skipTest f).not.not.and (skipTest e).not.not)
            (fun α ↦ by simp [and_comm]))) (.refl _)) ?_
        refine .trans (.symm (gkatBase_test_ite_right hle (.seq e f) (.test .one))) ?_
        exact .trans (.seq_congr (.test_and _ _) (.refl _)) (.seq_assoc _ _ _)
  | loop b e _ =>
    simp only [skipTest_loop]
    refine .trans (.loop_unroll b e) ?_
    refine .trans (.ite_congr (b := b) (b' := b.and b.not.not) (fun α ↦ by simp) (.refl _)
      (.symm (.ite_idem b.not.not (.test .one)))) ?_
    refine .trans (.symm (.ite_skew_assoc b b.not.not (.seq e (.loop b e))
      (.test .one) (.test .one))) ?_
    exact .ite_congr (bExpEquiv_refl _) (.symm (.loop_unroll b e)) (.refl _)

/-- Loop productivity peeling in `GKATBisimBase`: `e^(b) ≡ (E(e)̄ · e)^(b)`. -/
theorem gkatBase_loop_peel_skipTest {T : Type u} {A : Type v} (b : BExp T) (e : GExp T A) :
    GKATBisimBase (.loop b e) (.loop b (.seq (.test (skipTest e).not) e)) :=
  .trans (.loop_congr (bExpEquiv_refl b) (gkatBase_eq_ite_skipTest e))
    (.symm (.loop_tighten b (skipTest e).not e))

end Papers.arxiv_2507_07480

end
