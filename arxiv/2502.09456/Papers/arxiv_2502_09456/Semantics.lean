module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, Majid
   Alizadeh, Alireza Mahmoudian, "A Cut-free Sequent Calculus for Basic Intuitionistic Dynamic
   Topological Logic", arXiv:2502.09456 (v1), https://arxiv.org/abs/2502.09456v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09456.Calculi
public import Papers.arxiv_2502_09456.NablaAlgebra

/-!
# Algebraic and Dynamic-Topological Semantics and Soundness

This module bridges the $\nabla$-algebra and dynamic topological semantics of Section 1 with the
sequent calculi $\mathbf{STL(N, H)}$, $\mathbf{STL(N)}$, $\mathbf{iK_d}$, $\mathbf{iK_{d*}}$,
$\mathbf{iK_d^+}$, and $\mathbf{iK_{d*}^+}$ of Sections 2 and 3 in Amirhossein Akbar Tabatabai,
Majid Alizadeh, and Alireza Mahmoudian, *"A Cut-free Sequent Calculus for Basic Intuitionistic
Dynamic Topological Logic"*, arXiv:2502.09456v1, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_09456.Formula.eval` and `Papers.arxiv_2502_09456.FormulaStar.eval`:
  algebraic valuation of $\mathcal{L}$-formulas in Heyting $\nabla$-algebras and of
  $\mathcal{L}_*$-formulas in bounded-lattice $\nabla$-algebras.
- `Papers.arxiv_2502_09456.Sequent.ValidIn` and `Papers.arxiv_2502_09456.SequentStar.ValidIn`:
  semantic sequent validity $\bigsqcap_{B \in \Gamma} \llbracket B \rrbracket_v \le
  \llbracket \Delta \rrbracket_v$.
- `Papers.arxiv_2502_09456.STLNHProves.sound`, `Papers.arxiv_2502_09456.IKdPlusProves.sound`,
  `Papers.arxiv_2502_09456.IKdProves.sound`, `Papers.arxiv_2502_09456.STLNProves.sound`,
  `Papers.arxiv_2502_09456.IKdStarPlusProves.sound`, and
  `Papers.arxiv_2502_09456.ikdLogic_valid_ofContinuousMap`: soundness in normal (Heyting /
  distributive) $\nabla$-algebras and dynamic topological systems `(Opens X, f⁻¹)`.
- `Papers.arxiv_2502_09456.not_ikdProves_atom_imp_nabla_atom`: semantic refutation of
  $p \Rightarrow \nabla p$ in $\mathbf{iK_d}$ via `boolNotNablaAlgebra` alongside provability of
  $\{\Rightarrow p\} \vdash_{\mathbf{iK_d}} \, \Rightarrow \nabla p$ (Section 3.3, line 862).

## Source correspondence

- `main.tex`, Section 1 (lines 111–140), Section 2 (line 295), and
  Section 3.3 (line 862): `Formula.eval`, `FormulaStar.eval`, `Sequent.ValidIn`,
  `SequentStar.ValidIn`, `STLNHProves.sound`, `IKdProves.sound`, `STLNProves.sound`,
  `ikdLogic_valid_ofContinuousMap`, `not_ikdProves_atom_imp_nabla_atom`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_09456

universe u w

section Semantics
variable {V : Type u}

/-- Valuation of an $\mathcal{L}$-formula in a Heyting $\nabla$-algebra `N`. -/
@[expose] def Formula.eval {A : Type w} [HeytingAlgebra A] (N : NablaAlgebra A) (v : V → A) :
    Formula V → A
  | .atom p => v p
  | .top => ⊤
  | .bot => ⊥
  | .and B C => B.eval N v ⊓ C.eval N v
  | .or B C => B.eval N v ⊔ C.eval N v
  | .himp B C => B.eval N v ⇨ C.eval N v
  | .imp B C => N.imp (B.eval N v) (C.eval N v)
  | .nabla B => N.nabla (B.eval N v)

@[simp] theorem Formula.eval_atom {A : Type w} [HeytingAlgebra A] (N : NablaAlgebra A) (v : V → A)
    (p : V) : (Formula.atom p).eval N v = v p := rfl
@[simp] theorem Formula.eval_top {A : Type w} [HeytingAlgebra A] (N : NablaAlgebra A) (v : V → A) :
    (Formula.top : Formula V).eval N v = ⊤ := rfl
@[simp] theorem Formula.eval_bot {A : Type w} [HeytingAlgebra A] (N : NablaAlgebra A) (v : V → A) :
    (Formula.bot : Formula V).eval N v = ⊥ := rfl
@[simp] theorem Formula.eval_and {A : Type w} [HeytingAlgebra A] (N : NablaAlgebra A) (v : V → A)
    (B C : Formula V) : (B.and C).eval N v = B.eval N v ⊓ C.eval N v := rfl
@[simp] theorem Formula.eval_or {A : Type w} [HeytingAlgebra A] (N : NablaAlgebra A) (v : V → A)
    (B C : Formula V) : (B.or C).eval N v = B.eval N v ⊔ C.eval N v := rfl
@[simp] theorem Formula.eval_himp {A : Type w} [HeytingAlgebra A] (N : NablaAlgebra A) (v : V → A)
    (B C : Formula V) : (B.himp C).eval N v = B.eval N v ⇨ C.eval N v := rfl
@[simp] theorem Formula.eval_imp {A : Type w} [HeytingAlgebra A] (N : NablaAlgebra A) (v : V → A)
    (B C : Formula V) : (B.imp C).eval N v = N.imp (B.eval N v) (C.eval N v) := rfl
@[simp] theorem Formula.eval_nabla {A : Type w} [HeytingAlgebra A] (N : NablaAlgebra A) (v : V → A)
    (B : Formula V) : (Formula.nabla B).eval N v = N.nabla (B.eval N v) := rfl

@[simp] theorem Formula.eval_box {A : Type w} [HeytingAlgebra A] (N : NablaAlgebra A) (v : V → A)
    (B : Formula V) : B.box.eval N v = N.box (B.eval N v) := by
  rfl

@[simp] theorem Formula.eval_nablaIter {A : Type w} [HeytingAlgebra A] (N : NablaAlgebra A)
    (v : V → A) (n : ℕ) (B : Formula V) :
    (B.nablaIter n).eval N v = (N.nabla^[n]) (B.eval N v) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Formula.nablaIter_succ, Function.iterate_succ_apply', ih]

/-- Valuation of an $\mathcal{L}_*$-formula in any $\nabla$-algebra on a bounded lattice `A`. -/
@[expose] def FormulaStar.eval {A : Type w} [Lattice A] [BoundedOrder A] (N : NablaAlgebra A)
    (v : V → A) : FormulaStar V → A
  | .atom p => v p
  | .top => ⊤
  | .bot => ⊥
  | .and B C => B.eval N v ⊓ C.eval N v
  | .or B C => B.eval N v ⊔ C.eval N v
  | .imp B C => N.imp (B.eval N v) (C.eval N v)
  | .nabla B => N.nabla (B.eval N v)

@[simp] theorem FormulaStar.eval_atom {A : Type w} [Lattice A] [BoundedOrder A] (N : NablaAlgebra A)
    (v : V → A) (p : V) : (FormulaStar.atom p).eval N v = v p := rfl
@[simp] theorem FormulaStar.eval_top {A : Type w} [Lattice A] [BoundedOrder A] (N : NablaAlgebra A)
    (v : V → A) : (FormulaStar.top : FormulaStar V).eval N v = ⊤ := rfl
@[simp] theorem FormulaStar.eval_bot {A : Type w} [Lattice A] [BoundedOrder A] (N : NablaAlgebra A)
    (v : V → A) : (FormulaStar.bot : FormulaStar V).eval N v = ⊥ := rfl
@[simp] theorem FormulaStar.eval_and {A : Type w} [Lattice A] [BoundedOrder A] (N : NablaAlgebra A)
    (v : V → A) (B C : FormulaStar V) : (B.and C).eval N v = B.eval N v ⊓ C.eval N v := rfl
@[simp] theorem FormulaStar.eval_or {A : Type w} [Lattice A] [BoundedOrder A] (N : NablaAlgebra A)
    (v : V → A) (B C : FormulaStar V) : (B.or C).eval N v = B.eval N v ⊔ C.eval N v := rfl
@[simp] theorem FormulaStar.eval_imp {A : Type w} [Lattice A] [BoundedOrder A] (N : NablaAlgebra A)
    (v : V → A) (B C : FormulaStar V) : (B.imp C).eval N v = N.imp (B.eval N v) (C.eval N v) := rfl
@[simp] theorem FormulaStar.eval_nabla {A : Type w} [Lattice A] [BoundedOrder A]
    (N : NablaAlgebra A) (v : V → A) (B : FormulaStar V) :
    (FormulaStar.nabla B).eval N v = N.nabla (B.eval N v) := rfl

@[simp] theorem FormulaStar.eval_toFormula {A : Type w} [HeytingAlgebra A] (N : NablaAlgebra A)
    (v : V → A) (B : FormulaStar V) : B.toFormula.eval N v = B.eval N v := by
  induction B <;> simp_all

@[simp] theorem FormulaStar.eval_nablaIter {A : Type w} [Lattice A] [BoundedOrder A]
    (N : NablaAlgebra A) (v : V → A) (n : ℕ) (B : FormulaStar V) :
    (B.nablaIter n).eval N v = (N.nabla^[n]) (B.eval N v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [FormulaStar.nablaIter_succ, Function.iterate_succ_apply', ih]

/-- Evaluation of an optional succedent formula (`none` evaluates to $\bot$). -/
@[expose] def succedentEval {α : Type u} {A : Type w} [Bot A] (evalF : α → A) : Option α → A
  | none => ⊥
  | some B => evalF B

@[simp] theorem succedentEval_none {α : Type u} {A : Type w} [Bot A] (evalF : α → A) :
    succedentEval evalF none = ⊥ := rfl
@[simp] theorem succedentEval_some {α : Type u} {A : Type w} [Bot A] (evalF : α → A) (B : α) :
    succedentEval evalF (some B) = evalF B := rfl

/-- Algebraic validity of an $\mathcal{L}$-sequent $\Gamma \Rightarrow \Delta$ in a Heyting
$\nabla$-algebra `N`: for all valuations $v$, $\bigsqcap_{B \in \Gamma} \llbracket B \rrbracket_v
\le \llbracket \Delta \rrbracket_v$. -/
def Sequent.ValidIn {A : Type w} [HeytingAlgebra A] (N : NablaAlgebra A) (S : Sequent V) : Prop :=
  ∀ v : V → A, (S.antecedent.map (Formula.eval N v)).inf ≤ succedentEval (Formula.eval N v)
    S.succedent

theorem Sequent.validIn_def {A : Type w} [HeytingAlgebra A] (N : NablaAlgebra A) (S : Sequent V) :
    S.ValidIn N = (∀ v : V → A, (S.antecedent.map (Formula.eval N v)).inf ≤
      succedentEval (Formula.eval N v) S.succedent) := by rfl

/-- Algebraic validity of an $\mathcal{L}_*$-sequent $\Gamma \Rightarrow \Delta$ in a
$\nabla$-algebra `N`. -/
def SequentStar.ValidIn {A : Type w} [Lattice A] [BoundedOrder A] (N : NablaAlgebra A)
    (S : SequentStar V) : Prop :=
  ∀ v : V → A, (S.antecedent.map (FormulaStar.eval N v)).inf ≤
    succedentEval (FormulaStar.eval N v) S.succedent

theorem SequentStar.validIn_def {A : Type w} [Lattice A] [BoundedOrder A] (N : NablaAlgebra A)
    (S : SequentStar V) :
    S.ValidIn N = (∀ v : V → A, (S.antecedent.map (FormulaStar.eval N v)).inf ≤
      succedentEval (FormulaStar.eval N v) S.succedent) := by rfl

private theorem eval_nablaMultiset_one_inf {A : Type w} [HeytingAlgebra A] {N : NablaAlgebra A}
    (hN : N.IsNormal) (v : V → A) (Γ : Multiset (Formula V)) :
    ((nablaMultiset 1 Γ).map (Formula.eval N v)).inf =
      N.nabla (Γ.map (Formula.eval N v)).inf := by
  rw [hN.nabla_multiset_inf, nablaMultiset_one, Multiset.map_map, Multiset.map_map]
  rfl

private theorem eval_nablaStarMultiset_one_inf {A : Type w} [Lattice A] [BoundedOrder A]
    {N : NablaAlgebra A} (hN : N.IsNormal) (v : V → A) (Γ : Multiset (FormulaStar V)) :
    ((nablaStarMultiset 1 Γ).map (FormulaStar.eval N v)).inf =
      N.nabla (Γ.map (FormulaStar.eval N v)).inf := by
  rw [hN.nabla_multiset_inf, nablaStarMultiset_one, Multiset.map_map, Multiset.map_map]
  rfl

private theorem multiset_inf_weakL {α : Type u} {A : Type w} [SemilatticeInf A] [OrderTop A]
    (evalF : α → A) {Γ : Multiset α} (Θ : Multiset α) {d : A}
    (h : (Γ.map evalF).inf ≤ d) : ((Γ + Θ).map evalF).inf ≤ d := by
  simp only [Multiset.map_add, Multiset.inf_add]
  exact inf_le_of_left_le h

private theorem multiset_inf_cut {α : Type u} {A : Type w} [SemilatticeInf A] [OrderTop A]
    (evalF : α → A) {Γ Θ : Multiset α} {a : α} {d : A}
    (h₁ : (Γ.map evalF).inf ≤ evalF a) (h₂ : ((Θ + {a}).map evalF).inf ≤ d) :
    ((Θ + Γ).map evalF).inf ≤ d := by
  simp only [Multiset.map_add, Multiset.inf_add, Multiset.map_singleton, Multiset.inf_singleton]
    at h₂ ⊢
  exact (inf_le_inf_left _ h₁).trans h₂

/-- Algebraic soundness of $\mathbf{STL(N, H)}$-derivations in normal Heyting $\nabla$-algebras. -/
theorem STLNHProvesFrom.sound {A : Type w} [HeytingAlgebra A] {N : NablaAlgebra A}
    (hN : N.IsNormal) {assumptions : Set (Sequent V)} {S : Sequent V}
    (hd : STLNHProvesFrom assumptions S) (hAssump : ∀ S' ∈ assumptions, S'.ValidIn N) :
    S.ValidIn N := by
  rw [stlnhProvesFrom_def] at hd
  rcases hd with ⟨d⟩
  induction d with
  | byAssumption hS => exact hAssump _ hS
  | idAx _ => intro v; simp
  | botL => intro v; simp [Formula.eval]
  | topR => intro v; simp [Formula.eval]
  | weakL B _ ih => intro v; exact multiset_inf_weakL _ {B} (ih v)
  | weakR _ _ ih => intro v; exact (ih v).trans bot_le
  | contractL _ _ ih =>
    intro v
    have h := ih v
    simpa [Multiset.inf_add, inf_assoc] using h
  | cut _ _ ih₁ ih₂ => intro v; exact multiset_inf_cut _ (ih₁ v) (ih₂ v)
  | andL1 _ _ _ ih =>
    intro v
    have h := ih v
    simp only [Multiset.map_add, Multiset.inf_add, Multiset.map_singleton, Multiset.inf_singleton,
      Formula.eval] at h ⊢
    exact (inf_le_inf_left _ inf_le_left).trans h
  | andL2 _ _ _ ih =>
    intro v
    have h := ih v
    simp only [Multiset.map_add, Multiset.inf_add, Multiset.map_singleton, Multiset.inf_singleton,
      Formula.eval] at h ⊢
    exact (inf_le_inf_left _ inf_le_right).trans h
  | andR _ _ ih₁ ih₂ => intro v; exact le_inf (ih₁ v) (ih₂ v)
  | orL _ _ ih₁ ih₂ =>
    intro v
    have h₁ := ih₁ v
    have h₂ := ih₂ v
    simp only [Multiset.map_add, Multiset.inf_add, Multiset.map_singleton, Multiset.inf_singleton,
      Formula.eval] at h₁ h₂ ⊢
    rw [inf_sup_left]
    exact sup_le h₁ h₂
  | orR1 _ _ _ ih => intro v; exact (ih v).trans le_sup_left
  | orR2 _ _ _ ih => intro v; exact (ih v).trans le_sup_right
  | @ruleN _ Δ _ ih =>
    intro v
    have h := ih v
    simp only [eval_nablaMultiset_one_inf hN]
    cases Δ with
    | none => simpa using N.nabla_mono h
    | some B => exact N.nabla_mono h
  | @impL _ _ A₀ B₀ _ _ ih₁ ih₂ =>
    intro v
    have h₁ := ih₁ v
    have h₂ := ih₂ v
    simp only [Multiset.map_add, Multiset.inf_add, Multiset.map_singleton, Multiset.inf_singleton,
      Formula.eval, succedentEval_some] at h₁ h₂ ⊢
    have hcou := N.nabla_imp_inf_le (A₀.eval N v) (B₀.eval N v)
    exact (le_inf inf_le_left ((le_inf inf_le_right (inf_le_left.trans h₁)).trans hcou)).trans h₂
  | impR _ ih =>
    intro v
    have h := ih v
    simp only [Multiset.map_add, Multiset.inf_add, Multiset.map_singleton, Multiset.inf_singleton,
      eval_nablaMultiset_one_inf hN, succedentEval_some] at h
    exact (N.nabla_inf_le_iff _ _ _).mp h
  | himpL _ _ ih₁ ih₂ =>
    intro v
    have h₁ := ih₁ v
    have h₂ := ih₂ v
    simp only [Multiset.map_add, Multiset.inf_add, Multiset.map_singleton, Multiset.inf_singleton,
      Formula.eval, succedentEval_some] at h₁ h₂ ⊢
    exact (le_inf inf_le_left
      ((le_inf inf_le_right (inf_le_left.trans h₁)).trans himp_inf_le)).trans h₂
  | himpR _ ih =>
    intro v
    have h := ih v
    simp only [Multiset.map_add, Multiset.inf_add, Multiset.map_singleton, Multiset.inf_singleton,
      succedentEval_some] at h
    exact le_himp_iff.mpr h

/-- Algebraic soundness of $\mathbf{STL(N, H)}$ in every normal Heyting $\nabla$-algebra. -/
theorem STLNHProves.sound {A : Type w} [HeytingAlgebra A] {N : NablaAlgebra A} (hN : N.IsNormal)
    {S : Sequent V} (h : STLNHProves S) : S.ValidIn N :=
  STLNHProvesFrom.sound hN ((stlnhProves_def S).mp h) (by simp)

/-- Algebraic soundness of $\mathbf{iK_d^+}$-derivations in normal Heyting $\nabla$-algebras. -/
theorem IKdPlusProvesFrom.sound {A : Type w} [HeytingAlgebra A] {N : NablaAlgebra A}
    (hN : N.IsNormal) {assumptions : Set (Sequent V)} {S : Sequent V}
    (hd : IKdPlusProvesFrom assumptions S) (hAssump : ∀ S' ∈ assumptions, S'.ValidIn N) :
    S.ValidIn N := by
  rw [ikdPlusProvesFrom_def] at hd
  rcases hd with ⟨d⟩
  induction d with
  | byAssumption hS => exact hAssump _ hS
  | idAtom _ => intro v; simp
  | botL => intro v; simp [Formula.eval]
  | topR => intro v; simp [Formula.eval]
  | weakL Θ _ ih => intro v; exact multiset_inf_weakL _ Θ (ih v)
  | weakR _ _ ih => intro v; exact (ih v).trans bot_le
  | cut _ _ ih₁ ih₂ => intro v; exact multiset_inf_cut _ (ih₁ v) (ih₂ v)
  | andL n A₀ B₀ _ ih =>
    intro v
    have h := ih v
    simp only [Multiset.map_add, Multiset.inf_add, Multiset.map_singleton, Multiset.inf_singleton,
      Formula.eval_nablaIter, Formula.eval, hN.nabla_iterate_inf, inf_assoc] at h ⊢
    exact h
  | andR _ _ ih₁ ih₂ => intro v; exact le_inf (ih₁ v) (ih₂ v)
  | orL n A₀ B₀ _ _ ih₁ ih₂ =>
    intro v
    have h₁ := ih₁ v
    have h₂ := ih₂ v
    simp only [Multiset.map_add, Multiset.inf_add, Multiset.map_singleton, Multiset.inf_singleton,
      Formula.eval_nablaIter, Formula.eval, N.nabla_iterate_sup] at h₁ h₂ ⊢
    rw [inf_sup_left]
    exact sup_le h₁ h₂
  | orR1 _ _ _ ih => intro v; exact (ih v).trans le_sup_left
  | orR2 _ _ _ ih => intro v; exact (ih v).trans le_sup_right
  | impL n A₀ B₀ _ _ ih₁ ih₂ =>
    intro v
    have h₁ := ih₁ v
    have h₂ := ih₂ v
    simp only [Multiset.map_add, Multiset.inf_add, Multiset.map_singleton, Multiset.inf_singleton,
      Formula.eval_nablaIter, Formula.eval, succedentEval_some] at h₁ h₂ ⊢
    have hcou : (N.nabla^[n + 1]) (N.imp (A₀.eval N v) (B₀.eval N v)) ⊓
        (N.nabla^[n]) (A₀.eval N v) ≤ (N.nabla^[n]) (B₀.eval N v) := by
      rw [Function.iterate_succ_apply, ← hN.nabla_iterate_inf]
      exact N.nabla_iterate_mono n (N.nabla_imp_inf_le _ _)
    exact (le_inf le_rfl ((le_inf inf_le_right h₁).trans hcou)).trans h₂
  | impR _ ih =>
    intro v
    have h := ih v
    simp only [Multiset.map_add, Multiset.inf_add, Multiset.map_singleton, Multiset.inf_singleton,
      eval_nablaMultiset_one_inf hN, succedentEval_some] at h
    exact (N.nabla_inf_le_iff _ _ _).mp h
  | himpL n A₀ B₀ _ _ ih₁ ih₂ =>
    intro v
    have h₁ := ih₁ v
    have h₂ := ih₂ v
    simp only [Multiset.map_add, Multiset.inf_add, Multiset.map_singleton, Multiset.inf_singleton,
      Formula.eval_nablaIter, Formula.eval, succedentEval_some] at h₁ h₂ ⊢
    have hcou : (N.nabla^[n]) (A₀.eval N v ⇨ B₀.eval N v) ⊓
        (N.nabla^[n]) (A₀.eval N v) ≤ (N.nabla^[n]) (B₀.eval N v) := by
      rw [← hN.nabla_iterate_inf]
      exact N.nabla_iterate_mono n himp_inf_le
    exact (le_inf inf_le_left ((le_inf inf_le_right h₁).trans hcou)).trans h₂
  | himpR _ ih =>
    intro v
    have h := ih v
    simp only [Multiset.map_add, Multiset.inf_add, Multiset.map_singleton, Multiset.inf_singleton,
      succedentEval_some] at h
    exact le_himp_iff.mpr h
  | @ruleN _ Δ _ ih =>
    intro v
    have h := ih v
    simp only [eval_nablaMultiset_one_inf hN]
    cases Δ with
    | none => simpa using N.nabla_mono h
    | some B => exact N.nabla_mono h

/-- Algebraic soundness of $\mathbf{iK_d^+}$ in every normal Heyting $\nabla$-algebra. -/
theorem IKdPlusProves.sound {A : Type w} [HeytingAlgebra A] {N : NablaAlgebra A} (hN : N.IsNormal)
    {S : Sequent V} (h : IKdPlusProves S) : S.ValidIn N :=
  IKdPlusProvesFrom.sound hN ((ikdPlusProves_def S).mp h) (by simp)

/-- Algebraic soundness of cut-free $\mathbf{iK_d}$ in every normal Heyting $\nabla$-algebra. -/
theorem IKdProves.sound {A : Type w} [HeytingAlgebra A] {N : NablaAlgebra A} (hN : N.IsNormal)
    {S : Sequent V} (h : IKdProves S) : S.ValidIn N :=
  h.toPlus.sound hN

/-- Topological soundness: every theorem of $\mathsf{iK_d}$ evaluates to $\top$ in the open-set
$\nabla$-algebra of every dynamic topological system $(X, f)$. -/
theorem ikdLogic_valid_ofContinuousMap {X : Type w} [TopologicalSpace X] (f : X → X)
    (hf : Continuous f) {A : Formula V} (hA : A ∈ ikdLogic V)
    (v : V → TopologicalSpace.Opens X) :
    A.eval (NablaAlgebra.ofContinuousMap f hf) v = ⊤ := by
  have hvalid := (mem_ikdLogic_iff.mp hA).sound (NablaAlgebra.isNormal_ofContinuousMap f hf) v
  exact top_le_iff.mp (by simpa [Sequent.validIn_def] using hvalid)

/-- Algebraic soundness of $\mathbf{STL(N)}$ in normal distributive $\nabla$-algebras. -/
theorem STLNProves.sound {A : Type w} [DistribLattice A] [BoundedOrder A] {N : NablaAlgebra A}
    (hN : N.IsNormal) {S : SequentStar V} (h : STLNProves S) : S.ValidIn N := by
  rw [stlnProves_def, stlnProvesFrom_def] at h
  rcases h with ⟨d⟩
  have hrec : ∀ {S' : SequentStar V}, STLNTree ∅ S' → S'.ValidIn N := by
    intro S' d'
    induction d' with
    | byAssumption hS => cases hS
    | idAx _ => intro v; simp
    | botL => intro v; simp [FormulaStar.eval]
    | topR => intro v; simp [FormulaStar.eval]
    | weakL B _ ih => intro v; exact multiset_inf_weakL _ {B} (ih v)
    | weakR _ _ ih => intro v; exact (ih v).trans bot_le
    | contractL _ _ ih =>
      intro v; simpa [Multiset.inf_add, inf_assoc] using ih v
    | cut _ _ ih₁ ih₂ => intro v; exact multiset_inf_cut _ (ih₁ v) (ih₂ v)
    | andL1 _ _ _ ih =>
      intro v
      have h := ih v
      simp only [Multiset.map_add, Multiset.inf_add, Multiset.map_singleton, Multiset.inf_singleton,
        FormulaStar.eval] at h ⊢
      exact (inf_le_inf_left _ inf_le_left).trans h
    | andL2 _ _ _ ih =>
      intro v
      have h := ih v
      simp only [Multiset.map_add, Multiset.inf_add, Multiset.map_singleton, Multiset.inf_singleton,
        FormulaStar.eval] at h ⊢
      exact (inf_le_inf_left _ inf_le_right).trans h
    | andR _ _ ih₁ ih₂ => intro v; exact le_inf (ih₁ v) (ih₂ v)
    | orL _ _ ih₁ ih₂ =>
      intro v
      have h₁ := ih₁ v
      have h₂ := ih₂ v
      simp only [Multiset.map_add, Multiset.inf_add, Multiset.map_singleton, Multiset.inf_singleton,
        FormulaStar.eval] at h₁ h₂ ⊢
      rw [inf_sup_left]
      exact sup_le h₁ h₂
    | orR1 _ _ _ ih => intro v; exact (ih v).trans le_sup_left
    | orR2 _ _ _ ih => intro v; exact (ih v).trans le_sup_right
    | @ruleN _ Δ _ ih =>
      intro v
      have h := ih v
      simp only [eval_nablaStarMultiset_one_inf hN]
      cases Δ with
      | none => simpa using N.nabla_mono h
      | some B => exact N.nabla_mono h
    | @impL _ _ A₀ B₀ _ _ ih₁ ih₂ =>
      intro v
      have h₁ := ih₁ v
      have h₂ := ih₂ v
      simp only [Multiset.map_add, Multiset.inf_add, Multiset.map_singleton, Multiset.inf_singleton,
        FormulaStar.eval, succedentEval_some] at h₁ h₂ ⊢
      have hcou := N.nabla_imp_inf_le (A₀.eval N v) (B₀.eval N v)
      exact (le_inf inf_le_left
        ((le_inf inf_le_right (inf_le_left.trans h₁)).trans hcou)).trans h₂
    | impR _ ih =>
      intro v
      have h := ih v
      simp only [Multiset.map_add, Multiset.inf_add, Multiset.map_singleton, Multiset.inf_singleton,
        eval_nablaStarMultiset_one_inf hN, succedentEval_some] at h
      exact (N.nabla_inf_le_iff _ _ _).mp h
  exact hrec d

/-- Algebraic soundness of $\mathbf{iK_{d*}^+}$ in normal distributive $\nabla$-algebras. -/
theorem IKdStarPlusProves.sound {A : Type w} [DistribLattice A] [BoundedOrder A]
    {N : NablaAlgebra A} (hN : N.IsNormal) {S : SequentStar V} (h : IKdStarPlusProves S) :
    S.ValidIn N := by
  rw [ikdStarPlusProves_def, ikdStarPlusProvesFrom_def] at h
  rcases h with ⟨d⟩
  have hrec : ∀ {S' : SequentStar V}, IKdStarPlusTree ∅ S' → S'.ValidIn N := by
    intro S' d'
    induction d' with
    | byAssumption hS => cases hS
    | idAtom _ => intro v; simp
    | botL => intro v; simp [FormulaStar.eval]
    | topR => intro v; simp [FormulaStar.eval]
    | weakL Θ _ ih => intro v; exact multiset_inf_weakL _ Θ (ih v)
    | weakR _ _ ih => intro v; exact (ih v).trans bot_le
    | cut _ _ ih₁ ih₂ => intro v; exact multiset_inf_cut _ (ih₁ v) (ih₂ v)
    | andL n A₀ B₀ _ ih =>
      intro v
      have h := ih v
      simp only [Multiset.map_add, Multiset.inf_add,
        Multiset.map_singleton, Multiset.inf_singleton, FormulaStar.eval_nablaIter,
        FormulaStar.eval, hN.nabla_iterate_inf, inf_assoc] at h ⊢
      exact h
    | andR _ _ ih₁ ih₂ => intro v; exact le_inf (ih₁ v) (ih₂ v)
    | orL n A₀ B₀ _ _ ih₁ ih₂ =>
      intro v
      have h₁ := ih₁ v
      have h₂ := ih₂ v
      simp only [Multiset.map_add, Multiset.inf_add,
        Multiset.map_singleton, Multiset.inf_singleton, FormulaStar.eval_nablaIter,
        FormulaStar.eval, N.nabla_iterate_sup] at h₁ h₂ ⊢
      rw [inf_sup_left]
      exact sup_le h₁ h₂
    | orR1 _ _ _ ih => intro v; exact (ih v).trans le_sup_left
    | orR2 _ _ _ ih => intro v; exact (ih v).trans le_sup_right
    | impL n A₀ B₀ _ _ ih₁ ih₂ =>
      intro v
      have h₁ := ih₁ v
      have h₂ := ih₂ v
      simp only [Multiset.map_add, Multiset.inf_add,
        Multiset.map_singleton, Multiset.inf_singleton, FormulaStar.eval_nablaIter,
        FormulaStar.eval, succedentEval_some] at h₁ h₂ ⊢
      have hcou : (N.nabla^[n + 1]) (N.imp (A₀.eval N v) (B₀.eval N v)) ⊓
          (N.nabla^[n]) (A₀.eval N v) ≤ (N.nabla^[n]) (B₀.eval N v) := by
        rw [Function.iterate_succ_apply, ← hN.nabla_iterate_inf]
        exact N.nabla_iterate_mono n (N.nabla_imp_inf_le _ _)
      exact (le_inf le_rfl ((le_inf inf_le_right h₁).trans hcou)).trans h₂
    | impR _ ih =>
      intro v
      have h := ih v
      simp only [Multiset.map_add, Multiset.inf_add,
        Multiset.map_singleton, Multiset.inf_singleton, eval_nablaStarMultiset_one_inf hN,
        succedentEval_some] at h
      exact (N.nabla_inf_le_iff _ _ _).mp h
    | @ruleN _ Δ _ ih =>
      intro v
      have h := ih v
      simp only [eval_nablaStarMultiset_one_inf hN] at h ⊢
      cases Δ with
      | none => simpa using N.nabla_mono h
      | some B => exact N.nabla_mono h
  exact hrec d

/-- Algebraic soundness of cut-free $\mathbf{iK_{d*}}$ in normal distributive $\nabla$-algebras. -/
theorem IKdStarProves.sound {A : Type w} [DistribLattice A] [BoundedOrder A] {N : NablaAlgebra A}
    (hN : N.IsNormal) {S : SequentStar V} (h : IKdStarProves S) : S.ValidIn N :=
  h.toPlus.sound hN

/-- Failure of the $\mathbf{LJ}$-style deduction theorem in $\mathbf{iK_d}$:
$\{\Rightarrow p\} \vdash_{\mathbf{iK_d}} \, \Rightarrow \nabla p$ holds via rule $(N)$, whereas
$p \Rightarrow \nabla p$ is not provable in $\mathbf{iK_d}$ (refuted semantically via the dynamic
topological system `boolNotNablaAlgebra`). -/
theorem not_ikdProves_atom_imp_nabla_atom (p : V) :
    IKdProvesFrom {⟨0, some (.atom p)⟩} ⟨0, some (.nabla (.atom p))⟩ ∧
      ¬ IKdProves ⟨{.atom p}, some (.nabla (.atom p))⟩ := by
  refine ⟨?_, ?_⟩
  · rw [ikdProvesFrom_def]
    exact ⟨(IKdTree.ruleN (IKdTree.byAssumption (Set.mem_singleton _))).castSeq (by simp)⟩
  · intro hprov
    have hvalid := hprov.sound (NablaAlgebra.isNormal_ofContinuousMap Bool.not
      continuous_of_discreteTopology) (fun _ ↦ NablaAlgebra.trueOpen)
    simp only [Multiset.map_singleton, Multiset.inf_singleton,
      succedentEval_some, Formula.eval] at hvalid
    have hmem : true ∈ (NablaAlgebra.boolNotNablaAlgebra.nabla NablaAlgebra.trueOpen) :=
      hvalid (rfl : true ∈ NablaAlgebra.trueOpen)
    rw [NablaAlgebra.boolNotNablaAlgebra_nabla_trueOpen] at hmem
    exact Bool.noConfusion hmem

end Semantics

end Papers.arxiv_2502_09456

end
