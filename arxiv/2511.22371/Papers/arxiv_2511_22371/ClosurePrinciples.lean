module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Khaitovich and Aybüke Özgün,
   "Hyperintensional Intention", arXiv:2511.22371 (v1), https://arxiv.org/abs/2511.22371
   (EPTCS 437, 2025, pp. 48–64, doi:10.4204/EPTCS.437.8). Original paper copyright (c) 2025
   Khaitovich & Özgün, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_22371.Semantics

/-!
# Side-Effect Closure Principles and Theorem 1 Refutations

Formalizes Section 2 (`\label{CLE}`–`\label{AEq}`) and Section 4.2 Theorem 1 (`main.tex:643-648`)
of Daniil Khaitovich and Aybüke Özgün, *"Hyperintensional Intention"* (`arXiv:2511.22371v1`,
EPTCS 437, 2025, pp. 48–64), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* **Side-effect closure principles** (`ClosureLogicalEntailment`, `ClosureNecessaryEntailment`,
  `ClosureLogicalEquiv`, `ClosureNecessaryEquiv`) and their complete-lattice counterparts
  (`ClosureLogicalEntailmentCompleteLattice`, `ClosureNecessaryEntailmentCompleteLattice`,
  `ClosureLogicalEquivCompleteLattice`, `ClosureNecessaryEquivCompleteLattice`).
* **Three-element decision-problem countermodel** (`ThreeProblem.instSemilatticeSup`,
  `ThreeProblem.instNonempty`, `ThreeProblem.instFinite`, `ThreeProblem.hasUnrestrictedFusion`,
  `ThreeProblem.not_a_le_b`, `ThreeProblem.not_b_le_a`, `ThreeProblem.a_sup_b`).
* **Theorem 1 refutations over `HasUnrestrictedFusion`** (`not_closureNecessaryEquiv`,
  `not_closureNecessaryEntailment`, `not_closureLogicalEntailment`, `not_closureLogicalEquiv`,
  `not_atomicClosureNecessaryEntailment`, `not_atomicClosureNecessaryEquiv`,
  `not_modelAtomicClosureEntailment`, `not_modelAtomicClosureEquiv`) and over `CompleteLattice`
  (`not_closureNecessaryEquivCompleteLattice`, `not_closureNecessaryEntailmentCompleteLattice`,
  `not_closureLogicalEntailmentCompleteLattice`, `not_closureLogicalEquivCompleteLattice`).
* **Atomic boundary theorems** (`atomicClosureLogicalEntailment_holds`,
  `atomicClosureLogicalEquiv_holds`): logic-wide `CLE` and `CLEq` restricted strictly to atomic
  propositions hold vacuously under arbitrary valuations.
-/

public section

namespace Papers.arxiv_2511_22371

universe u

/-! ### Side-Effect Closure Principles (Section 2, Principles 1–4) -/

/-- Principle 1 (`\label{CLE}`): Closure under logical entailment,
$\models \varphi \to \psi \implies \models I\varphi \to I\psi$. -/
@[expose] def ClosureLogicalEntailment (Atom : Type u) : Prop :=
  ∀ φ ψ : CPLFormula Atom,
    (φ.toInt.imp ψ.toInt).Valid → ((IntFormula.intend φ).imp (.intend ψ)).Valid

/-- Definitional unfolding of `ClosureLogicalEntailment`. -/
theorem closureLogicalEntailment_def (Atom : Type u) :
    ClosureLogicalEntailment Atom =
      ∀ φ ψ : CPLFormula Atom,
        (φ.toInt.imp ψ.toInt).Valid → ((IntFormula.intend φ).imp (.intend ψ)).Valid :=
  rfl

/-- Principle 2 (`\label{AE}`): Necessary entailment,
$\models \boxplus(\varphi \to \psi) \to (I\varphi \to I\psi)$. -/
@[expose] def ClosureNecessaryEntailment (Atom : Type u) : Prop :=
  ∀ φ ψ : CPLFormula Atom,
    (((φ.toInt.imp ψ.toInt).nec).imp ((IntFormula.intend φ).imp (.intend ψ))).Valid

/-- Definitional unfolding of `ClosureNecessaryEntailment`. -/
theorem closureNecessaryEntailment_def (Atom : Type u) :
    ClosureNecessaryEntailment Atom =
      ∀ φ ψ : CPLFormula Atom,
        (((φ.toInt.imp ψ.toInt).nec).imp ((IntFormula.intend φ).imp (.intend ψ))).Valid :=
  rfl

/-- Principle 3 (`\label{CLEq}`): Closure under logical equivalence,
$\models \varphi \leftrightarrow \psi \implies \models I\varphi \leftrightarrow I\psi$. -/
@[expose] def ClosureLogicalEquiv (Atom : Type u) : Prop :=
  ∀ φ ψ : CPLFormula Atom,
    (φ.toInt.biimp ψ.toInt).Valid → ((IntFormula.intend φ).biimp (.intend ψ)).Valid

/-- Definitional unfolding of `ClosureLogicalEquiv`. -/
theorem closureLogicalEquiv_def (Atom : Type u) :
    ClosureLogicalEquiv Atom =
      ∀ φ ψ : CPLFormula Atom,
        (φ.toInt.biimp ψ.toInt).Valid → ((IntFormula.intend φ).biimp (.intend ψ)).Valid :=
  rfl

/-- Principle 4 (`\label{AEq}`): Necessary equivalence,
$\models \boxplus(\varphi \leftrightarrow \psi) \to (I\varphi \leftrightarrow I\psi)$. -/
@[expose] def ClosureNecessaryEquiv (Atom : Type u) : Prop :=
  ∀ φ ψ : CPLFormula Atom,
    (((φ.toInt.biimp ψ.toInt).nec).imp ((IntFormula.intend φ).biimp (.intend ψ))).Valid

/-- Definitional unfolding of `ClosureNecessaryEquiv`. -/
theorem closureNecessaryEquiv_def (Atom : Type u) :
    ClosureNecessaryEquiv Atom =
      ∀ φ ψ : CPLFormula Atom,
        (((φ.toInt.biimp ψ.toInt).nec).imp ((IntFormula.intend φ).biimp (.intend ψ))).Valid :=
  rfl

/-- Complete-lattice variant of Principle 1 (`\label{CLE}`): closure under logical entailment
over complete-lattice problem-sensitive models. -/
@[expose] def ClosureLogicalEntailmentCompleteLattice (Atom : Type u) : Prop :=
  ∀ φ ψ : CPLFormula Atom,
    (φ.toInt.imp ψ.toInt).ValidCompleteLattice →
      ((IntFormula.intend φ).imp (.intend ψ)).ValidCompleteLattice

/-- Definitional unfolding of `ClosureLogicalEntailmentCompleteLattice`. -/
theorem closureLogicalEntailmentCompleteLattice_def (Atom : Type u) :
    ClosureLogicalEntailmentCompleteLattice Atom =
      ∀ φ ψ : CPLFormula Atom,
        (φ.toInt.imp ψ.toInt).ValidCompleteLattice →
          ((IntFormula.intend φ).imp (.intend ψ)).ValidCompleteLattice :=
  rfl

/-- Complete-lattice variant of Principle 2 (`\label{AE}`): necessary entailment
over complete-lattice problem-sensitive models. -/
@[expose] def ClosureNecessaryEntailmentCompleteLattice (Atom : Type u) : Prop :=
  ∀ φ ψ : CPLFormula Atom,
    (((φ.toInt.imp ψ.toInt).nec).imp ((IntFormula.intend φ).imp (.intend ψ))).ValidCompleteLattice

/-- Definitional unfolding of `ClosureNecessaryEntailmentCompleteLattice`. -/
theorem closureNecessaryEntailmentCompleteLattice_def (Atom : Type u) :
    ClosureNecessaryEntailmentCompleteLattice Atom =
      ∀ φ ψ : CPLFormula Atom,
        (((φ.toInt.imp ψ.toInt).nec).imp
          ((IntFormula.intend φ).imp (.intend ψ))).ValidCompleteLattice :=
  rfl

/-- Complete-lattice variant of Principle 3 (`\label{CLEq}`): closure under logical equivalence
over complete-lattice problem-sensitive models. -/
@[expose] def ClosureLogicalEquivCompleteLattice (Atom : Type u) : Prop :=
  ∀ φ ψ : CPLFormula Atom,
    (φ.toInt.biimp ψ.toInt).ValidCompleteLattice →
      ((IntFormula.intend φ).biimp (.intend ψ)).ValidCompleteLattice

/-- Definitional unfolding of `ClosureLogicalEquivCompleteLattice`. -/
theorem closureLogicalEquivCompleteLattice_def (Atom : Type u) :
    ClosureLogicalEquivCompleteLattice Atom =
      ∀ φ ψ : CPLFormula Atom,
        (φ.toInt.biimp ψ.toInt).ValidCompleteLattice →
          ((IntFormula.intend φ).biimp (.intend ψ)).ValidCompleteLattice :=
  rfl

/-- Complete-lattice variant of Principle 4 (`\label{AEq}`): necessary equivalence
over complete-lattice problem-sensitive models. -/
@[expose] def ClosureNecessaryEquivCompleteLattice (Atom : Type u) : Prop :=
  ∀ φ ψ : CPLFormula Atom,
    (((φ.toInt.biimp ψ.toInt).nec).imp
      ((IntFormula.intend φ).biimp (.intend ψ))).ValidCompleteLattice

/-- Definitional unfolding of `ClosureNecessaryEquivCompleteLattice`. -/
theorem closureNecessaryEquivCompleteLattice_def (Atom : Type u) :
    ClosureNecessaryEquivCompleteLattice Atom =
      ∀ φ ψ : CPLFormula Atom,
        (((φ.toInt.biimp ψ.toInt).nec).imp
          ((IntFormula.intend φ).biimp (.intend ψ))).ValidCompleteLattice :=
  rfl

/-! ### Three-Element Decision-Problem Join-Semilattice (`ThreeProblem`) -/

namespace ThreeProblem

/-- Binary problem fusion $\oplus$ on `{a, b, c}` with $a \sqcup b = c$. -/
@[expose] def sup : ThreeProblem.{u} → ThreeProblem.{u} → ThreeProblem.{u}
  | .a, .a => .a
  | .b, .b => .b
  | _, _ => .c

/-- Problem parthood $x \le y \iff x \oplus y = y$ on `ThreeProblem`. -/
@[expose] def le (x y : ThreeProblem.{u}) : Prop :=
  sup x y = y

/-- Join-semilattice structure on `ThreeProblem` with top fusion element `c`. -/
instance instSemilatticeSup : SemilatticeSup ThreeProblem.{u} where
  sup := ThreeProblem.sup
  le := ThreeProblem.le
  lt x y := ThreeProblem.le x y ∧ ¬ ThreeProblem.le y x
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> simp [ThreeProblem.le, ThreeProblem.sup]
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y := by cases x <;> cases y <;> simp [ThreeProblem.le, ThreeProblem.sup]
  le_sup_left x y := by cases x <;> cases y <;> rfl
  le_sup_right x y := by cases x <;> cases y <;> rfl
  sup_le x y z := by cases x <;> cases y <;> cases z <;> simp [ThreeProblem.le, ThreeProblem.sup]

/-- `ThreeProblem` is inhabited by `ThreeProblem.a`. -/
instance instNonempty : Nonempty ThreeProblem.{u} := ⟨.a⟩

private def toFin3 : ThreeProblem.{u} → Fin 3
  | .a => 0
  | .b => 1
  | .c => 2

private def ofFin3 : Fin 3 → ThreeProblem.{u}
  | 0 => .a
  | 1 => .b
  | _ => .c

private theorem left_inv_fin3 (x : ThreeProblem.{u}) : ofFin3 (toFin3 x) = x := by
  cases x <;> rfl

private theorem right_inv_fin3 (n : Fin 3) : toFin3 (ofFin3 n) = n := by
  fin_cases n <;> rfl

/-- `ThreeProblem` is finite of cardinality $3$. -/
instance instFinite : Finite ThreeProblem.{u} :=
  Finite.of_equiv (Fin 3) ⟨ofFin3, toFin3, right_inv_fin3, left_inv_fin3⟩

/-- `ThreeProblem` satisfies unrestricted nonempty fusion. -/
theorem hasUnrestrictedFusion : HasUnrestrictedFusion ThreeProblem.{u} :=
  HasUnrestrictedFusion.of_finite ThreeProblem.{u}

/-- In `ThreeProblem`, $a \not\le b$. -/
theorem not_a_le_b : ¬ ((ThreeProblem.a : ThreeProblem.{u}) ≤ .b) := by
  simp [LE.le, ThreeProblem.le, ThreeProblem.sup]

/-- In `ThreeProblem`, $b \not\le a$. -/
theorem not_b_le_a : ¬ ((ThreeProblem.b : ThreeProblem.{u}) ≤ .a) := by
  simp [LE.le, ThreeProblem.le, ThreeProblem.sup]

/-- In `ThreeProblem`, $a \sqcup b = c$. -/
@[simp] theorem a_sup_b : (ThreeProblem.a : ThreeProblem.{u}) ⊔ .b = .c := rfl

private theorem le_iff_cases (x y : ThreeProblem.{u}) :
    x ≤ y ↔ x = y ∨ y = .c := by
  cases x <;> cases y <;> simp [LE.le, ThreeProblem.le, ThreeProblem.sup]

end ThreeProblem

/-! ### Theorem 1 Refutations over `HasUnrestrictedFusion` (Section 4.2) -/

section CountermodelThreeProblem

private def threeSolRaw {Atom : Type u} (p q : Atom) (r : Atom) :
    Set ThreeProblem.{u} :=
  {x | (r = p → x = .a ∨ x = .c) ∧ (r ≠ p → r = q → x = .b ∨ x = .c)}

private theorem threeSolRaw_mono {Atom : Type u} (p q r : Atom) ⦃x y : ThreeProblem.{u}⦄
    (hxy : x ≤ y) (hx : x ∈ threeSolRaw p q r) : y ∈ threeSolRaw p q r := by
  rw [ThreeProblem.le_iff_cases] at hxy
  rcases hxy with rfl | rfl
  · exact hx
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ _ ↦ Or.inr rfl⟩

private def threeSol {Atom : Type u} (p q : Atom) :
    Atom → UpperSet ThreeProblem.{u} :=
  mkSolAtom (threeSolRaw p q) (threeSolRaw_mono p q)

private theorem a_mem_threeSol_left {Atom : Type u} (p q : Atom) :
    (ThreeProblem.a : ThreeProblem.{u}) ∈ threeSol p q p := by
  rw [threeSol, mem_mkSolAtom]
  exact ⟨fun _ ↦ Or.inl rfl, fun h _ ↦ absurd rfl h⟩

private theorem a_notMem_threeSol_right {Atom : Type u} {p q : Atom} (hpq : p ≠ q) :
    (ThreeProblem.a : ThreeProblem.{u}) ∉ threeSol p q q := by
  rw [threeSol, mem_mkSolAtom]
  rintro ⟨_, h2⟩
  rcases h2 hpq.symm rfl with h' | h' <;> cases h'

private def trivRel {W : Type u} : SetRel W W := ⊤

private theorem trivRel_isSerial {W : Type u} : (trivRel : SetRel W W).IsSerial := by
  intro w
  exact ⟨w, by simp [trivRel]⟩

private def univVal (Atom : Type u) (W : Type u) : Atom → Set W := fun _ ↦ Set.univ

end CountermodelThreeProblem

/-- Model-local atomic closure under necessary entailment fails on `ThreeProblem`. -/
theorem not_modelAtomicClosureEntailment {Atom : Type u} [Nontrivial Atom] :
    ¬ ∀ (W P : Type u) [Nonempty W] [Nonempty P] [SemilatticeSup P], HasUnrestrictedFusion P →
      ∀ (R : SetRel W W), R.IsSerial → ∀ (s : Atom → UpperSet P) (f : W → P) (V : Atom → Set W)
        (p q : Atom),
        ((CPLFormula.var p).toInt.imp (CPLFormula.var q).toInt).ValidInModel R s f V →
          ((IntFormula.intend (.var p)).imp (.intend (.var q))).ValidInModel R s f V := by
  intro h
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Atom
  have hvalid :
      ((CPLFormula.var p).toInt.imp (CPLFormula.var q).toInt).ValidInModel
        (trivRel : SetRel PUnit.{u + 1} PUnit.{u + 1}) (threeSol p q)
        (fun _ ↦ ThreeProblem.a) (univVal Atom PUnit.{u + 1}) := by
    intro w
    simp [IntFormula.satisfies_imp, univVal]
  have himp := h PUnit.{u + 1} ThreeProblem.{u} ThreeProblem.hasUnrestrictedFusion
    trivRel trivRel_isSerial (threeSol p q) (fun _ ↦ ThreeProblem.a)
    (univVal Atom PUnit.{u + 1}) p q hvalid PUnit.unit
  simp only [IntFormula.satisfies_imp, IntFormula.satisfies_intend, CPLFormula.truthSet_var,
    CPLFormula.sol_var] at himp
  exact a_notMem_threeSol_right hpq
    (himp ⟨fun _ _ ↦ trivial, a_mem_threeSol_left p q⟩).2

/-- Model-local atomic closure under necessary equivalence fails on `ThreeProblem`. -/
theorem not_modelAtomicClosureEquiv {Atom : Type u} [Nontrivial Atom] :
    ¬ ∀ (W P : Type u) [Nonempty W] [Nonempty P] [SemilatticeSup P], HasUnrestrictedFusion P →
      ∀ (R : SetRel W W), R.IsSerial → ∀ (s : Atom → UpperSet P) (f : W → P) (V : Atom → Set W)
        (p q : Atom),
        ((CPLFormula.var p).toInt.biimp (CPLFormula.var q).toInt).ValidInModel R s f V →
          ((IntFormula.intend (.var p)).biimp (.intend (.var q))).ValidInModel R s f V := by
  intro h
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Atom
  have hvalid :
      ((CPLFormula.var p).toInt.biimp (CPLFormula.var q).toInt).ValidInModel
        (trivRel : SetRel PUnit.{u + 1} PUnit.{u + 1}) (threeSol p q)
        (fun _ ↦ ThreeProblem.a) (univVal Atom PUnit.{u + 1}) := by
    intro w
    simp [IntFormula.satisfies_biimp, univVal]
  have hbi := h PUnit.{u + 1} ThreeProblem.{u} ThreeProblem.hasUnrestrictedFusion
    trivRel trivRel_isSerial (threeSol p q) (fun _ ↦ ThreeProblem.a)
    (univVal Atom PUnit.{u + 1}) p q hvalid PUnit.unit
  simp only [IntFormula.satisfies_biimp, IntFormula.satisfies_intend, CPLFormula.truthSet_var,
    CPLFormula.sol_var] at hbi
  exact a_notMem_threeSol_right hpq
    (hbi.1 ⟨fun _ _ ↦ trivial, a_mem_threeSol_left p q⟩).2

/-- Principle 2 (`AE`) fails even when restricted to atomic propositions (`Theorem 1`). -/
theorem not_atomicClosureNecessaryEntailment {Atom : Type u} [Nontrivial Atom] :
    ¬ ∀ p q : Atom,
      ((((CPLFormula.var p).toInt.imp (CPLFormula.var q).toInt).nec).imp
        ((IntFormula.intend (.var p)).imp (.intend (.var q)))).Valid := by
  intro h
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Atom
  have hinst := h p q PUnit.{u + 1} ThreeProblem.{u} ThreeProblem.hasUnrestrictedFusion
    trivRel trivRel_isSerial (threeSol p q) (fun _ ↦ ThreeProblem.a)
    (univVal Atom PUnit.{u + 1}) PUnit.unit
  simp only [IntFormula.satisfies_imp, IntFormula.satisfies_nec, IntFormula.satisfies_toInt,
    CPLFormula.satisfies_var, IntFormula.satisfies_intend, CPLFormula.truthSet_var,
    CPLFormula.sol_var] at hinst
  exact a_notMem_threeSol_right hpq
    (hinst (fun _ _ ↦ trivial) ⟨fun _ _ ↦ trivial, a_mem_threeSol_left p q⟩).2

/-- Principle 4 (`AEq`) fails even when restricted to atomic propositions (`Theorem 1`). -/
theorem not_atomicClosureNecessaryEquiv {Atom : Type u} [Nontrivial Atom] :
    ¬ ∀ p q : Atom,
      ((((CPLFormula.var p).toInt.biimp (CPLFormula.var q).toInt).nec).imp
        ((IntFormula.intend (.var p)).biimp (.intend (.var q)))).Valid := by
  intro h
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Atom
  have hinst := h p q PUnit.{u + 1} ThreeProblem.{u} ThreeProblem.hasUnrestrictedFusion
    trivRel trivRel_isSerial (threeSol p q) (fun _ ↦ ThreeProblem.a)
    (univVal Atom PUnit.{u + 1}) PUnit.unit
  simp only [IntFormula.satisfies_imp, IntFormula.satisfies_nec, IntFormula.satisfies_biimp,
    IntFormula.satisfies_toInt, CPLFormula.satisfies_var, IntFormula.satisfies_intend,
    CPLFormula.truthSet_var, CPLFormula.sol_var] at hinst
  exact a_notMem_threeSol_right hpq
    ((hinst (fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩)).1
      ⟨fun _ _ ↦ trivial, a_mem_threeSol_left p q⟩).2

/-- Principle 2 (`ClosureNecessaryEntailment`) is invalid (`Theorem 1`). -/
theorem not_closureNecessaryEntailment {Atom : Type u} [Nontrivial Atom] :
    ¬ ClosureNecessaryEntailment Atom := by
  intro h
  exact not_atomicClosureNecessaryEntailment fun p q ↦ h (.var p) (.var q)

/-- Principle 4 (`ClosureNecessaryEquiv`) is invalid (`Theorem 1`). -/
theorem not_closureNecessaryEquiv {Atom : Type u} [Nontrivial Atom] :
    ¬ ClosureNecessaryEquiv Atom := by
  intro h
  exact not_atomicClosureNecessaryEquiv fun p q ↦ h (.var p) (.var q)

/-- Principle 3 (`ClosureLogicalEquiv`) is invalid, witnessed by `p ∨ ¬p` and `q ∨ ¬q`
(`Theorem 1`). -/
theorem not_closureLogicalEquiv {Atom : Type u} [Nontrivial Atom] :
    ¬ ClosureLogicalEquiv Atom := by
  intro h
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Atom
  have hbi : ((CPLFormula.atomTaut p).toInt.biimp (CPLFormula.atomTaut q).toInt).Valid := by
    intro W P _ _ _ _ R _ s f V w
    simp [IntFormula.satisfies_biimp]
  have hinst := h (CPLFormula.atomTaut p) (CPLFormula.atomTaut q) hbi
    PUnit.{u + 1} ThreeProblem.{u} ThreeProblem.hasUnrestrictedFusion
    trivRel trivRel_isSerial (threeSol p q) (fun _ ↦ ThreeProblem.a)
    (univVal Atom PUnit.{u + 1}) PUnit.unit
  simp only [IntFormula.satisfies_biimp, IntFormula.satisfies_intend,
    CPLFormula.truthSet_atomTaut, CPLFormula.sol_atomTaut] at hinst
  exact a_notMem_threeSol_right hpq
    (hinst.1 ⟨fun _ _ ↦ trivial, a_mem_threeSol_left p q⟩).2

/-- Principle 1 (`ClosureLogicalEntailment`) is invalid, witnessed by `p ∨ ¬p` and `q ∨ ¬q`
(`Theorem 1`). -/
theorem not_closureLogicalEntailment {Atom : Type u} [Nontrivial Atom] :
    ¬ ClosureLogicalEntailment Atom := by
  intro h
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Atom
  have himp : ((CPLFormula.atomTaut p).toInt.imp (CPLFormula.atomTaut q).toInt).Valid := by
    intro W P _ _ _ _ R _ s f V w
    simp [IntFormula.satisfies_imp]
  have hinst := h (CPLFormula.atomTaut p) (CPLFormula.atomTaut q) himp
    PUnit.{u + 1} ThreeProblem.{u} ThreeProblem.hasUnrestrictedFusion
    trivRel trivRel_isSerial (threeSol p q) (fun _ ↦ ThreeProblem.a)
    (univVal Atom PUnit.{u + 1}) PUnit.unit
  simp only [IntFormula.satisfies_imp, IntFormula.satisfies_intend,
    CPLFormula.truthSet_atomTaut, CPLFormula.sol_atomTaut] at hinst
  exact a_notMem_threeSol_right hpq
    (hinst ⟨fun _ _ ↦ trivial, a_mem_threeSol_left p q⟩).2

/-! ### Theorem 1 Refutations over `CompleteLattice` (`P = Set Atom`) -/

section CountermodelCompleteLattice

private def setAtomSol (Atom : Type u) : Atom → UpperSet (Set Atom) :=
  mkSolAtom (fun r ↦ {X : Set Atom | r ∈ X}) (fun _ _ _ hXY hrX ↦ hXY hrX)

private theorem singleton_mem_setAtomSol_self {Atom : Type u} (p : Atom) :
    ({p} : Set Atom) ∈ setAtomSol Atom p :=
  Set.mem_singleton p

private theorem singleton_notMem_setAtomSol_of_ne {Atom : Type u} {p q : Atom} (hpq : p ≠ q) :
    ({p} : Set Atom) ∉ setAtomSol Atom q :=
  Set.notMem_singleton_iff.mpr hpq.symm

end CountermodelCompleteLattice

/-- Principle 2 (`AE`) fails over complete-lattice problem models (`P = Set Atom`). -/
theorem not_closureNecessaryEntailmentCompleteLattice {Atom : Type u} [Nontrivial Atom] :
    ¬ ClosureNecessaryEntailmentCompleteLattice Atom := by
  intro h
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Atom
  have hinst := h (.var p) (.var q) PUnit.{u + 1} (Set Atom)
    trivRel trivRel_isSerial (setAtomSol Atom) (fun _ ↦ ({p} : Set Atom))
    (univVal Atom PUnit.{u + 1}) PUnit.unit
  simp only [IntFormula.satisfies_imp, IntFormula.satisfies_nec, IntFormula.satisfies_toInt,
    CPLFormula.satisfies_var, IntFormula.satisfies_intend, CPLFormula.truthSet_var,
    CPLFormula.sol_var] at hinst
  exact singleton_notMem_setAtomSol_of_ne hpq
    (hinst (fun _ _ ↦ trivial) ⟨fun _ _ ↦ trivial, singleton_mem_setAtomSol_self p⟩).2

/-- Principle 4 (`AEq`) fails over complete-lattice problem models (`P = Set Atom`). -/
theorem not_closureNecessaryEquivCompleteLattice {Atom : Type u} [Nontrivial Atom] :
    ¬ ClosureNecessaryEquivCompleteLattice Atom := by
  intro h
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Atom
  have hinst := h (.var p) (.var q) PUnit.{u + 1} (Set Atom)
    trivRel trivRel_isSerial (setAtomSol Atom) (fun _ ↦ ({p} : Set Atom))
    (univVal Atom PUnit.{u + 1}) PUnit.unit
  simp only [IntFormula.satisfies_imp, IntFormula.satisfies_nec, IntFormula.satisfies_biimp,
    IntFormula.satisfies_toInt, CPLFormula.satisfies_var, IntFormula.satisfies_intend,
    CPLFormula.truthSet_var, CPLFormula.sol_var] at hinst
  exact singleton_notMem_setAtomSol_of_ne hpq
    ((hinst (fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩)).1
      ⟨fun _ _ ↦ trivial, singleton_mem_setAtomSol_self p⟩).2

/-- Principle 3 (`CLEq`) fails over complete-lattice problem models (`P = Set Atom`). -/
theorem not_closureLogicalEquivCompleteLattice {Atom : Type u} [Nontrivial Atom] :
    ¬ ClosureLogicalEquivCompleteLattice Atom := by
  intro h
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Atom
  have hbi :
      ((CPLFormula.atomTaut p).toInt.biimp
        (CPLFormula.atomTaut q).toInt).ValidCompleteLattice := by
    intro W P _ _ R _ s f V w
    simp [IntFormula.satisfies_biimp]
  have hinst := h (CPLFormula.atomTaut p) (CPLFormula.atomTaut q) hbi PUnit.{u + 1} (Set Atom)
    trivRel trivRel_isSerial (setAtomSol Atom) (fun _ ↦ ({p} : Set Atom))
    (univVal Atom PUnit.{u + 1}) PUnit.unit
  simp only [IntFormula.satisfies_biimp, IntFormula.satisfies_intend,
    CPLFormula.truthSet_atomTaut, CPLFormula.sol_atomTaut] at hinst
  exact singleton_notMem_setAtomSol_of_ne hpq
    (hinst.1 ⟨fun _ _ ↦ trivial, singleton_mem_setAtomSol_self p⟩).2

/-- Principle 1 (`CLE`) fails over complete-lattice problem models (`P = Set Atom`). -/
theorem not_closureLogicalEntailmentCompleteLattice {Atom : Type u} [Nontrivial Atom] :
    ¬ ClosureLogicalEntailmentCompleteLattice Atom := by
  intro h
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Atom
  have himp :
      ((CPLFormula.atomTaut p).toInt.imp
        (CPLFormula.atomTaut q).toInt).ValidCompleteLattice := by
    intro W P _ _ R _ s f V w
    simp [IntFormula.satisfies_imp]
  have hinst := h (CPLFormula.atomTaut p) (CPLFormula.atomTaut q) himp PUnit.{u + 1} (Set Atom)
    trivRel trivRel_isSerial (setAtomSol Atom) (fun _ ↦ ({p} : Set Atom))
    (univVal Atom PUnit.{u + 1}) PUnit.unit
  simp only [IntFormula.satisfies_imp, IntFormula.satisfies_intend,
    CPLFormula.truthSet_atomTaut, CPLFormula.sol_atomTaut] at hinst
  exact singleton_notMem_setAtomSol_of_ne hpq
    (hinst ⟨fun _ _ ↦ trivial, singleton_mem_setAtomSol_self p⟩).2

/-! ### Case 1 Erratum Boundary Theorems: Logic-Wide Atomic `CLE` and `CLEq` -/

section AtomicBoundary

private theorem eq_of_var_imp_valid {Atom : Type u} {p q : Atom}
    (h : ((CPLFormula.var p).toInt.imp (CPLFormula.var q).toInt).Valid) : p = q := by
  classical
  have hinst := h PUnit.{u + 1} ThreeProblem.{u} ThreeProblem.hasUnrestrictedFusion
    trivRel trivRel_isSerial (fun _ ↦ ⊤) (fun _ ↦ ThreeProblem.a)
    (fun r ↦ if r = p then Set.univ else ∅) PUnit.unit
  simp only [IntFormula.satisfies_imp, IntFormula.satisfies_toInt,
    CPLFormula.satisfies_var] at hinst
  have hq := hinst (by simp)
  split_ifs at hq with hqp
  · exact hqp.symm
  · exact absurd hq (Set.notMem_empty _)

end AtomicBoundary

/-- Under logic-wide validity $\models$ over arbitrary valuations, Principle 1 (`CLE`) restricted
strictly to atomic propositions holds vacuously because $\models p \to q$ forces $p = q$. -/
theorem atomicClosureLogicalEntailment_holds {Atom : Type u} :
    ∀ p q : Atom,
      ((CPLFormula.var p).toInt.imp (CPLFormula.var q).toInt).Valid →
        ((IntFormula.intend (.var p)).imp (.intend (.var q))).Valid := by
  intro p q h
  obtain rfl := eq_of_var_imp_valid h
  intro W P _ _ _ _ R _ s f V w
  simp [IntFormula.satisfies_imp]

/-- Under logic-wide validity $\models$ over arbitrary valuations, Principle 3 (`CLEq`) restricted
strictly to atomic propositions holds vacuously because $\models p \leftrightarrow q$ forces $p =
  q$. -/
theorem atomicClosureLogicalEquiv_holds {Atom : Type u} :
    ∀ p q : Atom,
      ((CPLFormula.var p).toInt.biimp (CPLFormula.var q).toInt).Valid →
        ((IntFormula.intend (.var p)).biimp (.intend (.var q))).Valid := by
  intro p q h
  have himp : ((CPLFormula.var p).toInt.imp (CPLFormula.var q).toInt).Valid := by
    intro W P _ _ _ hfus R hser s f V w
    have hw := h W P hfus R hser s f V w
    simp only [IntFormula.satisfies_biimp] at hw
    simp only [IntFormula.satisfies_imp]
    exact hw.1
  obtain rfl := eq_of_var_imp_valid himp
  intro W P _ _ _ _ R _ s f V w
  simp [IntFormula.satisfies_biimp]

end Papers.arxiv_2511_22371
