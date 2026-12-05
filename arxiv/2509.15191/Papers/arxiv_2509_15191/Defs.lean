module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juvenal Murwanashyaka, "A non-sequential
   arithmetical theory with pairing", arXiv:2509.15191 (v1), https://arxiv.org/abs/2509.15191v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.CumulativeHierarchy.Reflection
public import Mathlib.ModelTheory.Bundled

/-!
# Foundational Theories, Direct Interpretability, and Pairing in Weak Arithmetic

This module formalizes the foundational languages, first-order theories, direct interpretability
definitions, standard models, and elementary arithmetic and acyclicity lemmas for Juvenal
Murwanashyaka, *"A non-sequential arithmetical theory with pairing"* (`arXiv:2509.15191v1`).

## Main definitions and results

* **Set theories $\mathsf{AS}$ and $\mathsf{VS}$** (`cantor_robinson.tex`, lines 143–179):
  `as1Sentence`, `as2Sentence`, `adjunctiveSetTheory`, `vsSentence`, `vaughtSetTheory`, containment
  `models_vaughtSetTheory_of_models_adjunctiveSetTheory`, and the hereditarily finite non-vacuity
  model `ZFSet.stageSubstructure Ordinal.omega0`.
* **Direct interpretability, Vaught theories, and sequentiality** (`cantor_robinson.tex`,
  lines 129–134, 183–204): `setTheoryStructureOfRel`, `ModelsSetTheoryWithRel`,
  `DirectlyInterprets`, `IsVaughtTheory`, `IsSequentialDirect`,
  `IsSequentialDirect.isVaughtTheory`, and `isSequentialDirect_adjunctiveSetTheory`.
* **Purely functional Robinson's $\mathsf{Q}$ and pairing axiom $\Theta$** (`cantor_robinson.tex`,
  lines 259–328, 408–413): `RobinsonFunc`, `robinsonLang`, `q1Sentence`–`q7Sentence`, `qTheory`,
  `thetaSentence`, `qThetaTheory`, standard model `StdNat`, standard embedding `natEmbed`, standard
  part `stdPart`, predecessor `qPred`, and non-standard closure properties of addition and
  multiplication in arbitrary models of $\mathsf{Q}$.
* **Tree language and tree theory $\mathsf{T}$** (`cantor_robinson.tex`, lines 541–565):
  `TreeFunc`, `TreeRel`, `treeLang`, `t1Sentence`–`t4Sentence`, `treeTheory`, and the finite binary
  tree term model `FinBinTree`.
* **Binary magma language and acyclicity schema** (`cantor_robinson.tex`, lines 625–636, 661–664):
  `BinMagmaFunc`, `binMagmaLang`, `IsNonVarFullTerm`, `IsAcyclicBinOp`, and variable-restriction
  acyclicity `IsAcyclicBinOp.realize_ne_of_mem_varFinset`.

All proofs in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_15191

open FirstOrder FirstOrder.Language
open scoped FirstOrder ZFSet

universe u v

private theorem map_vec0 {α β : Type*} (f : α → β) :
    (fun i : Fin 0 ↦ f (![] i)) = ![] := by
  funext i; exact i.elim0

private theorem map_vec1 {α β : Type*} (f : α → β) (a : α) :
    (fun i : Fin 1 ↦ f (![a] i)) = ![f a] := by
  funext i; exact Fin.cases rfl (fun j ↦ j.elim0) i

private theorem map_vec2 {α β : Type*} (f : α → β) (a b : α) :
    (fun i : Fin 2 ↦ f (![a, b] i)) = ![f a, f b] := by
  funext i; exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ k.elim0) j) i

private theorem fin_append_vec2_zero {α : Type*} {m : ℕ} (a b : α) (p : Fin m → α) :
    Fin.append ![a, b] p ⟨0, by omega⟩ = a :=
  Fin.append_left ![a, b] p (0 : Fin 2)

private theorem fin_append_vec2_one {α : Type*} {m : ℕ} (a b : α) (p : Fin m → α) :
    Fin.append ![a, b] p ⟨1, by omega⟩ = b :=
  Fin.append_left ![a, b] p (1 : Fin 2)

private theorem finite_sum_of_finite {α β : Type*} [Finite α] [Finite β] : Finite (α ⊕ β) := by
  cases nonempty_fintype α; cases nonempty_fintype β; infer_instance

/-! ### Adjunctive set theory $\mathsf{AS}$ and Vaught set theory $\mathsf{VS}$ -/

/-- Atomic set-membership bounded formula $t_1 \in t_2$ in `Language.setTheory`. -/
def setMemFormula {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.setTheory.Term (α ⊕ Fin n)) :
    Language.setTheory.BoundedFormula α n :=
  Language.setTheory.memSymb.boundedFormula ![t₁, t₂]

/-- Unapplied definitional equality for `setMemFormula`. -/
theorem setMemFormula_def {α : Type*} {n : ℕ} :
    (setMemFormula : Language.setTheory.Term (α ⊕ Fin n) →
      Language.setTheory.Term (α ⊕ Fin n) → Language.setTheory.BoundedFormula α n) =
      fun t₁ t₂ ↦ Language.setTheory.memSymb.boundedFormula ![t₁, t₂] := by rfl

/-- Realization of `setMemFormula` evaluates `Language.setTheory.memSymb` on realized terms. -/
@[simp]
theorem realize_setMemFormula {M : Type*} [Language.setTheory.Structure M] {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.setTheory.Term (α ⊕ Fin n)) (val : α → M) (xs : Fin n → M) :
    (setMemFormula t₁ t₂).Realize val xs ↔
      Structure.RelMap Language.setTheory.memSymb
        ![t₁.realize (Sum.elim val xs), t₂.realize (Sum.elim val xs)] := by
  rw [setMemFormula, Relations.boundedFormula, BoundedFormula.Realize, map_vec2]

/-- Empty-set axiom $\mathsf{AS}_1$: $\exists x \forall y \, [y \notin x]$. -/
def as1Sentence : Language.setTheory.Sentence :=
  (setMemFormula (&1) (&0)).not.all.ex

/-- Definitional unfolding of `as1Sentence`. -/
theorem as1Sentence_def : as1Sentence = (setMemFormula (&1) (&0)).not.all.ex := by rfl

/-- Semantic characterization of `as1Sentence`. -/
@[simp]
theorem realize_as1Sentence {M : Type*} [Language.setTheory.Structure M] :
    M ⊨ as1Sentence ↔
      ∃ x : M, ∀ y : M, ¬ Structure.RelMap Language.setTheory.memSymb ![y, x] := by
  simp [as1Sentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Adjunction axiom $\mathsf{AS}_2$:
$\forall x \forall y \exists z \forall w \, [w \in z \leftrightarrow (w \in x \vee w = y)]$. -/
def as2Sentence : Language.setTheory.Sentence :=
  ((setMemFormula (&3) (&2)).iff (setMemFormula (&3) (&0) ⊔ (&3 =' &1))).all.ex.all.all

/-- Definitional unfolding of `as2Sentence`. -/
theorem as2Sentence_def :
    as2Sentence =
      ((setMemFormula (&3) (&2)).iff (setMemFormula (&3) (&0) ⊔ (&3 =' &1))).all.ex.all.all := by
  rfl

/-- Semantic characterization of `as2Sentence`. -/
@[simp]
theorem realize_as2Sentence {M : Type*} [Language.setTheory.Structure M] :
    M ⊨ as2Sentence ↔
      ∀ x y : M, ∃ z : M, ∀ w : M,
        Structure.RelMap Language.setTheory.memSymb ![w, z] ↔
          (Structure.RelMap Language.setTheory.memSymb ![w, x] ∨ w = y) := by
  simp [as2Sentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Adjunctive set theory $\mathsf{AS} = \{\mathsf{AS}_1, \mathsf{AS}_2\}$. -/
def adjunctiveSetTheory : Language.setTheory.Theory := {as1Sentence, as2Sentence}

/-- Definitional unfolding of `adjunctiveSetTheory`. -/
theorem adjunctiveSetTheory_def : adjunctiveSetTheory = {as1Sentence, as2Sentence} := by rfl

/-- Characterization of models of `adjunctiveSetTheory`. -/
theorem models_adjunctiveSetTheory_iff {M : Type*} [Language.setTheory.Structure M] :
    M ⊨ adjunctiveSetTheory ↔
      (∃ x : M, ∀ y : M, ¬ Structure.RelMap Language.setTheory.memSymb ![y, x]) ∧
        ∀ x y : M, ∃ z : M, ∀ w : M,
          Structure.RelMap Language.setTheory.memSymb ![w, z] ↔
            (Structure.RelMap Language.setTheory.memSymb ![w, x] ∨ w = y) := by
  simp [adjunctiveSetTheory, Theory.model_iff]

private def vsDisjEqAux (m : ℕ) :
    ∀ k : ℕ, k ≤ m → Language.setTheory.BoundedFormula Empty (m + 2)
  | 0, _ => ⊥
  | k + 1, hk =>
    vsDisjEqAux m k (Nat.le_of_succ_le hk) ⊔
      (&(Fin.last (m + 1)) =' &(Fin.castSucc (Fin.castSucc ⟨k, hk⟩)))

private theorem realize_vsDisjEqAux {M : Type*} [Language.setTheory.Structure M] (m : ℕ)
    (val : Empty → M) (xs : Fin m → M) (y z : M) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (vsDisjEqAux m k hk).Realize val (Fin.snoc (Fin.snoc xs y) z) ↔
        ∃ i : Fin k, z = xs ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
  | 0, _ => by simp [vsDisjEqAux]
  | k + 1, hk => by
    rw [vsDisjEqAux, BoundedFormula.realize_sup, realize_vsDisjEqAux m val xs y z k]
    simp only [BoundedFormula.realize_bdEqual, Term.realize_var, Function.comp_apply,
      Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
    refine ⟨?_, ?_⟩
    · rintro (⟨i, hi⟩ | hlast)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last k, hlast⟩
    · rintro ⟨i, hi⟩
      revert hi
      exact Fin.lastCases (fun hi ↦ Or.inr hi) (fun j hi ↦ Or.inl ⟨j, hi⟩) i

/-- The $n$-th axiom $\mathsf{VS}_n$ of Vaught set theory $\mathsf{VS}$. -/
def vsSentence : ℕ → Language.setTheory.Sentence
  | 0 => as1Sentence
  | n + 1 =>
    ((setMemFormula (&(Fin.last (n + 2)))
        (&(Fin.castSucc (Fin.last (n + 1))))).iff
      (vsDisjEqAux (n + 1) (n + 1) le_rfl)).all.ex.alls

/-- Semantic characterization of `vsSentence 0`. -/
@[simp]
theorem realize_vsSentence_zero {M : Type*} [Language.setTheory.Structure M] :
    M ⊨ vsSentence 0 ↔
      ∃ x : M, ∀ y : M, ¬ Structure.RelMap Language.setTheory.memSymb ![y, x] := by
  simp [vsSentence]

/-- Semantic characterization of `vsSentence (n + 1)`. -/
@[simp]
theorem realize_vsSentence_succ {M : Type*} [Language.setTheory.Structure M] (n : ℕ) :
    M ⊨ vsSentence (n + 1) ↔
      ∀ xs : Fin (n + 1) → M, ∃ y : M, ∀ z : M,
        Structure.RelMap Language.setTheory.memSymb ![z, y] ↔ ∃ i : Fin (n + 1), z = xs i := by
  rw [vsSentence, Sentence.Realize, BoundedFormula.realize_alls]
  refine forall_congr' fun xs ↦ ?_
  rw [BoundedFormula.realize_ex]
  refine exists_congr fun y ↦ ?_
  rw [BoundedFormula.realize_all]
  refine forall_congr' fun z ↦ ?_
  rw [BoundedFormula.realize_iff, realize_vsDisjEqAux]
  simp [Fin.snoc_last, Fin.snoc_castSucc]

/-- Vaught's weak set theory $\mathsf{VS} = \{\mathsf{VS}_n \mid n \in \mathbb{N}\}$. -/
def vaughtSetTheory : Language.setTheory.Theory := Set.range vsSentence

/-- Definitional unfolding of `vaughtSetTheory`. -/
theorem vaughtSetTheory_def : vaughtSetTheory = Set.range vsSentence := by rfl

/-- Characterization of models of `vaughtSetTheory`. -/
theorem models_vaughtSetTheory_iff {M : Type*} [Language.setTheory.Structure M] :
    M ⊨ vaughtSetTheory ↔
      (∃ x : M, ∀ y : M, ¬ Structure.RelMap Language.setTheory.memSymb ![y, x]) ∧
        ∀ (n : ℕ) (xs : Fin (n + 1) → M), ∃ y : M, ∀ z : M,
          Structure.RelMap Language.setTheory.memSymb ![z, y] ↔ ∃ i : Fin (n + 1), z = xs i := by
  rw [vaughtSetTheory, Theory.model_iff]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun h ↦ ⟨by simpa using h 0, fun n ↦ by simpa using h (n + 1)⟩, ?_⟩
  rintro ⟨h0, hsucc⟩ (_ | n)
  · simpa using h0
  · simpa using hsucc n

/-- Every model of adjunctive set theory $\mathsf{AS}$ models Vaught set theory $\mathsf{VS}$. -/
theorem models_vaughtSetTheory_of_models_adjunctiveSetTheory {M : Type*}
    [Language.setTheory.Structure M] (h : M ⊨ adjunctiveSetTheory) :
    M ⊨ vaughtSetTheory := by
  rcases models_adjunctiveSetTheory_iff.mp h with ⟨⟨emp, hemp⟩, hadj⟩
  rw [models_vaughtSetTheory_iff]
  refine ⟨⟨emp, hemp⟩, fun n ↦ ?_⟩
  induction n with
  | zero =>
    intro xs; obtain ⟨y, hy⟩ := hadj emp (xs 0)
    exact ⟨y, fun z ↦ by rw [hy]; simp [hemp z, Fin.exists_fin_one]⟩
  | succ n ih =>
    intro xs
    obtain ⟨y₀, hy₀⟩ := ih (Fin.init xs)
    obtain ⟨y, hy⟩ := hadj y₀ (xs (Fin.last (n + 1)))
    refine ⟨y, fun z ↦ ?_⟩
    rw [hy, hy₀]
    refine ⟨?_, ?_⟩
    · rintro (⟨i, rfl⟩ | rfl)
      · exact ⟨i.castSucc, rfl⟩
      · exact ⟨Fin.last (n + 1), rfl⟩
    · rintro ⟨i, rfl⟩
      exact Fin.lastCases (Or.inr rfl) (fun j ↦ Or.inl ⟨j, rfl⟩) i

/-- The hereditarily finite sets $V_\omega$ (`ZFSet.stageSubstructure Ordinal.omega0`) form a
model of `adjunctiveSetTheory`. -/
theorem stageSubstructure_omega0_models_adjunctiveSetTheory :
    (ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{u})) ⊨ adjunctiveSetTheory := by
  rw [models_adjunctiveSetTheory_iff]
  have hemp_mem : (∅ : ZFSet.{u}) ∈ ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{u}) := by
    rw [ZFSet.mem_stageSubstructure_iff, ZFSet.mem_vonNeumann, ZFSet.rank_empty]
    exact Ordinal.omega0_pos
  refine ⟨⟨⟨∅, hemp_mem⟩, fun y ↦ by rw [ZFSet.relMap_substructure_memSymb]; simp⟩, fun x y ↦ ?_⟩
  have hx_mem : x.1 ∈ ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{u}) := x.2
  rw [ZFSet.mem_stageSubstructure_iff, ZFSet.mem_vonNeumann] at hx_mem
  have hy_mem : y.1 ∈ ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{u}) := y.2
  rw [ZFSet.mem_stageSubstructure_iff, ZFSet.mem_vonNeumann] at hy_mem
  have hins : insert y.1 x.1 ∈ ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{u}) := by
    rw [ZFSet.mem_stageSubstructure_iff, ZFSet.mem_vonNeumann]
    have hsub : insert y.1 x.1 ⊆ V_ (max x.1.rank (Order.succ y.1.rank)) := by
      intro w hw; rw [ZFSet.mem_insert_iff] at hw; rw [ZFSet.mem_vonNeumann]
      rcases hw with rfl | hw
      · exact lt_of_lt_of_le (Order.lt_succ y.1.rank) (le_max_right _ _)
      · exact lt_of_lt_of_le (ZFSet.rank_lt_of_mem hw) (le_max_left _ _)
    have hmax : max x.1.rank (Order.succ y.1.rank) < Ordinal.omega0 :=
      max_lt hx_mem (Ordinal.isSuccLimit_omega0.succ_lt hy_mem)
    exact lt_of_le_of_lt (ZFSet.subset_vonNeumann.mp hsub) hmax
  refine ⟨⟨insert y.1 x.1, hins⟩, fun w ↦ ?_⟩
  simp only [ZFSet.relMap_substructure_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ZFSet.mem_insert_iff, Subtype.ext_iff]
  tauto

/-- The hereditarily finite sets $V_\omega$ form a model of `vaughtSetTheory`. -/
theorem stageSubstructure_omega0_models_vaughtSetTheory :
    (ZFSet.stageSubstructure (Ordinal.omega0 : Ordinal.{u})) ⊨ vaughtSetTheory :=
  models_vaughtSetTheory_of_models_adjunctiveSetTheory
    stageSubstructure_omega0_models_adjunctiveSetTheory

/-! ### Direct interpretability, Vaught theories, and sequential theories -/

/-- Equip a carrier `M` with a `Language.setTheory` structure interpreting membership by `R`. -/
@[instance_reducible]
def setTheoryStructureOfRel {M : Type*} (R : M → M → Prop) :
    Language.setTheory.Structure M where
  funMap {_} f := isEmptyElim f
  RelMap {n} r xs := match n, r with | 2, .mem => R (xs 0) (xs 1)

/-- Membership evaluation on `setTheoryStructureOfRel R`. -/
@[simp]
theorem setTheoryStructureOfRel_relMap_memSymb {M : Type*} (R : M → M → Prop) (xs : Fin 2 → M) :
    @Structure.RelMap Language.setTheory M (setTheoryStructureOfRel R) 2
      Language.setTheory.memSymb xs ↔ R (xs 0) (xs 1) := by rfl

/-- Predicate asserting that `(M, R)` satisfies the set theory `S` when `∈` is interpreted by
`R`. -/
def ModelsSetTheoryWithRel (M : Type*) (R : M → M → Prop)
    (S : Language.setTheory.Theory) : Prop :=
  @Theory.Model Language.setTheory M (setTheoryStructureOfRel R) S

/-- Definitional unfolding of `ModelsSetTheoryWithRel`. -/
theorem modelsSetTheoryWithRel_def (M : Type*) (R : M → M → Prop)
    (S : Language.setTheory.Theory) :
    ModelsSetTheoryWithRel M R S =
      @Theory.Model Language.setTheory M (setTheoryStructureOfRel R) S := by rfl

/-- Explicit characterization of `(M, R) ⊨ adjunctiveSetTheory`. -/
@[simp]
theorem modelsSetTheoryWithRel_adjunctiveSetTheory_iff {M : Type*} {R : M → M → Prop} :
    ModelsSetTheoryWithRel M R adjunctiveSetTheory ↔
      (∃ x : M, ∀ y : M, ¬ R y x) ∧
        ∀ x y : M, ∃ z : M, ∀ w : M, R w z ↔ (R w x ∨ w = y) := by
  let _ : Language.setTheory.Structure M := setTheoryStructureOfRel R
  simpa [ModelsSetTheoryWithRel] using (models_adjunctiveSetTheory_iff (M := M))

/-- Explicit characterization of `(M, R) ⊨ vaughtSetTheory`. -/
@[simp]
theorem modelsSetTheoryWithRel_vaughtSetTheory_iff {M : Type*} {R : M → M → Prop} :
    ModelsSetTheoryWithRel M R vaughtSetTheory ↔
      (∃ x : M, ∀ y : M, ¬ R y x) ∧
        ∀ (n : ℕ) (xs : Fin (n + 1) → M), ∃ y : M, ∀ z : M,
          R z y ↔ ∃ i : Fin (n + 1), z = xs i := by
  let _ : Language.setTheory.Structure M := setTheoryStructureOfRel R
  simpa [ModelsSetTheoryWithRel] using (models_vaughtSetTheory_iff (M := M))

/-- Monotonicity from `adjunctiveSetTheory` to `vaughtSetTheory` for `ModelsSetTheoryWithRel`. -/
theorem ModelsSetTheoryWithRel.vaughtSetTheory_of_adjunctiveSetTheory {M : Type*}
    {R : M → M → Prop} (h : ModelsSetTheoryWithRel M R adjunctiveSetTheory) :
    ModelsSetTheoryWithRel M R vaughtSetTheory := by
  let _ : Language.setTheory.Structure M := setTheoryStructureOfRel R
  exact models_vaughtSetTheory_of_models_adjunctiveSetTheory h

/-- Direct interpretability of a set theory `S` in a first-order `L`-theory `T`:
there exist parameter arity `k + 1`, parameter formula $\alpha(u_0, \ldots, u_k)$, and membership
formula $\varphi(x, y, u_0, \ldots, u_k)$ such that in every nonempty model $\mathcal{M} \models T$,
$\alpha$ is satisfiable and every tuple $\vec{p}$ satisfying $\alpha$ makes $(M, R_{\vec{p}})$ a
model of `S`. -/
def DirectlyInterprets {L : Language.{u, v}} (T : L.Theory)
    (S : Language.setTheory.Theory) : Prop :=
  ∃ (k : ℕ) (α : L.BoundedFormula Empty (k + 1))
    (φ : L.BoundedFormula Empty (2 + (k + 1))),
    ∀ M : Theory.ModelType.{u, v, max u v} T,
      (∃ p : Fin (k + 1) → M, α.Realize Empty.elim p) ∧
      ∀ p : Fin (k + 1) → M, α.Realize Empty.elim p →
        ModelsSetTheoryWithRel M
          (fun x y ↦ φ.Realize Empty.elim (Fin.append ![x, y] p)) S

/-- Unapplied definitional equality for `DirectlyInterprets`. -/
theorem directlyInterprets_def {L : Language.{u, v}} :
    (DirectlyInterprets (L := L)) =
      fun (T : L.Theory) (S : Language.setTheory.Theory) ↦
        ∃ (k : ℕ) (α : L.BoundedFormula Empty (k + 1))
          (φ : L.BoundedFormula Empty (2 + (k + 1))),
          ∀ M : Theory.ModelType.{u, v, max u v} T,
            (∃ p : Fin (k + 1) → M, α.Realize Empty.elim p) ∧
            ∀ p : Fin (k + 1) → M, α.Realize Empty.elim p →
              ModelsSetTheoryWithRel M
                (fun x y ↦ φ.Realize Empty.elim (Fin.append ![x, y] p)) S := by rfl

/-- Logical equivalence unfolding `DirectlyInterprets T S`. -/
theorem directlyInterprets_iff {L : Language.{u, v}} {T : L.Theory}
    {S : Language.setTheory.Theory} :
    DirectlyInterprets T S ↔
      ∃ (k : ℕ) (α : L.BoundedFormula Empty (k + 1))
        (φ : L.BoundedFormula Empty (2 + (k + 1))),
        ∀ M : Theory.ModelType.{u, v, max u v} T,
          (∃ p : Fin (k + 1) → M, α.Realize Empty.elim p) ∧
          ∀ p : Fin (k + 1) → M, α.Realize Empty.elim p →
            ModelsSetTheoryWithRel M
              (fun x y ↦ φ.Realize Empty.elim (Fin.append ![x, y] p)) S := by rfl

/-- Instantiates `DirectlyInterprets T S` on any nonempty `L`-structure `M : Type (max u v)`
modeling `T`. -/
theorem DirectlyInterprets.exists_params_of_model {L : Language.{u, v}} {T : L.Theory}
    {S : Language.setTheory.Theory} (h : DirectlyInterprets T S)
    (M : Type (max u v)) [Nonempty M] [L.Structure M] [M ⊨ T] :
    ∃ (k : ℕ) (α : L.BoundedFormula Empty (k + 1))
      (φ : L.BoundedFormula Empty (2 + (k + 1))),
      (∃ p : Fin (k + 1) → M, α.Realize Empty.elim p) ∧
      ∀ p : Fin (k + 1) → M, α.Realize Empty.elim p →
        ModelsSetTheoryWithRel M
          (fun x y ↦ φ.Realize Empty.elim (Fin.append ![x, y] p)) S := by
  rcases h with ⟨k, α, φ, hM⟩
  exact ⟨k, α, φ, hM (Theory.ModelType.of T M)⟩

/-- Extracts a concrete parameter tuple `p` in any nonempty model `M : Type (max u v)` of `T` from
`DirectlyInterprets T S`. -/
theorem DirectlyInterprets.exists_rel_of_model {L : Language.{u, v}} {T : L.Theory}
    {S : Language.setTheory.Theory} (h : DirectlyInterprets T S)
    (M : Type (max u v)) [Nonempty M] [L.Structure M] [M ⊨ T] :
    ∃ (k : ℕ) (φ : L.BoundedFormula Empty (2 + (k + 1))) (p : Fin (k + 1) → M),
      ModelsSetTheoryWithRel M
        (fun x y ↦ φ.Realize Empty.elim (Fin.append ![x, y] p)) S := by
  obtain ⟨k, α, φ, ⟨p, hp⟩, hmod⟩ := h.exists_params_of_model M
  exact ⟨k, φ, p, hmod p hp⟩

/-- Direct interpretability is preserved under passing to a stronger theory `T₁ ⊆ T₂`. -/
theorem DirectlyInterprets.of_subset {L : Language.{u, v}} {T₁ T₂ : L.Theory}
    {S : Language.setTheory.Theory} (h : DirectlyInterprets T₁ S) (hsub : T₁ ⊆ T₂) :
    DirectlyInterprets T₂ S := by
  rcases h with ⟨k, α, φ, hM⟩
  exact ⟨k, α, φ, fun M ↦ hM (M.subtheoryModel hsub)⟩

/-- A first-order theory `T` is a Vaught theory if it directly interprets Vaught set theory
$\mathsf{VS}$. -/
def IsVaughtTheory {L : Language.{u, v}} (T : L.Theory) : Prop :=
  DirectlyInterprets T vaughtSetTheory

/-- Unapplied definitional equality for `IsVaughtTheory`. -/
theorem isVaughtTheory_def {L : Language.{u, v}} :
    (IsVaughtTheory (L := L)) = fun T ↦ DirectlyInterprets T vaughtSetTheory := by rfl

/-- Logical equivalence unfolding `IsVaughtTheory T`. -/
@[simp]
theorem isVaughtTheory_iff {L : Language.{u, v}} {T : L.Theory} :
    IsVaughtTheory T ↔ DirectlyInterprets T vaughtSetTheory := by rfl

/-- A first-order theory `T` is sequential (via direct interpretability) if it directly interprets
adjunctive set theory $\mathsf{AS}$. -/
def IsSequentialDirect {L : Language.{u, v}} (T : L.Theory) : Prop :=
  DirectlyInterprets T adjunctiveSetTheory

/-- Unapplied definitional equality for `IsSequentialDirect`. -/
theorem isSequentialDirect_def {L : Language.{u, v}} :
    (IsSequentialDirect (L := L)) = fun T ↦ DirectlyInterprets T adjunctiveSetTheory := by rfl

/-- Logical equivalence unfolding `IsSequentialDirect T`. -/
@[simp]
theorem isSequentialDirect_iff {L : Language.{u, v}} {T : L.Theory} :
    IsSequentialDirect T ↔ DirectlyInterprets T adjunctiveSetTheory := by rfl

/-- Every sequential theory is a Vaught theory because $\mathsf{AS}$ implies $\mathsf{VS}$. -/
theorem IsSequentialDirect.isVaughtTheory {L : Language.{u, v}} {T : L.Theory}
    (h : IsSequentialDirect T) : IsVaughtTheory T := by
  rcases h with ⟨k, α, φ, hM⟩
  refine ⟨k, α, φ, fun M ↦ ?_⟩
  rcases hM M with ⟨hex, hall⟩
  exact ⟨hex, fun p hp ↦ (hall p hp).vaughtSetTheory_of_adjunctiveSetTheory⟩

/-- Adjunctive set theory $\mathsf{AS}$ is sequential via the tautological parameter formula
$u_0 = u_0$ and the membership formula $x \in y$. -/
theorem isSequentialDirect_adjunctiveSetTheory :
    IsSequentialDirect adjunctiveSetTheory := by
  rw [isSequentialDirect_iff, directlyInterprets_iff]
  refine ⟨0, (&0 =' &0), setMemFormula (&0) (&1), fun M ↦ ?_⟩
  obtain ⟨m₀⟩ := (inferInstance : Nonempty M)
  refine ⟨⟨![m₀], by simp⟩, fun p _ ↦ ?_⟩
  rw [modelsSetTheoryWithRel_adjunctiveSetTheory_iff]
  have hM : (M : Type) ⊨ adjunctiveSetTheory := inferInstance
  rw [models_adjunctiveSetTheory_iff] at hM
  have heval (x y : M) :
      (setMemFormula (&0) (&1)).Realize Empty.elim (Fin.append ![x, y] p) ↔
        Structure.RelMap Language.setTheory.memSymb ![x, y] := by
    simp only [realize_setMemFormula, Term.realize_var, Function.comp_apply, Sum.elim_inr]
    rw [show Fin.append ![x, y] p 0 = x from fin_append_vec2_zero x y p,
      show Fin.append ![x, y] p 1 = y from fin_append_vec2_one x y p]
  simpa only [heval] using hM

/-! ### Purely functional language of Robinson's $\mathsf{Q}$ and pairing axiom $\Theta$ -/

/-- Function symbols of the purely functional language of Robinson's arithmetic $\mathsf{Q}$. -/
inductive RobinsonFunc : ℕ → Type
  | zero : RobinsonFunc 0
  | succ : RobinsonFunc 1
  | add : RobinsonFunc 2
  | mul : RobinsonFunc 2
  deriving DecidableEq

instance instFiniteSigmaRobinsonFunc : Finite (Σ l, RobinsonFunc l) := by
  refine Finite.of_surjective
    (fun i : Fin 4 ↦ match i with
      | 0 => ⟨0, .zero⟩ | 1 => ⟨1, .succ⟩ | 2 => ⟨2, .add⟩ | 3 => ⟨2, .mul⟩) ?_
  rintro ⟨_, (_ | _ | _ | _)⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

/-- The purely functional first-order language $\{0, \mathrm{S}, +, \times\}$ of Robinson's
$\mathsf{Q}$. -/
abbrev robinsonLang : Language.{0, 0} := ⟨RobinsonFunc, fun _ ↦ Empty⟩

/-- Definitional unfolding of `robinsonLang`. -/
theorem robinsonLang_def : robinsonLang = ⟨RobinsonFunc, fun _ ↦ Empty⟩ := by rfl

instance instDecidableEqRobinsonLangFunctions (n : ℕ) :
    DecidableEq (robinsonLang.Functions n) := inferInstanceAs (DecidableEq (RobinsonFunc n))

instance instFiniteSigmaRobinsonLangFunctions : Finite (Σ l, robinsonLang.Functions l) :=
  instFiniteSigmaRobinsonFunc

instance instFiniteRobinsonLangSymbols : Finite robinsonLang.Symbols :=
  have : Finite (Σ l, robinsonLang.Relations l) := by
    have : IsEmpty (Σ l, robinsonLang.Relations l) := ⟨fun ⟨_, r⟩ ↦ isEmptyElim r⟩
    infer_instance
  finite_sum_of_finite

/-- Interpretation of $0$ in a `robinsonLang`-structure `M`. -/
def qZero (M : Type*) [robinsonLang.Structure M] : M :=
  Structure.funMap (L := robinsonLang) RobinsonFunc.zero ![]

/-- Interpretation of successor $\mathrm{S}$ in a `robinsonLang`-structure `M`. -/
def qSucc (M : Type*) [robinsonLang.Structure M] (x : M) : M :=
  Structure.funMap (L := robinsonLang) RobinsonFunc.succ ![x]

/-- Interpretation of addition $+$ in a `robinsonLang`-structure `M`. -/
def qAdd (M : Type*) [robinsonLang.Structure M] (x y : M) : M :=
  Structure.funMap (L := robinsonLang) RobinsonFunc.add ![x, y]

/-- Interpretation of multiplication $\times$ in a `robinsonLang`-structure `M`. -/
def qMul (M : Type*) [robinsonLang.Structure M] (x y : M) : M :=
  Structure.funMap (L := robinsonLang) RobinsonFunc.mul ![x, y]

/-- Interpretation of $\pi(x, y) = (x + y)^2 + x$ in a `robinsonLang`-structure `M`. -/
def qPair (M : Type*) [robinsonLang.Structure M] (x y : M) : M :=
  qAdd M (qMul M (qAdd M x y) (qAdd M x y)) x

/-- Unapplied definitional equality for `qPair`. -/
theorem qPair_def (M : Type*) [robinsonLang.Structure M] :
    qPair M = fun x y ↦ qAdd M (qMul M (qAdd M x y) (qAdd M x y)) x := by rfl

/-- Pointwise expansion of `qPair M x y` as `(x + y)^2 + x`. -/
theorem qPair_apply (M : Type*) [robinsonLang.Structure M] (x y : M) :
    qPair M x y = qAdd M (qMul M (qAdd M x y) (qAdd M x y)) x := by rfl

/-- Constructor for a `robinsonLang`-structure from interpretations of `0`, `S`, `+`, and `×`. -/
@[instance_reducible]
def mkRobinsonStructure {M : Type*} (z : M) (s : M → M) (add mul : M → M → M) :
    robinsonLang.Structure M where
  funMap {n} f xs :=
    match n, f with
    | 0, .zero => z | 1, .succ => s (xs 0) | 2, .add => add (xs 0) (xs 1)
    | 2, .mul => mul (xs 0) (xs 1)
  RelMap {_} r := isEmptyElim r

@[simp]
theorem mkRobinsonStructure_funMap_zero {M : Type*} (z : M) (s : M → M)
    (add mul : M → M → M) (xs : Fin 0 → M) :
    @Structure.funMap robinsonLang M (mkRobinsonStructure z s add mul) 0
      RobinsonFunc.zero xs = z := by rfl

@[simp]
theorem mkRobinsonStructure_funMap_succ {M : Type*} (z : M) (s : M → M)
    (add mul : M → M → M) (xs : Fin 1 → M) :
    @Structure.funMap robinsonLang M (mkRobinsonStructure z s add mul) 1
      RobinsonFunc.succ xs = s (xs 0) := by rfl

@[simp]
theorem mkRobinsonStructure_funMap_add {M : Type*} (z : M) (s : M → M)
    (add mul : M → M → M) (xs : Fin 2 → M) :
    @Structure.funMap robinsonLang M (mkRobinsonStructure z s add mul) 2
      RobinsonFunc.add xs = add (xs 0) (xs 1) := by rfl

@[simp]
theorem mkRobinsonStructure_funMap_mul {M : Type*} (z : M) (s : M → M)
    (add mul : M → M → M) (xs : Fin 2 → M) :
    @Structure.funMap robinsonLang M (mkRobinsonStructure z s add mul) 2
      RobinsonFunc.mul xs = mul (xs 0) (xs 1) := by rfl

@[simp]
theorem qZero_mkRobinsonStructure {M : Type*} (z : M) (s : M → M) (add mul : M → M → M) :
    @qZero M (mkRobinsonStructure z s add mul) = z := by rfl

@[simp]
theorem qSucc_mkRobinsonStructure {M : Type*} (z : M) (s : M → M) (add mul : M → M → M)
    (x : M) : @qSucc M (mkRobinsonStructure z s add mul) x = s x := by rfl

@[simp]
theorem qAdd_mkRobinsonStructure {M : Type*} (z : M) (s : M → M) (add mul : M → M → M)
    (x y : M) : @qAdd M (mkRobinsonStructure z s add mul) x y = add x y := by rfl

@[simp]
theorem qMul_mkRobinsonStructure {M : Type*} (z : M) (s : M → M) (add mul : M → M → M)
    (x y : M) : @qMul M (mkRobinsonStructure z s add mul) x y = mul x y := by rfl

/-- Constant term $0$ in `robinsonLang`. -/
def rZero {α : Type*} : robinsonLang.Term α := Term.func RobinsonFunc.zero ![]

/-- Successor term $\mathrm{S}(t)$ in `robinsonLang`. -/
def rSucc {α : Type*} (t : robinsonLang.Term α) : robinsonLang.Term α :=
  Term.func RobinsonFunc.succ ![t]

/-- Addition term $t_1 + t_2$ in `robinsonLang`. -/
def rAdd {α : Type*} (t₁ t₂ : robinsonLang.Term α) : robinsonLang.Term α :=
  Term.func RobinsonFunc.add ![t₁, t₂]

/-- Multiplication term $t_1 \times t_2$ in `robinsonLang`. -/
def rMul {α : Type*} (t₁ t₂ : robinsonLang.Term α) : robinsonLang.Term α :=
  Term.func RobinsonFunc.mul ![t₁, t₂]

/-- Quadratic pairing term $\pi(t_1, t_2) = (t_1 + t_2)^2 + t_1$ in `robinsonLang`. -/
def rPairTerm {α : Type*} (t₁ t₂ : robinsonLang.Term α) : robinsonLang.Term α :=
  rAdd (rMul (rAdd t₁ t₂) (rAdd t₁ t₂)) t₁

/-- Definitional unfolding of `rPairTerm`. -/
theorem rPairTerm_def {α : Type*} (t₁ t₂ : robinsonLang.Term α) :
    rPairTerm t₁ t₂ = rAdd (rMul (rAdd t₁ t₂) (rAdd t₁ t₂)) t₁ := by rfl

@[simp]
theorem realize_rZero {M : Type*} [robinsonLang.Structure M] {α : Type*} (val : α → M) :
    (rZero : robinsonLang.Term α).realize val = qZero M := by
  simp only [rZero, qZero, Term.realize_func]; rw [map_vec0]

@[simp]
theorem realize_rSucc {M : Type*} [robinsonLang.Structure M] {α : Type*}
    (t : robinsonLang.Term α) (val : α → M) :
    (rSucc t).realize val = qSucc M (t.realize val) := by
  simp only [rSucc, qSucc, Term.realize_func]; rw [map_vec1]

@[simp]
theorem realize_rAdd {M : Type*} [robinsonLang.Structure M] {α : Type*}
    (t₁ t₂ : robinsonLang.Term α) (val : α → M) :
    (rAdd t₁ t₂).realize val = qAdd M (t₁.realize val) (t₂.realize val) := by
  simp only [rAdd, qAdd, Term.realize_func]; rw [map_vec2]

@[simp]
theorem realize_rMul {M : Type*} [robinsonLang.Structure M] {α : Type*}
    (t₁ t₂ : robinsonLang.Term α) (val : α → M) :
    (rMul t₁ t₂).realize val = qMul M (t₁.realize val) (t₂.realize val) := by
  simp only [rMul, qMul, Term.realize_func]; rw [map_vec2]

@[simp]
theorem realize_rPairTerm {M : Type*} [robinsonLang.Structure M] {α : Type*}
    (t₁ t₂ : robinsonLang.Term α) (val : α → M) :
    (rPairTerm t₁ t₂).realize val = qPair M (t₁.realize val) (t₂.realize val) := by
  simp [rPairTerm, qPair]

/-- Axiom $\mathsf{Q}_1$: $\forall x \forall y \, [x \neq y \to \mathrm{S}x \neq \mathrm{S}y]$. -/
def q1Sentence : robinsonLang.Sentence :=
  (((&0 =' &1).not.imp ((rSucc (&0) =' rSucc (&1)).not)).all).all

/-- Axiom $\mathsf{Q}_2$: $\forall x \, [\mathrm{S}x \neq 0]$. -/
def q2Sentence : robinsonLang.Sentence := ((rSucc (&0) =' rZero).not).all

/-- Axiom $\mathsf{Q}_3$: $\forall x \, [x = 0 \vee \exists y \, [x = \mathrm{S}y]]$. -/
def q3Sentence : robinsonLang.Sentence := ((&0 =' rZero) ⊔ ((&0 =' rSucc (&1)).ex)).all

/-- Axiom $\mathsf{Q}_4$: $\forall x \, [x + 0 = x]$. -/
def q4Sentence : robinsonLang.Sentence := (rAdd (&0) rZero =' &0).all

/-- Axiom $\mathsf{Q}_5$: $\forall x \forall y \, [x + \mathrm{S}y = \mathrm{S}(x + y)]$. -/
def q5Sentence : robinsonLang.Sentence :=
  ((rAdd (&0) (rSucc (&1)) =' rSucc (rAdd (&0) (&1))).all).all

/-- Axiom $\mathsf{Q}_6$: $\forall x \, [x \times 0 = 0]$. -/
def q6Sentence : robinsonLang.Sentence := (rMul (&0) rZero =' rZero).all

/-- Axiom $\mathsf{Q}_7$: $\forall x \forall y \, [x \times \mathrm{S}y = x \times y + x]$. -/
def q7Sentence : robinsonLang.Sentence :=
  ((rMul (&0) (rSucc (&1)) =' rAdd (rMul (&0) (&1)) (&0)).all).all

/-- Pairing injectivity axiom $\Theta$:
$\forall x \forall y \forall z \forall w \, [\pi(x, y) = \pi(z, w) \to x = z \wedge y = w]$. -/
def thetaSentence : robinsonLang.Sentence :=
  (((rPairTerm (&0) (&1) =' rPairTerm (&2) (&3)).imp ((&0 =' &2) ⊓ (&1 =' &3))).all).all.all.all

/-- Definitional unfolding of `thetaSentence`. -/
theorem thetaSentence_def :
    thetaSentence =
      (((rPairTerm (&0) (&1) =' rPairTerm (&2) (&3)).imp
        ((&0 =' &2) ⊓ (&1 =' &3))).all).all.all.all := by rfl

@[simp] theorem realize_q1Sentence {M : Type*} [robinsonLang.Structure M] :
    M ⊨ q1Sentence ↔ ∀ x y : M, x ≠ y → qSucc M x ≠ qSucc M y := by
  simp [q1Sentence, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp] theorem realize_q2Sentence {M : Type*} [robinsonLang.Structure M] :
    M ⊨ q2Sentence ↔ ∀ x : M, qSucc M x ≠ qZero M := by
  simp [q2Sentence, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp] theorem realize_q3Sentence {M : Type*} [robinsonLang.Structure M] :
    M ⊨ q3Sentence ↔ ∀ x : M, x = qZero M ∨ ∃ y : M, x = qSucc M y := by
  simp [q3Sentence, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp] theorem realize_q4Sentence {M : Type*} [robinsonLang.Structure M] :
    M ⊨ q4Sentence ↔ ∀ x : M, qAdd M x (qZero M) = x := by
  simp [q4Sentence, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp] theorem realize_q5Sentence {M : Type*} [robinsonLang.Structure M] :
    M ⊨ q5Sentence ↔ ∀ x y : M, qAdd M x (qSucc M y) = qSucc M (qAdd M x y) := by
  simp [q5Sentence, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp] theorem realize_q6Sentence {M : Type*} [robinsonLang.Structure M] :
    M ⊨ q6Sentence ↔ ∀ x : M, qMul M x (qZero M) = qZero M := by
  simp [q6Sentence, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp] theorem realize_q7Sentence {M : Type*} [robinsonLang.Structure M] :
    M ⊨ q7Sentence ↔ ∀ x y : M, qMul M x (qSucc M y) = qAdd M (qMul M x y) x := by
  simp [q7Sentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Semantic characterization of `thetaSentence` in terms of `qPair`. -/
@[simp]
theorem realize_thetaSentence {M : Type*} [robinsonLang.Structure M] :
    M ⊨ thetaSentence ↔
      ∀ x y z w : M, qPair M x y = qPair M z w → x = z ∧ y = w := by
  simp [thetaSentence, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Alias for `realize_thetaSentence` matching `models_*_iff` naming. -/
theorem models_thetaSentence_iff {M : Type*} [robinsonLang.Structure M] :
    M ⊨ thetaSentence ↔
      ∀ x y z w : M, qPair M x y = qPair M z w → x = z ∧ y = w :=
  realize_thetaSentence

/-- Robinson's arithmetic $\mathsf{Q} = \{\mathsf{Q}_1, \ldots, \mathsf{Q}_7\}$ in
`robinsonLang`. -/
def qTheory : robinsonLang.Theory :=
  {q1Sentence, q2Sentence, q3Sentence, q4Sentence, q5Sentence, q6Sentence, q7Sentence}

/-- Definitional unfolding of `qTheory`. -/
theorem qTheory_def :
    qTheory =
      {q1Sentence, q2Sentence, q3Sentence, q4Sentence, q5Sentence, q6Sentence, q7Sentence} := by
  rfl

/-- Explicit characterization of models of `qTheory` in terms of `qZero`, `qSucc`, `qAdd`, `qMul`.
-/
theorem models_qTheory_iff {M : Type*} [robinsonLang.Structure M] :
    M ⊨ qTheory ↔
      (∀ x y : M, x ≠ y → qSucc M x ≠ qSucc M y) ∧
      (∀ x : M, qSucc M x ≠ qZero M) ∧
      (∀ x : M, x = qZero M ∨ ∃ y : M, x = qSucc M y) ∧
      (∀ x : M, qAdd M x (qZero M) = x) ∧
      (∀ x y : M, qAdd M x (qSucc M y) = qSucc M (qAdd M x y)) ∧
      (∀ x : M, qMul M x (qZero M) = qZero M) ∧
      (∀ x y : M, qMul M x (qSucc M y) = qAdd M (qMul M x y) x) := by
  simp only [qTheory, Theory.model_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, realize_q1Sentence, realize_q2Sentence, realize_q3Sentence,
    realize_q4Sentence, realize_q5Sentence, realize_q6Sentence, realize_q7Sentence]

/-- The theory $\mathsf{Q} + \Theta$ obtained by extending `qTheory` with `thetaSentence`. -/
def qThetaTheory : robinsonLang.Theory := insert thetaSentence qTheory

/-- Definitional unfolding of `qThetaTheory`. -/
theorem qThetaTheory_def : qThetaTheory = insert thetaSentence qTheory := by rfl

/-- `qTheory` is a subtheory of `qThetaTheory`. -/
theorem qTheory_subset_qThetaTheory : qTheory ⊆ qThetaTheory :=
  Set.subset_insert thetaSentence qTheory

/-- Explicit characterization of models of `qThetaTheory`. -/
theorem models_qThetaTheory_iff {M : Type*} [robinsonLang.Structure M] :
    M ⊨ qThetaTheory ↔
      M ⊨ qTheory ∧ ∀ x y z w : M, qPair M x y = qPair M z w → x = z ∧ y = w := by
  rw [qThetaTheory, Theory.model_iff, Theory.model_iff]
  simp only [Set.mem_insert_iff, forall_eq_or_imp, realize_thetaSentence]
  exact and_comm

/-- Every model of `qThetaTheory` is a model of `qTheory`. -/
theorem models_qTheory_of_models_qThetaTheory {M : Type*} [robinsonLang.Structure M]
    [h : M ⊨ qThetaTheory] : M ⊨ qTheory :=
  (models_qThetaTheory_iff.mp h).1

/-- Every model of `qThetaTheory` satisfies `thetaSentence`. -/
theorem models_thetaSentence_of_models_qThetaTheory {M : Type*} [robinsonLang.Structure M]
    [h : M ⊨ qThetaTheory] : M ⊨ thetaSentence :=
  realize_thetaSentence.mpr (models_qThetaTheory_iff.mp h).2

/-- On natural numbers, the polynomial $\pi(x, y) = (x + y)^2 + x$ is injective. -/
theorem natPair_injective :
    Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + p.2) * (p.1 + p.2) + p.1) := by
  have hlt_sq : ∀ a b : ℕ, a < b → a * a + a < b * b := by
    intro a b hab
    have hle : a + 1 ≤ b := hab
    have hmul : (a + 1) * (a + 1) ≤ b * b := Nat.mul_le_mul hle hle
    have hexp : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    omega
  rintro ⟨x, y⟩ ⟨z, w⟩ h
  dsimp at h
  have hs : x + y = z + w := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hlt_sq (x + y) (z + w) hlt; omega
    · have h1 := hlt_sq (z + w) (x + y) hgt; omega
  rw [hs] at h
  have hxz : x = z := by omega
  subst hxz
  exact Prod.ext rfl (by omega)

/-- Explicit `robinsonLang`-structure on `ℕ` (not registered as a global instance). -/
@[instance_reducible]
def natRobinsonStructure : robinsonLang.Structure ℕ :=
  mkRobinsonStructure 0 Nat.succ (· + ·) (· * ·)

/-- Dedicated wrapper around `ℕ` carrying the standard model of `qThetaTheory`. -/
structure StdNat where
  /-- Underlying natural number. -/
  val : ℕ
  deriving DecidableEq

@[ext]
theorem StdNat.ext {a b : StdNat} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance instNonemptyStdNat : Nonempty StdNat := ⟨⟨0⟩⟩

instance instStructureStdNat : robinsonLang.Structure StdNat :=
  mkRobinsonStructure ⟨0⟩ (fun x ↦ ⟨x.val + 1⟩) (fun x y ↦ ⟨x.val + y.val⟩)
    (fun x y ↦ ⟨x.val * y.val⟩)

theorem qZero_stdNat : qZero StdNat = ⟨0⟩ := by rfl
theorem qSucc_stdNat (x : StdNat) : qSucc StdNat x = ⟨x.val + 1⟩ := by rfl
theorem qAdd_stdNat (x y : StdNat) : qAdd StdNat x y = ⟨x.val + y.val⟩ := by rfl
theorem qMul_stdNat (x y : StdNat) : qMul StdNat x y = ⟨x.val * y.val⟩ := by rfl

@[simp]
theorem qPair_stdNat (x y : StdNat) :
    qPair StdNat x y = ⟨(x.val + y.val) * (x.val + y.val) + x.val⟩ := by rfl

instance instModelQTheoryStdNat : StdNat ⊨ qTheory := by
  rw [models_qTheory_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy hS; apply hxy
    simp only [qSucc_stdNat, StdNat.mk.injEq] at hS
    exact StdNat.ext (by omega)
  · intro x hS; simp only [qSucc_stdNat, qZero_stdNat, StdNat.mk.injEq] at hS; omega
  · intro x
    rcases Nat.eq_zero_or_pos x.val with h0 | hpos
    · exact Or.inl (StdNat.ext h0)
    · exact Or.inr ⟨⟨x.val - 1⟩, StdNat.ext (by simp; omega)⟩
  · intro x; exact StdNat.ext (by simp)
  · intro x y; exact StdNat.ext (by simp; omega)
  · intro x; exact StdNat.ext (by simp)
  · intro x y; exact StdNat.ext (by simp [Nat.mul_add])

instance instModelQThetaTheoryStdNat : StdNat ⊨ qThetaTheory := by
  rw [models_qThetaTheory_iff]
  refine ⟨inferInstance, fun x y z w h ↦ ?_⟩
  simp only [qPair_stdNat, StdNat.mk.injEq] at h
  have hinj := @natPair_injective (x.val, y.val) (z.val, w.val) h
  injection hinj with hx hy
  exact ⟨StdNat.ext hx, StdNat.ext hy⟩

/-! ### Standard embedding, standard part, predecessor, and arithmetic in models of $\mathsf{Q}$ -/

/-- Canonical embedding of `ℕ` into any `robinsonLang`-structure `M` via numerals. -/
def natEmbed (M : Type*) [robinsonLang.Structure M] : ℕ → M
  | 0 => qZero M
  | n + 1 => qSucc M (natEmbed M n)

@[simp]
theorem natEmbed_zero (M : Type*) [robinsonLang.Structure M] : natEmbed M 0 = qZero M := by rfl

@[simp]
theorem natEmbed_succ (M : Type*) [robinsonLang.Structure M] (n : ℕ) :
    natEmbed M (n + 1) = qSucc M (natEmbed M n) := by rfl

/-- `natEmbed M n` equals the $n$-fold iterate of `qSucc M` applied to `qZero M`. -/
theorem natEmbed_eq_iterate (M : Type*) [robinsonLang.Structure M] (n : ℕ) :
    natEmbed M n = (qSucc M)^[n] (qZero M) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [natEmbed_succ, ih, Function.iterate_succ_apply']

/-- The standard part $\mathbb{N}^{\mathcal{M}} \subseteq M$ of a `robinsonLang`-structure `M`. -/
def stdPart (M : Type*) [robinsonLang.Structure M] : Set M := Set.range (natEmbed M)

/-- Definitional unfolding of `stdPart`. -/
theorem stdPart_def (M : Type*) [robinsonLang.Structure M] :
    stdPart M = Set.range (natEmbed M) := by rfl

/-- Membership in `stdPart M` means equality with `natEmbed M n` for some `n : ℕ`. -/
theorem mem_stdPart_iff {M : Type*} [robinsonLang.Structure M] {x : M} :
    x ∈ stdPart M ↔ ∃ n : ℕ, natEmbed M n = x := by rfl

@[simp]
theorem natEmbed_mem_stdPart (M : Type*) [robinsonLang.Structure M] (n : ℕ) :
    natEmbed M n ∈ stdPart M := ⟨n, rfl⟩

@[simp]
theorem qZero_mem_stdPart (M : Type*) [robinsonLang.Structure M] :
    qZero M ∈ stdPart M := ⟨0, rfl⟩

/-- Successor preserves membership in `stdPart M`. -/
theorem qSucc_mem_stdPart {M : Type*} [robinsonLang.Structure M] {x : M}
    (hx : x ∈ stdPart M) : qSucc M x ∈ stdPart M := by
  rcases hx with ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩

@[simp]
theorem natEmbed_stdNat (n : ℕ) : natEmbed StdNat n = ⟨n⟩ := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

@[simp]
theorem stdPart_stdNat : stdPart StdNat = Set.univ := by
  ext x; simp only [mem_stdPart_iff, natEmbed_stdNat, Set.mem_univ, iff_true]; exact ⟨x.val, rfl⟩

/-- In any model of $\mathsf{Q}$, `qSucc M` is injective. -/
theorem qSucc_injective (M : Type*) [robinsonLang.Structure M] [M ⊨ qTheory] :
    Function.Injective (qSucc M) := by
  have hQ := models_qTheory_iff.mp (inferInstance : M ⊨ qTheory)
  intro x y hxy; by_contra hne; exact hQ.1 x y hne hxy

@[simp]
theorem qSucc_inj {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory] {x y : M} :
    qSucc M x = qSucc M y ↔ x = y :=
  (qSucc_injective M).eq_iff

/-- In any model of $\mathsf{Q}$, `qSucc M x ≠ qZero M`. -/
theorem qSucc_ne_qZero (M : Type*) [robinsonLang.Structure M] [M ⊨ qTheory] (x : M) :
    qSucc M x ≠ qZero M :=
  (models_qTheory_iff.mp (inferInstance : M ⊨ qTheory)).2.1 x

/-- Symmetric form `qZero M ≠ qSucc M x` in any model of $\mathsf{Q}$. -/
theorem qZero_ne_qSucc (M : Type*) [robinsonLang.Structure M] [M ⊨ qTheory] (x : M) :
    qZero M ≠ qSucc M x :=
  (qSucc_ne_qZero M x).symm

/-- Every element of a model of $\mathsf{Q}$ is either `qZero M` or a successor. -/
theorem eq_qZero_or_exists_qSucc (M : Type*) [robinsonLang.Structure M] [M ⊨ qTheory] (x : M) :
    x = qZero M ∨ ∃ y : M, x = qSucc M y :=
  (models_qTheory_iff.mp (inferInstance : M ⊨ qTheory)).2.2.1 x

@[simp]
theorem qAdd_qZero {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory] (x : M) :
    qAdd M x (qZero M) = x :=
  (models_qTheory_iff.mp (inferInstance : M ⊨ qTheory)).2.2.2.1 x

@[simp]
theorem qAdd_qSucc {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory] (x y : M) :
    qAdd M x (qSucc M y) = qSucc M (qAdd M x y) :=
  (models_qTheory_iff.mp (inferInstance : M ⊨ qTheory)).2.2.2.2.1 x y

@[simp]
theorem qMul_qZero {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory] (x : M) :
    qMul M x (qZero M) = qZero M :=
  (models_qTheory_iff.mp (inferInstance : M ⊨ qTheory)).2.2.2.2.2.1 x

@[simp]
theorem qMul_qSucc {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory] (x y : M) :
    qMul M x (qSucc M y) = qAdd M (qMul M x y) x :=
  (models_qTheory_iff.mp (inferInstance : M ⊨ qTheory)).2.2.2.2.2.2 x y

/-- In any model of $\mathsf{Q}$, `natEmbed M` is injective. -/
theorem natEmbed_injective (M : Type*) [robinsonLang.Structure M] [M ⊨ qTheory] :
    Function.Injective (natEmbed M) := by
  intro m
  induction m with
  | zero =>
    rintro (_ | n) hn
    · rfl
    · exact absurd hn (qZero_ne_qSucc M _)
  | succ m ih =>
    rintro (_ | n) hn
    · exact absurd hn (qSucc_ne_qZero M _)
    · rw [natEmbed_succ, natEmbed_succ, qSucc_inj] at hn
      exact congrArg Nat.succ (ih hn)

@[simp]
theorem natEmbed_inj {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory] {m n : ℕ} :
    natEmbed M m = natEmbed M n ↔ m = n :=
  (natEmbed_injective M).eq_iff

/-- Iterated successor in the second argument of `qAdd` pulls out as iterated `qSucc`. -/
theorem qAdd_qSucc_iterate_right {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory]
    (x y : M) (n : ℕ) :
    qAdd M x ((qSucc M)^[n] y) = (qSucc M)^[n] (qAdd M x y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', qAdd_qSucc, ih, Function.iterate_succ_apply']

/-- Adding the numeral `natEmbed M n` on the right applies `qSucc M` $n$ times. -/
theorem qAdd_natEmbed_right {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory]
    (x : M) (n : ℕ) :
    qAdd M x (natEmbed M n) = (qSucc M)^[n] x := by
  rw [natEmbed_eq_iterate, qAdd_qSucc_iterate_right, qAdd_qZero]

/-- `natEmbed M` preserves addition. -/
theorem qAdd_natEmbed {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory] (m n : ℕ) :
    qAdd M (natEmbed M m) (natEmbed M n) = natEmbed M (m + n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [natEmbed_succ, qAdd_qSucc, ih, Nat.add_succ, natEmbed_succ]

/-- `natEmbed M` preserves multiplication. -/
theorem qMul_natEmbed {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory] (m n : ℕ) :
    qMul M (natEmbed M m) (natEmbed M n) = natEmbed M (m * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [natEmbed_succ, qMul_qSucc, ih, qAdd_natEmbed, Nat.mul_succ]

/-- `natEmbed M` commutes with the pairing polynomial `qPair`. -/
theorem qPair_natEmbed {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory] (m n : ℕ) :
    qPair M (natEmbed M m) (natEmbed M n) = natEmbed M ((m + n) * (m + n) + m) := by
  rw [qPair_apply, qAdd_natEmbed, qMul_natEmbed, qAdd_natEmbed]

/-- In any model of $\mathsf{Q}$, `qPair M` is injective on pairs of standard elements. -/
theorem qPair_natEmbed_injective (M : Type*) [robinsonLang.Structure M] [M ⊨ qTheory] :
    Function.Injective (fun p : ℕ × ℕ ↦ qPair M (natEmbed M p.1) (natEmbed M p.2)) := by
  intro p₁ p₂ hp; dsimp at hp
  rw [qPair_natEmbed, qPair_natEmbed, natEmbed_inj] at hp
  exact natPair_injective hp

@[simp]
theorem mem_stdPart_qSucc_iff {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory] {x : M} :
    qSucc M x ∈ stdPart M ↔ x ∈ stdPart M := by
  refine ⟨?_, qSucc_mem_stdPart⟩
  rintro ⟨_ | k, hk⟩
  · exact absurd hk (qZero_ne_qSucc M x)
  · rw [natEmbed_succ, qSucc_inj] at hk; exact ⟨k, hk⟩

/-- `qSucc M x` is non-standard if and only if `x` is non-standard. -/
theorem notMem_stdPart_qSucc_iff {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory] {x : M} :
    qSucc M x ∉ stdPart M ↔ x ∉ stdPart M :=
  not_congr mem_stdPart_qSucc_iff

@[simp]
theorem mem_stdPart_qSucc_iterate_iff {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory]
    {x : M} (n : ℕ) : (qSucc M)^[n] x ∈ stdPart M ↔ x ∈ stdPart M := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', mem_stdPart_qSucc_iff, ih]

/-- Iterated successor preserves non-standardness in both directions. -/
theorem notMem_stdPart_qSucc_iterate_iff {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory]
    {x : M} (n : ℕ) : (qSucc M)^[n] x ∉ stdPart M ↔ x ∉ stdPart M :=
  not_congr (mem_stdPart_qSucc_iterate_iff n)

/-- Every element outside `stdPart M` is distinct from `qZero M`. -/
theorem ne_qZero_of_notMem_stdPart {M : Type*} [robinsonLang.Structure M]
    {x : M} (hx : x ∉ stdPart M) : x ≠ qZero M := by
  rintro rfl; exact hx (qZero_mem_stdPart M)

/-- Totalized predecessor operation on a `robinsonLang`-structure `M`. -/
noncomputable def qPred (M : Type*) [robinsonLang.Structure M] (x : M) : M :=
  @dite M (∃ y : M, x = qSucc M y) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ qZero M)

@[simp]
theorem qPred_qZero (M : Type*) [robinsonLang.Structure M] [M ⊨ qTheory] :
    qPred M (qZero M) = qZero M := by
  classical
  have h : ¬ ∃ y : M, qZero M = qSucc M y := fun ⟨y, hy⟩ ↦ qZero_ne_qSucc M y hy
  simp [qPred, h]

/-- On any non-zero element `x` in a model of $\mathsf{Q}$, `qSucc M (qPred M x) = x`. -/
theorem qSucc_qPred {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory] {x : M}
    (hx : x ≠ qZero M) : qSucc M (qPred M x) = x := by
  classical
  rcases eq_qZero_or_exists_qSucc M x with rfl | hex
  · exact absurd rfl hx
  · simp only [qPred, hex, ↓reduceDIte]
    exact (Classical.choose_spec hex).symm

@[simp]
theorem qPred_qSucc {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory] (x : M) :
    qPred M (qSucc M x) = x :=
  (qSucc_injective M) (qSucc_qPred (qSucc_ne_qZero M x))

/-- Predecessor preserves non-standardness in any model of $\mathsf{Q}$. -/
theorem notMem_stdPart_qPred {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory] {x : M}
    (hx : x ∉ stdPart M) : qPred M x ∉ stdPart M := by
  rw [← notMem_stdPart_qSucc_iff, qSucc_qPred (ne_qZero_of_notMem_stdPart hx)]; exact hx

/-- Iterated predecessor preserves non-standardness in any model of $\mathsf{Q}$. -/
theorem notMem_stdPart_qPred_iterate {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory]
    {x : M} (hx : x ∉ stdPart M) (k : ℕ) : (qPred M)^[k] x ∉ stdPart M := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact notMem_stdPart_qPred ih

/-- On any non-standard element `x`, $k$-fold successor cancels $k$-fold predecessor. -/
theorem qSucc_iterate_qPred_iterate {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory]
    {x : M} (hx : x ∉ stdPart M) (k : ℕ) :
    (qSucc M)^[k] ((qPred M)^[k] x) = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      qSucc_qPred (ne_qZero_of_notMem_stdPart (notMem_stdPart_qPred_iterate hx k)), ih]

/-- In any model of $\mathsf{Q}$, if `y` is non-standard then `qAdd M x y` is non-standard for
every `x : M`. -/
theorem qAdd_notMem_stdPart_right {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory]
    {x y : M} (hy : y ∉ stdPart M) : qAdd M x y ∉ stdPart M := by
  rintro ⟨k, hk⟩
  have hy_eq := (qSucc_iterate_qPred_iterate hy (k + 1)).symm
  set y' := (qPred M)^[k + 1] y
  have hadd : qAdd M x y = (qSucc M)^[k] (qSucc M (qAdd M x y')) := by
    calc
      qAdd M x y = qAdd M x ((qSucc M)^[k + 1] y') := by rw [hy_eq]
      _ = (qSucc M)^[k + 1] (qAdd M x y') := qAdd_qSucc_iterate_right x y' (k + 1)
      _ = (qSucc M)^[k] (qSucc M (qAdd M x y')) := Function.iterate_succ_apply (qSucc M) k _
  rw [natEmbed_eq_iterate, hadd] at hk
  exact qZero_ne_qSucc M _ ((qSucc_injective M).iterate k hk)

/-- In any model of $\mathsf{Q}$, if `x` is non-standard then `qAdd M x y` is non-standard for
every `y : M`. -/
theorem qAdd_notMem_stdPart_left {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory]
    {x y : M} (hx : x ∉ stdPart M) : qAdd M x y ∉ stdPart M := by
  by_cases hy : y ∈ stdPart M
  · rcases hy with ⟨n, rfl⟩
    rw [qAdd_natEmbed_right, notMem_stdPart_qSucc_iterate_iff]; exact hx
  · exact qAdd_notMem_stdPart_right hy

/-- In any model of $\mathsf{Q}$, if `x` is non-standard and `y ≠ qZero M`, then `qMul M x y` is
non-standard. -/
theorem qMul_notMem_stdPart_of_ne_qZero {M : Type*} [robinsonLang.Structure M] [M ⊨ qTheory]
    {x y : M} (hx : x ∉ stdPart M) (hy : y ≠ qZero M) : qMul M x y ∉ stdPart M := by
  rcases eq_qZero_or_exists_qSucc M y with rfl | ⟨y', rfl⟩
  · exact absurd rfl hy
  · rw [qMul_qSucc]; exact qAdd_notMem_stdPart_right hx

/-! ### Tree language and tree theory $\mathsf{T}$ -/

/-- Function symbols of the tree theory $\mathsf{T}$. -/
inductive TreeFunc : ℕ → Type
  | bot : TreeFunc 0
  | pair : TreeFunc 2
  deriving DecidableEq

/-- Relation symbol of the tree theory $\mathsf{T}$. -/
inductive TreeRel : ℕ → Type
  | sub : TreeRel 2
  deriving DecidableEq

instance instFiniteSigmaTreeFunc : Finite (Σ l, TreeFunc l) := by
  refine Finite.of_surjective (fun b : Bool ↦ if b then ⟨0, .bot⟩ else ⟨2, .pair⟩) ?_
  rintro ⟨_, (_ | _)⟩
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

instance instFiniteSigmaTreeRel : Finite (Σ l, TreeRel l) := by
  refine Finite.of_surjective (fun _ : Unit ↦ ⟨2, .sub⟩) ?_
  rintro ⟨_, ⟨⟩⟩; exact ⟨(), rfl⟩

/-- The first-order language $\{\perp, \langle \cdot, \cdot \rangle, \sqsubseteq\}$ of the tree
theory $\mathsf{T}$. -/
abbrev treeLang : Language.{0, 0} := ⟨TreeFunc, TreeRel⟩

/-- Definitional unfolding of `treeLang`. -/
theorem treeLang_def : treeLang = ⟨TreeFunc, TreeRel⟩ := by rfl

instance instDecidableEqTreeLangFunctions (n : ℕ) : DecidableEq (treeLang.Functions n) :=
  inferInstanceAs (DecidableEq (TreeFunc n))

instance instDecidableEqTreeLangRelations (n : ℕ) : DecidableEq (treeLang.Relations n) :=
  inferInstanceAs (DecidableEq (TreeRel n))

instance instFiniteSigmaTreeLangFunctions : Finite (Σ l, treeLang.Functions l) :=
  instFiniteSigmaTreeFunc

instance instFiniteSigmaTreeLangRelations : Finite (Σ l, treeLang.Relations l) :=
  instFiniteSigmaTreeRel

instance instFiniteTreeLangSymbols : Finite treeLang.Symbols := finite_sum_of_finite

/-- Interpretation of $\perp$ in a `treeLang`-structure `M`. -/
def treeBot (M : Type*) [treeLang.Structure M] : M :=
  Structure.funMap (L := treeLang) TreeFunc.bot ![]

/-- Interpretation of $\langle x, y \rangle$ in a `treeLang`-structure `M`. -/
def treePair (M : Type*) [treeLang.Structure M] (x y : M) : M :=
  Structure.funMap (L := treeLang) TreeFunc.pair ![x, y]

/-- Interpretation of $x \sqsubseteq y$ in a `treeLang`-structure `M`. -/
def treeSub (M : Type*) [treeLang.Structure M] (x y : M) : Prop :=
  Structure.RelMap (L := treeLang) TreeRel.sub ![x, y]

/-- Constructor for a `treeLang`-structure from interpretations of $\perp$,
$\langle \cdot, \cdot \rangle$, and $\sqsubseteq$. -/
@[instance_reducible]
def mkTreeStructure {M : Type*} (b : M) (p : M → M → M) (le : M → M → Prop) :
    treeLang.Structure M where
  funMap {n} f xs := match n, f with | 0, .bot => b | 2, .pair => p (xs 0) (xs 1)
  RelMap {n} r xs := match n, r with | 2, .sub => le (xs 0) (xs 1)

@[simp]
theorem mkTreeStructure_funMap_bot {M : Type*} (b : M) (p : M → M → M) (le : M → M → Prop)
    (xs : Fin 0 → M) :
    @Structure.funMap treeLang M (mkTreeStructure b p le) 0 TreeFunc.bot xs = b := by rfl

@[simp]
theorem mkTreeStructure_funMap_pair {M : Type*} (b : M) (p : M → M → M) (le : M → M → Prop)
    (xs : Fin 2 → M) :
    @Structure.funMap treeLang M (mkTreeStructure b p le) 2 TreeFunc.pair xs =
      p (xs 0) (xs 1) := by rfl

@[simp]
theorem mkTreeStructure_relMap_sub {M : Type*} (b : M) (p : M → M → M) (le : M → M → Prop)
    (xs : Fin 2 → M) :
    @Structure.RelMap treeLang M (mkTreeStructure b p le) 2 TreeRel.sub xs ↔
      le (xs 0) (xs 1) := by rfl

@[simp]
theorem treeBot_mkTreeStructure {M : Type*} (b : M) (p : M → M → M) (le : M → M → Prop) :
    @treeBot M (mkTreeStructure b p le) = b := by rfl

@[simp]
theorem treePair_mkTreeStructure {M : Type*} (b : M) (p : M → M → M) (le : M → M → Prop)
    (x y : M) : @treePair M (mkTreeStructure b p le) x y = p x y := by rfl

@[simp]
theorem treeSub_mkTreeStructure {M : Type*} (b : M) (p : M → M → M) (le : M → M → Prop)
    (x y : M) : @treeSub M (mkTreeStructure b p le) x y ↔ le x y := by rfl

/-- Constant term $\perp$ in `treeLang`. -/
def treeBotTerm {α : Type*} : treeLang.Term α := Term.func TreeFunc.bot ![]

/-- Pairing term $\langle t_1, t_2 \rangle$ in `treeLang`. -/
def treePairTerm {α : Type*} (t₁ t₂ : treeLang.Term α) : treeLang.Term α :=
  Term.func TreeFunc.pair ![t₁, t₂]

/-- Atomic subtree bounded formula $t_1 \sqsubseteq t_2$ in `treeLang`. -/
def treeSubFormula {α : Type*} {n : ℕ} (t₁ t₂ : treeLang.Term (α ⊕ Fin n)) :
    treeLang.BoundedFormula α n :=
  Relations.boundedFormula (L := treeLang) TreeRel.sub ![t₁, t₂]

@[simp]
theorem realize_treeBotTerm {M : Type*} [treeLang.Structure M] {α : Type*} (val : α → M) :
    (treeBotTerm : treeLang.Term α).realize val = treeBot M := by
  simp only [treeBotTerm, treeBot, Term.realize_func]; rw [map_vec0]

@[simp]
theorem realize_treePairTerm {M : Type*} [treeLang.Structure M] {α : Type*}
    (t₁ t₂ : treeLang.Term α) (val : α → M) :
    (treePairTerm t₁ t₂).realize val = treePair M (t₁.realize val) (t₂.realize val) := by
  simp only [treePairTerm, treePair, Term.realize_func]; rw [map_vec2]

@[simp]
theorem realize_treeSubFormula {M : Type*} [treeLang.Structure M] {α : Type*} {n : ℕ}
    (t₁ t₂ : treeLang.Term (α ⊕ Fin n)) (val : α → M) (xs : Fin n → M) :
    (treeSubFormula t₁ t₂).Realize val xs ↔
      treeSub M (t₁.realize (Sum.elim val xs)) (t₂.realize (Sum.elim val xs)) := by
  rw [treeSubFormula, Relations.boundedFormula, BoundedFormula.Realize, map_vec2, treeSub]

/-- Axiom $\mathsf{T}_1$: $\forall x \forall y \, [\langle x, y \rangle \neq \perp]$. -/
def t1Sentence : treeLang.Sentence := (((treePairTerm (&0) (&1) =' treeBotTerm).not).all).all

/-- Axiom $\mathsf{T}_2$:
$\forall x \forall y \forall z \forall w \, [\langle x, y \rangle = \langle z, w \rangle \to
x = z \wedge y = w]$. -/
def t2Sentence : treeLang.Sentence :=
  ((((treePairTerm (&0) (&1) =' treePairTerm (&2) (&3)).imp
    ((&0 =' &2) ⊓ (&1 =' &3))).all).all).all.all

/-- Axiom $\mathsf{T}_3$: $\forall x \, [x \sqsubseteq \perp \leftrightarrow x = \perp]$. -/
def t3Sentence : treeLang.Sentence :=
  ((treeSubFormula (&0) treeBotTerm).iff (&0 =' treeBotTerm)).all

/-- Axiom $\mathsf{T}_4$:
$\forall x \forall y \forall z \, [x \sqsubseteq \langle y, z \rangle \leftrightarrow
(x = \langle y, z \rangle \vee x \sqsubseteq y \vee x \sqsubseteq z)]$. -/
def t4Sentence : treeLang.Sentence :=
  (((treeSubFormula (&0) (treePairTerm (&1) (&2))).iff
    ((&0 =' treePairTerm (&1) (&2)) ⊔
      treeSubFormula (&0) (&1) ⊔
      treeSubFormula (&0) (&2))).all).all.all

@[simp]
theorem realize_t1Sentence {M : Type*} [treeLang.Structure M] :
    M ⊨ t1Sentence ↔ ∀ x y : M, treePair M x y ≠ treeBot M := by
  simp [t1Sentence, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_t2Sentence {M : Type*} [treeLang.Structure M] :
    M ⊨ t2Sentence ↔
      ∀ x y z w : M, treePair M x y = treePair M z w → x = z ∧ y = w := by
  simp [t2Sentence, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_t3Sentence {M : Type*} [treeLang.Structure M] :
    M ⊨ t3Sentence ↔ ∀ x : M, treeSub M x (treeBot M) ↔ x = treeBot M := by
  simp [t3Sentence, Sentence.Realize, Formula.Realize, Fin.snoc]

@[simp]
theorem realize_t4Sentence {M : Type*} [treeLang.Structure M] :
    M ⊨ t4Sentence ↔
      ∀ x y z : M,
        treeSub M x (treePair M y z) ↔
          (x = treePair M y z ∨ treeSub M x y ∨ treeSub M x z) := by
  simp [t4Sentence, Sentence.Realize, Formula.Realize, Fin.snoc, or_assoc]

/-- The tree theory $\mathsf{T} = \{\mathsf{T}_1, \mathsf{T}_2, \mathsf{T}_3, \mathsf{T}_4\}$. -/
def treeTheory : treeLang.Theory := {t1Sentence, t2Sentence, t3Sentence, t4Sentence}

/-- Definitional unfolding of `treeTheory`. -/
theorem treeTheory_def : treeTheory = {t1Sentence, t2Sentence, t3Sentence, t4Sentence} := by rfl

/-- Explicit characterization of models of `treeTheory`. -/
theorem models_treeTheory_iff {M : Type*} [treeLang.Structure M] :
    M ⊨ treeTheory ↔
      (∀ x y : M, treePair M x y ≠ treeBot M) ∧
      (∀ x y z w : M, treePair M x y = treePair M z w → x = z ∧ y = w) ∧
      (∀ x : M, treeSub M x (treeBot M) ↔ x = treeBot M) ∧
      (∀ x y z : M,
        treeSub M x (treePair M y z) ↔
          (x = treePair M y z ∨ treeSub M x y ∨ treeSub M x z)) := by
  simp only [treeTheory, Theory.model_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, realize_t1Sentence, realize_t2Sentence, realize_t3Sentence,
    realize_t4Sentence]

/-- Finite full binary trees, forming the minimal term model of `treeTheory`. -/
inductive FinBinTree : Type
  | leaf : FinBinTree
  | node (l r : FinBinTree) : FinBinTree
  deriving DecidableEq

/-- Subtree relation on `FinBinTree`. -/
def FinBinTree.IsSubtree (u : FinBinTree) : FinBinTree → Prop
  | .leaf => u = .leaf
  | .node l r => u = .node l r ∨ IsSubtree u l ∨ IsSubtree u r

@[simp]
theorem FinBinTree.isSubtree_leaf (u : FinBinTree) : u.IsSubtree .leaf ↔ u = .leaf := by rfl

@[simp]
theorem FinBinTree.isSubtree_node (u l r : FinBinTree) :
    u.IsSubtree (.node l r) ↔ u = .node l r ∨ u.IsSubtree l ∨ u.IsSubtree r := by rfl

instance instNonemptyFinBinTree : Nonempty FinBinTree := ⟨.leaf⟩

instance instStructureFinBinTree : treeLang.Structure FinBinTree :=
  mkTreeStructure .leaf .node FinBinTree.IsSubtree

instance instModelTreeTheoryFinBinTree : FinBinTree ⊨ treeTheory := by
  rw [models_treeTheory_iff]
  simp [treeBot, treePair, treeSub]

/-! ### Binary magma language and acyclicity schema -/

/-- Function symbol of the binary magma language $\{\langle \cdot, \cdot \rangle\}$. -/
inductive BinMagmaFunc : ℕ → Type
  | op : BinMagmaFunc 2
  deriving DecidableEq

instance instFiniteSigmaBinMagmaFunc : Finite (Σ l, BinMagmaFunc l) := by
  refine Finite.of_surjective (fun _ : Unit ↦ ⟨2, .op⟩) ?_
  rintro ⟨_, ⟨⟩⟩; exact ⟨(), rfl⟩

/-- The purely functional language with a single binary operation symbol. -/
abbrev binMagmaLang : Language.{0, 0} := ⟨BinMagmaFunc, fun _ ↦ Empty⟩

/-- Definitional unfolding of `binMagmaLang`. -/
theorem binMagmaLang_def : binMagmaLang = ⟨BinMagmaFunc, fun _ ↦ Empty⟩ := by rfl

instance instDecidableEqBinMagmaLangFunctions (n : ℕ) :
    DecidableEq (binMagmaLang.Functions n) :=
  inferInstanceAs (DecidableEq (BinMagmaFunc n))

instance instFiniteSigmaBinMagmaLangFunctions : Finite (Σ l, binMagmaLang.Functions l) :=
  instFiniteSigmaBinMagmaFunc

/-- Binary operation term constructor in `binMagmaLang`. -/
def binOpTerm {α : Type*} (t₁ t₂ : binMagmaLang.Term α) : binMagmaLang.Term α :=
  Term.func BinMagmaFunc.op ![t₁, t₂]

/-- Definitional unfolding of `binOpTerm`. -/
theorem binOpTerm_def {α : Type*} (t₁ t₂ : binMagmaLang.Term α) :
    binOpTerm t₁ t₂ = Term.func BinMagmaFunc.op ![t₁, t₂] := by rfl

@[simp]
theorem varFinset_binOpTerm {α : Type*} [DecidableEq α]
    (t₁ t₂ : binMagmaLang.Term α) :
    (binOpTerm t₁ t₂).varFinset = t₁.varFinset ∪ t₂.varFinset := by
  ext a; simp [binOpTerm, Term.varFinset, Fin.exists_fin_two]

/-- Equip a type `X` with a `binMagmaLang`-structure from a binary operation `op : X → X → X`. -/
@[instance_reducible]
def mkBinMagmaStructure {X : Type*} (op : X → X → X) : binMagmaLang.Structure X where
  funMap {n} f xs := match n, f with | 2, .op => op (xs 0) (xs 1)
  RelMap {_} r := isEmptyElim r

@[simp]
theorem mkBinMagmaStructure_funMap_op {X : Type*} (op : X → X → X) (xs : Fin 2 → X) :
    @Structure.funMap binMagmaLang X (mkBinMagmaStructure op) 2 BinMagmaFunc.op xs =
      op (xs 0) (xs 1) := by rfl

@[simp]
theorem realize_binOpTerm {X : Type*} (op : X → X → X) {α : Type*} (val : α → X)
    (t₁ t₂ : binMagmaLang.Term α) :
    @Term.realize binMagmaLang X (mkBinMagmaStructure op) _ val (binOpTerm t₁ t₂) =
      op (@Term.realize binMagmaLang X (mkBinMagmaStructure op) _ val t₁)
        (@Term.realize binMagmaLang X (mkBinMagmaStructure op) _ val t₂) := by
  let _ := mkBinMagmaStructure op
  simp only [binOpTerm, Term.realize_func]; rw [map_vec2]; rfl

/-- Predicate on a term $t(x_0, \ldots, x_\ell)$ in `binMagmaLang` stating that $t$ is not a
variable and every variable $x_0, \ldots, x_\ell$ occurs in $t$. -/
def IsNonVarFullTerm {ℓ : ℕ} (t : binMagmaLang.Term (Fin (ℓ + 1))) : Prop :=
  (∀ j : Fin (ℓ + 1), t ≠ Term.var j) ∧ ∀ j : Fin (ℓ + 1), j ∈ t.varFinset

/-- Definitional unfolding of `IsNonVarFullTerm`. -/
theorem isNonVarFullTerm_def {ℓ : ℕ} (t : binMagmaLang.Term (Fin (ℓ + 1))) :
    IsNonVarFullTerm t =
      ((∀ j : Fin (ℓ + 1), t ≠ Term.var j) ∧ ∀ j : Fin (ℓ + 1), j ∈ t.varFinset) := by rfl

@[simp]
theorem isNonVarFullTerm_iff {ℓ : ℕ} {t : binMagmaLang.Term (Fin (ℓ + 1))} :
    IsNonVarFullTerm t ↔
      (∀ j : Fin (ℓ + 1), t ≠ Term.var j) ∧ ∀ j : Fin (ℓ + 1), j ∈ t.varFinset := by rfl

/-- Acyclicity schema for a binary operation `op : X → X → X`. -/
def IsAcyclicBinOp {X : Type*} (op : X → X → X) : Prop :=
  ∀ (ℓ : ℕ) (t : binMagmaLang.Term (Fin (ℓ + 1))), IsNonVarFullTerm t →
    ∀ (w : Fin (ℓ + 1) → X) (i : Fin (ℓ + 1)),
      @Term.realize binMagmaLang X (mkBinMagmaStructure op) _ w t ≠ w i

/-- Definitional unfolding of `IsAcyclicBinOp`. -/
theorem isAcyclicBinOp_def {X : Type*} (op : X → X → X) :
    IsAcyclicBinOp op =
      ∀ (ℓ : ℕ) (t : binMagmaLang.Term (Fin (ℓ + 1))), IsNonVarFullTerm t →
        ∀ (w : Fin (ℓ + 1) → X) (i : Fin (ℓ + 1)),
          @Term.realize binMagmaLang X (mkBinMagmaStructure op) _ w t ≠ w i := by rfl

/-- Logical equivalence unfolding `IsAcyclicBinOp op`. -/
theorem isAcyclicBinOp_iff {X : Type*} {op : X → X → X} :
    IsAcyclicBinOp op ↔
      ∀ (ℓ : ℕ) (t : binMagmaLang.Term (Fin (ℓ + 1))), IsNonVarFullTerm t →
        ∀ (w : Fin (ℓ + 1) → X) (i : Fin (ℓ + 1)),
          @Term.realize binMagmaLang X (mkBinMagmaStructure op) _ w t ≠ w i := by rfl

private theorem mem_varFinset_restrictVar {L : Language} {α β : Type*} [DecidableEq α]
    [DecidableEq β] (t : L.Term α) (f : t.varFinset → β) (b : β) :
    b ∈ (t.restrictVar f).varFinset ↔ ∃ x : t.varFinset, f x = b := by
  induction t with
  | var a => simp [Term.restrictVar, eq_comm]
  | func F ts ih =>
    simp only [Term.restrictVar, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩; rw [ih i] at hi; rcases hi with ⟨x, rfl⟩
      exact ⟨Set.inclusion _ x, rfl⟩
    · rintro ⟨⟨a, ha⟩, rfl⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at ha
      rcases ha with ⟨i, hai⟩
      exact ⟨i, (ih i _).mpr ⟨⟨a, hai⟩, rfl⟩⟩

private theorem realize_restrictVar_aux {L : Language} {X : Type*} [L.Structure X]
    {α β : Type*} [DecidableEq α] (t : L.Term α) (f : t.varFinset → β)
    (w : α → X) (v : β → X) (hv : ∀ x : t.varFinset, v (f x) = w x.1) :
    (t.restrictVar f).realize v = t.realize w := by
  induction t with
  | var a => simpa [Term.restrictVar] using hv ⟨a, Finset.mem_singleton_self a⟩
  | func F ts ih =>
    simp only [Term.restrictVar, Term.realize_func]
    congr 1; funext i; exact ih i _ (fun x ↦ hv (Set.inclusion _ x))

/-- Reindexing any non-variable `binMagmaLang` term to its occurring variables shows that under
`IsAcyclicBinOp op`, evaluating `t` never equals the value of any occurring variable `i`. -/
theorem IsAcyclicBinOp.realize_ne_of_mem_varFinset {X : Type*} {op : X → X → X}
    (hacyc : IsAcyclicBinOp op) {α : Type*} [DecidableEq α]
    (t : binMagmaLang.Term α) (hnonvar : ∀ j : α, t ≠ Term.var j)
    (w : α → X) {i : α} (hi : i ∈ t.varFinset) :
    @Term.realize binMagmaLang X (mkBinMagmaStructure op) _ w t ≠ w i := by
  let _ : binMagmaLang.Structure X := mkBinMagmaStructure op
  have hpos : 0 < t.varFinset.card := Finset.card_pos.mpr ⟨i, hi⟩
  set ℓ := t.varFinset.card - 1
  have hcard : t.varFinset.card = ℓ + 1 := by omega
  let e : t.varFinset ≃ Fin (ℓ + 1) := t.varFinset.equivFinOfCardEq hcard
  let t' : binMagmaLang.Term (Fin (ℓ + 1)) := t.restrictVar e
  have hfull : IsNonVarFullTerm t' := by
    rw [isNonVarFullTerm_iff]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · cases t with
      | var a => exact absurd rfl (hnonvar a)
      | func F ts => simp [t', Term.restrictVar]
    · rw [mem_varFinset_restrictVar]
      exact ⟨e.symm j, e.apply_symm_apply j⟩
  let w' : Fin (ℓ + 1) → X := fun j ↦ w (e.symm j).1
  have heval : t'.realize w' = t.realize w :=
    realize_restrictVar_aux t e w w' (fun x ↦ by simp [w'])
  have hne := hacyc ℓ t' hfull w' (e ⟨i, hi⟩)
  simpa [heval, w'] using hne

end Papers.arxiv_2509_15191
