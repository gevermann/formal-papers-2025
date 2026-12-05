module

public import PaperLib.Logic.Modal.Contingency

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Fan, "Axiomatizing Rumsfeld Ignorance",
   arXiv:2507.17776 (v1), https://arxiv.org/abs/2507.17776v1, DOI:
   https://doi.org/10.1007/s10992-023-09725-4. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_17776/README.md.
-/

/-!
# Syntax and Bi-Relational Semantics of Rumsfeld Ignorance

This module develops the syntax and relational semantics of the logic of first-order ignorance and
Rumsfeld ignorance ($\mathbf{IRI}$) from Jie Fan, *Axiomatizing Rumsfeld Ignorance*
(`arXiv:2507.17776v1`), directly on Mathlib's homogeneous binary-relation carrier `SetRel`:
- The relational Rumsfeld ignorance operator `Papers.arxiv_2507_17776.rumsfeldIgnorant` on
  bi-frames $(W, R, R^\bullet)$, sending $X \subseteq W$ to the set of worlds in $\nabla_R(X)$
  possessing an $R^\bullet$-successor outside $\nabla_R(X)$, together with complement symmetry,
  degenerate cases, invariance under Humberstone's endpoint reflexivization
  `SetRel.reflexivizeEndpoints`, and transport along equivalences of world carriers.
- Syntax of $\mathbf{IRI}$ (`Papers.arxiv_2507_17776.IRIFormula`) over an arbitrary
  propositional-variable type $K$, derived Boolean connectives, the "knowing whether" modality
  `IRIFormula.kw`, iterated ignorance `IRIFormula.ignIter`, nonempty finite indexed conjunctions and
  disjunctions (`IRIFormula.conjFin`, `IRIFormula.disjFin`, `IRIFormula.conjFinOr`), and the
  injective syntactic embedding `Papers.arxiv_2507_17776.toIRIFormula` from the first-order
  ignorance fragment $\mathcal{L}(\mathit{I})$ (`ContingencyFormula`).
- Bi-relational Tarskian semantics (`IRIFormula.truthSet`, `IRIFormula.Satisfies`), preservation of
  the $\mathcal{L}(\mathit{I})$ fragment, invariance under endpoint reflexivization and
  $\Delta$-bisimilarity, transport along bijections `W₁ ≃ W₂`, bi-model and bi-frame validity
  (`IRIFormula.ValidInBiModel`, `IRIFormula.ValidOnBiFrame`), and universe-polymorphic
  satisfiability, validity, and semantic consequence over proper ($R \subseteq R^\bullet$),
  reverse-proper ($R^\bullet \subseteq R$), serial proper, reflexive, reflexive proper, and
  $\mathbf{S4}$ proper bi-frames.
- Single-relation semantics (`IRIFormula.SatisfiesSingle`, `IRIFormula.ValidInSingleModel`,
  `IRIFormula.ValidOnSingleFrame`, `IRIFormula.SatisfiableSingle`, `IRIFormula.ValidOverAllFrames`,
  `IRIFormula.EntailsOverAllFrames`) obtained by specializing $R^\bullet = R$.

## Main declarations

- `rumsfeldIgnorant`, `rumsfeldIgnorant_compl`, `reflexivizeEndpoints_rumsfeldIgnorant`,
  `relComap`, `comapVal`, `relComap_contingent`, `relComap_rumsfeldIgnorant`,
  `isSerial_relComap_equiv`: relational Rumsfeld ignorance operator, complement symmetry,
  endpoint-reflexivization invariance, and equivalence-preimage transport.
- `IRIFormula`, `IRIFormula.or`, `IRIFormula.imp`, `IRIFormula.iff`, `IRIFormula.kw`,
  `IRIFormula.ignIter`, `IRIFormula.conjFin`, `IRIFormula.disjFin`, `IRIFormula.conjFinOr`:
  formal syntax and derived connectives of $\mathbf{IRI}$.
- `toIRIFormula`, `toIRIFormula_injective`, `truthSet_toIRIFormula`,
  `satisfies_toIRIFormula_iff`, `deltaBisimilarBetween_satisfies_toIRIFormula_iff`: injective
  truth-preserving embedding of $\mathcal{L}(\mathit{I})$ into $\mathbf{IRI}$ and
  $\Delta$-bisimilarity invariance.
- `IRIFormula.truthSet`, `IRIFormula.Satisfies`, `IRIFormula.SatisfiesSet`,
  `IRIFormula.ValidInBiModel`, `IRIFormula.ValidOnBiFrame`,
  `IRIFormula.satisfies_reflexivizeEndpoints_iff`, `IRIFormula.satisfies_equiv_iff`:
  bi-relational satisfaction, validity, endpoint-reflexivization invariance, and equivalence
  transport.
- `IRIFormula.SatisfiableBi`, `IRIFormula.ValidOverAllBiFrames`,
  `IRIFormula.ValidOverProperBiFrames`, `IRIFormula.ValidOverRevProperBiFrames`,
  `IRIFormula.ValidOverSerialProperBiFrames`, `IRIFormula.ValidOverReflBiFrames`,
  `IRIFormula.ValidOverReflProperBiFrames`, `IRIFormula.ValidOverS4ProperBiFrames`,
  `IRIFormula.EntailsOverProperBiFrames`, `IRIFormula.EntailsOverSerialProperBiFrames`,
  `IRIFormula.EntailsOverReflProperBiFrames`: universe-polymorphic bi-frame satisfiability, class
  validities, and semantic consequence relations.
- `IRIFormula.SatisfiesSingle`, `IRIFormula.SatisfiesSetSingle`, `IRIFormula.ValidInSingleModel`,
  `IRIFormula.ValidOnSingleFrame`, `IRIFormula.SatisfiableSingle`,
  `IRIFormula.ValidOverAllFrames`, `IRIFormula.EntailsOverAllFrames`: single-relation semantics
  ($R^\bullet = R$).

## Source correspondence

- `Axiomatizing_Rumsfeld_Ignorance.tex` (Section 2, lines 156–161):
  `IRIFormula`, `IRIFormula.or`, `IRIFormula.imp`, `IRIFormula.iff`, `IRIFormula.kw`,
  `IRIFormula.ignIter`, `IRIFormula.conjFin`, `IRIFormula.disjFin`, `IRIFormula.conjFinOr`,
  `toIRIFormula`, `toIRIFormula_injective`.
- `Axiomatizing_Rumsfeld_Ignorance.tex` (`\label{def.semantics}`,
  lines 176, 186–203): `IRIFormula.SatisfiesSingle`, `IRIFormula.SatisfiesSetSingle`,
  `IRIFormula.ValidInSingleModel`, `IRIFormula.ValidOnSingleFrame`, `IRIFormula.SatisfiableSingle`,
  `IRIFormula.ValidOverAllFrames`, `IRIFormula.EntailsOverAllFrames`,
  `satisfiesSingle_toIRIFormula_iff`.
- `Axiomatizing_Rumsfeld_Ignorance.tex` (`\label{def.semantics-new}`,
  lines 264–285, 475, 785–805, 965): `rumsfeldIgnorant`, `IRIFormula.truthSet`,
  `IRIFormula.Satisfies`, `IRIFormula.SatisfiesSet`, `IRIFormula.ValidInBiModel`,
  `IRIFormula.ValidOnBiFrame`, `IRIFormula.SatisfiableBi`, `IRIFormula.ValidOverAllBiFrames`,
  `IRIFormula.ValidOverProperBiFrames`, `IRIFormula.ValidOverRevProperBiFrames`,
  `IRIFormula.ValidOverSerialProperBiFrames`, `IRIFormula.ValidOverReflBiFrames`,
  `IRIFormula.ValidOverReflProperBiFrames`, `IRIFormula.ValidOverS4ProperBiFrames`,
  `IRIFormula.EntailsOverProperBiFrames`, `IRIFormula.EntailsOverSerialProperBiFrames`,
  `IRIFormula.EntailsOverReflProperBiFrames`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_17776

section RelationalRumsfeldIgnorance
universe u w w₁ w₂

variable {K : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Relational Rumsfeld ignorance operator on a bi-frame $(W, R, R^\bullet)$: the set of states
$s \in W$ that belong to $\nabla_R(X)$ (`R.contingent X`) and admit an $R^\bullet$-successor
$t \in W$ outside $\nabla_R(X)$. -/
@[expose] def rumsfeldIgnorant (R Rb : SetRel W W) (X : Set W) : Set W :=
  R.contingent X ∩ {s : W | ∃ t : W, (s, t) ∈ Rb ∧ t ∉ R.contingent X}

lemma rumsfeldIgnorant_def (R Rb : SetRel W W) (X : Set W) :
    rumsfeldIgnorant R Rb X =
      R.contingent X ∩ {s : W | ∃ t : W, (s, t) ∈ Rb ∧ t ∉ R.contingent X} := rfl

@[simp, grind =] theorem mem_rumsfeldIgnorant_iff {R Rb : SetRel W W} {X : Set W} {s : W} :
    s ∈ rumsfeldIgnorant R Rb X ↔
      s ∈ R.contingent X ∧ ∃ t : W, (s, t) ∈ Rb ∧ t ∉ R.contingent X := Iff.rfl

/-- Every state in `rumsfeldIgnorant R Rb X` is first-order contingent for $X$ under $R$. -/
theorem rumsfeldIgnorant_subset_contingent (R Rb : SetRel W W) (X : Set W) :
    rumsfeldIgnorant R Rb X ⊆ R.contingent X := Set.inter_subset_left

/-- Monotonicity of `rumsfeldIgnorant` in the second accessibility relation $R^\bullet$. -/
theorem rumsfeldIgnorant_mono_right {R Rb₁ Rb₂ : SetRel W W} (h : Rb₁ ⊆ Rb₂) (X : Set W) :
    rumsfeldIgnorant R Rb₁ X ⊆ rumsfeldIgnorant R Rb₂ X :=
  fun _ ⟨hs, t, hst, ht⟩ ↦ ⟨hs, t, h hst, ht⟩

/-- Complement symmetry of relational Rumsfeld ignorance:
`rumsfeldIgnorant R Rb Xᶜ = rumsfeldIgnorant R Rb X`. -/
@[simp, grind =] theorem rumsfeldIgnorant_compl (R Rb : SetRel W W) (X : Set W) :
    rumsfeldIgnorant R Rb Xᶜ = rumsfeldIgnorant R Rb X := by
  rw [rumsfeldIgnorant_def, rumsfeldIgnorant_def, SetRel.contingent_compl]

/-- Relational Rumsfeld ignorance is empty when the first accessibility relation $R$ is empty. -/
@[simp] theorem empty_rumsfeldIgnorant (Rb : SetRel W W) (X : Set W) :
    rumsfeldIgnorant (∅ : SetRel W W) Rb X = ∅ := by ext s; simp

/-- Relational Rumsfeld ignorance is empty when the second accessibility relation $R^\bullet$ is
empty. -/
@[simp] theorem rumsfeldIgnorant_empty_right (R : SetRel W W) (X : Set W) :
    rumsfeldIgnorant R ∅ X = ∅ := by ext s; simp

/-- Relational Rumsfeld ignorance is empty when $R$ is the diagonal identity relation
`SetRel.id`. -/
@[simp] theorem id_rumsfeldIgnorant (Rb : SetRel W W) (X : Set W) :
    rumsfeldIgnorant (SetRel.id : SetRel W W) Rb X = ∅ := by ext s; simp

/-- The empty subset `∅` is nowhere Rumsfeld ignorant under any pair of accessibility relations. -/
@[simp] theorem rumsfeldIgnorant_empty_set (R Rb : SetRel W W) :
    rumsfeldIgnorant R Rb ∅ = ∅ := by ext s; simp

/-- The universal subset `Set.univ` is nowhere Rumsfeld ignorant under any pair of accessibility
relations. -/
@[simp] theorem rumsfeldIgnorant_univ (R Rb : SetRel W W) :
    rumsfeldIgnorant R Rb Set.univ = ∅ := by ext s; simp

/-- Humberstone's endpoint reflexivization of $R$ preserves `rumsfeldIgnorant` identically. -/
@[simp, grind =] theorem reflexivizeEndpoints_rumsfeldIgnorant (R Rb : SetRel W W) (X : Set W) :
    rumsfeldIgnorant R.reflexivizeEndpoints Rb X = rumsfeldIgnorant R Rb X := by
  rw [rumsfeldIgnorant_def, rumsfeldIgnorant_def, SetRel.reflexivizeEndpoints_contingent]

/-- Pullback `relComap f R` of a homogeneous binary relation `R : SetRel W₂ W₂` along
`f : W₁ → W₂`. -/
@[expose] def relComap (f : W₁ → W₂) (R : SetRel W₂ W₂) : SetRel W₁ W₁ :=
  {p : W₁ × W₁ | (f p.1, f p.2) ∈ R}

lemma relComap_def (f : W₁ → W₂) (R : SetRel W₂ W₂) :
    relComap f R = {p : W₁ × W₁ | (f p.1, f p.2) ∈ R} := rfl

@[simp, grind =] theorem mem_relComap_iff {f : W₁ → W₂} {R : SetRel W₂ W₂} {x y : W₁} :
    (x, y) ∈ relComap f R ↔ (f x, f y) ∈ R := Iff.rfl

/-- `relComap` is monotone with respect to relation inclusion. -/
theorem relComap_mono (f : W₁ → W₂) {R₁ R₂ : SetRel W₂ W₂} (h : R₁ ⊆ R₂) :
    relComap f R₁ ⊆ relComap f R₂ := fun _ hp ↦ h hp

/-- Pullback `comapVal f V` of a $K$-indexed valuation `V : K → Set W₂` along `f : W₁ → W₂`. -/
@[expose] def comapVal (f : W₁ → W₂) (V : K → Set W₂) (k : K) : Set W₁ := f ⁻¹' V k

lemma comapVal_def (f : W₁ → W₂) (V : K → Set W₂) (k : K) : comapVal f V k = f ⁻¹' V k := rfl

@[simp, grind =] theorem mem_comapVal_iff {f : W₁ → W₂} {V : K → Set W₂} {k : K} {x : W₁} :
    x ∈ comapVal f V k ↔ f x ∈ V k := Iff.rfl

/-- Pulling back an accessibility relation and subset along an equivalence `e : W₁ ≃ W₂` commutes
with `SetRel.contingent`. -/
@[simp] theorem relComap_contingent (e : W₁ ≃ W₂) (R : SetRel W₂ W₂) (X : Set W₂) :
    (relComap e R).contingent (e ⁻¹' X) = e ⁻¹' R.contingent X := by
  ext x
  simp only [SetRel.mem_contingent_iff, mem_relComap_iff, Set.mem_preimage]
  exact ⟨fun ⟨⟨t, hxt, ht⟩, ⟨u, hxu, hu⟩⟩ ↦ ⟨⟨e t, hxt, ht⟩, ⟨e u, hxu, hu⟩⟩,
    fun ⟨⟨t, hxt, ht⟩, ⟨u, hxu, hu⟩⟩ ↦
      ⟨⟨e.symm t, by simpa using hxt, by simpa using ht⟩,
       ⟨e.symm u, by simpa using hxu, by simpa using hu⟩⟩⟩

/-- Pulling back both accessibility relations and a subset along an equivalence `e : W₁ ≃ W₂`
commutes with `rumsfeldIgnorant`. -/
@[simp] theorem relComap_rumsfeldIgnorant (e : W₁ ≃ W₂) (R Rb : SetRel W₂ W₂) (X : Set W₂) :
    rumsfeldIgnorant (relComap e R) (relComap e Rb) (e ⁻¹' X) =
      e ⁻¹' rumsfeldIgnorant R Rb X := by
  ext x
  simp only [mem_rumsfeldIgnorant_iff, relComap_contingent, mem_relComap_iff, Set.mem_preimage]
  exact ⟨fun ⟨hx, t, hxt, ht⟩ ↦ ⟨hx, e t, hxt, ht⟩,
    fun ⟨hx, t, hxt, ht⟩ ↦ ⟨hx, e.symm t, by simpa using hxt, by simpa using ht⟩⟩

/-- Pulling back a serial relation along an equivalence `e : W₁ ≃ W₂` preserves `SetRel.IsSerial`.
-/
theorem isSerial_relComap_equiv (e : W₁ ≃ W₂) {R : SetRel W₂ W₂} (h : R.IsSerial) :
    (relComap e R).IsSerial := by
  rw [SetRel.isSerial_iff] at h ⊢
  intro x
  obtain ⟨y, hxy⟩ := h (e x)
  exact ⟨e.symm y, by simpa using hxy⟩

/-- Pulling back a reflexive relation along any map `f : W₁ → W₂` preserves `SetRel.IsRefl`. -/
scoped instance isRefl_relComap (f : W₁ → W₂) (R : SetRel W₂ W₂) [R.IsRefl] :
    (relComap f R).IsRefl :=
  ⟨fun x ↦ R.refl (f x)⟩

/-- Pulling back a transitive relation along any map `f : W₁ → W₂` preserves `SetRel.IsTrans`. -/
scoped instance isTrans_relComap (f : W₁ → W₂) (R : SetRel W₂ W₂) [R.IsTrans] :
    (relComap f R).IsTrans :=
  ⟨fun _ _ _ hxy hyz ↦ R.trans hxy hyz⟩

end RelationalRumsfeldIgnorance

section SyntaxAndEmbedding
universe u

/-- Formulas of the logic of first-order ignorance and Rumsfeld ignorance ($\mathbf{IRI}$) over a
propositional-variable type $K$, generated recursively by atomic variables $p_k$, negation
$\neg\varphi$, conjunction $\varphi \land \psi$, first-order ignorance $\mathit{I}\varphi$, and
Rumsfeld ignorance $\mathit{I}^R\varphi$. -/
inductive IRIFormula (K : Type u) : Type u
  /-- Propositional variable $p_k$ for $k \in K$. -/
  | var (k : K) : IRIFormula K
  /-- Classical negation $\neg\varphi$. -/
  | neg (φ : IRIFormula K) : IRIFormula K
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : IRIFormula K) : IRIFormula K
  /-- First-order ignorance $\mathit{I}\varphi$ ("one is ignorant whether $\varphi$"). -/
  | ign (φ : IRIFormula K) : IRIFormula K
  /-- Rumsfeld ignorance $\mathit{I}^R\varphi$ ("one is Rumsfeld ignorant of $\varphi$"). -/
  | rumsIgn (φ : IRIFormula K) : IRIFormula K

namespace IRIFormula

/-- Default $\mathbf{IRI}$ formula $p_{\mathrm{default}}$ when $K$ is inhabited. -/
instance instInhabited {K : Type u} [Inhabited K] : Inhabited (IRIFormula K) := ⟨var default⟩

/-- When $K$ is nonempty, `IRIFormula K` is nontrivial ($p_k \ne \neg p_k$). -/
instance instNontrivial {K : Type u} [Nonempty K] : Nontrivial (IRIFormula K) :=
  let ⟨k⟩ := ‹Nonempty K›
  ⟨⟨var k, (var k).neg, by rintro ⟨⟩⟩⟩

variable {K : Type u}

/-- Derived disjunction $\varphi \lor \psi := \neg(\neg\varphi \land \neg\psi)$. -/
@[expose] def or (φ ψ : IRIFormula K) : IRIFormula K := (φ.neg.and ψ.neg).neg
lemma or_def (φ ψ : IRIFormula K) : φ.or ψ = (φ.neg.and ψ.neg).neg := rfl

/-- Derived material implication $\varphi \to \psi := \neg(\varphi \land \neg\psi)$. -/
@[expose] def imp (φ ψ : IRIFormula K) : IRIFormula K := (φ.and ψ.neg).neg
lemma imp_def (φ ψ : IRIFormula K) : φ.imp ψ = (φ.and ψ.neg).neg := rfl

/-- Derived material biconditional $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land
(\psi \to \varphi)$. -/
@[expose] def iff (φ ψ : IRIFormula K) : IRIFormula K := (φ.imp ψ).and (ψ.imp φ)
lemma iff_def (φ ψ : IRIFormula K) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Derived "knowing whether" modality $\mathit{Kw}\varphi := \neg\mathit{I}\varphi$. -/
@[expose] def kw (φ : IRIFormula K) : IRIFormula K := φ.ign.neg
lemma kw_def (φ : IRIFormula K) : φ.kw = φ.ign.neg := rfl

/-- Iterated first-order ignorance $\mathit{I}^n\varphi$ ($n \in \mathbb{N}$), defined by
$\mathit{I}^0\varphi = \varphi$ and $\mathit{I}^{n+1}\varphi = \mathit{I}(\mathit{I}^n\varphi)$. -/
@[expose] def ignIter : ℕ → IRIFormula K → IRIFormula K
  | 0, φ => φ
  | n + 1, φ => (ignIter n φ).ign

lemma ignIter_def (n : ℕ) (φ : IRIFormula K) :
    ignIter n φ = match n with | 0 => φ | m + 1 => (ignIter m φ).ign := by cases n <;> rfl
@[simp, grind =] theorem ignIter_zero (φ : IRIFormula K) : ignIter 0 φ = φ := rfl
@[simp, grind =] theorem ignIter_succ (n : ℕ) (φ : IRIFormula K) :
    ignIter (n + 1) φ = (ignIter n φ).ign := rfl

/-- Nonempty finite indexed conjunction $\varphi_0 \land \cdots \land \varphi_{n-1}$ of an
$n$-tuple `f : Fin n → IRIFormula K` for $0 < n$, right-associated without trailing dummy
conjuncts. -/
@[expose] def conjFin : {n : ℕ} → (0 < n) → (Fin n → IRIFormula K) → IRIFormula K
  | 0, hn, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, hn, f => f ⟨0, hn⟩
  | m + 2, hn, f => (f ⟨0, hn⟩).and (conjFin (Nat.succ_pos m) fun i ↦ f i.succ)

lemma conjFin_def {n : ℕ} (hn : 0 < n) (f : Fin n → IRIFormula K) :
    conjFin hn f = match n, hn, f with
      | 0, hn, _ => absurd hn (Nat.lt_irrefl 0)
      | 1, hn, g => g ⟨0, hn⟩
      | m + 2, hn, g => (g ⟨0, hn⟩).and (conjFin (Nat.succ_pos m) fun i ↦ g i.succ) := by
  match n with | 1 => rfl | m + 2 => rfl
@[simp, grind =] theorem conjFin_one (hn : 0 < 1) (f : Fin 1 → IRIFormula K) :
    conjFin hn f = f ⟨0, hn⟩ := rfl
@[simp, grind =] theorem conjFin_succ_succ (m : ℕ) (hn : 0 < m + 2)
    (f : Fin (m + 2) → IRIFormula K) :
    conjFin hn f = (f ⟨0, hn⟩).and (conjFin (Nat.succ_pos m) fun i ↦ f i.succ) := rfl

/-- Nonempty finite indexed disjunction $\varphi_0 \lor \cdots \lor \varphi_{n-1}$ of an
$n$-tuple `f : Fin n → IRIFormula K` for $0 < n$, right-associated without trailing dummy
disjuncts. -/
@[expose] def disjFin : {n : ℕ} → (0 < n) → (Fin n → IRIFormula K) → IRIFormula K
  | 0, hn, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, hn, f => f ⟨0, hn⟩
  | m + 2, hn, f => (f ⟨0, hn⟩).or (disjFin (Nat.succ_pos m) fun i ↦ f i.succ)

lemma disjFin_def {n : ℕ} (hn : 0 < n) (f : Fin n → IRIFormula K) :
    disjFin hn f = match n, hn, f with
      | 0, hn, _ => absurd hn (Nat.lt_irrefl 0)
      | 1, hn, g => g ⟨0, hn⟩
      | m + 2, hn, g => (g ⟨0, hn⟩).or (disjFin (Nat.succ_pos m) fun i ↦ g i.succ) := by
  match n with | 1 => rfl | m + 2 => rfl
@[simp, grind =] theorem disjFin_one (hn : 0 < 1) (f : Fin 1 → IRIFormula K) :
    disjFin hn f = f ⟨0, hn⟩ := rfl
@[simp, grind =] theorem disjFin_succ_succ (m : ℕ) (hn : 0 < m + 2)
    (f : Fin (m + 2) → IRIFormula K) :
    disjFin hn f = (f ⟨0, hn⟩).or (disjFin (Nat.succ_pos m) fun i ↦ f i.succ) := rfl

/-- Finite indexed conjunction of `f : Fin n → IRIFormula K` with fallback formula `d` when
$n = 0$, and `IRIFormula.conjFin` when $0 < n$. -/
@[expose] def conjFinOr (d : IRIFormula K) : {n : ℕ} → (Fin n → IRIFormula K) → IRIFormula K
  | 0, _ => d
  | m + 1, f => conjFin (Nat.succ_pos m) f

lemma conjFinOr_def (d : IRIFormula K) {n : ℕ} (f : Fin n → IRIFormula K) :
    conjFinOr d f = match n, f with | 0, _ => d | m + 1, g => conjFin (Nat.succ_pos m) g := by
  cases n <;> rfl
@[simp, grind =] theorem conjFinOr_zero (d : IRIFormula K) (f : Fin 0 → IRIFormula K) :
    conjFinOr d f = d := rfl
@[simp, grind =] theorem conjFinOr_succ (d : IRIFormula K) (m : ℕ)
    (f : Fin (m + 1) → IRIFormula K) :
    conjFinOr d f = conjFin (Nat.succ_pos m) f := rfl

/-- For positive arity $0 < n$, `IRIFormula.conjFinOr d f` coincides with `IRIFormula.conjFin hn f`.
-/
theorem conjFinOr_of_pos (d : IRIFormula K) {n : ℕ} (hn : 0 < n) (f : Fin n → IRIFormula K) :
    conjFinOr d f = conjFin hn f := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m => rfl

end IRIFormula

section FragmentEmbedding
variable {K : Type u}

/-- Canonical syntactic embedding of the first-order ignorance / contingency fragment
$\mathcal{L}(\mathit{I})$ (`ContingencyFormula K`) into `IRIFormula K`, identifying $\nabla$ with
$\mathit{I}$ and omitting $\mathit{I}^R$. -/
@[expose] def toIRIFormula : ContingencyFormula K → IRIFormula K
  | .var k => .var k
  | .neg φ => (toIRIFormula φ).neg
  | .and φ ψ => (toIRIFormula φ).and (toIRIFormula ψ)
  | .cont φ => (toIRIFormula φ).ign

lemma toIRIFormula_def (φ : ContingencyFormula K) :
    toIRIFormula φ = match φ with
      | .var k => .var k | .neg ψ => (toIRIFormula ψ).neg
      | .and ψ χ => (toIRIFormula ψ).and (toIRIFormula χ)
      | .cont ψ => (toIRIFormula ψ).ign := by
  cases φ <;> rfl

@[simp, grind =] theorem toIRIFormula_var (k : K) :
    toIRIFormula (.var k : ContingencyFormula K) = .var k := rfl
@[simp, grind =] theorem toIRIFormula_neg (φ : ContingencyFormula K) :
    toIRIFormula φ.neg = (toIRIFormula φ).neg := rfl
@[simp, grind =] theorem toIRIFormula_and (φ ψ : ContingencyFormula K) :
    toIRIFormula (φ.and ψ) = (toIRIFormula φ).and (toIRIFormula ψ) := rfl
@[simp, grind =] theorem toIRIFormula_cont (φ : ContingencyFormula K) :
    toIRIFormula φ.cont = (toIRIFormula φ).ign := rfl
@[simp, grind =] theorem toIRIFormula_or (φ ψ : ContingencyFormula K) :
    toIRIFormula (φ.or ψ) = (toIRIFormula φ).or (toIRIFormula ψ) := by
  rw [ContingencyFormula.or_def, IRIFormula.or_def]; rfl
@[simp, grind =] theorem toIRIFormula_imp (φ ψ : ContingencyFormula K) :
    toIRIFormula (φ.imp ψ) = (toIRIFormula φ).imp (toIRIFormula ψ) := by
  rw [ContingencyFormula.imp_def, IRIFormula.imp_def]; rfl
@[simp, grind =] theorem toIRIFormula_iff (φ ψ : ContingencyFormula K) :
    toIRIFormula (φ.iff ψ) = (toIRIFormula φ).iff (toIRIFormula ψ) := by
  rw [ContingencyFormula.iff_def, IRIFormula.iff_def, toIRIFormula_and, toIRIFormula_imp,
    toIRIFormula_imp]
@[simp, grind =] theorem toIRIFormula_nonCont (φ : ContingencyFormula K) :
    toIRIFormula φ.nonCont = (toIRIFormula φ).kw := by
  rw [ContingencyFormula.nonCont_def, IRIFormula.kw_def, toIRIFormula_neg, toIRIFormula_cont]
@[simp, grind =] theorem toIRIFormula_contIter (n : ℕ) (φ : ContingencyFormula K) :
    toIRIFormula (ContingencyFormula.contIter n φ) = IRIFormula.ignIter n (toIRIFormula φ) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [ContingencyFormula.contIter_succ, IRIFormula.ignIter_succ, toIRIFormula_cont, ih]

/-- The fragment embedding `toIRIFormula` is injective. -/
theorem toIRIFormula_injective : Function.Injective (@toIRIFormula K) := by
  intro φ
  induction φ with
  | var k =>
    intro ψ h
    cases ψ <;> simp only [toIRIFormula_var, toIRIFormula_neg, toIRIFormula_and,
      toIRIFormula_cont, IRIFormula.var.injEq, reduceCtorEq] at h
    exact congrArg ContingencyFormula.var h
  | neg φ ih =>
    intro ψ h
    cases ψ <;> simp only [toIRIFormula_var, toIRIFormula_neg, toIRIFormula_and,
      toIRIFormula_cont, IRIFormula.neg.injEq, reduceCtorEq] at h
    exact congrArg ContingencyFormula.neg (ih h)
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h
    cases ψ <;> simp only [toIRIFormula_var, toIRIFormula_neg, toIRIFormula_and,
      toIRIFormula_cont, IRIFormula.and.injEq, reduceCtorEq] at h
    exact congrArg₂ ContingencyFormula.and (ih₁ h.1) (ih₂ h.2)
  | cont φ ih =>
    intro ψ h
    cases ψ <;> simp only [toIRIFormula_var, toIRIFormula_neg, toIRIFormula_and,
      toIRIFormula_cont, IRIFormula.ign.injEq, reduceCtorEq] at h
    exact congrArg ContingencyFormula.cont (ih h)

end FragmentEmbedding
end SyntaxAndEmbedding

section BiRelationalSemantics
universe u w w₁ w₂

namespace IRIFormula

section PointedAndFrameSemantics
variable {K : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Bi-relational truth set $\llbracket \varphi \rrbracket_{R, R^\bullet, V} \subseteq W$ of an
$\mathbf{IRI}$ formula $\varphi$ in a bi-model $(W, R, R^\bullet, V)$. -/
@[expose] def truthSet (R Rb : SetRel W W) (V : K → Set W) : IRIFormula K → Set W
  | .var k => V k
  | .neg φ => (truthSet R Rb V φ)ᶜ
  | .and φ ψ => truthSet R Rb V φ ∩ truthSet R Rb V ψ
  | .ign φ => R.contingent (truthSet R Rb V φ)
  | .rumsIgn φ => rumsfeldIgnorant R Rb (truthSet R Rb V φ)

lemma truthSet_def (R Rb : SetRel W W) (V : K → Set W) (φ : IRIFormula K) :
    φ.truthSet R Rb V = match φ with
      | .var k => V k | .neg ψ => (ψ.truthSet R Rb V)ᶜ
      | .and ψ χ => ψ.truthSet R Rb V ∩ χ.truthSet R Rb V
      | .ign ψ => R.contingent (ψ.truthSet R Rb V)
      | .rumsIgn ψ => rumsfeldIgnorant R Rb (ψ.truthSet R Rb V) := by cases φ <;> rfl

@[simp, grind =] theorem truthSet_var (R Rb : SetRel W W) (V : K → Set W) (k : K) :
    (var k).truthSet R Rb V = V k := rfl
@[simp, grind =] theorem truthSet_neg (R Rb : SetRel W W) (V : K → Set W) (φ : IRIFormula K) :
    φ.neg.truthSet R Rb V = (φ.truthSet R Rb V)ᶜ := rfl
@[simp, grind =] theorem truthSet_and (R Rb : SetRel W W) (V : K → Set W) (φ ψ : IRIFormula K) :
    (φ.and ψ).truthSet R Rb V = φ.truthSet R Rb V ∩ ψ.truthSet R Rb V := rfl
@[simp, grind =] theorem truthSet_or (R Rb : SetRel W W) (V : K → Set W) (φ ψ : IRIFormula K) :
    (φ.or ψ).truthSet R Rb V = φ.truthSet R Rb V ∪ ψ.truthSet R Rb V := by ext s; simp [or_def]
@[simp, grind =] theorem truthSet_imp (R Rb : SetRel W W) (V : K → Set W) (φ ψ : IRIFormula K) :
    (φ.imp ψ).truthSet R Rb V = (φ.truthSet R Rb V)ᶜ ∪ ψ.truthSet R Rb V := by ext s; simp [imp_def]
@[simp, grind =] theorem truthSet_iff (R Rb : SetRel W W) (V : K → Set W) (φ ψ : IRIFormula K) :
    (φ.iff ψ).truthSet R Rb V = {s : W | s ∈ φ.truthSet R Rb V ↔ s ∈ ψ.truthSet R Rb V} := by
  ext s
  simp only [iff_def, truthSet_and, truthSet_imp, Set.mem_inter_iff, Set.mem_union,
    Set.mem_compl_iff, Set.mem_ofPred_eq]
  tauto
@[simp, grind =] theorem truthSet_ign (R Rb : SetRel W W) (V : K → Set W) (φ : IRIFormula K) :
    φ.ign.truthSet R Rb V = R.contingent (φ.truthSet R Rb V) := rfl
@[simp, grind =] theorem truthSet_kw (R Rb : SetRel W W) (V : K → Set W) (φ : IRIFormula K) :
    φ.kw.truthSet R Rb V = (R.contingent (φ.truthSet R Rb V))ᶜ := rfl
@[simp, grind =] theorem truthSet_rumsIgn (R Rb : SetRel W W) (V : K → Set W) (φ : IRIFormula K) :
    φ.rumsIgn.truthSet R Rb V = rumsfeldIgnorant R Rb (φ.truthSet R Rb V) := rfl
@[simp, grind =] theorem truthSet_ignIter (R Rb : SetRel W W) (V : K → Set W) (n : ℕ)
    (φ : IRIFormula K) :
    (ignIter n φ).truthSet R Rb V = (R.contingent)^[n] (φ.truthSet R Rb V) := by
  induction n with
  | zero => rfl
  | succ m ih => rw [ignIter_succ, truthSet_ign, ih, Function.iterate_succ_apply']

@[simp, grind =] theorem truthSet_conjFin {n : ℕ} (hn : 0 < n) (f : Fin n → IRIFormula K)
    (R Rb : SetRel W W) (V : K → Set W) :
    (conjFin hn f).truthSet R Rb V = ⋂ i : Fin n, (f i).truthSet R Rb V := by
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k ih =>
    cases k with
    | zero =>
      ext s; simp only [conjFin_one, Set.mem_iInter]
      exact ⟨fun hs i ↦ (Fin.ext (Nat.lt_one_iff.mp i.isLt) : i = ⟨0, hn⟩).symm ▸ hs,
        fun hs ↦ hs ⟨0, hn⟩⟩
    | succ m =>
      ext s
      simp only [conjFin_succ_succ, truthSet_and, ih (Nat.succ_pos m), Set.mem_inter_iff,
        Set.mem_iInter, Fin.forall_fin_succ]
      rfl

@[simp, grind =] theorem truthSet_disjFin {n : ℕ} (hn : 0 < n) (f : Fin n → IRIFormula K)
    (R Rb : SetRel W W) (V : K → Set W) :
    (disjFin hn f).truthSet R Rb V = ⋃ i : Fin n, (f i).truthSet R Rb V := by
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k ih =>
    cases k with
    | zero =>
      ext s; simp only [disjFin_one, Set.mem_iUnion]
      exact ⟨fun hs ↦ ⟨⟨0, hn⟩, hs⟩,
        fun ⟨i, hi⟩ ↦ (Fin.ext (Nat.lt_one_iff.mp i.isLt) : i = ⟨0, hn⟩) ▸ hi⟩
    | succ m =>
      ext s
      simp only [disjFin_succ_succ, truthSet_or, ih (Nat.succ_pos m), Set.mem_union,
        Set.mem_iUnion, Fin.exists_fin_succ]
      rfl

@[simp, grind =] theorem truthSet_conjFinOr (d : IRIFormula K) {n : ℕ} (f : Fin n → IRIFormula K)
    (R Rb : SetRel W W) (V : K → Set W) :
    (conjFinOr d f).truthSet R Rb V =
      {s : W | (n = 0 → s ∈ d.truthSet R Rb V) ∧ ∀ i : Fin n, s ∈ (f i).truthSet R Rb V} := by
  cases n <;> { ext s; simp }

/-- Bi-relational satisfaction $(W, R, R^\bullet, V), s \models \varphi$, defined as membership in
`φ.truthSet R Rb V`. -/
@[expose] def Satisfies (R Rb : SetRel W W) (V : K → Set W) (s : W) (φ : IRIFormula K) : Prop :=
  s ∈ φ.truthSet R Rb V
lemma satisfies_def (R Rb : SetRel W W) (V : K → Set W) (s : W) (φ : IRIFormula K) :
    φ.Satisfies R Rb V s = (s ∈ φ.truthSet R Rb V) := rfl
lemma satisfies_iff_mem_truthSet {R Rb : SetRel W W} {V : K → Set W} {s : W}
    {φ : IRIFormula K} : φ.Satisfies R Rb V s ↔ s ∈ φ.truthSet R Rb V := Iff.rfl

@[simp, grind =] theorem satisfies_var {R Rb : SetRel W W} {V : K → Set W} {s : W} {k : K} :
    (var k).Satisfies R Rb V s ↔ s ∈ V k := Iff.rfl
@[simp, grind =] theorem satisfies_neg {R Rb : SetRel W W} {V : K → Set W} {s : W}
    {φ : IRIFormula K} : φ.neg.Satisfies R Rb V s ↔ ¬ φ.Satisfies R Rb V s := Iff.rfl
@[simp, grind =] theorem satisfies_and {R Rb : SetRel W W} {V : K → Set W} {s : W}
    {φ ψ : IRIFormula K} :
    (φ.and ψ).Satisfies R Rb V s ↔ φ.Satisfies R Rb V s ∧ ψ.Satisfies R Rb V s := Iff.rfl
@[simp, grind =] theorem satisfies_or {R Rb : SetRel W W} {V : K → Set W} {s : W}
    {φ ψ : IRIFormula K} :
    (φ.or ψ).Satisfies R Rb V s ↔ φ.Satisfies R Rb V s ∨ ψ.Satisfies R Rb V s := by
  simp [satisfies_def]
@[simp, grind =] theorem satisfies_imp {R Rb : SetRel W W} {V : K → Set W} {s : W}
    {φ ψ : IRIFormula K} :
    (φ.imp ψ).Satisfies R Rb V s ↔ (φ.Satisfies R Rb V s → ψ.Satisfies R Rb V s) := by
  simp [satisfies_def, imp_iff_not_or]
@[simp, grind =] theorem satisfies_iff {R Rb : SetRel W W} {V : K → Set W} {s : W}
    {φ ψ : IRIFormula K} :
    (φ.iff ψ).Satisfies R Rb V s ↔ (φ.Satisfies R Rb V s ↔ ψ.Satisfies R Rb V s) := by
  simp [satisfies_def]
@[simp, grind =] theorem satisfies_ign {R Rb : SetRel W W} {V : K → Set W} {s : W}
    {φ : IRIFormula K} :
    φ.ign.Satisfies R Rb V s ↔
      (∃ t : W, (s, t) ∈ R ∧ φ.Satisfies R Rb V t) ∧
        (∃ u : W, (s, u) ∈ R ∧ ¬ φ.Satisfies R Rb V u) := Iff.rfl
@[simp, grind =] theorem satisfies_kw {R Rb : SetRel W W} {V : K → Set W} {s : W}
    {φ : IRIFormula K} : φ.kw.Satisfies R Rb V s ↔ ¬ φ.ign.Satisfies R Rb V s := Iff.rfl

/-- Pairwise successor-agreement characterization of $\mathit{Kw}\varphi$: all $R$-successors of
$s$ agree on $\varphi$. -/
theorem satisfies_kw_iff_forall_iff {R Rb : SetRel W W} {V : K → Set W} {s : W}
    {φ : IRIFormula K} :
    φ.kw.Satisfies R Rb V s ↔
      ∀ t₁ t₂ : W, (s, t₁) ∈ R → (s, t₂) ∈ R →
        (φ.Satisfies R Rb V t₁ ↔ φ.Satisfies R Rb V t₂) := by
  simp only [satisfies_kw, satisfies_ign]
  exact ⟨fun h t₁ t₂ ht₁ ht₂ ↦
    ⟨fun h₁ ↦ Classical.byContradiction fun h₂ ↦ h ⟨⟨t₁, ht₁, h₁⟩, ⟨t₂, ht₂, h₂⟩⟩,
     fun h₂ ↦ Classical.byContradiction fun h₁ ↦ h ⟨⟨t₂, ht₂, h₂⟩, ⟨t₁, ht₁, h₁⟩⟩⟩,
    fun h ⟨⟨t₁, ht₁, h₁⟩, ⟨t₂, ht₂, h₂⟩⟩ ↦ h₂ ((h t₁ t₂ ht₁ ht₂).mp h₁)⟩

@[simp, grind =] theorem satisfies_rumsIgn {R Rb : SetRel W W} {V : K → Set W} {s : W}
    {φ : IRIFormula K} :
    φ.rumsIgn.Satisfies R Rb V s ↔
      φ.ign.Satisfies R Rb V s ∧ ∃ t : W, (s, t) ∈ Rb ∧ ¬ φ.ign.Satisfies R Rb V t := Iff.rfl
@[simp, grind =] theorem satisfies_ignIter {R Rb : SetRel W W} {V : K → Set W} {s : W} {n : ℕ}
    {φ : IRIFormula K} :
    (ignIter n φ).Satisfies R Rb V s ↔ s ∈ (R.contingent)^[n] (φ.truthSet R Rb V) := by
  rw [satisfies_def, truthSet_ignIter]
@[simp, grind =] theorem satisfies_conjFin {R Rb : SetRel W W} {V : K → Set W} {s : W}
    {n : ℕ} {hn : 0 < n} {f : Fin n → IRIFormula K} :
    (conjFin hn f).Satisfies R Rb V s ↔ ∀ i : Fin n, (f i).Satisfies R Rb V s := by
  simp [satisfies_def]
@[simp, grind =] theorem satisfies_disjFin {R Rb : SetRel W W} {V : K → Set W} {s : W}
    {n : ℕ} {hn : 0 < n} {f : Fin n → IRIFormula K} :
    (disjFin hn f).Satisfies R Rb V s ↔ ∃ i : Fin n, (f i).Satisfies R Rb V s := by
  simp [satisfies_def]
@[simp, grind =] theorem satisfies_conjFinOr {R Rb : SetRel W W} {V : K → Set W} {s : W}
    {d : IRIFormula K} {n : ℕ} {f : Fin n → IRIFormula K} :
    (conjFinOr d f).Satisfies R Rb V s ↔
      (n = 0 → d.Satisfies R Rb V s) ∧ ∀ i : Fin n, (f i).Satisfies R Rb V s := by
  simp [satisfies_def]

/-- Humberstone's endpoint reflexivization of $R$ preserves the bi-relational truth set of every
$\mathbf{IRI}$ formula. -/
@[simp] theorem truthSet_reflexivizeEndpoints (R Rb : SetRel W W) (V : K → Set W)
    (φ : IRIFormula K) :
    φ.truthSet R.reflexivizeEndpoints Rb V = φ.truthSet R Rb V := by
  induction φ with
  | var _ => rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ign _ ih => simp [ih]
  | rumsIgn _ ih => simp [ih]

/-- Humberstone's endpoint reflexivization of $R$ preserves and reflects bi-relational satisfaction
at every state. -/
@[simp, grind =] theorem satisfies_reflexivizeEndpoints_iff {R Rb : SetRel W W} {V : K → Set W}
    {s : W} {φ : IRIFormula K} :
    φ.Satisfies R.reflexivizeEndpoints Rb V s ↔ φ.Satisfies R Rb V s := by
  rw [satisfies_def, truthSet_reflexivizeEndpoints, ← satisfies_def]

/-- Pulling back a bi-model along an equivalence `e : W₁ ≃ W₂` commutes with `IRIFormula.truthSet`.
-/
@[simp] theorem truthSet_equiv (e : W₁ ≃ W₂) (R Rb : SetRel W₂ W₂) (V : K → Set W₂)
    (φ : IRIFormula K) :
    φ.truthSet (relComap e R) (relComap e Rb) (comapVal e V) = e ⁻¹' φ.truthSet R Rb V := by
  induction φ with
  | var _ => rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | ign _ ih => simp [ih]
  | rumsIgn _ ih => simp [ih]

/-- Bi-relational satisfaction is preserved and reflected under pullback along any equivalence
`e : W₁ ≃ W₂` of state spaces. -/
@[simp, grind =] theorem satisfies_equiv_iff (e : W₁ ≃ W₂) (R Rb : SetRel W₂ W₂)
    (V : K → Set W₂) (s : W₁) (φ : IRIFormula K) :
    φ.Satisfies (relComap e R) (relComap e Rb) (comapVal e V) s ↔ φ.Satisfies R Rb V (e s) := by
  rw [satisfies_def, truthSet_equiv, Set.mem_preimage, ← satisfies_def]

/-- Relational-isomorphism form of equivalence transport for `IRIFormula.Satisfies` along a
bijection `e : W₁ ≃ W₂`. -/
theorem satisfies_iff_of_equiv (e : W₁ ≃ W₂) {R₁ Rb₁ : SetRel W₁ W₁} {V₁ : K → Set W₁}
    {R₂ Rb₂ : SetRel W₂ W₂} {V₂ : K → Set W₂}
    (hR : ∀ x y : W₁, (x, y) ∈ R₁ ↔ (e x, e y) ∈ R₂)
    (hRb : ∀ x y : W₁, (x, y) ∈ Rb₁ ↔ (e x, e y) ∈ Rb₂)
    (hV : ∀ (k : K) (x : W₁), x ∈ V₁ k ↔ e x ∈ V₂ k)
    (s : W₁) (φ : IRIFormula K) :
    φ.Satisfies R₁ Rb₁ V₁ s ↔ φ.Satisfies R₂ Rb₂ V₂ (e s) := by
  have hRe : R₁ = relComap e R₂ := by ext ⟨x, y⟩; exact hR x y
  have hRbe : Rb₁ = relComap e Rb₂ := by ext ⟨x, y⟩; exact hRb x y
  have hVe : V₁ = comapVal e V₂ := by funext k; ext x; exact hV k x
  rw [hRe, hRbe, hVe, satisfies_equiv_iff]

/-- Pointed satisfaction of a set of $\mathbf{IRI}$ formulas $\Gamma$ in a bi-model
$(W, R, R^\bullet, V)$ at state $s$: every $\varphi \in \Gamma$ holds at $s$. -/
@[expose] def SatisfiesSet (R Rb : SetRel W W) (V : K → Set W) (s : W)
    (Γ : Set (IRIFormula K)) : Prop :=
  ∀ φ ∈ Γ, φ.Satisfies R Rb V s
lemma satisfiesSet_def (R Rb : SetRel W W) (V : K → Set W) (s : W) (Γ : Set (IRIFormula K)) :
    SatisfiesSet R Rb V s Γ = ∀ φ ∈ Γ, φ.Satisfies R Rb V s := rfl
@[simp, grind =] theorem satisfiesSet_iff {R Rb : SetRel W W} {V : K → Set W} {s : W}
    {Γ : Set (IRIFormula K)} :
    SatisfiesSet R Rb V s Γ ↔ ∀ φ ∈ Γ, φ.Satisfies R Rb V s := Iff.rfl

/-- The empty formula set is satisfied at every state of any bi-model. -/
theorem satisfiesSet_empty (R Rb : SetRel W W) (V : K → Set W) (s : W) :
    SatisfiesSet R Rb V s (∅ : Set (IRIFormula K)) := by simp

/-- Singleton set satisfaction reduces to single-formula satisfaction. -/
theorem satisfiesSet_singleton {R Rb : SetRel W W} {V : K → Set W} {s : W}
    {φ : IRIFormula K} : SatisfiesSet R Rb V s {φ} ↔ φ.Satisfies R Rb V s := by simp

/-- Satisfaction of `insert φ Γ` splits into satisfaction of `φ` and `Γ`. -/
theorem satisfiesSet_insert {R Rb : SetRel W W} {V : K → Set W} {s : W}
    {φ : IRIFormula K} {Γ : Set (IRIFormula K)} :
    SatisfiesSet R Rb V s (insert φ Γ) ↔
      φ.Satisfies R Rb V s ∧ SatisfiesSet R Rb V s Γ := by simp

/-- Preimage transport of `SatisfiesSet` along an equivalence of world carriers. -/
theorem satisfiesSet_equiv_iff (e : W₁ ≃ W₂) (R Rb : SetRel W₂ W₂)
    (V : K → Set W₂) (s : W₁) (Γ : Set (IRIFormula K)) :
    SatisfiesSet (relComap e R) (relComap e Rb) (comapVal e V) s Γ ↔
      SatisfiesSet R Rb V (e s) Γ := by simp

/-- Bi-model validity $(W, R, R^\bullet, V) \models \varphi$: $\varphi$ holds at every state
$s \in W$. -/
@[expose] def ValidInBiModel (R Rb : SetRel W W) (V : K → Set W) (φ : IRIFormula K) : Prop :=
  ∀ s : W, φ.Satisfies R Rb V s
lemma validInBiModel_def (R Rb : SetRel W W) (V : K → Set W) (φ : IRIFormula K) :
    φ.ValidInBiModel R Rb V = ∀ s : W, φ.Satisfies R Rb V s := rfl
@[simp, grind =] theorem validInBiModel_iff {R Rb : SetRel W W} {V : K → Set W}
    {φ : IRIFormula K} : φ.ValidInBiModel R Rb V ↔ ∀ s : W, φ.Satisfies R Rb V s := Iff.rfl

/-- Bi-model validity holds if and only if $\llbracket \varphi \rrbracket_{R, R^\bullet, V} = W$.
-/
theorem validInBiModel_iff_truthSet_eq_univ {R Rb : SetRel W W} {V : K → Set W}
    {φ : IRIFormula K} : φ.ValidInBiModel R Rb V ↔ φ.truthSet R Rb V = Set.univ := by
  simp [Set.eq_univ_iff_forall, satisfies_iff_mem_truthSet]

/-- Modus ponens for bi-model validity. -/
theorem ValidInBiModel.mp {R Rb : SetRel W W} {V : K → Set W} {φ ψ : IRIFormula K}
    (himp : (φ.imp ψ).ValidInBiModel R Rb V) (hφ : φ.ValidInBiModel R Rb V) :
    ψ.ValidInBiModel R Rb V := fun s ↦ satisfies_imp.mp (himp s) (hφ s)

/-- Replacement of equivalents under first-order ignorance $\mathit{I}$ for bi-model validity. -/
theorem ValidInBiModel.ign_iff {R Rb : SetRel W W} {V : K → Set W} {φ ψ : IRIFormula K}
    (h : (φ.iff ψ).ValidInBiModel R Rb V) : (φ.ign.iff ψ.ign).ValidInBiModel R Rb V := by
  have heq : φ.truthSet R Rb V = ψ.truthSet R Rb V := by ext s; exact satisfies_iff.mp (h s)
  intro s
  rw [satisfies_iff, satisfies_iff_mem_truthSet, satisfies_iff_mem_truthSet, truthSet_ign,
    truthSet_ign, heq]

/-- Replacement of equivalents under Rumsfeld ignorance $\mathit{I}^R$ for bi-model validity. -/
theorem ValidInBiModel.rumsIgn_iff {R Rb : SetRel W W} {V : K → Set W} {φ ψ : IRIFormula K}
    (h : (φ.iff ψ).ValidInBiModel R Rb V) : (φ.rumsIgn.iff ψ.rumsIgn).ValidInBiModel R Rb V := by
  have heq : φ.truthSet R Rb V = ψ.truthSet R Rb V := by ext s; exact satisfies_iff.mp (h s)
  intro s
  rw [satisfies_iff, satisfies_iff_mem_truthSet, satisfies_iff_mem_truthSet, truthSet_rumsIgn,
    truthSet_rumsIgn, heq]

/-- Bi-frame validity $(W, R, R^\bullet) \models \varphi$: $\varphi$ is valid in
$(W, R, R^\bullet, V)$ for every valuation $V : K \to \mathcal{P}(W)$. -/
@[expose] def ValidOnBiFrame (R Rb : SetRel W W) (φ : IRIFormula K) : Prop :=
  ∀ V : K → Set W, φ.ValidInBiModel R Rb V
lemma validOnBiFrame_def (R Rb : SetRel W W) (φ : IRIFormula K) :
    φ.ValidOnBiFrame R Rb = ∀ V : K → Set W, φ.ValidInBiModel R Rb V := rfl
@[simp, grind =] theorem validOnBiFrame_iff {R Rb : SetRel W W} {φ : IRIFormula K} :
    φ.ValidOnBiFrame R Rb ↔ ∀ (V : K → Set W) (s : W), φ.Satisfies R Rb V s := Iff.rfl

/-- Modus ponens for bi-frame validity. -/
theorem ValidOnBiFrame.mp {R Rb : SetRel W W} {φ ψ : IRIFormula K}
    (himp : (φ.imp ψ).ValidOnBiFrame R Rb) (hφ : φ.ValidOnBiFrame R Rb) :
    ψ.ValidOnBiFrame R Rb := fun V ↦ (himp V).mp (hφ V)

/-- Replacement of equivalents under $\mathit{I}$ for bi-frame validity. -/
theorem ValidOnBiFrame.ign_iff {R Rb : SetRel W W} {φ ψ : IRIFormula K}
    (h : (φ.iff ψ).ValidOnBiFrame R Rb) : (φ.ign.iff ψ.ign).ValidOnBiFrame R Rb :=
  fun V ↦ (h V).ign_iff

/-- Replacement of equivalents under $\mathit{I}^R$ for bi-frame validity. -/
theorem ValidOnBiFrame.rumsIgn_iff {R Rb : SetRel W W} {φ ψ : IRIFormula K}
    (h : (φ.iff ψ).ValidOnBiFrame R Rb) : (φ.rumsIgn.iff ψ.rumsIgn).ValidOnBiFrame R Rb :=
  fun V ↦ (h V).rumsIgn_iff

/-- Bi-frame validity is invariant under Humberstone's endpoint reflexivization of $R$. -/
@[grind =] theorem validOnBiFrame_reflexivizeEndpoints_iff {R Rb : SetRel W W}
    {φ : IRIFormula K} :
    φ.ValidOnBiFrame R.reflexivizeEndpoints Rb ↔ φ.ValidOnBiFrame R Rb := by
  simp only [validOnBiFrame_iff, satisfies_reflexivizeEndpoints_iff]

/-- Bi-frame validity is preserved and reflected under pullback along any equivalence
`e : W₁ ≃ W₂`. -/
theorem validOnBiFrame_equiv_iff (e : W₁ ≃ W₂) (R Rb : SetRel W₂ W₂) (φ : IRIFormula K) :
    φ.ValidOnBiFrame (relComap e R) (relComap e Rb) ↔ φ.ValidOnBiFrame R Rb := by
  refine ⟨fun h V₂ s₂ ↦ ?_, fun h V₁ s₁ ↦ ?_⟩
  · simpa using (satisfies_equiv_iff e R Rb V₂ (e.symm s₂) φ).mp
      (h (comapVal e V₂) (e.symm s₂))
  · have hV₁ : V₁ = comapVal e (comapVal e.symm V₁) := by funext k; ext x; simp
    rw [hV₁, satisfies_equiv_iff]
    exact h (comapVal e.symm V₁) (e s₁)

end PointedAndFrameSemantics

section ClassValiditiesAndEntailments
variable {K : Type u}

/-- Bi-relational satisfiability in universe `w`: there exists a pointed bi-model
$(W, R, R^\bullet, V, s)$ with $W : \mathrm{Type}\ w$ satisfying $\varphi$. -/
@[expose] def SatisfiableBi (φ : IRIFormula K) : Prop :=
  ∃ (W : Type w) (R Rb : SetRel W W) (V : K → Set W) (s : W), φ.Satisfies R Rb V s
lemma satisfiableBi_def (φ : IRIFormula K) :
    SatisfiableBi.{u, w} φ =
      ∃ (W : Type w) (R Rb : SetRel W W) (V : K → Set W) (s : W), φ.Satisfies R Rb V s := rfl
@[simp, grind =] theorem satisfiableBi_iff {φ : IRIFormula K} :
    SatisfiableBi.{u, w} φ ↔
      ∃ (W : Type w) (R Rb : SetRel W W) (V : K → Set W) (s : W), φ.Satisfies R Rb V s := Iff.rfl

/-- Validity of $\varphi$ over the class of all nonempty bi-frames $(W, R, R^\bullet)$ in universe
`w`. -/
@[expose] def ValidOverAllBiFrames (φ : IRIFormula K) : Prop :=
  ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W), φ.ValidOnBiFrame R Rb
lemma validOverAllBiFrames_def (φ : IRIFormula K) :
    ValidOverAllBiFrames.{u, w} φ =
      ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W), φ.ValidOnBiFrame R Rb := rfl
@[simp, grind =] theorem validOverAllBiFrames_iff {φ : IRIFormula K} :
    ValidOverAllBiFrames.{u, w} φ ↔
      ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W), φ.ValidOnBiFrame R Rb := Iff.rfl

/-- Validity of $\varphi$ over the class of all proper bi-frames ($R \subseteq R^\bullet$) on
nonempty carriers in universe `w`. -/
@[expose] def ValidOverProperBiFrames (φ : IRIFormula K) : Prop :=
  ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W), R ⊆ Rb → φ.ValidOnBiFrame R Rb
lemma validOverProperBiFrames_def (φ : IRIFormula K) :
    ValidOverProperBiFrames.{u, w} φ =
      ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W), R ⊆ Rb → φ.ValidOnBiFrame R Rb := rfl
@[simp, grind =] theorem validOverProperBiFrames_iff {φ : IRIFormula K} :
    ValidOverProperBiFrames.{u, w} φ ↔
      ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W), R ⊆ Rb → φ.ValidOnBiFrame R Rb := Iff.rfl

/-- Validity of $\varphi$ over the class of all bi-frames satisfying the reverse inclusion
$R^\bullet \subseteq R$ on nonempty carriers in universe `w`. -/
@[expose] def ValidOverRevProperBiFrames (φ : IRIFormula K) : Prop :=
  ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W), Rb ⊆ R → φ.ValidOnBiFrame R Rb
lemma validOverRevProperBiFrames_def (φ : IRIFormula K) :
    ValidOverRevProperBiFrames.{u, w} φ =
      ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W), Rb ⊆ R → φ.ValidOnBiFrame R Rb := rfl
@[simp, grind =] theorem validOverRevProperBiFrames_iff {φ : IRIFormula K} :
    ValidOverRevProperBiFrames.{u, w} φ ↔
      ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W), Rb ⊆ R → φ.ValidOnBiFrame R Rb := Iff.rfl

/-- Validity of $\varphi$ over the class of all serial proper bi-frames ($R \subseteq R^\bullet$
with both $R$ and $R^\bullet$ serial) on nonempty carriers in universe `w`. -/
@[expose] def ValidOverSerialProperBiFrames (φ : IRIFormula K) : Prop :=
  ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W),
    R ⊆ Rb → R.IsSerial → Rb.IsSerial → φ.ValidOnBiFrame R Rb
lemma validOverSerialProperBiFrames_def (φ : IRIFormula K) :
    ValidOverSerialProperBiFrames.{u, w} φ =
      ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W),
        R ⊆ Rb → R.IsSerial → Rb.IsSerial → φ.ValidOnBiFrame R Rb := rfl
@[simp, grind =] theorem validOverSerialProperBiFrames_iff {φ : IRIFormula K} :
    ValidOverSerialProperBiFrames.{u, w} φ ↔
      ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W),
        R ⊆ Rb → R.IsSerial → Rb.IsSerial → φ.ValidOnBiFrame R Rb := Iff.rfl

/-- Validity of $\varphi$ over the class of all reflexive bi-frames (both $R$ and $R^\bullet$
reflexive) on nonempty carriers in universe `w`. -/
@[expose] def ValidOverReflBiFrames (φ : IRIFormula K) : Prop :=
  ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W) [R.IsRefl] [Rb.IsRefl], φ.ValidOnBiFrame R Rb
lemma validOverReflBiFrames_def (φ : IRIFormula K) :
    ValidOverReflBiFrames.{u, w} φ =
      ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W) [R.IsRefl] [Rb.IsRefl],
        φ.ValidOnBiFrame R Rb := rfl
@[simp, grind =] theorem validOverReflBiFrames_iff {φ : IRIFormula K} :
    ValidOverReflBiFrames.{u, w} φ ↔
      ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W) [R.IsRefl] [Rb.IsRefl],
        φ.ValidOnBiFrame R Rb := Iff.rfl

/-- Validity of $\varphi$ over the class of all reflexive proper bi-frames ($R \subseteq R^\bullet$
with both $R$ and $R^\bullet$ reflexive) on nonempty carriers in universe `w`. -/
@[expose] def ValidOverReflProperBiFrames (φ : IRIFormula K) : Prop :=
  ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W) [R.IsRefl] [Rb.IsRefl],
    R ⊆ Rb → φ.ValidOnBiFrame R Rb
lemma validOverReflProperBiFrames_def (φ : IRIFormula K) :
    ValidOverReflProperBiFrames.{u, w} φ =
      ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W) [R.IsRefl] [Rb.IsRefl],
        R ⊆ Rb → φ.ValidOnBiFrame R Rb := rfl
@[simp, grind =] theorem validOverReflProperBiFrames_iff {φ : IRIFormula K} :
    ValidOverReflProperBiFrames.{u, w} φ ↔
      ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W) [R.IsRefl] [Rb.IsRefl],
        R ⊆ Rb → φ.ValidOnBiFrame R Rb := Iff.rfl

/-- Validity of $\varphi$ over the class of all $\mathbf{S4}$ proper bi-frames
($R \subseteq R^\bullet$ with both $R$ and $R^\bullet$ reflexive and transitive) on nonempty
carriers in universe `w`. -/
@[expose] def ValidOverS4ProperBiFrames (φ : IRIFormula K) : Prop :=
  ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W) [R.IsRefl] [R.IsTrans]
    [Rb.IsRefl] [Rb.IsTrans], R ⊆ Rb → φ.ValidOnBiFrame R Rb
lemma validOverS4ProperBiFrames_def (φ : IRIFormula K) :
    ValidOverS4ProperBiFrames.{u, w} φ =
      ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W) [R.IsRefl] [R.IsTrans]
        [Rb.IsRefl] [Rb.IsTrans], R ⊆ Rb → φ.ValidOnBiFrame R Rb := rfl
@[simp, grind =] theorem validOverS4ProperBiFrames_iff {φ : IRIFormula K} :
    ValidOverS4ProperBiFrames.{u, w} φ ↔
      ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W) [R.IsRefl] [R.IsTrans]
        [Rb.IsRefl] [Rb.IsTrans], R ⊆ Rb → φ.ValidOnBiFrame R Rb := Iff.rfl

/-- Semantic logical consequence $\Gamma \models_{\mathrm{prop}} \varphi$ over the class of all
proper bi-frames ($R \subseteq R^\bullet$) on nonempty carriers in universe `w`. -/
@[expose] def EntailsOverProperBiFrames (Γ : Set (IRIFormula K)) (φ : IRIFormula K) : Prop :=
  ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W),
    R ⊆ Rb → ∀ (V : K → Set W) (s : W), SatisfiesSet R Rb V s Γ → φ.Satisfies R Rb V s
lemma entailsOverProperBiFrames_def (Γ : Set (IRIFormula K)) (φ : IRIFormula K) :
    EntailsOverProperBiFrames.{u, w} Γ φ =
      ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W),
        R ⊆ Rb → ∀ (V : K → Set W) (s : W), SatisfiesSet R Rb V s Γ → φ.Satisfies R Rb V s := rfl
@[simp, grind =] theorem entailsOverProperBiFrames_iff {Γ : Set (IRIFormula K)}
    {φ : IRIFormula K} :
    EntailsOverProperBiFrames.{u, w} Γ φ ↔
      ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W),
        R ⊆ Rb → ∀ (V : K → Set W) (s : W),
          SatisfiesSet R Rb V s Γ → φ.Satisfies R Rb V s := Iff.rfl

/-- Semantic logical consequence $\Gamma \models_{\mathrm{ser}} \varphi$ over the class of all
serial proper bi-frames on nonempty carriers in universe `w`. -/
@[expose] def EntailsOverSerialProperBiFrames (Γ : Set (IRIFormula K)) (φ : IRIFormula K) :
    Prop :=
  ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W),
    R ⊆ Rb → R.IsSerial → Rb.IsSerial →
      ∀ (V : K → Set W) (s : W), SatisfiesSet R Rb V s Γ → φ.Satisfies R Rb V s
lemma entailsOverSerialProperBiFrames_def (Γ : Set (IRIFormula K)) (φ : IRIFormula K) :
    EntailsOverSerialProperBiFrames.{u, w} Γ φ =
      ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W),
        R ⊆ Rb → R.IsSerial → Rb.IsSerial →
          ∀ (V : K → Set W) (s : W), SatisfiesSet R Rb V s Γ → φ.Satisfies R Rb V s := rfl
@[simp, grind =] theorem entailsOverSerialProperBiFrames_iff {Γ : Set (IRIFormula K)}
    {φ : IRIFormula K} :
    EntailsOverSerialProperBiFrames.{u, w} Γ φ ↔
      ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W),
        R ⊆ Rb → R.IsSerial → Rb.IsSerial →
          ∀ (V : K → Set W) (s : W), SatisfiesSet R Rb V s Γ → φ.Satisfies R Rb V s := Iff.rfl

/-- Semantic logical consequence $\Gamma \models_{\mathrm{refl}} \varphi$ over the class of all
reflexive proper bi-frames on nonempty carriers in universe `w`. -/
@[expose] def EntailsOverReflProperBiFrames (Γ : Set (IRIFormula K)) (φ : IRIFormula K) : Prop :=
  ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W) [R.IsRefl] [Rb.IsRefl],
    R ⊆ Rb → ∀ (V : K → Set W) (s : W), SatisfiesSet R Rb V s Γ → φ.Satisfies R Rb V s
lemma entailsOverReflProperBiFrames_def (Γ : Set (IRIFormula K)) (φ : IRIFormula K) :
    EntailsOverReflProperBiFrames.{u, w} Γ φ =
      ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W) [R.IsRefl] [Rb.IsRefl],
        R ⊆ Rb → ∀ (V : K → Set W) (s : W), SatisfiesSet R Rb V s Γ → φ.Satisfies R Rb V s := rfl
@[simp, grind =] theorem entailsOverReflProperBiFrames_iff {Γ : Set (IRIFormula K)}
    {φ : IRIFormula K} :
    EntailsOverReflProperBiFrames.{u, w} Γ φ ↔
      ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W) [R.IsRefl] [Rb.IsRefl],
        R ⊆ Rb → ∀ (V : K → Set W) (s : W),
          SatisfiesSet R Rb V s Γ → φ.Satisfies R Rb V s := Iff.rfl

/-- Semantic consequence from `∅` over proper bi-frames coincides with class validity. -/
theorem entailsOverProperBiFrames_empty_iff {φ : IRIFormula K} :
    EntailsOverProperBiFrames.{u, w} ∅ φ ↔ ValidOverProperBiFrames.{u, w} φ := by
  simp [validOnBiFrame_iff]

/-- Semantic consequence from `∅` over serial proper bi-frames coincides with class validity. -/
theorem entailsOverSerialProperBiFrames_empty_iff {φ : IRIFormula K} :
    EntailsOverSerialProperBiFrames.{u, w} ∅ φ ↔ ValidOverSerialProperBiFrames.{u, w} φ := by
  simp [validOnBiFrame_iff]

/-- Semantic consequence from `∅` over reflexive proper bi-frames coincides with class validity. -/
theorem entailsOverReflProperBiFrames_empty_iff {φ : IRIFormula K} :
    EntailsOverReflProperBiFrames.{u, w} ∅ φ ↔ ValidOverReflProperBiFrames.{u, w} φ := by
  simp [validOnBiFrame_iff]

/-- Validity over all bi-frames implies validity over proper bi-frames. -/
theorem ValidOverAllBiFrames.validOverProperBiFrames {φ : IRIFormula K}
    (h : ValidOverAllBiFrames.{u, w} φ) : ValidOverProperBiFrames.{u, w} φ :=
  fun W _ R Rb _ ↦ h W R Rb

/-- Validity over all bi-frames implies validity over reverse-proper bi-frames. -/
theorem ValidOverAllBiFrames.validOverRevProperBiFrames {φ : IRIFormula K}
    (h : ValidOverAllBiFrames.{u, w} φ) : ValidOverRevProperBiFrames.{u, w} φ :=
  fun W _ R Rb _ ↦ h W R Rb

/-- Validity over all bi-frames implies validity over reflexive bi-frames. -/
theorem ValidOverAllBiFrames.validOverReflBiFrames {φ : IRIFormula K}
    (h : ValidOverAllBiFrames.{u, w} φ) : ValidOverReflBiFrames.{u, w} φ :=
  fun W _ R Rb _ _ ↦ h W R Rb

/-- Validity over proper bi-frames implies validity over serial proper bi-frames. -/
theorem ValidOverProperBiFrames.validOverSerialProperBiFrames {φ : IRIFormula K}
    (h : ValidOverProperBiFrames.{u, w} φ) : ValidOverSerialProperBiFrames.{u, w} φ :=
  fun W _ R Rb hsub _ _ ↦ h W R Rb hsub

/-- Validity over proper bi-frames implies validity over reflexive proper bi-frames. -/
theorem ValidOverProperBiFrames.validOverReflProperBiFrames {φ : IRIFormula K}
    (h : ValidOverProperBiFrames.{u, w} φ) : ValidOverReflProperBiFrames.{u, w} φ :=
  fun W _ R Rb _ _ hsub ↦ h W R Rb hsub

/-- Validity over reflexive bi-frames implies validity over reflexive proper bi-frames. -/
theorem ValidOverReflBiFrames.validOverReflProperBiFrames {φ : IRIFormula K}
    (h : ValidOverReflBiFrames.{u, w} φ) : ValidOverReflProperBiFrames.{u, w} φ :=
  fun W _ R Rb _ _ _ ↦ h W R Rb

/-- Validity over reflexive proper bi-frames implies validity over $\mathbf{S4}$ proper bi-frames.
-/
theorem ValidOverReflProperBiFrames.validOverS4ProperBiFrames {φ : IRIFormula K}
    (h : ValidOverReflProperBiFrames.{u, w} φ) : ValidOverS4ProperBiFrames.{u, w} φ :=
  fun W _ R Rb _ _ _ _ hsub ↦ h W R Rb hsub

/-- Entailment over proper bi-frames implies entailment over serial proper bi-frames. -/
theorem EntailsOverProperBiFrames.entailsOverSerialProperBiFrames {Γ : Set (IRIFormula K)}
    {φ : IRIFormula K} (h : EntailsOverProperBiFrames.{u, w} Γ φ) :
    EntailsOverSerialProperBiFrames.{u, w} Γ φ :=
  fun W _ R Rb hsub _ _ V s hΓ ↦ h W R Rb hsub V s hΓ

/-- Entailment over proper bi-frames implies entailment over reflexive proper bi-frames. -/
theorem EntailsOverProperBiFrames.entailsOverReflProperBiFrames {Γ : Set (IRIFormula K)}
    {φ : IRIFormula K} (h : EntailsOverProperBiFrames.{u, w} Γ φ) :
    EntailsOverReflProperBiFrames.{u, w} Γ φ :=
  fun W _ R Rb _ _ hsub V s hΓ ↦ h W R Rb hsub V s hΓ

end ClassValiditiesAndEntailments
end IRIFormula

section FragmentSemanticsBridge
variable {K : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- The syntactic embedding `toIRIFormula` preserves truth sets on every bi-model
$(W, R, R^\bullet, V)$, independently of $R^\bullet$. -/
@[simp] theorem truthSet_toIRIFormula (R Rb : SetRel W W) (V : K → Set W)
    (φ : ContingencyFormula K) : (toIRIFormula φ).truthSet R Rb V = φ.truthSet R V := by
  induction φ with
  | var _ => rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | cont _ ih => simp [ih]

/-- Pointed bi-relational satisfaction of `toIRIFormula φ` coincides with contingency-logic
satisfaction of `φ` along $R$, independently of $R^\bullet$. -/
@[simp, grind =] theorem satisfies_toIRIFormula_iff {R Rb : SetRel W W} {V : K → Set W}
    {s : W} {φ : ContingencyFormula K} :
    (toIRIFormula φ).Satisfies R Rb V s ↔ φ.Satisfies R V s := by
  rw [IRIFormula.satisfies_def, truthSet_toIRIFormula, ← ContingencyFormula.satisfies_def]

/-- Cross-frame $\Delta$-bisimilarity on the first accessibility relations $(R_1, V_1, s_1)$ and
$(R_2, V_2, s_2)$ preserves and reflects bi-relational satisfaction of all formulas in the
first-order ignorance fragment $\mathcal{L}(\mathit{I})$, regardless of $R_1^\bullet$ and
$R_2^\bullet$. -/
theorem deltaBisimilarBetween_satisfies_toIRIFormula_iff {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁}
    {s₁ : W₁} {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂} {s₂ : W₂}
    (h : R₁.DeltaBisimilarBetween V₁ s₁ R₂ V₂ s₂) (Rb₁ : SetRel W₁ W₁) (Rb₂ : SetRel W₂ W₂)
    (φ : ContingencyFormula K) :
    (toIRIFormula φ).Satisfies R₁ Rb₁ V₁ s₁ ↔ (toIRIFormula φ).Satisfies R₂ Rb₂ V₂ s₂ := by
  rw [satisfies_toIRIFormula_iff, satisfies_toIRIFormula_iff]
  exact h.satisfies_contingencyFormula_iff φ

end FragmentSemanticsBridge
end BiRelationalSemantics

section SingleRelationSemantics
universe u w

namespace IRIFormula

section PointedAndFrameSingle
variable {K : Type u} {W : Type w}

/-- Single-relation satisfaction $(W, R, V), s \models \varphi$ in the sense of Fine, defined by
specializing bi-relational satisfaction to $R^\bullet = R$. -/
@[expose] def SatisfiesSingle (R : SetRel W W) (V : K → Set W) (s : W) (φ : IRIFormula K) :
    Prop :=
  φ.Satisfies R R V s
lemma satisfiesSingle_def (R : SetRel W W) (V : K → Set W) (s : W) (φ : IRIFormula K) :
    φ.SatisfiesSingle R V s = φ.Satisfies R R V s := rfl

@[simp, grind =] theorem satisfiesSingle_var {R : SetRel W W} {V : K → Set W} {s : W} {k : K} :
    (var k).SatisfiesSingle R V s ↔ s ∈ V k := Iff.rfl
@[simp, grind =] theorem satisfiesSingle_neg {R : SetRel W W} {V : K → Set W} {s : W}
    {φ : IRIFormula K} : φ.neg.SatisfiesSingle R V s ↔ ¬ φ.SatisfiesSingle R V s := Iff.rfl
@[simp, grind =] theorem satisfiesSingle_and {R : SetRel W W} {V : K → Set W} {s : W}
    {φ ψ : IRIFormula K} :
    (φ.and ψ).SatisfiesSingle R V s ↔
      φ.SatisfiesSingle R V s ∧ ψ.SatisfiesSingle R V s := Iff.rfl
@[simp, grind =] theorem satisfiesSingle_or {R : SetRel W W} {V : K → Set W} {s : W}
    {φ ψ : IRIFormula K} :
    (φ.or ψ).SatisfiesSingle R V s ↔
      φ.SatisfiesSingle R V s ∨ ψ.SatisfiesSingle R V s := by simp [satisfiesSingle_def]
@[simp, grind =] theorem satisfiesSingle_imp {R : SetRel W W} {V : K → Set W} {s : W}
    {φ ψ : IRIFormula K} :
    (φ.imp ψ).SatisfiesSingle R V s ↔
      (φ.SatisfiesSingle R V s → ψ.SatisfiesSingle R V s) := by simp [satisfiesSingle_def]
@[simp, grind =] theorem satisfiesSingle_iff {R : SetRel W W} {V : K → Set W} {s : W}
    {φ ψ : IRIFormula K} :
    (φ.iff ψ).SatisfiesSingle R V s ↔
      (φ.SatisfiesSingle R V s ↔ ψ.SatisfiesSingle R V s) := by simp [satisfiesSingle_def]
@[simp, grind =] theorem satisfiesSingle_ign {R : SetRel W W} {V : K → Set W} {s : W}
    {φ : IRIFormula K} :
    φ.ign.SatisfiesSingle R V s ↔
      (∃ t : W, (s, t) ∈ R ∧ φ.SatisfiesSingle R V t) ∧
        (∃ u : W, (s, u) ∈ R ∧ ¬ φ.SatisfiesSingle R V u) := Iff.rfl
@[simp, grind =] theorem satisfiesSingle_kw {R : SetRel W W} {V : K → Set W} {s : W}
    {φ : IRIFormula K} :
    φ.kw.SatisfiesSingle R V s ↔ ¬ φ.ign.SatisfiesSingle R V s := Iff.rfl
@[simp, grind =] theorem satisfiesSingle_rumsIgn {R : SetRel W W} {V : K → Set W} {s : W}
    {φ : IRIFormula K} :
    φ.rumsIgn.SatisfiesSingle R V s ↔
      φ.ign.SatisfiesSingle R V s ∧ ∃ t : W, (s, t) ∈ R ∧ ¬ φ.ign.SatisfiesSingle R V t := Iff.rfl
@[simp, grind =] theorem satisfiesSingle_ignIter {R : SetRel W W} {V : K → Set W} {s : W}
    {n : ℕ} {φ : IRIFormula K} :
    (ignIter n φ).SatisfiesSingle R V s ↔ s ∈ (R.contingent)^[n] (φ.truthSet R R V) := by
  rw [satisfiesSingle_def, satisfies_ignIter]
@[simp, grind =] theorem satisfiesSingle_conjFin {R : SetRel W W} {V : K → Set W} {s : W}
    {n : ℕ} {hn : 0 < n} {f : Fin n → IRIFormula K} :
    (conjFin hn f).SatisfiesSingle R V s ↔ ∀ i : Fin n, (f i).SatisfiesSingle R V s := by
  simp [satisfiesSingle_def]
@[simp, grind =] theorem satisfiesSingle_disjFin {R : SetRel W W} {V : K → Set W} {s : W}
    {n : ℕ} {hn : 0 < n} {f : Fin n → IRIFormula K} :
    (disjFin hn f).SatisfiesSingle R V s ↔ ∃ i : Fin n, (f i).SatisfiesSingle R V s := by
  simp [satisfiesSingle_def]
@[simp, grind =] theorem satisfiesSingle_conjFinOr {R : SetRel W W} {V : K → Set W} {s : W}
    {d : IRIFormula K} {n : ℕ} {f : Fin n → IRIFormula K} :
    (conjFinOr d f).SatisfiesSingle R V s ↔
      (n = 0 → d.SatisfiesSingle R V s) ∧ ∀ i : Fin n, (f i).SatisfiesSingle R V s := by
  simp [satisfiesSingle_def]

/-- Single-relation satisfaction of a set of $\mathbf{IRI}$ formulas $\Gamma$ at state $s$ in
$(W, R, V)$. -/
@[expose] def SatisfiesSetSingle (R : SetRel W W) (V : K → Set W) (s : W)
    (Γ : Set (IRIFormula K)) : Prop := ∀ φ ∈ Γ, φ.SatisfiesSingle R V s
lemma satisfiesSetSingle_def (R : SetRel W W) (V : K → Set W) (s : W)
    (Γ : Set (IRIFormula K)) : SatisfiesSetSingle R V s Γ = ∀ φ ∈ Γ, φ.SatisfiesSingle R V s := rfl
@[simp, grind =] theorem satisfiesSetSingle_iff {R : SetRel W W} {V : K → Set W} {s : W}
    {Γ : Set (IRIFormula K)} :
    SatisfiesSetSingle R V s Γ ↔ ∀ φ ∈ Γ, φ.SatisfiesSingle R V s := Iff.rfl

/-- Single-relation set satisfaction coincides with bi-relational set satisfaction at $R^\bullet =
R$. -/
theorem satisfiesSetSingle_iff_satisfiesSet {R : SetRel W W} {V : K → Set W} {s : W}
    {Γ : Set (IRIFormula K)} : SatisfiesSetSingle R V s Γ ↔ SatisfiesSet R R V s Γ := Iff.rfl

/-- Validity of $\varphi$ in a single-relation Kripke model $(W, R, V)$. -/
@[expose] def ValidInSingleModel (R : SetRel W W) (V : K → Set W) (φ : IRIFormula K) : Prop :=
  ∀ s : W, φ.SatisfiesSingle R V s
lemma validInSingleModel_def (R : SetRel W W) (V : K → Set W) (φ : IRIFormula K) :
    φ.ValidInSingleModel R V = ∀ s : W, φ.SatisfiesSingle R V s := rfl
@[simp, grind =] theorem validInSingleModel_iff {R : SetRel W W} {V : K → Set W}
    {φ : IRIFormula K} :
    φ.ValidInSingleModel R V ↔ ∀ s : W, φ.SatisfiesSingle R V s := Iff.rfl

/-- Single-model validity coincides with bi-model validity at $R^\bullet = R$. -/
theorem validInSingleModel_iff_validInBiModel {R : SetRel W W} {V : K → Set W}
    {φ : IRIFormula K} : φ.ValidInSingleModel R V ↔ φ.ValidInBiModel R R V := Iff.rfl

/-- Modus ponens for single-relation model validity. -/
theorem ValidInSingleModel.mp {R : SetRel W W} {V : K → Set W} {φ ψ : IRIFormula K}
    (himp : (φ.imp ψ).ValidInSingleModel R V) (hφ : φ.ValidInSingleModel R V) :
    ψ.ValidInSingleModel R V := fun s ↦ satisfiesSingle_imp.mp (himp s) (hφ s)

/-- Validity of $\varphi$ on a single-relation Kripke frame $(W, R)$. -/
@[expose] def ValidOnSingleFrame (R : SetRel W W) (φ : IRIFormula K) : Prop :=
  ∀ V : K → Set W, φ.ValidInSingleModel R V
lemma validOnSingleFrame_def (R : SetRel W W) (φ : IRIFormula K) :
    φ.ValidOnSingleFrame R = ∀ V : K → Set W, φ.ValidInSingleModel R V := rfl
@[simp, grind =] theorem validOnSingleFrame_iff {R : SetRel W W} {φ : IRIFormula K} :
    φ.ValidOnSingleFrame R ↔ ∀ (V : K → Set W) (s : W), φ.SatisfiesSingle R V s := Iff.rfl

/-- Single-frame validity coincides with bi-frame validity at $R^\bullet = R$. -/
theorem validOnSingleFrame_iff_validOnBiFrame {R : SetRel W W} {φ : IRIFormula K} :
    φ.ValidOnSingleFrame R ↔ φ.ValidOnBiFrame R R := Iff.rfl

/-- Modus ponens for single-relation frame validity. -/
theorem ValidOnSingleFrame.mp {R : SetRel W W} {φ ψ : IRIFormula K}
    (himp : (φ.imp ψ).ValidOnSingleFrame R) (hφ : φ.ValidOnSingleFrame R) :
    ψ.ValidOnSingleFrame R := fun V ↦ (himp V).mp (hφ V)

end PointedAndFrameSingle

section ClassSingle
variable {K : Type u}

/-- Single-relation satisfiability in universe `w`: there exists a pointed Kripke model
$(W, R, V, s)$ with $W : \mathrm{Type}\ w$ satisfying $\varphi$. -/
@[expose] def SatisfiableSingle (φ : IRIFormula K) : Prop :=
  ∃ (W : Type w) (R : SetRel W W) (V : K → Set W) (s : W), φ.SatisfiesSingle R V s
lemma satisfiableSingle_def (φ : IRIFormula K) :
    SatisfiableSingle.{u, w} φ =
      ∃ (W : Type w) (R : SetRel W W) (V : K → Set W) (s : W), φ.SatisfiesSingle R V s := rfl
@[simp, grind =] theorem satisfiableSingle_iff {φ : IRIFormula K} :
    SatisfiableSingle.{u, w} φ ↔
      ∃ (W : Type w) (R : SetRel W W) (V : K → Set W) (s : W), φ.SatisfiesSingle R V s := Iff.rfl

/-- Every formula satisfiable under single-relation semantics is satisfiable under bi-relational
semantics. -/
theorem SatisfiableSingle.satisfiableBi {φ : IRIFormula K} (h : SatisfiableSingle.{u, w} φ) :
    SatisfiableBi.{u, w} φ := by
  obtain ⟨W, R, V, s, hs⟩ := h
  exact ⟨W, R, R, V, s, hs⟩

/-- Validity of $\varphi$ over the class of all nonempty single-relation Kripke frames $(W, R)$ in
universe `w`. -/
@[expose] def ValidOverAllFrames (φ : IRIFormula K) : Prop :=
  ∀ (W : Type w) [Nonempty W] (R : SetRel W W), φ.ValidOnSingleFrame R
lemma validOverAllFrames_def (φ : IRIFormula K) :
    ValidOverAllFrames.{u, w} φ =
      ∀ (W : Type w) [Nonempty W] (R : SetRel W W), φ.ValidOnSingleFrame R := rfl
@[simp, grind =] theorem validOverAllFrames_iff {φ : IRIFormula K} :
    ValidOverAllFrames.{u, w} φ ↔
      ∀ (W : Type w) [Nonempty W] (R : SetRel W W), φ.ValidOnSingleFrame R := Iff.rfl

/-- Every formula valid over proper bi-frames is valid over all single-relation frames. -/
theorem ValidOverProperBiFrames.validOverAllFrames {φ : IRIFormula K}
    (h : ValidOverProperBiFrames.{u, w} φ) : ValidOverAllFrames.{u, w} φ :=
  fun W _ R ↦ h W R R (Set.Subset.refl R)

/-- Every formula valid over reverse-proper bi-frames is valid over all single-relation frames. -/
theorem ValidOverRevProperBiFrames.validOverAllFrames {φ : IRIFormula K}
    (h : ValidOverRevProperBiFrames.{u, w} φ) : ValidOverAllFrames.{u, w} φ :=
  fun W _ R ↦ h W R R (Set.Subset.refl R)

/-- Semantic logical consequence $\Gamma \models \varphi$ over the class of all nonempty
single-relation Kripke frames in universe `w`. -/
@[expose] def EntailsOverAllFrames (Γ : Set (IRIFormula K)) (φ : IRIFormula K) : Prop :=
  ∀ (W : Type w) [Nonempty W] (R : SetRel W W) (V : K → Set W) (s : W),
    SatisfiesSetSingle R V s Γ → φ.SatisfiesSingle R V s
lemma entailsOverAllFrames_def (Γ : Set (IRIFormula K)) (φ : IRIFormula K) :
    EntailsOverAllFrames.{u, w} Γ φ =
      ∀ (W : Type w) [Nonempty W] (R : SetRel W W) (V : K → Set W) (s : W),
        SatisfiesSetSingle R V s Γ → φ.SatisfiesSingle R V s := rfl
@[simp, grind =] theorem entailsOverAllFrames_iff {Γ : Set (IRIFormula K)}
    {φ : IRIFormula K} :
    EntailsOverAllFrames.{u, w} Γ φ ↔
      ∀ (W : Type w) [Nonempty W] (R : SetRel W W) (V : K → Set W) (s : W),
        SatisfiesSetSingle R V s Γ → φ.SatisfiesSingle R V s := Iff.rfl

/-- Semantic consequence from `∅` over single-relation frames coincides with class validity. -/
theorem entailsOverAllFrames_empty_iff {φ : IRIFormula K} :
    EntailsOverAllFrames.{u, w} ∅ φ ↔ ValidOverAllFrames.{u, w} φ := by
  simp [validOnSingleFrame_iff]

end ClassSingle
end IRIFormula

/-- Single-relation satisfaction of `toIRIFormula φ` coincides with contingency-logic satisfaction
of `φ`. -/
@[simp, grind =] theorem satisfiesSingle_toIRIFormula_iff {K : Type u} {W : Type w}
    {R : SetRel W W} {V : K → Set W} {s : W} {φ : ContingencyFormula K} :
    (toIRIFormula φ).SatisfiesSingle R V s ↔ φ.Satisfies R V s :=
  satisfies_toIRIFormula_iff

end SingleRelationSemantics

end Papers.arxiv_2507_17776
