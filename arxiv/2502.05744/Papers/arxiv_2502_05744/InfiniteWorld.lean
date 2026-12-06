module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Faruk Saz, Siheng Xiong, Faramarz
   Fekri, "DISCD: Distributed Lossy Semantic Communication for Logical Deduction of Hypothesis",
   arXiv:2502.05744 (v1), https://arxiv.org/abs/2502.05744. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.BackAndForth.EhrenfeuchtFraisse
public import Mathlib.Data.Fintype.Powerset
public import Papers.arxiv_2502_05744.FiniteWorld

/-!
# Infinite-World First-Order Representations: Hintikka Constituents and Q-Sentences

This module formalizes the infinite-world portion of Section II.A ("Representing the State of the
World via First-Order Logic") of Saz, Xiong, and Fekri, *DISCD: Distributed Lossy Semantic
Communication for Logical Deduction of Hypothesis* (`arXiv:2502.05744v1`), under standard Lean
axioms on Mathlib's `FirstOrder.Language` and `PaperLib`'s canonical Hintikka normal-form
framework (`FirstOrder.Language.HintikkaCode`).

## Main declarations

- `relationalWorldLanguage`: Purely relational binary-predicate language over `P`, satisfying
  `FirstOrder.Language.IsRelational` and `Finite (Σ l, L.Relations l)` when `P` is finite.
- `infiniteWorldHintikkaDNF`, `realize_infiniteWorldHintikkaDNF_iff`,
  `not_realize_hintikkaConstituent_and_of_ne`, `existsUnique_hintikkaConstituent_realize`,
  `mem_realizedHintikkaCodes_iff_entails`: Unconditional Hintikka Distributive Normal Form
  (Theorem 2, Hintikka 1965) representing any first-order sentence $m$ of quantifier rank $d$ in a
  finite relational language as a finite disjunction of mutually exclusive depth-$d$ Hintikka
  constituents (`FirstOrder.Language.HintikkaCode`), across arbitrary (including countably infinite)
  structures.
- `QPattern`, `qFormula`, `qGroundedSentence`, `realizedQPattern`, `realize_qFormula_iff`,
  `AttributivePattern`, `attributiveFormula`, `realizedAttributivePattern`,
  `realize_attributiveFormula_iff`, `ConstituentSpec`, `constituentPositiveSentence`,
  `constituentSentence`, `realizedConstituent`, `realize_constituentSentence_iff`,
  `card_constituents_of_width`, `card_compatible_constituents_of_width`: Explicit formalization of
  Definitions 2–4 (Q-sentences, attributive constituents, width-$w$ constituents, and binomial
  compatibility counting).
- `errata_thm2_positive_only_not_mutually_exclusive`,
  `errata_thm2_reversed_entailment_counterexample`,
  `errata_thm2_reversed_entailment_hintikka_counterexample`,
  `errata_thm2_fixed_depth2_insufficient`: Concrete counterexamples on `ℕ` for Definition 4
  universal closure, Theorem 2 reversed entailment ($m \models C^j$), and the insufficiency of
  equality-free fixed depth-2 `ConstituentSpec` for arbitrary FOL sentences.
- `bookExampleLanguage`, `everyPersonOwnsBookSentence`,
  `everyPersonOwnsBookSentence_quantifierRank`, `realize_everyPersonOwnsBookSentence_iff_dnf`,
  `bookExampleModifiedAttributiveFormula`,
  `realize_everyPersonOwnsBookSentence_iff_modifiedAttributive`,
  `natBookStructure_models_everyPersonOwnsBook`: Formalization of the worked example
  $\forall x (\mathrm{Person}(x) \to \exists y (\mathrm{Book}(y) \land \mathrm{Owns}(x, y)))$
  with genuine unary `Person`, `Book` and binary `Owns` predicates, its unconditional depth-2
  Hintikka DNF representation, and a countably infinite model on `ℕ`.

## Source correspondence

- Section II.A, Definition 2 (eq. (3), lines 107–113): `QPattern`, `qFormula`,
  `qGroundedSentence`, `card_qPattern`, `paperQSentenceCount`, `realize_qFormula_iff`.
- Section II.A, Definition 3 (eq. (4), lines 117–123): `AttributivePattern`, `attributiveFormula`,
  `card_attributivePattern`, `realize_attributiveFormula_iff`.
- Section II.A, Definition 4 (eq. (5), lines 127–133, 166, 172): `ConstituentSpec`,
  `constituentPositiveSentence`, `constituentSentence`, `realize_constituentSentence_iff`,
  `not_realize_constituentSentence_and_of_ne`, `existsUnique_constituentSpec_realize`,
  `card_constituents_of_width`, `card_compatible_constituents_of_width`.
- Section II.A, Theorem 2 (eq. (6), lines 137–143):
  `infiniteWorldHintikkaDNF`, `realize_infiniteWorldHintikkaDNF_iff`,
  `mem_realizedHintikkaCodes_iff_entails`.
- Section II.A, Worked Example (eqs. (7)–(9), lines 145–170): `bookExampleLanguage`,
  `everyPersonOwnsBookSentence`, `realize_everyPersonOwnsBookSentence_iff_dnf`,
  `bookExampleModifiedAttributiveFormula`,
  `realize_everyPersonOwnsBookSentence_iff_modifiedAttributive`,
  `natBookStructure_models_everyPersonOwnsBook`.
-/

public section

namespace Papers.arxiv_2502_05744

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Section 1: Unconditional Hintikka Distributive Normal Form (Theorem 2) -/

/-- The purely relational infinite-world language with binary predicate symbols indexed by `P` and
no function or constant symbols. -/
@[expose, nolint defsWithUnderscore]
def relationalWorldLanguage (P : Type u) : FirstOrder.Language.{0, u} where
  Functions _ := PEmpty
  Relations
    | 0 => PEmpty
    | 1 => PEmpty
    | 2 => P
    | _ + 3 => PEmpty

instance instIsRelationalRelationalWorldLanguage (P : Type u) :
    (relationalWorldLanguage P).IsRelational :=
  fun _ ↦ ⟨fun x ↦ PEmpty.elim x⟩

instance instFiniteRelationsRelationalWorldLanguage (P : Type u) [Finite P] :
    Finite (Σ l, (relationalWorldLanguage P).Relations l) := by
  refine Finite.of_injective
    (f := fun p : Σ l, (relationalWorldLanguage P).Relations l ↦
      (match p with
      | ⟨0, r⟩ => PEmpty.elim r
      | ⟨1, r⟩ => PEmpty.elim r
      | ⟨2, r⟩ => r
      | ⟨_ + 3, r⟩ => PEmpty.elim r : P)) ?_
  rintro ⟨l₁, r₁⟩ ⟨l₂, r₂⟩ h
  match l₁, r₁, l₂, r₂ with
  | 0, r₁, _, _ => exact PEmpty.elim r₁
  | 1, r₁, _, _ => exact PEmpty.elim r₁
  | _ + 3, r₁, _, _ => exact PEmpty.elim r₁
  | 2, _, 0, r₂ => exact PEmpty.elim r₂
  | 2, _, 1, r₂ => exact PEmpty.elim r₂
  | 2, _, _ + 3, r₂ => exact PEmpty.elim r₂
  | 2, r₁, 2, r₂ =>
    dsimp only at h
    subst h
    rfl

private theorem subsingleton_empty_fun {α : Type*} (v : Empty → α) :
    v = Empty.elim := by
  ext x
  exact Empty.elim x

private theorem subsingleton_fin0_fun {α : Type*} (xs : Fin 0 → α) :
    xs = Fin.elim0 := by
  ext ⟨i, hi⟩
  omega

/-- Semantic realization of a sentence formula `φ : L.Sentence` agrees with `BoundedFormula.Realize`
at `Empty.elim` and `Fin.elim0`. -/
theorem realize_sentence_iff_elim0 {L : FirstOrder.Language} {M : Type w} [L.Structure M]
    (φ : L.Sentence) :
    M ⊨ φ ↔ BoundedFormula.Realize φ (Empty.elim : Empty → M) (Fin.elim0 : Fin 0 → M) := by
  change BoundedFormula.Realize φ (default : Empty → M) (default : Fin 0 → M) ↔
    BoundedFormula.Realize φ (Empty.elim : Empty → M) (Fin.elim0 : Fin 0 → M)
  rw [subsingleton_empty_fun (default : Empty → M), subsingleton_fin0_fun (default : Fin 0 → M)]

/-- The unconditional Hintikka distributive normal form of any first-order sentence `m` in a finite
relational language `L`: the finite disjunction of all depth-$d$ Hintikka constituent sentences
`c.toFormula` realized together with `m`, where $d = m.\mathrm{quantifierRank}$. -/
@[nolint defsWithUnderscore]
noncomputable def infiniteWorldHintikkaDNF {L : FirstOrder.Language.{u, v}} [L.IsRelational]
    [Finite (Σ l, L.Relations l)] (m : L.Sentence) : L.Sentence :=
  BoundedFormula.iSup (L := L)
    fun c : m.realizedHintikkaCodes m.quantifierRank ↦ c.1.toFormula

/-- **Theorem 2 (Hintikka's Distributive Normal Form in Infinite / Arbitrary Worlds)**:
Over any finite relational language `L`, every first-order sentence `m` is unconditionally
semantically equivalent in every `L`-structure `M` (finite or countably infinite, in any universe
`w`) to the finite disjunction `infiniteWorldHintikkaDNF m` of depth-$d$ Hintikka constituents
($d = m.\mathrm{quantifierRank}$). -/
theorem realize_infiniteWorldHintikkaDNF_iff {L : FirstOrder.Language.{u, v}} [L.IsRelational]
    [Finite (Σ l, L.Relations l)] (m : L.Sentence) (M : Type w) [L.Structure M] :
    M ⊨ m ↔ M ⊨ infiniteWorldHintikkaDNF m := by
  rw [realize_sentence_iff_elim0, realize_sentence_iff_elim0]
  exact m.realize_iff_realize_iSup_realizedHintikkaCodes le_rfl (Fin.elim0 : Fin 0 → M)

/-- Distinct depth-`k` Hintikka constituents are mutually exclusive in every `L`-structure `M`. -/
theorem not_realize_hintikkaConstituent_and_of_ne {L : FirstOrder.Language.{u, v}} [L.IsRelational]
    [Finite (Σ l, L.Relations l)] {k : ℕ} {c₁ c₂ : L.HintikkaCode k 0} (hne : c₁ ≠ c₂)
    (M : Type w) [L.Structure M] :
    ¬ (M ⊨ (c₁.toFormula ⊓ c₂.toFormula)) := by
  rw [Sentence.realize_inf, realize_sentence_iff_elim0, realize_sentence_iff_elim0,
    HintikkaCode.realize_toFormula_iff_hintikkaCode_eq,
    HintikkaCode.realize_toFormula_iff_hintikkaCode_eq]
  rintro ⟨h1, h2⟩
  exact hne (h1.symm.trans h2)

/-- Depth-`k` Hintikka constituents partition all `L`-structures: every structure `M` satisfies a
unique depth-`k` Hintikka constituent sentence `c.toFormula`. -/
theorem existsUnique_hintikkaConstituent_realize {L : FirstOrder.Language.{u, v}} [L.IsRelational]
    [Finite (Σ l, L.Relations l)] (k : ℕ) (M : Type w) [L.Structure M] :
    ∃! c : L.HintikkaCode k 0, M ⊨ c.toFormula := by
  refine ⟨L.hintikkaCode k (Fin.elim0 : Fin 0 → M), ?_, ?_⟩
  · dsimp only
    rw [realize_sentence_iff_elim0, HintikkaCode.realize_toFormula_iff_hintikkaCode_eq]
  · intro c hc
    rw [realize_sentence_iff_elim0, HintikkaCode.realize_toFormula_iff_hintikkaCode_eq] at hc
    exact hc.symm

/-- Entailment characterization of the disjuncts in `infiniteWorldHintikkaDNF`: for any structure
`M` and any depth `k ≥ m.quantifierRank`, the depth-`k` Hintikka constituent `c` realized by `M`
belongs to `m.realizedHintikkaCodes k` if and only if `c.toFormula` semantically entails `m`
($C^j \models m$) across all `L`-structures. -/
theorem mem_realizedHintikkaCodes_iff_entails {L : FirstOrder.Language.{u, v}} [L.IsRelational]
    [Finite (Σ l, L.Relations l)] {k : ℕ} {m : L.Sentence} (hm : m.quantifierRank ≤ k)
    (M : Type w) [L.Structure M] :
    L.hintikkaCode k (Fin.elim0 : Fin 0 → M) ∈ m.realizedHintikkaCodes k ↔
      ∀ (N : Type w) [L.Structure N], N ⊨ (L.hintikkaCode k (Fin.elim0 : Fin 0 → M)).toFormula →
        N ⊨ m := by
  have hdnf : ∀ (N : Type w) [L.Structure N],
      N ⊨ m ↔ L.hintikkaCode k (Fin.elim0 : Fin 0 → N) ∈ m.realizedHintikkaCodes k := by
    intro N _
    rw [realize_sentence_iff_elim0,
      m.realize_iff_realize_iSup_realizedHintikkaCodes hm (Fin.elim0 : Fin 0 → N),
      BoundedFormula.realize_iSup]
    constructor
    · rintro ⟨⟨c, hc⟩, hreal⟩
      rw [HintikkaCode.realize_toFormula_iff_hintikkaCode_eq] at hreal
      exact hreal ▸ hc
    · intro hmem
      exact ⟨⟨L.hintikkaCode k (Fin.elim0 : Fin 0 → N), hmem⟩,
        (HintikkaCode.realize_toFormula_iff_hintikkaCode_eq _ _).mpr rfl⟩
  constructor
  · intro hmem N _ hN
    rw [realize_sentence_iff_elim0, HintikkaCode.realize_toFormula_iff_hintikkaCode_eq] at hN
    rw [hdnf N, hN]
    exact hmem
  · intro hent
    rw [← hdnf M]
    exact hent M ((realize_sentence_iff_elim0 (M := M) _).mpr
      ((HintikkaCode.realize_toFormula_iff_hintikkaCode_eq _ _).mpr rfl))

/-- A countably infinite structure on `ℕ` over `relationalWorldLanguage Unit` where $R(x, y)$ holds
if and only if $x = 0$ and $y = 0$. -/
@[instance_reducible, nolint defsWithUnderscore]
def natRelPointedStructure : (relationalWorldLanguage Unit).Structure ℕ where
  funMap {_n} f _ := PEmpty.elim f
  RelMap {n} r xs :=
    match n, r with
    | 0, r => PEmpty.elim r
    | 1, r => PEmpty.elim r
    | 2, () => xs 0 = 0 ∧ xs 1 = 0
    | _ + 3, r => PEmpty.elim r

/-- A countably infinite structure on `ℕ` over `relationalWorldLanguage Unit` where $R(x, y)$ is
always false. -/
@[instance_reducible, nolint defsWithUnderscore]
def natRelEmptyStructure : (relationalWorldLanguage Unit).Structure ℕ where
  funMap {_n} f _ := PEmpty.elim f
  RelMap {n} r _ :=
    match n, r with
    | 0, r => PEmpty.elim r
    | 1, r => PEmpty.elim r
    | 2, () => False
    | _ + 3, r => PEmpty.elim r

/-- Reversed-entailment counterexample for Theorem 2 on canonical Hintikka constituents
`HintikkaCode (relationalWorldLanguage Unit) 2 0`: the tautological sentence $m = \top$ holds in
two countably infinite structures on `ℕ` with distinct depth-2 Hintikka constituents, and therefore
entails no single depth-2 Hintikka constituent under the literal condition $m \models C^j$. -/
theorem errata_thm2_reversed_entailment_hintikka_counterexample :
    let L := relationalWorldLanguage Unit
    let m : L.Sentence := ⊤
    (@Sentence.Realize L ℕ natRelPointedStructure m) ∧
      (@Sentence.Realize L ℕ natRelEmptyStructure m) ∧
      (∀ c : L.HintikkaCode 2 0,
        ¬ (∀ (M : Type) [L.Structure M], M ⊨ m → M ⊨ c.toFormula)) := by
  intro L m
  have hm1 : @Sentence.Realize L ℕ natRelPointedStructure m := by
    let _ := natRelPointedStructure; exact Sentence.realize_top ℕ
  have hm2 : @Sentence.Realize L ℕ natRelEmptyStructure m := by
    let _ := natRelEmptyStructure; exact Sentence.realize_top ℕ
  refine ⟨hm1, hm2, fun c hent ↦ ?_⟩
  have hc1 : @hintikkaCode L _ ℕ natRelPointedStructure 2 0 Fin.elim0 = c := by
    let _ := natRelPointedStructure
    exact (HintikkaCode.realize_toFormula_iff_hintikkaCode_eq c Fin.elim0).mp
      ((realize_sentence_iff_elim0 c.toFormula).mp (hent ℕ hm1))
  have hc2 : @hintikkaCode L _ ℕ natRelEmptyStructure 2 0 Fin.elim0 = c := by
    let _ := natRelEmptyStructure
    exact (HintikkaCode.realize_toFormula_iff_hintikkaCode_eq c Fin.elim0).mp
      ((realize_sentence_iff_elim0 c.toFormula).mp (hent ℕ hm2))
  have hcode_eq :
      @hintikkaCode L _ ℕ natRelPointedStructure 2 0 Fin.elim0 =
        @hintikkaCode L _ ℕ natRelEmptyStructure 2 0 Fin.elim0 := hc1.trans hc2.symm
  let r0 : L.Relations 2 := ()
  let φ : L.Sentence := (Relations.boundedFormula₂ (L := L) r0 (&0) (&0)).ex
  have hφ_rank : φ.quantifierRank ≤ 2 := by
    have h0 :
        (Relations.boundedFormula₂ (L := L) (α := Empty) (n := 1) r0 (&0) (&0)).quantifierRank =
          0 :=
      BoundedFormula.quantifierRank_boundedFormula r0 _
    dsimp only [φ]
    rw [BoundedFormula.quantifierRank_ex, h0]
    omega
  have hbf :
      @TauCeti.BFEquiv.{0, 0, 0, 0, 0} L _ ℕ ℕ natRelPointedStructure natRelEmptyStructure
        (Nat.cast.{1} 2) 0 Fin.elim0 Fin.elim0 :=
    (@hintikkaCode_eq_iff_bfEquiv L _ ℕ ℕ natRelPointedStructure natRelEmptyStructure
      2 0 Fin.elim0 Fin.elim0).mp hcode_eq
  have hbr := (@bfEquiv_natCast_iff_boundedRankEquiv L _ _ ℕ ℕ natRelPointedStructure
    natRelEmptyStructure 2 0 Fin.elim0 Fin.elim0).mp hbf
  have hiff := (@boundedRankEquiv_iff L ℕ ℕ natRelPointedStructure natRelEmptyStructure
    2 0 Fin.elim0 Fin.elim0).mp hbr φ hφ_rank
  have h1 : @BoundedFormula.Realize L ℕ natRelPointedStructure Empty 0 φ Empty.elim Fin.elim0 := by
    let _ := natRelPointedStructure
    dsimp only [φ]
    rw [BoundedFormula.realize_ex]
    refine ⟨0, ?_⟩
    rw [BoundedFormula.realize_rel₂]
    exact ⟨rfl, rfl⟩
  have h2 : @BoundedFormula.Realize L ℕ natRelEmptyStructure Empty 0 φ Empty.elim Fin.elim0 :=
    hiff.mp h1
  let _ := natRelEmptyStructure
  dsimp only [φ] at h2
  rw [BoundedFormula.realize_ex] at h2
  rcases h2 with ⟨x, hx⟩
  rw [BoundedFormula.realize_rel₂] at hx
  exact hx

/-! ### Section 2: Paper Definitions 2–4 (Q-Sentences, Attributive Constituents, Constituents) -/

/-- A 2-variable Q-pattern assigns a pair of signs $(\delta_r, \delta'_r) \in \{+1, -1\}^2$
(represented as `Bool × Bool`) to each binary predicate `r : P`, specifying the truth values of
$R_r(x_0, x_1)$ and $R_r(x_1, x_0)$. -/
@[nolint defsWithUnderscore]
abbrev QPattern (P : Type u) : Type u :=
  P → Bool × Bool

/-- The number of 2-variable Q-patterns over a finite predicate set `P` is $4^{|\mathbf{P}|}$. -/
theorem card_qPattern (P : Type u) [Fintype P] [DecidableEq P] :
    Fintype.card (QPattern P) = 4 ^ Fintype.card P := by
  simp [QPattern, Fintype.card_prod, Fintype.card_bool]

/-- The combinatorial parameter $K = 4^{|\mathbf{P}| \times |\mathbf{E}|^2} / 2$ counting
pair-indexed signed Q-combinations modulo orientation symmetry. -/
@[nolint defsWithUnderscore]
def paperQSentenceCount (numPred numEnt : ℕ) : ℕ :=
  4 ^ (numPred * numEnt ^ 2) / 2

/-- For nonempty predicate and entity sets,
$4^{|\mathbf{P}| \times |\mathbf{E}|^2} / 2 = 2^{2 |\mathbf{P}| \cdot |\mathbf{E}|^2 - 1}$. -/
theorem paperQSentenceCount_eq_two_pow {numPred numEnt : ℕ}
    (hP : 0 < numPred) (hE : 0 < numEnt) :
    paperQSentenceCount numPred numEnt = 2 ^ (2 * (numPred * numEnt ^ 2) - 1) := by
  unfold paperQSentenceCount
  have hpos : 0 < 2 * (numPred * numEnt ^ 2) :=
    Nat.mul_pos (by decide) (Nat.mul_pos hP (Nat.pow_pos hE))
  have h4 : (4 : ℕ) ^ (numPred * numEnt ^ 2) = 2 ^ (2 * (numPred * numEnt ^ 2)) := by
    change (2 ^ 2) ^ (numPred * numEnt ^ 2) = 2 ^ (2 * (numPred * numEnt ^ 2))
    rw [← pow_mul]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [h4, hk, Nat.succ_sub_one, pow_succ, Nat.mul_div_cancel _ (by decide)]

/-- For nonempty predicate and entity sets, `paperQSentenceCount numPred numEnt` is strictly
positive. -/
theorem paperQSentenceCount_pos {numPred numEnt : ℕ} (hP : 0 < numPred) (hE : 0 < numEnt) :
    0 < paperQSentenceCount numPred numEnt := by
  rw [paperQSentenceCount_eq_two_pow hP hE]
  exact Nat.pow_pos (by decide)

/-- The 2-variable first-order Q-formula
$Q_q(x_0, x_1) = \bigwedge_{r \in \mathbf{P}} (\delta_r R_r(x_0, x_1) \land
\delta'_r R_r(x_1, x_0))$ in `(worldLanguage P E).BoundedFormula Empty 2`. -/
@[nolint defsWithUnderscore]
noncomputable def qFormula {P : Type u} {E : Type v} [Fintype P] (q : QPattern P) :
    (worldLanguage P E).BoundedFormula Empty 2 :=
  finsetInfBoundedFormula Finset.univ fun r : P ↦
    signedBoundedFormula (q r).1
      (Relations.boundedFormula₂ (L := worldLanguage P E) r (&0) (&1)) ⊓
    signedBoundedFormula (q r).2
      (Relations.boundedFormula₂ (L := worldLanguage P E) r (&1) (&0))

/-- The grounded Q-sentence $Q_q(a, b)$ evaluated on two entity constants `a b : E`. -/
@[nolint defsWithUnderscore]
noncomputable def qGroundedSentence {P : Type u} {E : Type v} [Fintype P] (q : QPattern P)
    (a b : E) : (worldLanguage P E).Sentence :=
  finsetInfSentence Finset.univ fun r : P ↦
    signedAtomSentence r a b (q r).1 ⊓ signedAtomSentence r b a (q r).2

/-- The unique Q-pattern realized by an ordered pair of elements `(x, y)` in a first-order
structure `M` over `worldLanguage P E`. -/
@[nolint defsWithUnderscore]
noncomputable def realizedQPattern {P : Type u} {E : Type v} (M : Type w)
    [(worldLanguage P E).Structure M] (x y : M) : QPattern P :=
  fun r ↦ by
    classical
    exact
      (decide (Structure.RelMap (L := worldLanguage P E) (n := 2) r ![x, y]),
       decide (Structure.RelMap (L := worldLanguage P E) (n := 2) r ![y, x]))

/-- The first component `(realizedQPattern M x y r).1` is `true` if and only if `r` holds on
`![x, y]`. -/
@[simp]
theorem realizedQPattern_fst_eq_true_iff {P : Type u} {E : Type v} (M : Type w)
    [(worldLanguage P E).Structure M] (x y : M) (r : P) :
    (realizedQPattern (P := P) (E := E) M x y r).1 = true ↔
      Structure.RelMap (L := worldLanguage P E) (n := 2) r ![x, y] := by
  classical
  simp [realizedQPattern]

/-- The second component `(realizedQPattern M x y r).2` is `true` if and only if `r` holds on
`![y, x]`. -/
@[simp]
theorem realizedQPattern_snd_eq_true_iff {P : Type u} {E : Type v} (M : Type w)
    [(worldLanguage P E).Structure M] (x y : M) (r : P) :
    (realizedQPattern (P := P) (E := E) M x y r).2 = true ↔
      Structure.RelMap (L := worldLanguage P E) (n := 2) r ![y, x] := by
  classical
  simp [realizedQPattern]

/-- A pair `(x, y)` in a structure `M` satisfies `qFormula q` if and only if `q` equals
`realizedQPattern M x y`. -/
@[simp]
theorem realize_qFormula_iff {P : Type u} {E : Type v} [Fintype P] (M : Type w)
    [(worldLanguage P E).Structure M] (q : QPattern P) (x y : M) :
    (qFormula (E := E) q).Realize Empty.elim ![x, y] ↔
      q = realizedQPattern (P := P) (E := E) M x y := by
  simp only [qFormula, realize_finsetInfBoundedFormula, Finset.mem_univ, forall_true_left,
    BoundedFormula.realize_inf]
  have h1 : ∀ r : P,
      (Relations.boundedFormula₂ (L := worldLanguage P E) r (&0) (&1)).Realize
        Empty.elim (![x, y] : Fin 2 → M) ↔
      (realizedQPattern (P := P) (E := E) M x y r).1 = true := fun r ↦ by
    rw [realize_worldRel₂, realizedQPattern_fst_eq_true_iff]; rfl
  have h2 : ∀ r : P,
      (Relations.boundedFormula₂ (L := worldLanguage P E) r (&1) (&0)).Realize
        Empty.elim (![x, y] : Fin 2 → M) ↔
      (realizedQPattern (P := P) (E := E) M x y r).2 = true := fun r ↦ by
    rw [realize_worldRel₂, realizedQPattern_snd_eq_true_iff]; rfl
  constructor
  · intro h
    ext r : 1
    exact Prod.ext ((realize_signedBoundedFormula_iff_eq_bool (h1 r)).mp (h r).1).symm
      ((realize_signedBoundedFormula_iff_eq_bool (h2 r)).mp (h r).2).symm
  · rintro rfl r
    exact ⟨(realize_signedBoundedFormula_iff_eq_bool (h1 r)).mpr rfl,
           (realize_signedBoundedFormula_iff_eq_bool (h2 r)).mpr rfl⟩

/-- Every pair `(x, y)` in a structure `M` satisfies a unique Q-formula. -/
theorem existsUnique_qPattern_realize {P : Type u} {E : Type v} [Fintype P] (M : Type w)
    [(worldLanguage P E).Structure M] (x y : M) :
    ∃! q : QPattern P, (qFormula (E := E) q).Realize Empty.elim ![x, y] :=
  ⟨realizedQPattern (P := P) (E := E) M x y, (realize_qFormula_iff M _ x y).mpr rfl,
    fun q hq ↦ (realize_qFormula_iff M q x y).mp hq⟩

/-- An attributive pattern assigns a sign $\delta_i \in \{+1, -1\}$ (as `Bool`) to each Q-pattern
$i \in \mathcal{I}_{\mathcal{Q}}$, specifying which Q-relations an entity $x$ realizes with at
least one entity $b$. -/
@[nolint defsWithUnderscore]
abbrev AttributivePattern (P : Type u) : Type u :=
  QPattern P → Bool

/-- The number of attributive patterns over a finite predicate set `P` is
$2^{|\mathcal{I}_{\mathcal{Q}}|} = 2^{4^{|\mathbf{P}|}}$. -/
theorem card_attributivePattern (P : Type u) [Fintype P] [DecidableEq P] :
    Fintype.card (AttributivePattern P) = 2 ^ (4 ^ Fintype.card P) := by
  simp [AttributivePattern, Fintype.card_bool]

/-- The 1-variable attributive constituent formula
$C_t(x) = \bigwedge_{q \in \mathcal{I}_{\mathcal{Q}}} \delta_{t(q)} (\exists b,\, Q_q(x, b))$. -/
@[nolint defsWithUnderscore]
noncomputable def attributiveFormula {P : Type u} {E : Type v} [Fintype P]
    (t : AttributivePattern P) : (worldLanguage P E).BoundedFormula Empty 1 := by
  classical
  exact finsetInfBoundedFormula Finset.univ fun q : QPattern P ↦
    signedBoundedFormula (t q) (qFormula (E := E) q).ex

/-- The unique attributive pattern realized by an element `x : M` in a structure `M`, recording
which Q-patterns `q` are realized by `(x, y)` for some `y : M`. -/
@[nolint defsWithUnderscore]
noncomputable def realizedAttributivePattern {P : Type u} {E : Type v} (M : Type w)
    [(worldLanguage P E).Structure M] (x : M) : AttributivePattern P :=
  fun q ↦ by
    classical
    exact decide (∃ y : M, realizedQPattern (P := P) (E := E) M x y = q)

/-- `realizedAttributivePattern M x q` is `true` if and only if some `y : M` realizes Q-pattern `q`
with `x`. -/
@[simp]
theorem realizedAttributivePattern_eq_true_iff {P : Type u} {E : Type v} (M : Type w)
    [(worldLanguage P E).Structure M] (x : M) (q : QPattern P) :
    realizedAttributivePattern (P := P) (E := E) M x q = true ↔
      ∃ y : M, realizedQPattern (P := P) (E := E) M x y = q := by
  classical
  simp [realizedAttributivePattern]

private theorem snoc_singleton_eq_pair {α : Type*} (x y : α) :
    Fin.snoc (![x] : Fin 1 → α) y = ![x, y] := by
  ext ⟨i, hi⟩
  rcases i with _ | i
  · rfl
  · obtain rfl : i = 0 := by omega
    rfl

private theorem snoc_default_eq_singleton {α : Type*} (x : α) :
    Fin.snoc (default : Fin 0 → α) x = ![x] := by
  ext ⟨i, hi⟩
  obtain rfl : i = 0 := by omega
  rfl

/-- An entity `x` in any structure `M` (finite or infinite) satisfies `attributiveFormula t` if and
only if `t` equals `realizedAttributivePattern M x`. -/
@[simp]
theorem realize_attributiveFormula_iff {P : Type u} {E : Type v} [Fintype P] (M : Type w)
    [(worldLanguage P E).Structure M] (t : AttributivePattern P) (x : M) :
    (attributiveFormula (E := E) t).Realize Empty.elim ![x] ↔
      t = realizedAttributivePattern (P := P) (E := E) M x := by
  classical
  simp only [attributiveFormula, realize_finsetInfBoundedFormula, Finset.mem_univ,
    forall_true_left]
  have hex : ∀ q : QPattern P,
      (qFormula (E := E) q).ex.Realize Empty.elim (![x] : Fin 1 → M) ↔
        realizedAttributivePattern (P := P) (E := E) M x q = true := fun q ↦ by
    rw [BoundedFormula.realize_ex, realizedAttributivePattern_eq_true_iff]
    refine exists_congr fun y ↦ ?_
    rw [snoc_singleton_eq_pair, realize_qFormula_iff, eq_comm]
  exact ⟨fun h ↦ by ext q; exact ((realize_signedBoundedFormula_iff_eq_bool (hex q)).mp (h q)).symm,
    by rintro rfl q; exact (realize_signedBoundedFormula_iff_eq_bool (hex q)).mpr rfl⟩

/-- Every element `x : M` in a structure `M` satisfies a unique attributive constituent formula. -/
theorem existsUnique_attributivePattern_realize {P : Type u} {E : Type v} [Fintype P] (M : Type w)
    [(worldLanguage P E).Structure M] (x : M) :
    ∃! t : AttributivePattern P, (attributiveFormula (E := E) t).Realize Empty.elim ![x] :=
  ⟨realizedAttributivePattern (P := P) (E := E) M x,
    (realize_attributiveFormula_iff M _ x).mpr rfl,
    fun t ht ↦ (realize_attributiveFormula_iff M t x).mp ht⟩

/-- A constituent specification $C^w$ is a finite set of attributive patterns that are exemplified
in the world; its cardinality is its width $w$. -/
@[nolint defsWithUnderscore]
abbrev ConstituentSpec (P : Type u) : Type u :=
  Finset (AttributivePattern P)

/-- The width $w = |C|$ of a constituent specification `C`, i.e., the number of distinct
attributive constituents present in `C`. -/
@[nolint defsWithUnderscore]
def ConstituentSpec.width {P : Type u} (C : ConstituentSpec P) : ℕ :=
  C.card

/-- The positive existential constituent conjunction $\bigwedge_{t \in C} \exists x,\, C_t(x)$. -/
@[nolint defsWithUnderscore]
noncomputable def constituentPositiveSentence {P : Type u} {E : Type v} [Fintype P]
    (C : ConstituentSpec P) : (worldLanguage P E).Sentence :=
  finsetInfSentence C fun t ↦ (attributiveFormula (E := E) t).ex

/-- The universal closure sentence $\forall x,\, \bigvee_{t \in C} C_t(x)$ ensuring that every
entity in the world realizes one of the attributive constituents in `C`. -/
@[nolint defsWithUnderscore]
noncomputable def constituentExhaustiveSentence {P : Type u} {E : Type v} [Fintype P]
    (C : ConstituentSpec P) : (worldLanguage P E).Sentence :=
  (finsetSupBoundedFormula C fun t ↦ attributiveFormula (E := E) t).all

/-- Hintikka's complete constituent sentence
$C^w = \left(\bigwedge_{t \in C} \exists x,\, C_t(x)\right) \land
\left(\forall x,\, \bigvee_{t \in C} C_t(x)\right)$, asserting that the set of attributive
constituents realized in the world is exactly `C`. -/
@[nolint defsWithUnderscore]
noncomputable def constituentSentence {P : Type u} {E : Type v} [Fintype P]
    (C : ConstituentSpec P) : (worldLanguage P E).Sentence :=
  constituentPositiveSentence (E := E) C ⊓ constituentExhaustiveSentence (E := E) C

/-- The constituent realized by a first-order structure `M`, consisting of all attributive patterns
realized by at least one element of `M`. -/
@[nolint defsWithUnderscore]
noncomputable def realizedConstituent {P : Type u} {E : Type v} [Fintype P] (M : Type w)
    [(worldLanguage P E).Structure M] : ConstituentSpec P := by
  classical
  exact Finset.univ.filter fun t : AttributivePattern P ↦
    ∃ x : M, realizedAttributivePattern (P := P) (E := E) M x = t

/-- An attributive pattern `t` belongs to `realizedConstituent M` if and only if some `x : M`
realizes `t`. -/
@[simp]
theorem mem_realizedConstituent_iff {P : Type u} {E : Type v} [Fintype P] (M : Type w)
    [(worldLanguage P E).Structure M] (t : AttributivePattern P) :
    t ∈ realizedConstituent (P := P) (E := E) M ↔
      ∃ x : M, realizedAttributivePattern (P := P) (E := E) M x = t := by
  classical
  simp [realizedConstituent]

/-- A structure `M` satisfies `constituentPositiveSentence C` iff `C ⊆ realizedConstituent M`. -/
@[simp]
theorem realize_constituentPositiveSentence_iff {P : Type u} {E : Type v} [Fintype P]
    (M : Type w) [(worldLanguage P E).Structure M] (C : ConstituentSpec P) :
    M ⊨ constituentPositiveSentence (E := E) C ↔
      C ⊆ realizedConstituent (P := P) (E := E) M := by
  simp only [constituentPositiveSentence, realize_finsetInfSentence, Finset.subset_iff,
    mem_realizedConstituent_iff]
  refine forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
  change (attributiveFormula (E := E) t).ex.Realize (default : Empty → M) (default : Fin 0 → M) ↔
    ∃ x : M, realizedAttributivePattern (P := P) (E := E) M x = t
  rw [BoundedFormula.realize_ex, subsingleton_empty_fun (default : Empty → M)]
  refine exists_congr fun x ↦ ?_
  rw [snoc_default_eq_singleton, realize_attributiveFormula_iff, eq_comm]

/-- A structure `M` satisfies `constituentExhaustiveSentence C` iff
`realizedConstituent M ⊆ C`. -/
@[simp]
theorem realize_constituentExhaustiveSentence_iff {P : Type u} {E : Type v} [Fintype P]
    (M : Type w) [(worldLanguage P E).Structure M] (C : ConstituentSpec P) :
    M ⊨ constituentExhaustiveSentence (E := E) C ↔
      realizedConstituent (P := P) (E := E) M ⊆ C := by
  change (finsetSupBoundedFormula C fun t ↦ attributiveFormula (E := E) t).all.Realize
      (default : Empty → M) (default : Fin 0 → M) ↔
    realizedConstituent (P := P) (E := E) M ⊆ C
  rw [BoundedFormula.realize_all, subsingleton_empty_fun (default : Empty → M),
    Finset.subset_iff]
  simp only [snoc_default_eq_singleton, realize_finsetSupBoundedFormula,
    realize_attributiveFormula_iff, mem_realizedConstituent_iff]
  refine ⟨fun h t ⟨x, hx⟩ ↦ ?_, fun h x ↦ ⟨_, h ⟨x, rfl⟩, rfl⟩⟩
  obtain ⟨t', ht'C, rfl⟩ := h x
  exact hx ▸ ht'C

/-- A structure `M` (finite or countably infinite) satisfies `constituentSentence C` if and only if
`C` equals `realizedConstituent M`. -/
@[simp]
theorem realize_constituentSentence_iff {P : Type u} {E : Type v} [Fintype P]
    (M : Type w) [(worldLanguage P E).Structure M] (C : ConstituentSpec P) :
    M ⊨ constituentSentence (E := E) C ↔
      C = realizedConstituent (P := P) (E := E) M := by
  rw [constituentSentence, Sentence.realize_inf, realize_constituentPositiveSentence_iff,
    realize_constituentExhaustiveSentence_iff, Finset.Subset.antisymm_iff]

attribute [irreducible] qFormula attributiveFormula realizedConstituent

/-- Distinct constituents are mutually exclusive in every first-order structure `M`. -/
theorem not_realize_constituentSentence_and_of_ne {P : Type u} {E : Type v} [Fintype P]
    (M : Type w) [(worldLanguage P E).Structure M] {C₁ C₂ : ConstituentSpec P} (hne : C₁ ≠ C₂) :
    ¬ (M ⊨ (constituentSentence (E := E) C₁ ⊓ constituentSentence (E := E) C₂)) := by
  rw [Sentence.realize_inf, realize_constituentSentence_iff, realize_constituentSentence_iff]
  rintro ⟨rfl, h2⟩
  exact hne h2.symm

/-- Constituents partition all structures over `worldLanguage P E`: every structure `M` satisfies a
unique constituent sentence. -/
theorem existsUnique_constituentSpec_realize {P : Type u} {E : Type v} [Fintype P]
    (M : Type w) [(worldLanguage P E).Structure M] :
    ∃! C : ConstituentSpec P, M ⊨ constituentSentence (E := E) C :=
  ⟨realizedConstituent (P := P) (E := E) M,
    (realize_constituentSentence_iff M _).mpr rfl,
    fun C hC ↦ (realize_constituentSentence_iff M C).mp hC⟩

/-- The number of constituent specifications of width `w` over an attributive pattern universe `α`
is $\binom{|\alpha|}{w}$. -/
theorem card_constituents_of_width {α : Type*} [Fintype α] (w : ℕ) :
    (Finset.powersetCard w (Finset.univ : Finset α)).card = Nat.choose (Fintype.card α) w := by
  rw [Finset.card_powersetCard, Finset.card_univ]

/-- The number of constituents of width `S_obs.card + i` that contain a fixed observed set
`S_obs : Finset α` of $c = |S_{\mathrm{obs}}|$ distinct attributive constituents is
$\binom{|\alpha| - c}{i}$. -/
theorem card_compatible_constituents_of_width {α : Type*} [Fintype α] [DecidableEq α]
    (S_obs : Finset α) (i : ℕ) :
    ((Finset.powersetCard (S_obs.card + i) (Finset.univ : Finset α)).filter
      (fun C ↦ S_obs ⊆ C)).card = Nat.choose (Fintype.card α - S_obs.card) i := by
  have hcard_sdiff : (Finset.univ \ S_obs).card = Fintype.card α - S_obs.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S_obs), Finset.card_univ]
  rw [← hcard_sdiff, ← Finset.card_powersetCard i (Finset.univ \ S_obs)]
  refine Finset.card_bij (fun C _ ↦ C \ S_obs) ?_ ?_ ?_
  · intro C hC
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hC
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ C) Finset.Subset.rfl, ?_⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC.2, hC.1, Nat.add_sub_cancel_left]
  · intro C₁ hC₁ C₂ hC₂ hEq
    simp only [Finset.mem_filter] at hC₁ hC₂
    rw [← Finset.sdiff_union_of_subset hC₁.2, ← Finset.sdiff_union_of_subset hC₂.2, hEq]
  · intro D hD
    rw [Finset.mem_powersetCard] at hD
    have hDisj : Disjoint D S_obs :=
      Finset.disjoint_of_subset_left hD.1 Finset.sdiff_disjoint
    refine ⟨S_obs ∪ D, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      rw [Finset.card_union_of_disjoint hDisj.symm, hD.2]
      exact ⟨rfl, Finset.subset_union_left⟩
    · rw [Finset.union_comm, Finset.union_sdiff_cancel_right hDisj]

/-! ### Section 3: Errata Counterexamples for Definition 4 and Simplified Depth-2 Constituents -/

/-- A countably infinite structure on `ℕ` over `worldLanguage Unit Unit` where $R(x, y)$ holds iff
$x = 0 \land y = 0$. -/
@[instance_reducible, nolint defsWithUnderscore]
def natPointedStructure : (worldLanguage Unit Unit).Structure ℕ where
  funMap {n} f _ :=
    match n, f with
    | 0, () => 0
    | _ + 1, f => PEmpty.elim f
  RelMap {n} r xs :=
    match n, r with
    | 0, r => PEmpty.elim r
    | 1, r => PEmpty.elim r
    | 2, () => xs 0 = 0 ∧ xs 1 = 0
    | _ + 3, r => PEmpty.elim r

/-- A countably infinite structure on `ℕ` over `worldLanguage Unit Unit` where $R(x, y)$ is always
false. -/
@[instance_reducible, nolint defsWithUnderscore]
def natEmptyRelStructure : (worldLanguage Unit Unit).Structure ℕ where
  funMap {n} f _ :=
    match n, f with
    | 0, () => 0
    | _ + 1, f => PEmpty.elim f
  RelMap {n} r _ :=
    match n, r with
    | 0, r => PEmpty.elim r
    | 1, r => PEmpty.elim r
    | 2, () => False
    | _ + 3, r => PEmpty.elim r

/-- On the countably infinite domain `M = ℕ` equipped with `natPointedStructure`, two distinct
positive-only constituent sentences `constituentPositiveSentence C₁` and
`constituentPositiveSentence C₂` hold simultaneously, whereas the full constituent sentences with
universal closure are mutually exclusive. -/
theorem errata_thm2_positive_only_not_mutually_exclusive :
    let _ : (worldLanguage Unit Unit).Structure ℕ := natPointedStructure
    ∃ C₁ C₂ : ConstituentSpec Unit,
      C₁ ≠ C₂ ∧
      (ℕ ⊨ (constituentPositiveSentence (E := Unit) C₁ ⊓
            constituentPositiveSentence (E := Unit) C₂)) ∧
      ¬ (ℕ ⊨ (constituentSentence (E := Unit) C₁ ⊓
              constituentSentence (E := Unit) C₂)) := by
  classical
  let _ : (worldLanguage Unit Unit).Structure ℕ := natPointedStructure
  let t₀ : AttributivePattern Unit := realizedAttributivePattern (P := Unit) (E := Unit) ℕ 0
  let t₁ : AttributivePattern Unit := realizedAttributivePattern (P := Unit) (E := Unit) ℕ 1
  have ht_ne : t₀ ≠ t₁ := by
    intro h
    let qTrue : QPattern Unit := fun _ ↦ (true, true)
    have h00 : Structure.RelMap (L := worldLanguage Unit Unit) (n := 2) () (![0, 0] : Fin 2 → ℕ) :=
      ⟨rfl, rfl⟩
    have h0 : t₀ qTrue = true := by
      rw [realizedAttributivePattern_eq_true_iff]
      refine ⟨0, ?_⟩
      ext ⟨⟩
      · exact (realizedQPattern_fst_eq_true_iff ℕ 0 0 ()).mpr h00
      · exact (realizedQPattern_snd_eq_true_iff ℕ 0 0 ()).mpr h00
    have h1 : t₁ qTrue = true := h ▸ h0
    rw [realizedAttributivePattern_eq_true_iff] at h1
    rcases h1 with ⟨y, hy⟩
    have hy1 : (realizedQPattern (P := Unit) (E := Unit) ℕ 1 y ()).1 = true := by rw [hy]
    rw [realizedQPattern_fst_eq_true_iff] at hy1
    change (1 : ℕ) = 0 ∧ y = 0 at hy1
    exact Nat.one_ne_zero hy1.1
  let C₁ : ConstituentSpec Unit := {t₀}
  let C₂ : ConstituentSpec Unit := {t₀, t₁}
  have hC_ne : C₁ ≠ C₂ := by
    intro h
    have hmem : t₁ ∈ C₁ := by
      rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self t₁)
    rw [Finset.mem_singleton] at hmem
    exact ht_ne hmem.symm
  refine ⟨C₁, C₂, hC_ne, ?_, not_realize_constituentSentence_and_of_ne ℕ hC_ne⟩
  rw [Sentence.realize_inf, realize_constituentPositiveSentence_iff,
    realize_constituentPositiveSentence_iff]
  have h0_mem : t₀ ∈ realizedConstituent (P := Unit) (E := Unit) ℕ :=
    (mem_realizedConstituent_iff ℕ t₀).mpr ⟨0, rfl⟩
  have h1_mem : t₁ ∈ realizedConstituent (P := Unit) (E := Unit) ℕ :=
    (mem_realizedConstituent_iff ℕ t₁).mpr ⟨1, rfl⟩
  refine ⟨Finset.singleton_subset_iff.mpr h0_mem, ?_⟩
  rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨h0_mem, h1_mem⟩

/-- The literal reversed constituent entailment condition $m \models C^j$ on `ConstituentSpec`. -/
@[nolint defsWithUnderscore]
def SentenceEntailsConstituent {P : Type u} {E : Type v} [Fintype P]
    (m : (worldLanguage P E).Sentence) (C : ConstituentSpec P) : Prop :=
  ∀ (M : Type (max u v)) [(worldLanguage P E).Structure M],
    M ⊨ m → M ⊨ constituentSentence (E := E) C

/-- On a countably infinite universe `ℕ`, $m = \top$ holds in two structures realizing distinct
`ConstituentSpec` constituents and therefore entails no single constituent under $m \models C^j$. -/
theorem errata_thm2_reversed_entailment_counterexample :
    let m : (worldLanguage Unit Unit).Sentence := ⊤
    (@Sentence.Realize _ ℕ natPointedStructure m) ∧
      (@Sentence.Realize _ ℕ natEmptyRelStructure m) ∧
      (∀ C : ConstituentSpec Unit, ¬ SentenceEntailsConstituent (E := Unit) m C) := by
  intro m
  have hm1 : @Sentence.Realize _ ℕ natPointedStructure m := by
    let _ := natPointedStructure; exact Sentence.realize_top ℕ
  have hm2 : @Sentence.Realize _ ℕ natEmptyRelStructure m := by
    let _ := natEmptyRelStructure; exact Sentence.realize_top ℕ
  refine ⟨hm1, hm2, fun C hEnt ↦ ?_⟩
  have hC1 : C = @realizedConstituent Unit Unit _ ℕ natPointedStructure := by
    let _ := natPointedStructure
    exact (realize_constituentSentence_iff ℕ C).mp (hEnt ℕ hm1)
  have hC2 : C = @realizedConstituent Unit Unit _ ℕ natEmptyRelStructure := by
    let _ := natEmptyRelStructure
    exact (realize_constituentSentence_iff ℕ C).mp (hEnt ℕ hm2)
  have hne : @realizedConstituent Unit Unit _ ℕ natPointedStructure ≠
      @realizedConstituent Unit Unit _ ℕ natEmptyRelStructure := by
    intro hEq
    let t₀ := @realizedAttributivePattern Unit Unit ℕ natPointedStructure 0
    have ht₀_in : t₀ ∈ @realizedConstituent Unit Unit _ ℕ natPointedStructure := by
      let _ := natPointedStructure
      exact (mem_realizedConstituent_iff ℕ t₀).mpr ⟨0, rfl⟩
    rw [hEq] at ht₀_in
    let _ := natEmptyRelStructure
    rw [mem_realizedConstituent_iff] at ht₀_in
    rcases ht₀_in with ⟨x, hx⟩
    let qTrue : QPattern Unit := fun _ ↦ (true, true)
    have h0 : t₀ qTrue = true := by
      let _ := natPointedStructure
      have h00 : Structure.RelMap (L := worldLanguage Unit Unit) (n := 2) ()
          (![0, 0] : Fin 2 → ℕ) := ⟨rfl, rfl⟩
      rw [realizedAttributivePattern_eq_true_iff]
      refine ⟨0, ?_⟩
      ext ⟨⟩
      · exact (realizedQPattern_fst_eq_true_iff ℕ 0 0 ()).mpr h00
      · exact (realizedQPattern_snd_eq_true_iff ℕ 0 0 ()).mpr h00
    have hx_true : @realizedAttributivePattern Unit Unit ℕ natEmptyRelStructure x qTrue = true :=
      hx.symm ▸ h0
    rw [realizedAttributivePattern_eq_true_iff] at hx_true
    rcases hx_true with ⟨y, hy⟩
    have hy1 : (@realizedQPattern Unit Unit ℕ natEmptyRelStructure x y ()).1 = true := by rw [hy]
    rw [realizedQPattern_fst_eq_true_iff] at hy1
    exact hy1
  exact hne (hC1.symm.trans hC2)

/-- Countably infinite structure on `ℕ` where $R(x, y) \iff x = y$. -/
@[instance_reducible, nolint defsWithUnderscore]
def natDiagStructure : (worldLanguage Unit Unit).Structure ℕ where
  funMap {n} f _ :=
    match n, f with
    | 0, () => 0
    | _ + 1, f => PEmpty.elim f
  RelMap {n} r xs :=
    match n, r with
    | 0, r => PEmpty.elim r
    | 1, r => PEmpty.elim r
    | 2, () => xs 0 = xs 1
    | _ + 3, r => PEmpty.elim r

/-- Countably infinite structure on `ℕ` where $R(x, y) \iff x \ne y$. -/
@[instance_reducible, nolint defsWithUnderscore]
def natNonDiagStructure : (worldLanguage Unit Unit).Structure ℕ where
  funMap {n} f _ :=
    match n, f with
    | 0, () => 0
    | _ + 1, f => PEmpty.elim f
  RelMap {n} r xs :=
    match n, r with
    | 0, r => PEmpty.elim r
    | 1, r => PEmpty.elim r
    | 2, () => xs 0 ≠ xs 1
    | _ + 3, r => PEmpty.elim r

/-- Counterexample showing that the simplified equality-free depth-2 `ConstituentSpec` of
Definitions 2–4 does not determine arbitrary FOL sentences: on `ℕ`, `natDiagStructure`
($R(x, y) \iff x = y$) and `natNonDiagStructure` ($R(x, y) \iff x \ne y$) realize the exact same
`ConstituentSpec`, yet $\forall x,\, R(x, x)$ holds in the former and fails in the latter. This
explains why arbitrary-depth Hintikka constituents (`FirstOrder.Language.HintikkaCode`, which track
equality, diagonal predicates, and quantifier rank) are needed for Theorem 2. -/
theorem errata_thm2_fixed_depth2_insufficient :
    let m : (worldLanguage Unit Unit).Sentence :=
      (Relations.boundedFormula₂ (L := worldLanguage Unit Unit) () (&0) (&0)).all
    @realizedConstituent Unit Unit _ ℕ natDiagStructure =
        @realizedConstituent Unit Unit _ ℕ natNonDiagStructure ∧
      (@Sentence.Realize _ ℕ natDiagStructure m) ∧
      ¬ (@Sentence.Realize _ ℕ natNonDiagStructure m) := by
  intro m
  have hdiag : ∀ x y : ℕ,
      @realizedQPattern Unit Unit ℕ natDiagStructure x y () =
        if x = y then (true, true) else (false, false) := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      ext
      · exact (@realizedQPattern_fst_eq_true_iff Unit Unit ℕ natDiagStructure x x ()).mpr rfl
      · exact (@realizedQPattern_snd_eq_true_iff Unit Unit ℕ natDiagStructure x x ()).mpr rfl
    · have hne' : y ≠ x := Ne.symm hxy
      simp only [hxy, ↓reduceIte]
      ext
      · rw [Bool.eq_false_iff]
        intro h
        rw [@realizedQPattern_fst_eq_true_iff Unit Unit ℕ natDiagStructure x y ()] at h
        exact hxy h
      · rw [Bool.eq_false_iff]
        intro h
        rw [@realizedQPattern_snd_eq_true_iff Unit Unit ℕ natDiagStructure x y ()] at h
        exact hne' h
  have hnondiag : ∀ x y : ℕ,
      @realizedQPattern Unit Unit ℕ natNonDiagStructure x y () =
        if x = y then (false, false) else (true, true) := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      ext
      · rw [Bool.eq_false_iff]
        intro h
        rw [@realizedQPattern_fst_eq_true_iff Unit Unit ℕ natNonDiagStructure x x ()] at h
        exact h rfl
      · rw [Bool.eq_false_iff]
        intro h
        rw [@realizedQPattern_snd_eq_true_iff Unit Unit ℕ natNonDiagStructure x x ()] at h
        exact h rfl
    · have hne' : y ≠ x := Ne.symm hxy
      simp only [hxy, ↓reduceIte]
      ext
      · exact (@realizedQPattern_fst_eq_true_iff Unit Unit ℕ natNonDiagStructure x y ()).mpr hxy
      · exact (@realizedQPattern_snd_eq_true_iff Unit Unit ℕ natNonDiagStructure x y ()).mpr hne'
  have hpat_eq : ∀ x : ℕ,
      @realizedAttributivePattern Unit Unit ℕ natDiagStructure x =
        @realizedAttributivePattern Unit Unit ℕ natNonDiagStructure x := by
    intro x
    ext q
    apply Bool.eq_iff_iff.mpr
    rw [@realizedAttributivePattern_eq_true_iff Unit Unit ℕ natDiagStructure x q,
      @realizedAttributivePattern_eq_true_iff Unit Unit ℕ natNonDiagStructure x q]
    constructor
    · rintro ⟨y, hy⟩
      by_cases hxy : x = y
      · refine ⟨x + 1, ?_⟩
        funext ⟨⟩
        rw [hnondiag x (x + 1), ← hy, hdiag x y]
        simp [hxy]
      · refine ⟨x, ?_⟩
        funext ⟨⟩
        rw [hnondiag x x, ← hy, hdiag x y]
        simp [hxy]
    · rintro ⟨y, hy⟩
      by_cases hxy : x = y
      · refine ⟨x + 1, ?_⟩
        funext ⟨⟩
        rw [hdiag x (x + 1), ← hy, hnondiag x y]
        simp [hxy]
      · refine ⟨x, ?_⟩
        funext ⟨⟩
        rw [hdiag x x, ← hy, hnondiag x y]
        simp [hxy]
  refine ⟨?_, ?_, ?_⟩
  · ext t
    rw [@mem_realizedConstituent_iff Unit Unit _ ℕ natDiagStructure t,
      @mem_realizedConstituent_iff Unit Unit _ ℕ natNonDiagStructure t]
    exact exists_congr fun x ↦ by rw [hpat_eq x]
  · let _ := natDiagStructure
    let r0 : (worldLanguage Unit Unit).Relations 2 := ()
    rw [realize_sentence_iff_elim0]
    change (Relations.boundedFormula₂ (L := worldLanguage Unit Unit) r0 (&0) (&0)).all.Realize
      Empty.elim Fin.elim0
    rw [BoundedFormula.realize_all]
    intro x
    rw [BoundedFormula.realize_rel₂]
    rfl
  · let _ := natNonDiagStructure
    let r0 : (worldLanguage Unit Unit).Relations 2 := ()
    rw [realize_sentence_iff_elim0]
    change ¬ (Relations.boundedFormula₂ (L := worldLanguage Unit Unit) r0 (&0) (&0)).all.Realize
      Empty.elim Fin.elim0
    rw [BoundedFormula.realize_all]
    intro h
    have h0 := h 0
    rw [BoundedFormula.realize_rel₂] at h0
    exact h0 rfl

/-! ### Section 4: Worked Example — "Every Person Owns a Book" (eqs. (7)–(9)) -/

/-- Unary predicate symbols (`Person`, `Book`) for the worked example "Every person owns a book". -/
inductive BookUnaryPred : Type
  | person
  | book
  deriving DecidableEq

attribute [nolint defsWithUnderscore] instDecidableEqBookUnaryPred

@[nolint defsWithUnderscore]
instance : Fintype BookUnaryPred where
  elems := {.person, .book}
  complete x := by cases x <;> decide

/-- Binary predicate symbol (`Owns`) for the worked example "Every person owns a book". -/
inductive BookBinaryPred : Type
  | owns
  deriving DecidableEq

attribute [nolint defsWithUnderscore] instDecidableEqBookBinaryPred

@[nolint defsWithUnderscore]
instance : Fintype BookBinaryPred where
  elems := {.owns}
  complete x := by cases x; decide

/-- The purely relational first-order language for the worked example "Every person owns a book",
having genuine unary predicates $\mathrm{Person}(x)$, $\mathrm{Book}(y)$ and binary predicate
$\mathrm{Owns}(x, y)$. -/
@[expose, nolint defsWithUnderscore]
def bookExampleLanguage : FirstOrder.Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 0 => PEmpty
    | 1 => BookUnaryPred
    | 2 => BookBinaryPred
    | _ + 3 => PEmpty

instance instIsRelationalBookExampleLanguage : bookExampleLanguage.IsRelational :=
  fun _ ↦ ⟨fun x ↦ PEmpty.elim x⟩

instance instFiniteRelationsBookExampleLanguage :
    Finite (Σ l, bookExampleLanguage.Relations l) := by
  refine Finite.of_injective
    (f := fun p : Σ l, bookExampleLanguage.Relations l ↦
      (match p with
      | ⟨0, r⟩ => PEmpty.elim r
      | ⟨1, r⟩ => Sum.inl r
      | ⟨2, r⟩ => Sum.inr r
      | ⟨_ + 3, r⟩ => PEmpty.elim r : BookUnaryPred ⊕ BookBinaryPred)) ?_
  rintro ⟨l₁, r₁⟩ ⟨l₂, r₂⟩ h
  match l₁, r₁, l₂, r₂ with
  | 0, r₁, _, _ => exact PEmpty.elim r₁
  | _ + 3, r₁, _, _ => exact PEmpty.elim r₁
  | 1, _, 0, r₂ => exact PEmpty.elim r₂
  | 1, _, _ + 3, r₂ => exact PEmpty.elim r₂
  | 2, _, 0, r₂ => exact PEmpty.elim r₂
  | 2, _, _ + 3, r₂ => exact PEmpty.elim r₂
  | 1, r₁, 2, r₂ => cases h
  | 2, r₁, 1, r₂ => cases h
  | 1, r₁, 1, r₂ =>
    have h' : r₁ = r₂ := Sum.inl.inj h
    subst h'; rfl
  | 2, r₁, 2, r₂ =>
    have h' : r₁ = r₂ := Sum.inr.inj h
    subst h'; rfl

/-- The 1-variable formula $\mathrm{Person}(x_0)$ in `bookExampleLanguage`. -/
@[nolint defsWithUnderscore]
def personFormula : bookExampleLanguage.BoundedFormula Empty 1 :=
  Relations.boundedFormula₁ (L := bookExampleLanguage) .person (&0)

/-- The 2-variable formula $\mathrm{Book}(x_1)$ in `bookExampleLanguage`. -/
@[nolint defsWithUnderscore]
def bookSecondVarFormula : bookExampleLanguage.BoundedFormula Empty 2 :=
  Relations.boundedFormula₁ (L := bookExampleLanguage) .book (&1)

/-- The 2-variable formula $\mathrm{Owns}(x_0, x_1)$ in `bookExampleLanguage`. -/
@[nolint defsWithUnderscore]
def ownsFormula : bookExampleLanguage.BoundedFormula Empty 2 :=
  Relations.boundedFormula₂ (L := bookExampleLanguage) .owns (&0) (&1)

/-- Realization of `personFormula` at `![x]`. -/
@[simp]
theorem realize_personFormula {M : Type w} [bookExampleLanguage.Structure M] (x : M) :
    personFormula.Realize Empty.elim (![x] : Fin 1 → M) ↔
      Structure.RelMap (L := bookExampleLanguage) (n := 1) .person ![x] :=
  BoundedFormula.realize_rel₁ (L := bookExampleLanguage) (R := BookUnaryPred.person)

/-- Realization of `bookSecondVarFormula` at `![x, y]`. -/
@[simp]
theorem realize_bookSecondVarFormula {M : Type w} [bookExampleLanguage.Structure M] (x y : M) :
    bookSecondVarFormula.Realize Empty.elim (![x, y] : Fin 2 → M) ↔
      Structure.RelMap (L := bookExampleLanguage) (n := 1) .book ![y] :=
  BoundedFormula.realize_rel₁ (L := bookExampleLanguage) (R := BookUnaryPred.book)

/-- Realization of `ownsFormula` at `![x, y]`. -/
@[simp]
theorem realize_ownsFormula {M : Type w} [bookExampleLanguage.Structure M] (x y : M) :
    ownsFormula.Realize Empty.elim (![x, y] : Fin 2 → M) ↔
      Structure.RelMap (L := bookExampleLanguage) (n := 2) .owns ![x, y] :=
  BoundedFormula.realize_rel₂ (L := bookExampleLanguage) (R := BookBinaryPred.owns)

/-- The first-order sentence
$m = \forall x (\mathrm{Person}(x) \to \exists y (\mathrm{Book}(y) \land \mathrm{Owns}(x, y)))$
formalizing "Every person owns a book" (eq. (7)). -/
@[nolint defsWithUnderscore]
def everyPersonOwnsBookSentence : bookExampleLanguage.Sentence :=
  (personFormula.imp (bookSecondVarFormula ⊓ ownsFormula).ex).all

/-- `everyPersonOwnsBookSentence` has quantifier rank $2$. -/
theorem everyPersonOwnsBookSentence_quantifierRank :
    everyPersonOwnsBookSentence.quantifierRank = 2 := by
  have hp : personFormula.quantifierRank = 0 :=
    BoundedFormula.quantifierRank_boundedFormula
      (L := bookExampleLanguage) (l := 1) (R := BookUnaryPred.person) _
  have hb : bookSecondVarFormula.quantifierRank = 0 :=
    BoundedFormula.quantifierRank_boundedFormula
      (L := bookExampleLanguage) (l := 1) (R := BookUnaryPred.book) _
  have ho : ownsFormula.quantifierRank = 0 :=
    BoundedFormula.quantifierRank_boundedFormula
      (L := bookExampleLanguage) (l := 2) (R := BookBinaryPred.owns) _
  dsimp only [everyPersonOwnsBookSentence]
  rw [BoundedFormula.quantifierRank_all, BoundedFormula.quantifierRank_imp,
    BoundedFormula.quantifierRank_ex, BoundedFormula.quantifierRank_inf, hp, hb, ho]
  rfl

/-- Semantic characterization of `everyPersonOwnsBookSentence` in any structure `M`. -/
theorem realize_everyPersonOwnsBookSentence_iff (M : Type w) [bookExampleLanguage.Structure M] :
    M ⊨ everyPersonOwnsBookSentence ↔
      ∀ x : M,
        Structure.RelMap (L := bookExampleLanguage) (n := 1) .person ![x] →
        ∃ y : M,
          Structure.RelMap (L := bookExampleLanguage) (n := 1) .book ![y] ∧
          Structure.RelMap (L := bookExampleLanguage) (n := 2) .owns ![x, y] := by
  rw [realize_sentence_iff_elim0 (L := bookExampleLanguage) (M := M)]
  change (personFormula.imp (bookSecondVarFormula ⊓ ownsFormula).ex).all.Realize
      Empty.elim Fin.elim0 ↔ _
  rw [BoundedFormula.realize_all]
  refine forall_congr' fun x ↦ ?_
  have hsnoc : Fin.snoc (Fin.elim0 : Fin 0 → M) x = ![x] := by
    funext ⟨i, hi⟩
    obtain rfl : i = 0 := by omega
    simp [Fin.snoc]
  rw [hsnoc, BoundedFormula.realize_imp, realize_personFormula]
  refine imp_congr_right fun _ ↦ ?_
  rw [BoundedFormula.realize_ex]
  refine exists_congr fun y ↦ ?_
  rw [snoc_singleton_eq_pair, BoundedFormula.realize_inf, realize_bookSecondVarFormula,
    realize_ownsFormula]

/-- Unconditional depth-2 Hintikka DNF representation of "Every person owns a book" (eq. (9)):
directly instantiating Theorem 2 (`realize_infiniteWorldHintikkaDNF_iff`), every structure `M`
(finite or countably infinite) satisfies `everyPersonOwnsBookSentence` if and only if it satisfies
`infiniteWorldHintikkaDNF everyPersonOwnsBookSentence`. -/
theorem realize_everyPersonOwnsBookSentence_iff_dnf (M : Type w)
    [bookExampleLanguage.Structure M] :
    M ⊨ everyPersonOwnsBookSentence ↔ M ⊨ infiniteWorldHintikkaDNF everyPersonOwnsBookSentence :=
  realize_infiniteWorldHintikkaDNF_iff everyPersonOwnsBookSentence M

/-- The modified attributive constituent formula $C'_t(x)$ for the worked example (lines 151–160),
conjoining $[\mathrm{Person}(x) \land \exists y (\mathrm{Book}(y) \land \mathrm{Owns}(x, y))]$ or
$[\neg \mathrm{Person}(x)]$ with the depth-1 Hintikka attributive constituent `c.toFormula`. -/
@[nolint defsWithUnderscore]
noncomputable def bookExampleModifiedAttributiveFormula
    (c : bookExampleLanguage.HintikkaCode 1 1) (isPerson : Bool) :
    bookExampleLanguage.BoundedFormula Empty 1 :=
  if isPerson then
    (personFormula ⊓ (bookSecondVarFormula ⊓ ownsFormula).ex) ⊓ c.toFormula
  else
    personFormula.not ⊓ c.toFormula

/-- A structure `M` satisfies `everyPersonOwnsBookSentence` if and only if every entity `x : M`
satisfies `bookExampleModifiedAttributiveFormula c isPerson` for some realized depth-1 attributive
Hintikka code `c` and branch `isPerson : Bool`. -/
theorem realize_everyPersonOwnsBookSentence_iff_modifiedAttributive (M : Type w)
    [bookExampleLanguage.Structure M] :
    M ⊨ everyPersonOwnsBookSentence ↔
      ∀ x : M,
        ∃ c : bookExampleLanguage.HintikkaCode 1 1,
          ∃ isPerson : Bool,
            (bookExampleModifiedAttributiveFormula c isPerson).Realize Empty.elim ![x] := by
  rw [realize_everyPersonOwnsBookSentence_iff]
  constructor
  · intro hm x
    let c := bookExampleLanguage.hintikkaCode 1 (![x] : Fin 1 → M)
    have hc : c.toFormula.Realize Empty.elim (![x] : Fin 1 → M) :=
      (HintikkaCode.realize_toFormula_iff_hintikkaCode_eq c ![x]).mpr rfl
    by_cases hpx : Structure.RelMap (L := bookExampleLanguage) (n := 1) .person ![x]
    · refine ⟨c, true, ?_⟩
      simp only [bookExampleModifiedAttributiveFormula, ↓reduceIte, BoundedFormula.realize_inf,
        realize_personFormula, BoundedFormula.realize_ex]
      refine ⟨⟨hpx, ?_⟩, hc⟩
      obtain ⟨y, hyb, hyo⟩ := hm x hpx
      refine ⟨y, ?_⟩
      rw [snoc_singleton_eq_pair, realize_bookSecondVarFormula, realize_ownsFormula]
      exact ⟨hyb, hyo⟩
    · refine ⟨c, false, ?_⟩
      simp only [bookExampleModifiedAttributiveFormula, Bool.false_eq_true, ↓reduceIte,
        BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_personFormula]
      exact ⟨hpx, hc⟩
  · intro h x hpx
    obtain ⟨c, isPerson, his⟩ := h x
    cases isPerson
    · simp only [bookExampleModifiedAttributiveFormula, Bool.false_eq_true, ↓reduceIte,
        BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_personFormula] at his
      exact False.elim (his.1 hpx)
    · simp only [bookExampleModifiedAttributiveFormula, ↓reduceIte, BoundedFormula.realize_inf,
        realize_personFormula, BoundedFormula.realize_ex] at his
      obtain ⟨y, hy⟩ := his.1.2
      rw [snoc_singleton_eq_pair, realize_bookSecondVarFormula, realize_ownsFormula] at hy
      exact ⟨y, hy⟩

/-- A countably infinite structure on `ℕ` over `bookExampleLanguage` in which even natural numbers
`2k` are people, odd natural numbers `2k + 1` are books, and each person `2k` owns book `2k + 1`. -/
@[instance_reducible, nolint defsWithUnderscore]
def natBookStructure : bookExampleLanguage.Structure ℕ where
  funMap {_n} f _ := PEmpty.elim f
  RelMap {n} r xs :=
    match n, r with
    | 0, r => PEmpty.elim r
    | 1, .person => xs 0 % 2 = 0
    | 1, .book => xs 0 % 2 = 1
    | 2, .owns => xs 0 % 2 = 0 ∧ xs 1 = xs 0 + 1
    | _ + 3, r => PEmpty.elim r

/-- The countably infinite model `natBookStructure` on `ℕ` has infinitely many people and books and
satisfies both `everyPersonOwnsBookSentence` and its depth-2 Hintikka DNF. -/
theorem natBookStructure_models_everyPersonOwnsBook :
    let _ : bookExampleLanguage.Structure ℕ := natBookStructure
    (∀ k : ℕ, Structure.RelMap (L := bookExampleLanguage) (n := 1) .person ![2 * k]) ∧
    (∀ k : ℕ, Structure.RelMap (L := bookExampleLanguage) (n := 1) .book ![2 * k + 1]) ∧
    (ℕ ⊨ everyPersonOwnsBookSentence) ∧
    (ℕ ⊨ infiniteWorldHintikkaDNF everyPersonOwnsBookSentence) := by
  let _ : bookExampleLanguage.Structure ℕ := natBookStructure
  have hmod : ℕ ⊨ everyPersonOwnsBookSentence := by
    rw [realize_everyPersonOwnsBookSentence_iff]
    intro x hx
    change x % 2 = 0 at hx
    exact ⟨x + 1, by change (x + 1) % 2 = 1; omega, ⟨hx, rfl⟩⟩
  exact ⟨fun k ↦ Nat.mul_mod_right 2 k, fun k ↦ by change (2 * k + 1) % 2 = 1; omega,
    hmod, (realize_everyPersonOwnsBookSentence_iff_dnf ℕ).mp hmod⟩

end Papers.arxiv_2502_05744
