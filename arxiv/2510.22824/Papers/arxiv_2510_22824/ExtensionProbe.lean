module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirco A. Mannucci, "Logical GANs:
   Adversarial Learning through Ehrenfeucht Fraisse Games", arXiv:2510.22824 (v1),
   https://arxiv.org/abs/2510.22824v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22824.EFGame

/-!
# The Extension-Probe Game and Bounded EF Equivalence

This module formalizes Section 4.1 (*A Builder--Opponent View (Extension-Probe Game)*) of
Mirco A. Mannucci, *Logical GANs: Adversarial Learning through Ehrenfeucht--Fraïssé Games*
(`arXiv:2510.22824v1`), together with the source discrepancies comparison between the literal
one-sided
(forth-only) reading and the two-sided (back-and-forth) reading of the game. All results are
proved under standard Lean axioms.

## Source correspondence

- **Section 4.1, Definition 4.1** (`main.tex:150-152`): explicit two-sided Extension-Probe game
  strategy (`ExtensionProbeStrategy`) and winning predicate (`ExtensionProbeWins`) for
  $\mathrm{EP}_k(T)$.
- **Section 4.1, Proposition 4.2** (`\label{prop:ep_ef_equiv}`, `main.tex:154-157`): equivalence
  between winning $\mathrm{EP}_k(T)$ on $G$ and existence of a model $B \models T$ with a winning
  Duplicator strategy in $EF_k(G, B)$ (`prop_ep_ef_equiv`), together with the finite-signature
  sentence-indistinguishability and bounded-rank equivalence characterizations
  (`prop_ep_ef_equiv_sentenceIndistinguishable`,
  `extensionProbeWins_iff_exists_model_boundedRankEquiv`).
- **Source discrepancies comparison for Definition 4.1 and Proposition 4.2** (`main.tex:150-157`):
  formalization of the literal one-sided (forth-only) game (`ForthOnlyStrategy`,
  `ForthOnlyExtensionProbeWins`), proof of the forward implication
  (`extensionProbeWins_imp_forthOnlyExtensionProbeWins`), standing-hypotheses non-vacuity witness
  (`errata_counterexample_standing_hypotheses`), and counterexample refuting the converse at
  depth $k = 2$ on $G = \bot_{\mathrm{Fin}\,1}$ and $T = \mathrm{Th}(K_2)$
  (`forthOnlyExtensionProbeWins_errata_counterexample`,
  `not_extensionProbeWins_errata_counterexample`, `forthOnly_not_iff_duplicatorWinsEF_errata`).
-/

public section

namespace Papers.arxiv_2510_22824

open FirstOrder FirstOrder.Language

universe u v w w'

/-! ### Two-Sided Extension-Probe Game and Bounded EF Equivalence -/

section ExtensionProbe

variable {L : Language.{u, v}} [L.IsRelational]

/-- A winning $k$-round two-sided Extension-Probe strategy for Builder on `G` with respect to
theory `T`: Builder commits to a witness model `Target ⊨ T` together with a winning $k$-round
Ehrenfeucht–Fraïssé back-and-forth strategy between `G` and `Target`. -/
structure ExtensionProbeStrategy (L : Language.{u, v}) [L.IsRelational]
    (k : ℕ) (T : L.Theory) (G : Type w) [L.Structure G] : Type (max u v (w + 1)) where
  /-- Witness target carrier chosen by Builder. -/
  Target : Type w
  /-- First-order structure on the witness target carrier. -/
  targetStruct : L.Structure Target
  /-- Proof that the witness target satisfies the target theory `T`. -/
  target_models : @Theory.Model L Target targetStruct T
  /-- Winning `k`-round back-and-forth strategy maintaining partial isomorphisms. -/
  strategy : @TauCeti.EFStrategy L _ G Target _ targetStruct k 0 Fin.elim0 Fin.elim0

/-- Builder wins the two-sided $k$-round Extension-Probe game $\mathrm{EP}_k(T)$ on `G` when
there exists a winning `ExtensionProbeStrategy`. -/
def ExtensionProbeWins (L : Language.{u, v}) [L.IsRelational]
    (k : ℕ) (T : L.Theory) (G : Type w) [L.Structure G] : Prop :=
  Nonempty (ExtensionProbeStrategy L k T G)

/-- Definitional unfolding of `ExtensionProbeWins`. -/
theorem extensionProbeWins_def (k : ℕ) (T : L.Theory) (G : Type w) [L.Structure G] :
    ExtensionProbeWins L k T G = Nonempty (ExtensionProbeStrategy L k T G) := by rfl

/-- Characterization of winning $\mathrm{EP}_k(T)$ on `G` in terms of existence of a model
`B ⊨ T` with a winning $k$-round Duplicator strategy in $EF_k(G, B)$. -/
@[simp, grind =] theorem extensionProbeWins_iff {k : ℕ} {T : L.Theory}
    {G : Type w} [L.Structure G] :
    ExtensionProbeWins L k T G ↔
      ∃ (B : Type w) (instB : L.Structure B),
        @Theory.Model L B instB T ∧ @DuplicatorWinsEF L _ k G B _ instB := by
  constructor
  · rintro ⟨s⟩
    exact ⟨s.Target, s.targetStruct, s.target_models,
      (@duplicatorWinsEF_iff L _ G s.Target _ s.targetStruct k).mpr ⟨s.strategy⟩⟩
  · rintro ⟨B, instB, hBT, hwin⟩
    rcases (@duplicatorWinsEF_iff L _ G B _ instB k).mp hwin with ⟨s⟩
    exact ⟨⟨B, instB, hBT, s⟩⟩

/-- Equivalence of the two-sided Extension-Probe game $\mathrm{EP}_k(T)$ to bounded
Ehrenfeucht–Fraïssé equivalence: Builder wins $\mathrm{EP}_k(T)$ on `G` if and only if there
exists a model `B ⊨ T` such that Duplicator wins $EF_k(G, B)$. -/
theorem prop_ep_ef_equiv {k : ℕ} {T : L.Theory} {G : Type w} [L.Structure G] :
    ExtensionProbeWins L k T G ↔
      ∃ (B : Type w) (instB : L.Structure B),
        @Theory.Model L B instB T ∧ @DuplicatorWinsEF L _ k G B _ instB :=
  extensionProbeWins_iff

/-- Over a finite relational signature, Builder wins $\mathrm{EP}_k(T)$ on `G` if and only if
there exists a model `B ⊨ T` indistinguishable from `G` by all first-order sentences of quantifier
rank at most $k$. -/
theorem prop_ep_ef_equiv_sentenceIndistinguishable [Finite (Σ l, L.Relations l)]
    {k : ℕ} {T : L.Theory} {G : Type w} [L.Structure G] :
    ExtensionProbeWins L k T G ↔
      ∃ (B : Type w) (instB : L.Structure B),
        @Theory.Model L B instB T ∧ @SentenceIndistinguishableUpTo L k G B _ instB := by
  rw [prop_ep_ef_equiv]
  exact exists_congr fun B ↦ exists_congr fun instB ↦ and_congr_right fun _ ↦
    (@ef_characterization L _ _ G B _ instB k).symm

/-- Over a finite relational signature, Builder wins $\mathrm{EP}_k(T)$ on `G` if and only if
there exists a model `B ⊨ T` whose empty tuple satisfies `FirstOrder.Language.BoundedRankEquiv k`
with the empty tuple of `G`. -/
theorem extensionProbeWins_iff_exists_model_boundedRankEquiv [Finite (Σ l, L.Relations l)]
    {k : ℕ} {T : L.Theory} {G : Type w} [L.Structure G] :
    ExtensionProbeWins L k T G ↔
      ∃ (B : Type w) (instB : L.Structure B),
        @Theory.Model L B instB T ∧
          @Language.BoundedRankEquiv L G B _ instB k 0 Fin.elim0 Fin.elim0 := by
  rw [prop_ep_ef_equiv_sentenceIndistinguishable]
  exact exists_congr fun B ↦ exists_congr fun instB ↦ and_congr_right fun _ ↦
    @sentenceIndistinguishableUpTo_iff_boundedRankEquiv L k G B _ instB

/-- Every genuine model `G ⊨ T` wins $\mathrm{EP}_k(T)$ at every depth $k$ by taking $B = G$. -/
theorem ExtensionProbeWins.of_model {G : Type w} [instG : L.Structure G] {T : L.Theory}
    (hG : G ⊨ T) (k : ℕ) : ExtensionProbeWins L k T G :=
  extensionProbeWins_iff.mpr ⟨G, instG, hG, DuplicatorWinsEF.refl k G⟩

/-- Winning $\mathrm{EP}_k(T)$ is downward monotone in the depth budget $k$. -/
theorem ExtensionProbeWins.of_le {k₁ k₂ : ℕ} {T : L.Theory} {G : Type w} [L.Structure G]
    (hk : k₁ ≤ k₂) (h : ExtensionProbeWins L k₂ T G) : ExtensionProbeWins L k₁ T G := by
  rcases extensionProbeWins_iff.mp h with ⟨B, instB, hBT, hwin⟩
  exact extensionProbeWins_iff.mpr
    ⟨B, instB, hBT, @DuplicatorWinsEF.of_le L _ G B _ instB k₁ k₂ hk hwin⟩

/-- If Builder wins $\mathrm{EP}_k(T)$ on `G`, then `G` satisfies every sentence `φ ∈ T` of
quantifier rank at most `k`. -/
theorem ExtensionProbeWins.realize_of_mem_theory {k : ℕ} {T : L.Theory}
    {G : Type w} [L.Structure G] (h : ExtensionProbeWins L k T G)
    {φ : L.Sentence} (hφT : φ ∈ T) (hφk : BoundedFormula.quantifierRank φ ≤ k) : G ⊨ φ := by
  rcases extensionProbeWins_iff.mp h with ⟨B, instB, hBT, hwin⟩
  have hBφ : @Sentence.Realize L B instB φ := hBT.realize_of_mem φ hφT
  have hind := (@sentenceIndistinguishableUpTo_iff L k G B _ instB).mp
    (@DuplicatorWinsEF.sentenceIndistinguishableUpTo L _ G B _ instB k hwin)
  exact (hind φ hφk).mpr hBφ

/-! ### Literal One-Sided (Forth-Only) Game and Errata Counterexample -/

/-- A $k$-round one-sided (forth-only) strategy from `M` into `N`: at each round Opponent picks an
element $x \in M$ and Builder responds with $y \in N$ preserving `TauCeti.SameAtomicType`. -/
inductive ForthOnlyStrategy (L : Language.{u, v}) [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    ℕ → {n : ℕ} → (Fin n → M) → (Fin n → N) → Type (max w w') where
  | zero {n} {a : Fin n → M} {b : Fin n → N}
      (atomic : TauCeti.SameAtomicType (L := L) a b) : ForthOnlyStrategy L 0 a b
  | succ {k n} {a : Fin n → M} {b : Fin n → N}
      (atomic : TauCeti.SameAtomicType (L := L) a b) (forth : M → N)
      (forth_cont : ∀ x : M, ForthOnlyStrategy L k (Fin.snoc a x) (Fin.snoc b (forth x))) :
      ForthOnlyStrategy L (k + 1) a b

/-- Every two-sided `TauCeti.EFStrategy` restricts to a one-sided `ForthOnlyStrategy`. -/
def toForthOnlyStrategy {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    ∀ {k n : ℕ} {a : Fin n → M} {b : Fin n → N},
      TauCeti.EFStrategy L k a b → ForthOnlyStrategy L k a b
  | 0, _, _, _, .zero h => .zero h
  | _ + 1, _, _, _, .succ h f _ fc _ => .succ h f fun x ↦ toForthOnlyStrategy (fc x)

/-- Literal one-sided (forth-only) Extension-Probe winning predicate: there exists a model
`B ⊨ T` for which Builder has a $k$-round forth-only strategy against Opponent moves in `G`. -/
def ForthOnlyExtensionProbeWins (L : Language.{u, v}) [L.IsRelational]
    (k : ℕ) (T : L.Theory) (G : Type w) [L.Structure G] : Prop :=
  ∃ (B : Type w) (instB : L.Structure B),
    @Theory.Model L B instB T ∧
      Nonempty (@ForthOnlyStrategy L _ G B _ instB k 0 Fin.elim0 Fin.elim0)

/-- Definitional unfolding of `ForthOnlyExtensionProbeWins`. -/
theorem forthOnlyExtensionProbeWins_def (k : ℕ) (T : L.Theory) (G : Type w) [L.Structure G] :
    ForthOnlyExtensionProbeWins L k T G =
      ∃ (B : Type w) (instB : L.Structure B),
        @Theory.Model L B instB T ∧
          Nonempty (@ForthOnlyStrategy L _ G B _ instB k 0 Fin.elim0 Fin.elim0) := by rfl

/-- Any winning two-sided Extension-Probe strategy induces a winning one-sided (forth-only)
Extension-Probe strategy. -/
theorem extensionProbeWins_imp_forthOnlyExtensionProbeWins {k : ℕ} {T : L.Theory}
    {G : Type w} [L.Structure G] (h : ExtensionProbeWins L k T G) :
    ForthOnlyExtensionProbeWins L k T G := by
  rcases h with ⟨s⟩
  exact ⟨s.Target, s.targetStruct, s.target_models,
    ⟨@toForthOnlyStrategy L _ G s.Target _ s.targetStruct k 0 Fin.elim0 Fin.elim0 s.strategy⟩⟩

/-- Candidate `1`-vertex empty graph $G = \bot$ on `Fin 1`. -/
def errataProbeGraph : SimpleGraph (Fin 1) := ⊥

/-- Target `2`-vertex complete graph $B_0 = K_2 = \top$ on `Fin 2`. -/
def errataTargetGraph : SimpleGraph (Fin 2) := ⊤

/-- First-order `Language.graph`-structure on `Fin 1` induced by `errataProbeGraph`. -/
@[instance_reducible]
def errataProbeStructure : Language.graph.Structure (Fin 1) := errataProbeGraph.structure

/-- First-order `Language.graph`-structure on `Fin 2` induced by `errataTargetGraph`. -/
@[instance_reducible]
def errataTargetStructure : Language.graph.Structure (Fin 2) := errataTargetGraph.structure

/-- Complete first-order theory $T = \mathrm{Th}(K_2)$ of the $2$-vertex complete graph. -/
def errataCompleteGraphTheory : Language.graph.Theory :=
  @Language.completeTheory Language.graph (Fin 2) errataTargetStructure

/-- Both the candidate structure `Fin 1` and the target model `Fin 2` in the one-sided
Extension-Probe counterexample are finite and nonempty, and `Fin 2` models
`errataCompleteGraphTheory`. -/
theorem errata_counterexample_standing_hypotheses :
    Finite (Fin 1) ∧ Nonempty (Fin 1) ∧ Finite (Fin 2) ∧ Nonempty (Fin 2) ∧
      @Theory.Model Language.graph (Fin 2) errataTargetStructure errataCompleteGraphTheory := by
  let : Language.graph.Structure (Fin 2) := errataTargetStructure
  exact ⟨inferInstance, ⟨0⟩, inferInstance, ⟨0⟩, Language.model_completeTheory⟩

private theorem sameAtomicType_errata_const_zero {n : ℕ} (a : Fin n → Fin 1)
    {b : Fin n → Fin 2} (hb : ∀ i : Fin n, b i = 0) :
    @TauCeti.SameAtomicType Language.graph n (Fin 1) (Fin 2)
      errataProbeStructure errataTargetStructure _ a b := by
  let : Language.graph.Structure (Fin 1) := errataProbeStructure
  let : Language.graph.Structure (Fin 2) := errataTargetStructure
  refine (TauCeti.sameAtomicType_iff a b).mpr ⟨fun i j ↦ ?_, fun {l} r f ↦ ?_⟩
  · simp [Subsingleton.elim (a i) (a j), hb i, hb j]
  · cases r with
    | adj =>
      change errataProbeGraph.Adj (a (f 0)) (a (f 1)) ↔
        errataTargetGraph.Adj (b (f 0)) (b (f 1))
      simp [errataProbeGraph, errataTargetGraph, hb (f 0), hb (f 1)]

private def errataForthOnlyStrategy :
    ∀ (k : ℕ) {n : ℕ} (a : Fin n → Fin 1) {b : Fin n → Fin 2},
      (∀ i : Fin n, b i = 0) →
      @ForthOnlyStrategy Language.graph _ (Fin 1) (Fin 2)
        errataProbeStructure errataTargetStructure k n a b
  | 0, _, a, _, hb =>
    @ForthOnlyStrategy.zero Language.graph _ (Fin 1) (Fin 2)
      errataProbeStructure errataTargetStructure _ _ _ (sameAtomicType_errata_const_zero a hb)
  | k + 1, _, a, _, hb =>
    @ForthOnlyStrategy.succ Language.graph _ (Fin 1) (Fin 2)
      errataProbeStructure errataTargetStructure k _ _ _
      (sameAtomicType_errata_const_zero a hb) (fun _ ↦ 0) fun x ↦
      errataForthOnlyStrategy k (Fin.snoc a x) fun i ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [Fin.snoc_last]
        · simpa [Fin.snoc_castSucc] using hb j

/-- Under the literal one-sided (forth-only) game, Builder wins $\mathrm{EP}_k(\mathrm{Th}(K_2))$
on the `1`-vertex empty graph `Fin 1` for every round budget $k$. -/
theorem forthOnlyExtensionProbeWins_errata_counterexample (k : ℕ) :
    @ForthOnlyExtensionProbeWins Language.graph _ k errataCompleteGraphTheory
      (Fin 1) errataProbeStructure := by
  let : Language.graph.Structure (Fin 2) := errataTargetStructure
  exact ⟨Fin 2, errataTargetStructure, Language.model_completeTheory,
    ⟨errataForthOnlyStrategy k Fin.elim0 fun i ↦ i.elim0⟩⟩

/-- The rank-$2$ sentence $\exists x_0 \exists x_1,\, x_0 \ne x_1$ in `Language.graph`. -/
def twoDistinctVerticesSentence : Language.graph.Sentence :=
  (((Term.var (Sum.inr (0 : Fin 2))).bdEqual (Term.var (Sum.inr (1 : Fin 2)))).not).exs

/-- `twoDistinctVerticesSentence` has quantifier rank $2$. -/
@[simp] theorem quantifierRank_twoDistinctVerticesSentence :
    BoundedFormula.quantifierRank twoDistinctVerticesSentence = 2 := by
  simp [twoDistinctVerticesSentence]

/-- A `Language.graph`-structure `V` satisfies `twoDistinctVerticesSentence` iff `V` has two
distinct elements. -/
theorem realize_twoDistinctVerticesSentence_iff {V : Type w} [Language.graph.Structure V] :
    (V ⊨ twoDistinctVerticesSentence) ↔ ∃ xs : Fin 2 → V, xs 0 ≠ xs 1 := by
  rw [twoDistinctVerticesSentence, Sentence.Realize, BoundedFormula.realize_exs]
  simp [Term.bdEqual, BoundedFormula.Realize]

/-- At round budget $k = 2$, no model $B \models \mathrm{Th}(K_2)$ admits a winning Duplicator
strategy in $EF_2(\mathrm{Fin}\,1, B)$, so Builder does not win the two-sided game. -/
theorem not_extensionProbeWins_errata_counterexample :
    ¬ @ExtensionProbeWins Language.graph _ 2 errataCompleteGraphTheory
      (Fin 1) errataProbeStructure := by
  let : Language.graph.Structure (Fin 1) := errataProbeStructure
  intro hwin
  have hmem : twoDistinctVerticesSentence ∈ errataCompleteGraphTheory := by
    let : Language.graph.Structure (Fin 2) := errataTargetStructure
    change (Fin 2) ⊨ twoDistinctVerticesSentence
    rw [realize_twoDistinctVerticesSentence_iff]
    exact ⟨![0, 1], by decide⟩
  have hFin1 : (Fin 1) ⊨ twoDistinctVerticesSentence :=
    hwin.realize_of_mem_theory hmem (by simp)
  rw [realize_twoDistinctVerticesSentence_iff] at hFin1
  rcases hFin1 with ⟨xs, hne⟩
  exact hne (Subsingleton.elim (xs 0) (xs 1))

/-- Direct refutation of equivalence between the literal one-sided (forth-only) game and bounded
two-sided EF equivalence: at depth $k = 2$ over $\mathrm{Th}(K_2)$, Builder wins the forth-only
game on `Fin 1`, yet no model $B \models \mathrm{Th}(K_2)$ satisfies $EF_2(\mathrm{Fin}\,1, B)$. -/
theorem forthOnly_not_iff_duplicatorWinsEF_errata :
    @ForthOnlyExtensionProbeWins Language.graph _ 2 errataCompleteGraphTheory
      (Fin 1) errataProbeStructure ∧
    ¬ ∃ (B : Type) (instB : Language.graph.Structure B),
        @Theory.Model Language.graph B instB errataCompleteGraphTheory ∧
          @DuplicatorWinsEF Language.graph _ 2 (Fin 1) B errataProbeStructure instB :=
  ⟨forthOnlyExtensionProbeWins_errata_counterexample 2, fun h ↦
    not_extensionProbeWins_errata_counterexample
      ((@extensionProbeWins_iff Language.graph _ 2 errataCompleteGraphTheory
        (Fin 1) errataProbeStructure).mpr h)⟩

end ExtensionProbe

end Papers.arxiv_2510_22824
