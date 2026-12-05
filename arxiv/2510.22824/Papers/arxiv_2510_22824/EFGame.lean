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

public import PaperLib.ModelTheory.BackAndForth.EhrenfeuchtFraisse
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.ModelTheory.Graph

/-!
# Ehrenfeucht–Fraïssé Games and EF Round-Resilience

This module formalizes Section 3 (*Ehrenfeucht–Fraïssé Games*) and the round-resilience
pseudodistance surrogates of Section 3 and Section 5.3 of Mirco A. Mannucci,
*Logical GANs: Adversarial Learning through Ehrenfeucht--Fraïssé Games* (`arXiv:2510.22824v1`).
All results are proved under standard Lean axioms.

## Source correspondence

- **Section 3, Definition 3.1** (`main.tex:115-117`): pointed and unpointed $r$-round
  Ehrenfeucht–Fraïssé games (`DuplicatorWinsEFPointed`, `DuplicatorWinsEF`).
- **Section 3, Theorem 3.2** (`\label{thm:ef_char}`, `main.tex:119-122`): equivalence between
  bounded-rank first-order sentence indistinguishability (`SentenceIndistinguishableUpTo`) and
  existence of a winning $r$-round Duplicator strategy (`ef_characterization`,
  `ef_characterization_tfae`, `forall_duplicatorWinsEF_iff_elementarilyEquivalent`).
- **Section 3, EF round-resilience and pseudodistance** (`main.tex:124-126`): uncapped
  round-resilience $r^\star(\mathcal{A}, \mathcal{B}) \in \mathbb{N}_\infty$
  (`roundResilienceENat`, `min_roundResilienceENat_le`) and the uncapped reciprocal
  pseudodistance $\tilde{d}_{\mathrm{EF}}(\mathcal{A}, \mathcal{B}) = 1 / (1 + r^\star)$
  (`efInvPseudodistance`, ultrametric and triangle inequalities).
- **Section 5.3, depth-capped EF round-resilience and surrogates** (`main.tex:234`):
  $r^*(\mathcal{A}, \mathcal{B}; k)$ (`cappedRoundResilience`) together with the monotone
  surrogates $d_{\mathrm{EF}} = -r^*$ (`efNegSurrogate`, `efNegDistance`) and
  $\tilde{d}_{\mathrm{EF}} = 1 / (1 + r^*)$ (`efInvSurrogate`, `efInvDistance`).
-/

public section

namespace Papers.arxiv_2510_22824

open FirstOrder FirstOrder.Language

universe u v w w' w'' o

/-! ### Ehrenfeucht–Fraïssé Game and Bounded-Rank Indistinguishability -/

section EFGame

variable {L : Language.{u, v}} [L.IsRelational]

/-- Pointed $r$-round Ehrenfeucht–Fraïssé game: Duplicator has a winning $r$-round strategy
starting from paired $n$-tuples `a : Fin n → M` and `b : Fin n → N`. -/
def DuplicatorWinsEFPointed (L : Language.{u, v}) [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (r : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N) : Prop :=
  Nonempty (TauCeti.EFStrategy L r a b)

/-- Definitional unfolding of `DuplicatorWinsEFPointed`. -/
theorem duplicatorWinsEFPointed_def {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (r : ℕ) {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    DuplicatorWinsEFPointed L r a b = Nonempty (TauCeti.EFStrategy L r a b) := by rfl

/-- Unfolding characterization of `DuplicatorWinsEFPointed`. -/
@[simp, grind =] theorem duplicatorWinsEFPointed_iff {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {r n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    DuplicatorWinsEFPointed L r a b ↔ Nonempty (TauCeti.EFStrategy L r a b) := Iff.rfl

/-- Pointed $r$-round EF win is equivalent to ordinal depth-$r$ `TauCeti.BFEquiv`. -/
theorem duplicatorWinsEFPointed_iff_bfEquiv {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {r n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    DuplicatorWinsEFPointed L r a b ↔ TauCeti.BFEquiv (L := L) (r : Ordinal.{o}) n a b :=
  TauCeti.EFStrategy.nonempty_iff_bfEquiv

/-- Pointed $r$-round EF win is equivalent to equality of depth-$r$ Hintikka codes. -/
theorem duplicatorWinsEFPointed_iff_hintikkaCode_eq {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {r n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    DuplicatorWinsEFPointed L r a b ↔ L.hintikkaCode r a = L.hintikkaCode r b := by
  rw [duplicatorWinsEFPointed_iff_bfEquiv.{u, v, w, w', 0}, hintikkaCode_eq_iff_bfEquiv]

/-- Unpointed $r$-round Ehrenfeucht–Fraïssé game $EF_r(M, N)$: Duplicator has a winning $r$-round
strategy starting from the empty partial isomorphism. -/
def DuplicatorWinsEF (L : Language.{u, v}) [L.IsRelational]
    (r : ℕ) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] : Prop :=
  Nonempty (TauCeti.EFStrategy L r (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N))

/-- Definitional unfolding of `DuplicatorWinsEF`. -/
theorem duplicatorWinsEF_def (r : ℕ) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    DuplicatorWinsEF L r M N =
      Nonempty (TauCeti.EFStrategy L r (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)) := by rfl

/-- Unfolding characterization of `DuplicatorWinsEF`. -/
@[simp, grind =] theorem duplicatorWinsEF_iff {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {r : ℕ} :
    DuplicatorWinsEF L r M N ↔
      Nonempty (TauCeti.EFStrategy L r (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)) := Iff.rfl

/-- `DuplicatorWinsEF` is `DuplicatorWinsEFPointed` specialized to `Fin.elim0`. -/
theorem duplicatorWinsEF_eq_duplicatorWinsEFPointed {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (r : ℕ) :
    DuplicatorWinsEF L r M N =
      DuplicatorWinsEFPointed L r (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) := by rfl

/-- Duplicator wins $EF_r(M, N)$ iff the empty tuples of `M` and `N` satisfy `TauCeti.BFEquiv r`. -/
theorem duplicatorWinsEF_iff_bfEquiv {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {r : ℕ} :
    DuplicatorWinsEF L r M N ↔
      TauCeti.BFEquiv (L := L) (r : Ordinal.{o}) 0
        (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) :=
  TauCeti.EFStrategy.nonempty_iff_bfEquiv

/-- Duplicator wins $EF_r(M, N)$ iff the empty tuples have the same depth-$r$ Hintikka code. -/
theorem duplicatorWinsEF_iff_hintikkaCode_eq {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {r : ℕ} :
    DuplicatorWinsEF L r M N ↔
      L.hintikkaCode r (Fin.elim0 : Fin 0 → M) = L.hintikkaCode r (Fin.elim0 : Fin 0 → N) := by
  rw [duplicatorWinsEF_iff_bfEquiv.{u, v, w, w', 0}, hintikkaCode_eq_iff_bfEquiv]

/-- At round $0$, Duplicator wins $EF_0(M, N)$ iff the empty tuples have the same atomic type. -/
theorem duplicatorWinsEF_zero_iff_sameAtomicType {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    DuplicatorWinsEF L 0 M N ↔
      TauCeti.SameAtomicType (L := L) (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) := by
  rw [duplicatorWinsEF_iff_bfEquiv.{u, v, w, w', 0}, Nat.cast_zero, TauCeti.BFEquiv.zero]

/-- In any relational language without nullary relations, Duplicator wins $EF_0(M, N)$. -/
theorem duplicatorWinsEF_zero [IsEmpty (L.Relations 0)] {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] : DuplicatorWinsEF L 0 M N :=
  duplicatorWinsEF_zero_iff_sameAtomicType.mpr TauCeti.sameAtomicType_elim0

namespace DuplicatorWinsEF
/-- Duplicator always has a winning strategy in $EF_r(M, M)$ by playing the identity map. -/
@[refl] theorem refl (r : ℕ) (M : Type w) [L.Structure M] : DuplicatorWinsEF L r M M :=
  duplicatorWinsEF_iff_bfEquiv.{u, v, w, w, 0}.mpr
    (TauCeti.BFEquiv.refl (r : Ordinal.{0}) (Fin.elim0 : Fin 0 → M))

/-- Existence of a winning Duplicator strategy in $EF_r$ is symmetric. -/
@[symm] theorem symm {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {r : ℕ} (h : DuplicatorWinsEF L r M N) : DuplicatorWinsEF L r N M :=
  duplicatorWinsEF_iff_bfEquiv.{u, v, w', w, 0}.mpr
    (duplicatorWinsEF_iff_bfEquiv.{u, v, w, w', 0}.mp h).symm

/-- Existence of a winning Duplicator strategy in $EF_r$ is transitive across three structures. -/
@[trans] theorem trans {M : Type w} {N : Type w'} {P : Type w''}
    [L.Structure M] [L.Structure N] [L.Structure P] {r : ℕ}
    (hMN : DuplicatorWinsEF L r M N) (hNP : DuplicatorWinsEF L r N P) :
    DuplicatorWinsEF L r M P :=
  duplicatorWinsEF_iff_bfEquiv.{u, v, w, w'', 0}.mpr
    ((duplicatorWinsEF_iff_bfEquiv.{u, v, w, w', 0}.mp hMN).trans
      (duplicatorWinsEF_iff_bfEquiv.{u, v, w', w'', 0}.mp hNP))

/-- A winning Duplicator strategy for $r_2$ rounds restricts to any $r_1 \le r_2$. -/
theorem of_le {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (h : DuplicatorWinsEF L r₂ M N) :
    DuplicatorWinsEF L r₁ M N :=
  duplicatorWinsEF_iff_bfEquiv.{u, v, w, w', 0}.mpr
    ((duplicatorWinsEF_iff_bfEquiv.{u, v, w, w', 0}.mp h).mono (Nat.cast_le.mpr hr))

/-- Winning $EF_r(M, N)$ at any round $r$ implies winning at round $0$. -/
theorem zero_of_wins {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {r : ℕ} (h : DuplicatorWinsEF L r M N) : DuplicatorWinsEF L 0 M N :=
  h.of_le (Nat.zero_le r)

/-- Any first-order isomorphism `M ≃[L] N` induces a winning Duplicator strategy in $EF_r(M, N)$. -/
theorem of_equiv {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) (r : ℕ) : DuplicatorWinsEF L r M N := by
  rw [duplicatorWinsEF_iff_bfEquiv.{u, v, w, w', 0}]
  have hbf := e.bfEquiv (r : Ordinal.{0}) (Fin.elim0 : Fin 0 → M)
  rwa [Subsingleton.elim (e ∘ (Fin.elim0 : Fin 0 → M)) (Fin.elim0 : Fin 0 → N)] at hbf
end DuplicatorWinsEF

/-- Symmetry of `DuplicatorWinsEF` as an equivalence. -/
theorem duplicatorWinsEF_comm (r : ℕ) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    DuplicatorWinsEF L r M N ↔ DuplicatorWinsEF L r N M :=
  ⟨DuplicatorWinsEF.symm, DuplicatorWinsEF.symm⟩

/-- Bounded-rank first-order sentence indistinguishability: two `L`-structures `M` and `N`
satisfy the same first-order sentences of quantifier rank at most `r`. -/
def SentenceIndistinguishableUpTo (L : Language.{u, v}) (r : ℕ)
    (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] : Prop :=
  ∀ φ : L.Sentence, BoundedFormula.quantifierRank φ ≤ r → (M ⊨ φ ↔ N ⊨ φ)

/-- Definitional unfolding of `SentenceIndistinguishableUpTo`. -/
theorem sentenceIndistinguishableUpTo_def (L : Language.{u, v}) (r : ℕ)
    (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    SentenceIndistinguishableUpTo L r M N =
      ∀ φ : L.Sentence, BoundedFormula.quantifierRank φ ≤ r → (M ⊨ φ ↔ N ⊨ φ) := by rfl

/-- Unfolding characterization of `SentenceIndistinguishableUpTo`. -/
@[simp, grind =] theorem sentenceIndistinguishableUpTo_iff {L : Language.{u, v}} {r : ℕ}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    SentenceIndistinguishableUpTo L r M N ↔
      ∀ φ : L.Sentence, BoundedFormula.quantifierRank φ ≤ r → (M ⊨ φ ↔ N ⊨ φ) := Iff.rfl

namespace SentenceIndistinguishableUpTo
/-- Sentence indistinguishability up to rank `r` is reflexive. -/
@[refl] theorem refl {L : Language.{u, v}} (r : ℕ) (M : Type w) [L.Structure M] :
    SentenceIndistinguishableUpTo L r M M := fun _ _ ↦ Iff.rfl

/-- Sentence indistinguishability up to rank `r` is symmetric. -/
@[symm] theorem symm {L : Language.{u, v}} {r : ℕ} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (h : SentenceIndistinguishableUpTo L r M N) :
    SentenceIndistinguishableUpTo L r N M := fun φ hφ ↦ (h φ hφ).symm

/-- Sentence indistinguishability up to rank `r` is transitive. -/
@[trans] theorem trans {L : Language.{u, v}} {r : ℕ} {M : Type w} {N : Type w'} {P : Type w''}
    [L.Structure M] [L.Structure N] [L.Structure P]
    (hMN : SentenceIndistinguishableUpTo L r M N) (hNP : SentenceIndistinguishableUpTo L r N P) :
    SentenceIndistinguishableUpTo L r M P := fun φ hφ ↦ (hMN φ hφ).trans (hNP φ hφ)

/-- Sentence indistinguishability is downward monotone in the quantifier rank bound `r`. -/
theorem of_le {L : Language.{u, v}} {r₁ r₂ : ℕ} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (hr : r₁ ≤ r₂) (h : SentenceIndistinguishableUpTo L r₂ M N) :
    SentenceIndistinguishableUpTo L r₁ M N := fun φ hφ ↦ h φ (hφ.trans hr)
end SentenceIndistinguishableUpTo

/-- Satisfaction of `φ : L.Sentence` in `M` coincides with realization at
`(Empty.elim, Fin.elim0)`. -/
theorem sentence_realize_iff_boundedFormula_realize_elim0
    {L : Language.{u, v}} {M : Type w} [L.Structure M] (φ : L.Sentence) :
    (M ⊨ φ) ↔ BoundedFormula.Realize φ Empty.elim (Fin.elim0 : Fin 0 → M) := by
  simp only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → M) Empty.elim,
    Subsingleton.elim (default : Fin 0 → M) Fin.elim0]

/-- Sentence indistinguishability up to rank `r` coincides with `L.BoundedRankEquiv r` on
`Fin.elim0`. -/
theorem sentenceIndistinguishableUpTo_iff_boundedRankEquiv {L : Language.{u, v}} {r : ℕ}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    SentenceIndistinguishableUpTo L r M N ↔
      L.BoundedRankEquiv r (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) := by
  rw [sentenceIndistinguishableUpTo_iff, boundedRankEquiv_iff]
  simp only [sentence_realize_iff_boundedFormula_realize_elim0]

/-- Over any relational language, a winning $r$-round Duplicator strategy implies agreement on all
first-order sentences of quantifier rank at most $r$. -/
theorem DuplicatorWinsEF.sentenceIndistinguishableUpTo {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {r : ℕ} (h : DuplicatorWinsEF L r M N) :
    SentenceIndistinguishableUpTo L r M N :=
  sentenceIndistinguishableUpTo_iff_boundedRankEquiv.mpr
    (duplicatorWinsEF_iff_bfEquiv.{u, v, w, w', 0}.mp h).boundedRankEquiv

/-- Ehrenfeucht–Fraïssé characterization: over a finite relational signature, two structures are
indistinguishable by all first-order sentences of quantifier rank at most $r$ if and only if
Duplicator has a winning strategy in $EF_r(M, N)$. -/
theorem ef_characterization [Finite (Σ l, L.Relations l)] {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {r : ℕ} :
    SentenceIndistinguishableUpTo L r M N ↔ DuplicatorWinsEF L r M N := by
  rw [sentenceIndistinguishableUpTo_iff_boundedRankEquiv, duplicatorWinsEF_iff,
    nonempty_efStrategy_iff_boundedRankEquiv]

/-- Four-way Ehrenfeucht–Fraïssé characterization: over a finite relational signature, sentence
indistinguishability up to rank $r$, existence of a winning Duplicator strategy in $EF_r(M, N)$,
`BoundedRankEquiv r` on empty tuples, and equality of depth-$r$ Hintikka codes are equivalent. -/
theorem ef_characterization_tfae [Finite (Σ l, L.Relations l)] (r : ℕ)
    (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    List.TFAE [
      SentenceIndistinguishableUpTo L r M N, DuplicatorWinsEF L r M N,
      L.BoundedRankEquiv r (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N),
      L.hintikkaCode r (Fin.elim0 : Fin 0 → M) = L.hintikkaCode r (Fin.elim0 : Fin 0 → N)] := by
  tfae_have 1 ↔ 3 := sentenceIndistinguishableUpTo_iff_boundedRankEquiv
  tfae_have 2 ↔ 1 := ef_characterization.symm
  tfae_have 2 ↔ 4 := duplicatorWinsEF_iff_hintikkaCode_eq
  tfae_finish

/-- Over a finite relational signature, Duplicator wins $EF_r(M, N)$ for all $r \in \mathbb{N}$
if and only if $M$ and $N$ are elementarily equivalent ($M \equiv N$). -/
theorem forall_duplicatorWinsEF_iff_elementarilyEquivalent [Finite (Σ l, L.Relations l)]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    (∀ r : ℕ, DuplicatorWinsEF L r M N) ↔ (M ≅[L] N) := by
  simp only [← ef_characterization, sentenceIndistinguishableUpTo_iff_boundedRankEquiv,
    forall_boundedRankEquiv_elim0_iff_elementarilyEquivalent]

end EFGame

/-! ### EF Round-Resilience and Monotone Pseudodistance Surrogates -/

section RoundResilience

variable {L : Language.{u, v}} [L.IsRelational]

/-- Depth-capped EF round-resilience $r^*(M, N; k)$: the largest round count $r \le k$ for which
Duplicator wins $EF_r(M, N)$. -/
noncomputable def cappedRoundResilience (L : Language.{u, v}) [L.IsRelational]
    (k : ℕ) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] : ℕ := by
  classical exact ((Finset.range (k + 1)).filter fun r ↦ DuplicatorWinsEF L r M N).sup id

/-- Definitional unfolding of `cappedRoundResilience`. -/
theorem cappedRoundResilience_def (k : ℕ) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] :
    cappedRoundResilience L k M N =
      by classical exact ((Finset.range (k + 1)).filter fun r ↦ DuplicatorWinsEF L r M N).sup id :=
  by rfl

/-- At cap $k = 0$, the capped EF round-resilience is $0$. -/
@[simp] theorem cappedRoundResilience_zero {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] : cappedRoundResilience L 0 M N = 0 := by
  classical
  rw [cappedRoundResilience_def]
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun _ hr ↦
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hr).1))

/-- The depth-capped EF round-resilience $r^*(M, N; k)$ never exceeds the depth cap $k$. -/
theorem cappedRoundResilience_le (k : ℕ) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] : cappedRoundResilience L k M N ≤ k := by
  classical
  rw [cappedRoundResilience_def]
  exact Finset.sup_le fun _ hr ↦
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)

/-- Any round $r \le k$ at which Duplicator wins $EF_r(M, N)$ satisfies $r \le r^*(M, N; k)$. -/
theorem le_cappedRoundResilience {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {r k : ℕ} (hrk : r ≤ k) (h : DuplicatorWinsEF L r M N) :
    r ≤ cappedRoundResilience L k M N := by
  classical
  rw [cappedRoundResilience_def]
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hrk), h⟩)

/-- Whenever Duplicator wins $EF_0(M, N)$, Duplicator wins at `cappedRoundResilience L k M N`. -/
theorem duplicatorWinsEF_cappedRoundResilience {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k : ℕ} (h0 : DuplicatorWinsEF L 0 M N) :
    DuplicatorWinsEF L (cappedRoundResilience L k M N) M N := by
  classical
  by_contra hnot
  have hpos : 0 < cappedRoundResilience L k M N :=
    Nat.pos_of_ne_zero fun hzero ↦ hnot (hzero ▸ h0)
  have hle : cappedRoundResilience L k M N ≤ cappedRoundResilience L k M N - 1 := by
    rw [cappedRoundResilience_def]
    refine Finset.sup_le fun r hr ↦ ?_
    have hrwin : DuplicatorWinsEF L r M N := (Finset.mem_filter.mp hr).2
    have hlt : r < cappedRoundResilience L k M N :=
      lt_of_not_ge fun hge ↦ hnot (hrwin.of_le hge)
    change r ≤ cappedRoundResilience L k M N - 1
    omega
  omega

/-- If `cappedRoundResilience L k M N > 0`, Duplicator wins at `cappedRoundResilience L k M N`. -/
theorem duplicatorWinsEF_of_cappedRoundResilience_pos {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k : ℕ} (hpos : 0 < cappedRoundResilience L k M N) :
    DuplicatorWinsEF L (cappedRoundResilience L k M N) M N := by
  classical
  refine duplicatorWinsEF_cappedRoundResilience (by_contra fun hnot0 ↦ ?_)
  have hle : cappedRoundResilience L k M N ≤ 0 := by
    rw [cappedRoundResilience_def]
    exact Finset.sup_le fun _ hr ↦ False.elim (hnot0 (Finset.mem_filter.mp hr).2.zero_of_wins)
  omega

/-- Under round-$0$ agreement, for $r \le k$, Duplicator wins $EF_r(M, N)$ iff
$r \le r^*(M, N; k)$. -/
theorem duplicatorWinsEF_iff_le_cappedRoundResilience {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {r k : ℕ}
    (h0 : DuplicatorWinsEF L 0 M N) (hrk : r ≤ k) :
    DuplicatorWinsEF L r M N ↔ r ≤ cappedRoundResilience L k M N :=
  ⟨le_cappedRoundResilience hrk, fun hle ↦ (duplicatorWinsEF_cappedRoundResilience h0).of_le hle⟩

/-- Under round-$0$ agreement, $r^*(M, N; k) = r$ (for $r \le k$) iff Duplicator wins $EF_r(M, N)$
and loses $EF_{r+1}(M, N)$ whenever $r < k$. -/
theorem cappedRoundResilience_eq_iff {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {r k : ℕ}
    (h0 : DuplicatorWinsEF L 0 M N) (hrk : r ≤ k) :
    cappedRoundResilience L k M N = r ↔
      DuplicatorWinsEF L r M N ∧ (r < k → ¬ DuplicatorWinsEF L (r + 1) M N) := by
  constructor
  · rintro rfl
    refine ⟨duplicatorWinsEF_cappedRoundResilience h0, fun hlt hsucc ↦ ?_⟩
    have hle := le_cappedRoundResilience (Nat.succ_le_of_lt hlt) hsucc
    omega
  · rintro ⟨hrwin, hnot⟩
    have hge : r ≤ cappedRoundResilience L k M N := le_cappedRoundResilience hrk hrwin
    have hle : cappedRoundResilience L k M N ≤ k := cappedRoundResilience_le k
    by_contra hne
    have hlt : r < cappedRoundResilience L k M N := lt_of_le_of_ne hge (Ne.symm hne)
    exact hnot (lt_of_lt_of_le hlt hle)
      ((duplicatorWinsEF_cappedRoundResilience h0).of_le (Nat.succ_le_of_lt hlt))

/-- For $k > 0$, $r^*(M, N; k) = k$ if and only if Duplicator wins $EF_k(M, N)$. -/
theorem cappedRoundResilience_eq_self_iff_of_pos {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k : ℕ} (hk : 0 < k) :
    cappedRoundResilience L k M N = k ↔ DuplicatorWinsEF L k M N := by
  refine ⟨fun heq ↦ ?_, fun hwin ↦
    le_antisymm (cappedRoundResilience_le k) (le_cappedRoundResilience le_rfl hwin)⟩
  have hwin := duplicatorWinsEF_of_cappedRoundResilience_pos (L := L) (M := M) (N := N)
    (k := k) (by omega)
  rwa [heq] at hwin

/-- Under round-$0$ agreement, $r^*(M, N; k) = k$ if and only if Duplicator wins $EF_k(M, N)$. -/
theorem cappedRoundResilience_eq_self_iff {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k : ℕ} (h0 : DuplicatorWinsEF L 0 M N) :
    cappedRoundResilience L k M N = k ↔ DuplicatorWinsEF L k M N := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [duplicatorWinsEF_iff.mp h0]
  · exact cappedRoundResilience_eq_self_iff_of_pos hk

/-- On identical structures, the capped EF round-resilience is always the full cap $k$. -/
@[simp] theorem cappedRoundResilience_refl (k : ℕ) (M : Type w) [L.Structure M] :
    cappedRoundResilience L k M M = k :=
  (cappedRoundResilience_eq_self_iff (DuplicatorWinsEF.refl 0 M)).mpr (DuplicatorWinsEF.refl k M)

/-- The capped EF round-resilience is symmetric across structures. -/
theorem cappedRoundResilience_symm (k : ℕ) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] :
    cappedRoundResilience L k M N = cappedRoundResilience L k N M := by
  classical
  rw [cappedRoundResilience_def, cappedRoundResilience_def]
  congr 1; ext r; simp only [Finset.mem_filter, duplicatorWinsEF_comm r M N]

/-- Ultrametric inequality for capped EF round-resilience:
$\min(r^*(M, N; k), r^*(N, P; k)) \le r^*(M, P; k)$. -/
theorem min_cappedRoundResilience_le (k : ℕ) {M : Type w} {N : Type w'} {P : Type w''}
    [L.Structure M] [L.Structure N] [L.Structure P] :
    min (cappedRoundResilience L k M N) (cappedRoundResilience L k N P) ≤
      cappedRoundResilience L k M P := by
  set m := min (cappedRoundResilience L k M N) (cappedRoundResilience L k N P)
  rcases Nat.eq_zero_or_pos m with hm0 | hmp
  · omega
  · exact le_cappedRoundResilience ((Nat.min_le_left _ _).trans (cappedRoundResilience_le k))
      (((duplicatorWinsEF_of_cappedRoundResilience_pos
        (lt_of_lt_of_le hmp (Nat.min_le_left _ _))).of_le (Nat.min_le_left _ _)).trans
       ((duplicatorWinsEF_of_cappedRoundResilience_pos
        (lt_of_lt_of_le hmp (Nat.min_le_right _ _))).of_le (Nat.min_le_right _ _)))

/-- Uncapped EF round-resilience $r^\star(M, N) \in \mathbb{N}_\infty$: the supremum of all rounds
$r \in \mathbb{N}$ at which Duplicator wins $EF_r(M, N)$. -/
noncomputable def roundResilienceENat (L : Language.{u, v}) [L.IsRelational]
    (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] : ℕ∞ :=
  sSup ((fun r : ℕ ↦ (r : ℕ∞)) '' {r : ℕ | DuplicatorWinsEF L r M N})

/-- Definitional unfolding of `roundResilienceENat`. -/
theorem roundResilienceENat_def (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    roundResilienceENat L M N =
      sSup ((fun r : ℕ ↦ (r : ℕ∞)) '' {r : ℕ | DuplicatorWinsEF L r M N}) := by rfl

/-- If Duplicator wins $EF_r(M, N)$, then $(r : \mathbb{N}_\infty) \le r^\star(M, N)$. -/
theorem le_roundResilienceENat {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {r : ℕ} (h : DuplicatorWinsEF L r M N) : (r : ℕ∞) ≤ roundResilienceENat L M N :=
  le_sSup (Set.mem_image_of_mem (fun r : ℕ ↦ (r : ℕ∞)) h)

/-- Uncapped EF round-resilience is symmetric. -/
theorem roundResilienceENat_symm (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    roundResilienceENat L M N = roundResilienceENat L N M := by
  rw [roundResilienceENat_def, roundResilienceENat_def]
  congr 2; ext r; exact duplicatorWinsEF_comm r M N

/-- The uncapped EF round-resilience $r^\star(M, N)$ equals $\top$ iff Duplicator wins $EF_r(M, N)$
for every $r \in \mathbb{N}$. -/
theorem roundResilienceENat_eq_top_iff {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    roundResilienceENat L M N = ⊤ ↔ ∀ r : ℕ, DuplicatorWinsEF L r M N := by
  constructor
  · intro htop r; by_contra hnot
    have hle : roundResilienceENat L M N ≤ (r : ℕ∞) := by
      refine sSup_le ?_; rintro _ ⟨m, hm, rfl⟩
      exact Nat.cast_le.mpr (le_of_lt (lt_of_not_ge fun hge ↦ hnot (hm.of_le hge)))
    rw [htop] at hle; exact ENat.natCast_ne_top r (top_unique hle)
  · intro hall; by_contra hne
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hne
    exact Nat.not_succ_le_self r (Nat.cast_le.mp (hr.symm ▸ le_roundResilienceENat (hall (r + 1))))

/-- On identical structures, the uncapped EF round-resilience is $\top$. -/
@[simp] theorem roundResilienceENat_refl (M : Type w) [L.Structure M] :
    roundResilienceENat L M M = ⊤ :=
  roundResilienceENat_eq_top_iff.mpr fun r ↦ DuplicatorWinsEF.refl r M

/-- Over a finite relational signature, $r^\star(M, N) = \top$ iff $M \equiv N$. -/
theorem roundResilienceENat_eq_top_iff_elementarilyEquivalent [Finite (Σ l, L.Relations l)]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    roundResilienceENat L M N = ⊤ ↔ (M ≅[L] N) :=
  roundResilienceENat_eq_top_iff.trans forall_duplicatorWinsEF_iff_elementarilyEquivalent

private theorem duplicatorWinsEF_of_pos_le_roundResilienceENat {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {r : ℕ} (hr : 0 < r)
    (hle : (r : ℕ∞) ≤ roundResilienceENat L M N) : DuplicatorWinsEF L r M N := by
  by_contra hnot
  have hub : roundResilienceENat L M N ≤ ((r - 1 : ℕ) : ℕ∞) := by
    rw [roundResilienceENat_def]; refine sSup_le ?_; rintro _ ⟨m, hm, rfl⟩
    exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt (lt_of_not_ge fun hge ↦ hnot (hm.of_le hge)))
  have hcontra : r ≤ r - 1 := Nat.cast_le.mp (hle.trans hub)
  omega

/-- Ultrametric inequality for uncapped EF round-resilience:
$\min(r^\star(M, N), r^\star(N, P)) \le r^\star(M, P)$. -/
theorem min_roundResilienceENat_le {M : Type w} {N : Type w'} {P : Type w''}
    [L.Structure M] [L.Structure N] [L.Structure P] :
    min (roundResilienceENat L M N) (roundResilienceENat L N P) ≤ roundResilienceENat L M P := by
  cases hm : min (roundResilienceENat L M N) (roundResilienceENat L N P) with
  | top =>
    have hMN : roundResilienceENat L M N = ⊤ := top_unique (hm ▸ min_le_left _ _)
    have hNP : roundResilienceENat L N P = ⊤ := top_unique (hm ▸ min_le_right _ _)
    rw [roundResilienceENat_eq_top_iff.mpr fun r ↦
      (roundResilienceENat_eq_top_iff.mp hMN r).trans (roundResilienceENat_eq_top_iff.mp hNP r)]
  | coe r =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact bot_le
    · exact le_roundResilienceENat
        ((duplicatorWinsEF_of_pos_le_roundResilienceENat hr (hm ▸ min_le_left _ _)).trans
          (duplicatorWinsEF_of_pos_le_roundResilienceENat hr (hm ▸ min_le_right _ _)))

/-- Negative round-resilience surrogate $d_{\mathrm{EF}}(r) = -r$. -/
def efNegSurrogate (r : ℕ) : ℤ := -(r : ℤ)

/-- Definitional unfolding of `efNegSurrogate`. -/
theorem efNegSurrogate_def (r : ℕ) : efNegSurrogate r = -(r : ℤ) := by rfl

/-- `efNegSurrogate` is strictly antitone in the round-resilience $r$. -/
theorem efNegSurrogate_strictAnti : StrictAnti efNegSurrogate :=
  fun _ _ h ↦ neg_lt_neg (Int.ofNat_lt.mpr h)

/-- `efNegSurrogate` is antitone in the round-resilience $r$. -/
theorem efNegSurrogate_anti : Antitone efNegSurrogate := efNegSurrogate_strictAnti.antitone

/-- Capped negative EF pseudodistance $d_{\mathrm{EF}}(M, N; k) = -r^*(M, N; k)$. -/
noncomputable def efNegDistance (L : Language.{u, v}) [L.IsRelational]
    (k : ℕ) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] : ℤ :=
  efNegSurrogate (cappedRoundResilience L k M N)

/-- Definitional unfolding of `efNegDistance`. -/
theorem efNegDistance_def (k : ℕ) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    efNegDistance L k M N = efNegSurrogate (cappedRoundResilience L k M N) := by rfl

/-- `efNegDistance` is symmetric. -/
theorem efNegDistance_symm (k : ℕ) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    efNegDistance L k M N = efNegDistance L k N M := by
  simp only [efNegDistance_def, cappedRoundResilience_symm k M N]

/-- `efNegDistance` satisfies the ultrametric triangle inequality. -/
theorem efNegDistance_ultrametric (k : ℕ) {M : Type w} {N : Type w'} {P : Type w''}
    [L.Structure M] [L.Structure N] [L.Structure P] :
    efNegDistance L k M P ≤ max (efNegDistance L k M N) (efNegDistance L k N P) := by
  have h := efNegSurrogate_anti (min_cappedRoundResilience_le (L := L) (M := M) (N := N) (P := P) k)
  rwa [efNegSurrogate_anti.map_min] at h

/-- Reciprocal round-resilience surrogate $\tilde{d}_{\mathrm{EF}}(r) = 1 / (1 + r)$. -/
noncomputable def efInvSurrogate (r : ℕ) : ℝ := 1 / (1 + (r : ℝ))

/-- Definitional unfolding of `efInvSurrogate`. -/
theorem efInvSurrogate_def (r : ℕ) : efInvSurrogate r = 1 / (1 + (r : ℝ)) := by rfl

private theorem one_add_natCast_pos (r : ℕ) : (0 : ℝ) < 1 + (r : ℝ) :=
  add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg r)

/-- `efInvSurrogate r` is strictly positive for every $r \in \mathbb{N}$. -/
theorem efInvSurrogate_pos (r : ℕ) : 0 < efInvSurrogate r :=
  div_pos zero_lt_one (one_add_natCast_pos r)

/-- `efInvSurrogate r` is at most $1$ for every $r \in \mathbb{N}$. -/
theorem efInvSurrogate_le_one (r : ℕ) : efInvSurrogate r ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right (Nat.cast_nonneg r))
    (le_of_lt (one_add_natCast_pos r))

/-- `efInvSurrogate` is strictly antitone in the round-resilience $r$. -/
theorem efInvSurrogate_strictAnti : StrictAnti efInvSurrogate := fun a _ hab ↦
  one_div_lt_one_div_of_lt (one_add_natCast_pos a)
    (add_lt_add_of_le_of_lt le_rfl (Nat.cast_lt.mpr hab))

/-- `efInvSurrogate` is antitone in the round-resilience $r$. -/
theorem efInvSurrogate_anti : Antitone efInvSurrogate := efInvSurrogate_strictAnti.antitone

/-- Capped reciprocal EF pseudodistance
$\tilde{d}_{\mathrm{EF}}(M, N; k) = 1 / (1 + r^*(M, N; k))$. -/
noncomputable def efInvDistance (L : Language.{u, v}) [L.IsRelational]
    (k : ℕ) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] : ℝ :=
  efInvSurrogate (cappedRoundResilience L k M N)

/-- Definitional unfolding of `efInvDistance`. -/
theorem efInvDistance_def (k : ℕ) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    efInvDistance L k M N = efInvSurrogate (cappedRoundResilience L k M N) := by rfl

/-- `efInvDistance` is strictly positive. -/
theorem efInvDistance_pos (k : ℕ) {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    0 < efInvDistance L k M N := efInvSurrogate_pos _

/-- `efInvDistance` is bounded above by $1$. -/
theorem efInvDistance_le_one (k : ℕ) {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    efInvDistance L k M N ≤ 1 := efInvSurrogate_le_one _

/-- `efInvDistance` is symmetric. -/
theorem efInvDistance_symm (k : ℕ) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    efInvDistance L k M N = efInvDistance L k N M := by
  simp only [efInvDistance_def, cappedRoundResilience_symm k M N]

/-- Ultrametric triangle inequality for the capped reciprocal EF pseudodistance. -/
theorem efInvDistance_ultrametric (k : ℕ) {M : Type w} {N : Type w'} {P : Type w''}
    [L.Structure M] [L.Structure N] [L.Structure P] :
    efInvDistance L k M P ≤ max (efInvDistance L k M N) (efInvDistance L k N P) := by
  have h := efInvSurrogate_anti (min_cappedRoundResilience_le (L := L) (M := M) (N := N) (P := P) k)
  rwa [efInvSurrogate_anti.map_min] at h

private noncomputable def efInvSurrogateENat (x : ℕ∞) : ℝ :=
  WithTop.recTopCoe (0 : ℝ) efInvSurrogate x

private theorem efInvSurrogateENat_anti : Antitone efInvSurrogateENat := by
  intro a b hab
  cases a with
  | top =>
    cases b with
    | top => exact le_rfl
    | coe n => exact absurd (top_unique hab) (ENat.natCast_ne_top n)
  | coe m =>
    cases b with
    | top => exact le_of_lt (efInvSurrogate_pos m)
    | coe n => exact efInvSurrogate_anti (Nat.cast_le.mp hab)

/-- Uncapped reciprocal EF pseudodistance
$\tilde{d}_{\mathrm{EF}}(M, N) = 1 / (1 + r^\star(M, N))$, sending $r^\star = \top$ to $0$. -/
noncomputable def efInvPseudodistance (L : Language.{u, v}) [L.IsRelational]
    (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] : ℝ :=
  WithTop.recTopCoe (0 : ℝ) efInvSurrogate (roundResilienceENat L M N)

/-- Definitional unfolding of `efInvPseudodistance`. -/
theorem efInvPseudodistance_def (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    efInvPseudodistance L M N =
      WithTop.recTopCoe (0 : ℝ) efInvSurrogate (roundResilienceENat L M N) := by rfl

/-- `efInvPseudodistance` is nonnegative. -/
theorem efInvPseudodistance_nonneg {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    0 ≤ efInvPseudodistance L M N := by
  rw [efInvPseudodistance_def]
  cases roundResilienceENat L M N with
  | top => exact le_rfl
  | coe r => exact le_of_lt (efInvSurrogate_pos r)

/-- `efInvPseudodistance` is bounded above by $1$. -/
theorem efInvPseudodistance_le_one {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    efInvPseudodistance L M N ≤ 1 := by
  rw [efInvPseudodistance_def]
  cases roundResilienceENat L M N with
  | top => exact zero_le_one
  | coe r => exact efInvSurrogate_le_one r

/-- `efInvPseudodistance` is symmetric. -/
theorem efInvPseudodistance_symm (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    efInvPseudodistance L M N = efInvPseudodistance L N M := by
  rw [efInvPseudodistance_def, efInvPseudodistance_def, roundResilienceENat_symm]

/-- On identical structures, the uncapped reciprocal EF pseudodistance vanishes. -/
@[simp] theorem efInvPseudodistance_refl (M : Type w) [L.Structure M] :
    efInvPseudodistance L M M = 0 := by
  rw [efInvPseudodistance_def, roundResilienceENat_refl]; rfl

/-- The uncapped reciprocal EF pseudodistance vanishes iff Duplicator wins $EF_r(M, N)$ for all
$r \in \mathbb{N}$. -/
theorem efInvPseudodistance_eq_zero_iff {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    efInvPseudodistance L M N = 0 ↔ ∀ r : ℕ, DuplicatorWinsEF L r M N := by
  rw [← roundResilienceENat_eq_top_iff, efInvPseudodistance_def]
  cases roundResilienceENat L M N with
  | top => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | coe r => simp only [ENat.natCast_ne_top, iff_false]; exact ne_of_gt (efInvSurrogate_pos r)

/-- Over a finite relational signature, the uncapped reciprocal EF pseudodistance vanishes iff
$M$ and $N$ are elementarily equivalent ($M \equiv N$). -/
theorem efInvPseudodistance_eq_zero_iff_elementarilyEquivalent [Finite (Σ l, L.Relations l)]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    efInvPseudodistance L M N = 0 ↔ (M ≅[L] N) :=
  efInvPseudodistance_eq_zero_iff.trans forall_duplicatorWinsEF_iff_elementarilyEquivalent

/-- Ultrametric inequality for the uncapped reciprocal EF pseudodistance. -/
theorem efInvPseudodistance_ultrametric {M : Type w} {N : Type w'} {P : Type w''}
    [L.Structure M] [L.Structure N] [L.Structure P] :
    efInvPseudodistance L M P ≤ max (efInvPseudodistance L M N) (efInvPseudodistance L N P) := by
  have h := efInvSurrogateENat_anti
    (min_roundResilienceENat_le (L := L) (M := M) (N := N) (P := P))
  rw [efInvSurrogateENat_anti.map_min] at h; exact h

/-- Triangle inequality for the uncapped reciprocal EF pseudodistance. -/
theorem efInvPseudodistance_triangle {M : Type w} {N : Type w'} {P : Type w''}
    [L.Structure M] [L.Structure N] [L.Structure P] :
    efInvPseudodistance L M P ≤ efInvPseudodistance L M N + efInvPseudodistance L N P :=
  (efInvPseudodistance_ultrametric (L := L) (M := M) (N := N) (P := P)).trans
    (max_le (le_add_of_nonneg_right efInvPseudodistance_nonneg)
      (le_add_of_nonneg_left efInvPseudodistance_nonneg))

end RoundResilience

/-! ### Graph Signature Instances -/

/-- `Language.graph` has no nullary relation symbols. -/
scoped instance instIsEmptyGraphRelationsZero : IsEmpty (Language.graph.Relations 0) :=
  ⟨by rintro ⟨⟩⟩

/-- `Language.graph` has finitely many relation symbols across all arities. -/
scoped instance instFiniteGraphRelationsSigma : Finite (Σ l, Language.graph.Relations l) := by
  refine Finite.of_injective (fun _ : Σ l, Language.graph.Relations l ↦ ()) ?_
  rintro ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ _; rfl

end Papers.arxiv_2510_22824
