module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Dor Minzer, Shuo Wang,
   "Multi-Pass Streaming Lower Bounds for Approximating Max-Cut", arXiv:2503.23404,
   https://arxiv.org/abs/2503.23404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Streaming.MultiPass
public import CslibFrontier.Foundations.Analysis.LpNorm
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Sym.Sym2
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Multi-Pass Streaming Lower Bounds for Max-Cut

This module defines the combinatorial, communication-theoretic, Fourier-analytic, and streaming
objects used in the formalization of Yumou Fei, Dor Minzer, and Shuo Wang,
*Multi-Pass Streaming Lower Bounds for Approximating Max-Cut* (`arXiv:2503.23404`):

* Labeled matchings `Ω^{U, m}` (`LabeledMatching`), restrictions `Ω_z` (`restrictedSpace`),
  subsumption (`Subsumes`), global sets and rectangles (`IsGlobalSet`, `IsGlobalRect`), and
  the matching inclusion probability `Ψ(n, m, d)` (`psi`) from Sections 1, 2, and 4
  (`introduction.tex:109-118`, `structure_vs_randomness.tex:9-58`,
  `global_hypercontractivity.tex:16-28`).
* Multiparty number-in-hand (NIH) communication protocols (`NIHProtocol`, `RandNIHProtocol`),
  the `DIHP(n, α, K)` distributions `distNo` and `distYes`, protocol advantage (`detAdv`,
  `randAdv`), rectangle potentials (`potential`), and global protocols (`GlobalProtocol`) from
  Sections 1–2 (`introduction.tex:139-174`, `structure_vs_randomness.tex:142-160`).
* Affine bipartition subspaces `L(y)` (`affineSubspace`), induced bipartition distributions
  `condProb`, partition subspaces `V^{B, b}` (`VertexPartition`, `partitionSubspace`),
  canonical cube identifications (`fromCube`, `toCube`), Fourier decay (`decayBoundF`,
  `IsDecaying`), and multi-pass streaming Max-Cut / Max-DiCut approximation models
  (`maxCut`, `maxDiCut`, `ApproximatesMaxCut`, `ApproximatesMaxDiCut`) from Sections 1 and 3
  (`introduction.tex:71-93`, `global_rectangle.tex:20-37,198-254`).
-/

public section

namespace Papers.arxiv_2503_23404

open Finset
open scoped BigOperators ENNReal

/-! ### Undirected Edges, Matchings, and Labeled Matchings -/

/-- An undirected non-loop edge on a vertex type `U`, represented as a non-diagonal element of
`Sym2 U`. -/
abbrev Edge (U : Type*) : Type _ :=
  {e : Sym2 U // ¬e.IsDiag}

/-- Edge label in `{-1, 0, 1}` representing an absent edge (`zero`), a same-side labeled edge
(`pos`, value `+1`), or a crossing labeled edge (`neg`, value `-1`). -/
inductive EdgeLabel : Type
  | neg
  | zero
  | pos
  deriving DecidableEq, Repr

namespace EdgeLabel

/-- The canonical enumeration of the three edge labels. -/
instance : Fintype EdgeLabel where
  elems := {.neg, .zero, .pos}
  complete x := by cases x <;> simp

/-- Real value of an edge label in `{-1, 0, 1}`. -/
@[expose] def toReal : EdgeLabel → ℝ
  | .neg => -1
  | .zero => 0
  | .pos => 1

@[simp] theorem toReal_neg : toReal .neg = -1 := rfl
@[simp] theorem toReal_zero : toReal .zero = 0 := rfl
@[simp] theorem toReal_pos : toReal .pos = 1 := rfl

/-- Sign label `(-1)^{a + b}` of an edge under a bipartition `x : U → Bool`: `pos` when endpoints
agree and `neg` when endpoints differ. -/
@[expose] def ofBipartition (a b : Bool) : EdgeLabel :=
  if a = b then .pos else .neg

theorem ofBipartition_symm (a b : Bool) : ofBipartition a b = ofBipartition b a := by
  cases a <;> cases b <;> rfl

@[simp] theorem ofBipartition_ne_zero (a b : Bool) : ofBipartition a b ≠ .zero := by
  cases a <;> cases b <;> decide

theorem toReal_ofBipartition (a b : Bool) :
    (ofBipartition a b).toReal = (-1 : ℝ) ^ (a != b).toNat := by
  cases a <;> cases b <;> norm_num [ofBipartition]

/-- Nonzero sign label corresponding to a boolean (`false ↦ +1`, `true ↦ -1`). -/
@[expose] def ofBool (b : Bool) : EdgeLabel :=
  if b then .neg else .pos

@[simp] theorem ofBool_false : ofBool false = .pos := rfl
@[simp] theorem ofBool_true : ofBool true = .neg := rfl

@[simp] theorem ofBool_ne_zero (b : Bool) : ofBool b ≠ .zero := by
  cases b <;> decide

theorem toReal_ofBool (b : Bool) : (ofBool b).toReal = (-1 : ℝ) ^ b.toNat := by
  cases b <;> norm_num [ofBool]

end EdgeLabel

/-- A signed edge assignment `y ∈ {-1, 0, 1}^{\binom{U}{2}}`. -/
abbrev SignedGraph (U : Type*) : Type _ :=
  Edge U → EdgeLabel

section GraphCore

variable {U : Type*}

/-- The simple graph on `U` whose edges are the elements of `S : Finset (Edge U)`. -/
@[expose] def toSimpleGraph (S : Finset (Edge U)) : SimpleGraph U where
  Adj u v := ∃ h : ¬(s(u, v)).IsDiag, (⟨s(u, v), h⟩ : Edge U) ∈ S
  symm := ⟨fun u v ⟨h, hmem⟩ => by
    refine ⟨by simpa only [Sym2.eq_swap] using h, ?_⟩
    convert hmem using 1
    exact Subtype.ext Sym2.eq_swap⟩
  loopless := ⟨fun u ⟨h, _⟩ => h (Sym2.mk_isDiag_iff.mpr rfl)⟩

@[simp] theorem toSimpleGraph_adj (S : Finset (Edge U)) (u v : U) :
    (toSimpleGraph S).Adj u v ↔ ∃ h : ¬(s(u, v)).IsDiag, (⟨s(u, v), h⟩ : Edge U) ∈ S :=
  Iff.rfl

instance instDecidableRelToSimpleGraph [DecidableEq U] (S : Finset (Edge U)) :
    DecidableRel (toSimpleGraph S).Adj := fun u v =>
  if h : (s(u, v)).IsDiag then
    isFalse fun ⟨hn, _⟩ => hn h
  else
    decidable_of_iff ((⟨s(u, v), h⟩ : Edge U) ∈ S)
      ⟨fun hm => ⟨h, hm⟩, fun ⟨_, hm⟩ => hm⟩

/-- A set of edges `S` is a matching if distinct edges in `S` are vertex-disjoint
(`introduction.tex:111`). -/
@[expose] def IsMatching (S : Finset (Edge U)) : Prop :=
  ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → ∀ u : U, u ∈ e₁.1 → u ∉ e₂.1

instance instDecidableIsMatching [Fintype U] [DecidableEq U] (S : Finset (Edge U)) :
    Decidable (IsMatching S) :=
  inferInstanceAs (Decidable (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → ∀ u : U, u ∈ e₁.1 → u ∉ e₂.1))

theorem isMatching_empty : IsMatching (∅ : Finset (Edge U)) := by
  intro e₁ h₁
  exact absurd h₁ (notMem_empty _)

theorem IsMatching.subset {S T : Finset (Edge U)} (hT : IsMatching T) (hST : S ⊆ T) :
    IsMatching S :=
  fun e₁ h₁ e₂ h₂ hne u hu => hT e₁ (hST h₁) e₂ (hST h₂) hne u hu

/-- A signed assignment `z` subsumes `z'` if `z` agrees with `z'` on `supp(z')`
(`structure_vs_randomness.tex:33-36`). -/
@[expose] def Subsumes (z z' : SignedGraph U) : Prop :=
  ∀ e, z' e ≠ .zero → z e = z' e

instance instDecidableSubsumes [Fintype U] [DecidableEq U] (z z' : SignedGraph U) :
    Decidable (Subsumes z z') :=
  inferInstanceAs (Decidable (∀ e, z' e ≠ .zero → z e = z' e))

theorem Subsumes.refl (z : SignedGraph U) : Subsumes z z :=
  fun _ _ => rfl

theorem Subsumes.trans {z₁ z₂ z₃ : SignedGraph U}
    (h₁₂ : Subsumes z₁ z₂) (h₂₃ : Subsumes z₂ z₃) : Subsumes z₁ z₃ := by
  intro e he
  have h2 : z₂ e = z₃ e := h₂₃ e he
  rw [h₁₂ e (h2 ▸ he), h2]

/-- The all-zero trivial restriction `0 ∈ {-1, 0, 1}^{\binom{U}{2}}`. -/
def zeroConstraint (U : Type*) : SignedGraph U :=
  fun _ => .zero

theorem subsumes_zeroConstraint (z : SignedGraph U) : Subsumes z (zeroConstraint U) :=
  fun _ h => absurd rfl h

end GraphCore

section GraphBasics

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The support `supp(z) ⊆ \binom{U}{2}` of a signed edge assignment `z`
(`introduction.tex:111`). -/
def supp (z : SignedGraph U) : Finset (Edge U) :=
  univ.filter fun e => z e ≠ .zero

@[simp] theorem mem_supp {z : SignedGraph U} {e : Edge U} : e ∈ supp z ↔ z e ≠ .zero := by
  simp [supp]

@[simp] theorem supp_zeroConstraint : supp (zeroConstraint U) = ∅ := by
  ext e
  simp [zeroConstraint]

theorem subsumes_iff (z z' : SignedGraph U) :
    Subsumes z z' ↔ supp z' ⊆ supp z ∧ ∀ e ∈ supp z', z e = z' e := by
  constructor
  · intro h
    refine ⟨fun e he => mem_supp.mpr ?_, fun e he => h e (mem_supp.mp he)⟩
    rw [h e (mem_supp.mp he)]
    exact mem_supp.mp he
  · rintro ⟨_, h⟩ e he
    exact h e (mem_supp.mpr he)

theorem Subsumes.supp_subset {z z' : SignedGraph U} (h : Subsumes z z') :
    supp z' ⊆ supp z :=
  ((subsumes_iff z z').mp h).1

/-- The set `N(S) ⊆ U` of vertices incident to some edge in `S`
(`structure_vs_randomness.tex:25`). -/
def incidentVertices (S : Finset (Edge U)) : Finset U :=
  univ.filter fun u => ∃ e ∈ S, u ∈ e.1

@[simp] theorem mem_incidentVertices {S : Finset (Edge U)} {u : U} :
    u ∈ incidentVertices S ↔ ∃ e ∈ S, u ∈ e.1 := by
  simp [incidentVertices]

end GraphBasics

/-- The collection `ℳ_{U, d}` of all matchings over `U` of size exactly `d`
(`global_hypercontractivity.tex:17`). -/
def matchings (U : Type*) [Fintype U] [DecidableEq U] (d : ℕ) : Finset (Finset (Edge U)) :=
  univ.filter fun S => IsMatching S ∧ S.card = d

/-- The collection `ℳ_{U, ≤ d}` of all matchings over `U` of size at most `d`
(`global_hypercontractivity.tex:17`). -/
def matchingsLe (U : Type*) [Fintype U] [DecidableEq U] (d : ℕ) : Finset (Finset (Edge U)) :=
  univ.filter fun S => IsMatching S ∧ S.card ≤ d

/-- An element of `Ω^{U, m}`: a signed edge assignment whose support is a matching of size `m`
(`introduction.tex:113-118`, Definition 1.4 / `def:matchings`). -/
@[ext] structure LabeledMatching (U : Type*) [Fintype U] [DecidableEq U] (m : ℕ) where
  /-- The underlying `{-1, 0, 1}`-valued assignment on undirected edges. -/
  toFun : SignedGraph U
  /-- The support of `toFun` is a matching. -/
  isMatching_supp : IsMatching (supp toFun)
  /-- The support has cardinality `m`. -/
  card_supp : (supp toFun).card = m

section GraphBasics

variable {U : Type*} [Fintype U] [DecidableEq U]

@[simp] theorem mem_matchings {d : ℕ} {S : Finset (Edge U)} :
    S ∈ matchings U d ↔ IsMatching S ∧ S.card = d := by
  simp [matchings]

@[simp] theorem mem_matchingsLe {d : ℕ} {S : Finset (Edge U)} :
    S ∈ matchingsLe U d ↔ IsMatching S ∧ S.card ≤ d := by
  simp [matchingsLe]

instance instDecidableEqLabeledMatching (m : ℕ) : DecidableEq (LabeledMatching U m) :=
  fun a b => decidable_of_iff (a.toFun = b.toFun) ⟨fun h => LabeledMatching.ext h, congrArg _⟩

instance instFintypeLabeledMatching (m : ℕ) : Fintype (LabeledMatching U m) :=
  Fintype.ofEquiv
    {y : SignedGraph U // IsMatching (supp y) ∧ (supp y).card = m}
    { toFun := fun y => ⟨y.1, y.2.1, y.2.2⟩
      invFun := fun y => ⟨y.toFun, y.isMatching_supp, y.card_supp⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- The restricted space `Ω_z ⊆ Ω^{U, m}` of labeled matchings agreeing with `z` on `supp(z)`
(`structure_vs_randomness.tex:9-16`, `def:restrictions`). -/
def restrictedSpace (m : ℕ) (z : SignedGraph U) : Finset (LabeledMatching U m) :=
  univ.filter fun y => Subsumes y.toFun z

@[simp] theorem mem_restrictedSpace {m : ℕ} {z : SignedGraph U} {y : LabeledMatching U m} :
    y ∈ restrictedSpace m z ↔ Subsumes y.toFun z := by
  simp [restrictedSpace]

@[simp] theorem restrictedSpace_zeroConstraint (m : ℕ) :
    restrictedSpace m (zeroConstraint U) = univ := by
  ext y
  simp [subsumes_zeroConstraint]

theorem restrictedSpace_subset_of_subsumes {m : ℕ} {z z' : SignedGraph U}
    (h : Subsumes z z') : restrictedSpace m z ⊆ restrictedSpace m z' :=
  fun _ hy => mem_restrictedSpace.mpr ((mem_restrictedSpace.mp hy).trans h)

/-- `z` is a restriction for `Ω^{U, m}` if `Ω_z` is nonempty
(`structure_vs_randomness.tex:14`). -/
@[expose] def IsRestriction (m : ℕ) (z : SignedGraph U) : Prop :=
  (restrictedSpace m z).Nonempty

theorem isRestriction_iff_nonempty {m : ℕ} {z : SignedGraph U} :
    IsRestriction m z ↔ (restrictedSpace m z).Nonempty :=
  Iff.rfl

instance instDecidableIsRestriction (m : ℕ) (z : SignedGraph U) :
    Decidable (IsRestriction m z) :=
  inferInstanceAs (Decidable (restrictedSpace m z).Nonempty)

/-- A subset `A ⊆ Ω^{U, m}` is `z'`-global if `A ⊆ Ω_{z'}` and every further restriction `z`
subsuming `z'` increases the relative density of `A` by at most `2^{|supp(z)| - |supp(z')|}`
(`structure_vs_randomness.tex:40-47`, `def:global_set`). -/
def IsGlobalSet {m : ℕ} (z' : SignedGraph U) (A : Finset (LabeledMatching U m)) : Prop :=
  A ⊆ restrictedSpace m z' ∧
    ∀ z : SignedGraph U, IsRestriction m z → Subsumes z z' →
      ((A ∩ restrictedSpace m z).card : ℝ) / (restrictedSpace m z).card ≤
        (2 : ℝ) ^ ((supp z).card - (supp z').card) *
          (((A ∩ restrictedSpace m z').card : ℝ) / (restrictedSpace m z').card)

theorem isGlobalSet_iff {m : ℕ} {z' : SignedGraph U} {A : Finset (LabeledMatching U m)} :
    IsGlobalSet z' A ↔
      A ⊆ restrictedSpace m z' ∧
        ∀ z : SignedGraph U, IsRestriction m z → Subsumes z z' →
          ((A ∩ restrictedSpace m z).card : ℝ) / (restrictedSpace m z).card ≤
            (2 : ℝ) ^ ((supp z).card - (supp z').card) *
              (((A ∩ restrictedSpace m z').card : ℝ) / (restrictedSpace m z').card) :=
  Iff.rfl

/-- A subset `A ⊆ Ω^{U, m}` is global if it is `0`-global
(`structure_vs_randomness.tex:45-46`). -/
def IsGlobal {m : ℕ} (A : Finset (LabeledMatching U m)) : Prop :=
  IsGlobalSet (zeroConstraint U) A

theorem isGlobal_iff {m : ℕ} {A : Finset (LabeledMatching U m)} :
    IsGlobal A ↔ IsGlobalSet (zeroConstraint U) A :=
  Iff.rfl

/-- A combinatorial rectangle `R = A^{(1)} × ⋯ × A^{(K)}` is `ζ`-global if each `A^{(i)}` is
`z^{(i)}`-global (`structure_vs_randomness.tex:51-58`). -/
def IsGlobalRect {K m : ℕ} (ζ : Fin K → SignedGraph U)
    (R : Fin K → Finset (LabeledMatching U m)) : Prop :=
  ∀ i : Fin K, IsGlobalSet (ζ i) (R i)

theorem isGlobalRect_iff {K m : ℕ} {ζ : Fin K → SignedGraph U}
    {R : Fin K → Finset (LabeledMatching U m)} :
    IsGlobalRect ζ R ↔ ∀ i : Fin K, IsGlobalSet (ζ i) (R i) :=
  Iff.rfl

/-- Total restriction size `|ζ| = ∑_{i=1}^K |supp(z^{(i)})|`
(`structure_vs_randomness.tex:57`). -/
def restrictionSize {K : ℕ} (ζ : Fin K → SignedGraph U) : ℕ :=
  ∑ i : Fin K, (supp (ζ i)).card

theorem restrictionSize_eq {K : ℕ} (ζ : Fin K → SignedGraph U) :
    restrictionSize ζ = ∑ i : Fin K, (supp (ζ i)).card := by
  rfl

/-- The rectangle subset of `(Fin K → LabeledMatching U m)` determined by a tuple of player sets. -/
def rectSet {K m : ℕ} (R : Fin K → Finset (LabeledMatching U m)) :
    Finset (Fin K → LabeledMatching U m) :=
  Fintype.piFinset R

@[simp] theorem mem_rectSet {K m : ℕ} {R : Fin K → Finset (LabeledMatching U m)}
    {y : Fin K → LabeledMatching U m} :
    y ∈ rectSet R ↔ ∀ i, y i ∈ R i :=
  Fintype.mem_piFinset

theorem card_rectSet {K m : ℕ} (R : Fin K → Finset (LabeledMatching U m)) :
    (rectSet R).card = ∏ i : Fin K, (R i).card :=
  Fintype.card_piFinset R

end GraphBasics

/-! ### Matching Inclusion Probability `Ψ(n, m, d)` -/

/-- `Ψ(n, m, d)`: probability that a fixed matching of size `d` on `n` vertices is contained in a
uniformly random matching of size `m` (`global_hypercontractivity.tex:19-21`, `def:Psi`). -/
@[expose] noncomputable def psi : ℕ → ℕ → ℕ → ℝ
  | _, _, 0 => 1
  | n, m, d + 1 => ((m : ℝ) / ((n.choose 2 : ℕ) : ℝ)) * psi (n - 2) (m - 1) d

@[simp] theorem psi_zero (n m : ℕ) : psi n m 0 = 1 := rfl

theorem psi_succ (n m d : ℕ) :
    psi n m (d + 1) = ((m : ℝ) / ((n.choose 2 : ℕ) : ℝ)) * psi (n - 2) (m - 1) d :=
  rfl

/-! ### Affine Bipartition Subspaces and Induced Bipartition Distributions -/

section AffineBipartition

variable {U : Type*}

/-- Consistency of a bipartition `x : U → Bool` with edge `e = {u, v}` having label `lbl`. -/
@[expose] def edgeConsistent (x : U → Bool) (e : Edge U) (lbl : EdgeLabel) : Prop :=
  ∀ u v : U, e.1 = s(u, v) →
    (lbl = .pos → x u = x v) ∧ (lbl = .neg → x u ≠ x v)

instance instDecidableEdgeConsistent [Fintype U] [DecidableEq U]
    (x : U → Bool) (e : Edge U) (lbl : EdgeLabel) : Decidable (edgeConsistent x e lbl) :=
  inferInstanceAs (Decidable (∀ u v : U, e.1 = s(u, v) →
    (lbl = .pos → x u = x v) ∧ (lbl = .neg → x u ≠ x v)))

/-- The edge label `(-1)^{x_u + x_v}` induced by a bipartition `x : U → Bool` on `e : Edge U`. -/
def bipartitionEdgeLabel (x : U → Bool) (e : Edge U) : EdgeLabel :=
  Sym2.lift ⟨fun u v => EdgeLabel.ofBipartition (x u) (x v),
    fun _ _ => EdgeLabel.ofBipartition_symm _ _⟩ e.1

theorem bipartitionEdgeLabel_mk (x : U → Bool) {u v : U} (h : ¬(s(u, v)).IsDiag) :
    bipartitionEdgeLabel x ⟨s(u, v), h⟩ = EdgeLabel.ofBipartition (x u) (x v) := by
  simp [bipartitionEdgeLabel]

@[simp] theorem bipartitionEdgeLabel_ne_zero (x : U → Bool) (e : Edge U) :
    bipartitionEdgeLabel x e ≠ .zero := by
  rcases e with ⟨e', _⟩
  induction e' using Sym2.ind with
  | _ u v => exact EdgeLabel.ofBipartition_ne_zero (x u) (x v)

variable [Fintype U] [DecidableEq U]

/-- The affine subspace `L(y) ⊆ 𝔽₂^U` of bipartitions consistent with constraint `y`
(`global_rectangle.tex:20-26`, `def:L(y)`). -/
def affineSubspace (y : SignedGraph U) : Finset (U → Bool) :=
  univ.filter fun x => ∀ e : Edge U, edgeConsistent x e (y e)

@[simp] theorem mem_affineSubspace {y : SignedGraph U} {x : U → Bool} :
    x ∈ affineSubspace y ↔ ∀ e : Edge U, edgeConsistent x e (y e) := by
  simp [affineSubspace]

theorem affineSubspace_antitone {z z' : SignedGraph U} (h : Subsumes z z') :
    affineSubspace z ⊆ affineSubspace z' := by
  intro x hx
  rw [mem_affineSubspace] at hx ⊢
  intro e u v huv
  by_cases hz' : z' e = .zero
  · simp [hz']
  · rw [← h e hz']
    exact hx e u v huv

/-- The induced probability distribution `Pr[x | A]` on `𝔽₂^U` associated with `A ⊆ Ω^{U, m}`
(`global_rectangle.tex:32-37`, `def:conditional-probability`). -/
noncomputable def condProb {m : ℕ} (A : Finset (LabeledMatching U m)) (x : U → Bool) : ℝ :=
  ((A.card : ℝ)⁻¹) *
    ∑ y ∈ A, (if x ∈ affineSubspace y.toFun then (1 : ℝ) else 0) / (affineSubspace y.toFun).card

theorem condProb_eq {m : ℕ} (A : Finset (LabeledMatching U m)) (x : U → Bool) :
    condProb A x = ((A.card : ℝ)⁻¹) *
      ∑ y ∈ A, (if x ∈ affineSubspace y.toFun then (1 : ℝ) else 0) /
        (affineSubspace y.toFun).card := by
  rfl

/-- Given a bipartition `x : U → Bool` and a matching `M ∈ ℳ_{U, m}`, the unique labeled matching
in `Ω^{U, m}` with support `M` consistent with `x` (`introduction.tex:144`). -/
def labelByBipartition {m : ℕ} (x : U → Bool) (M : Finset (Edge U))
    (hM : IsMatching M) (hcard : M.card = m) : LabeledMatching U m where
  toFun e := if e ∈ M then bipartitionEdgeLabel x e else .zero
  isMatching_supp := by
    have hsupp : supp (fun e => if e ∈ M then bipartitionEdgeLabel x e else .zero) = M := by
      ext e
      simp [bipartitionEdgeLabel_ne_zero]
    rw [hsupp]
    exact hM
  card_supp := by
    have hsupp : supp (fun e => if e ∈ M then bipartitionEdgeLabel x e else .zero) = M := by
      ext e
      simp [bipartitionEdgeLabel_ne_zero]
    rw [hsupp]
    exact hcard

theorem supp_labelByBipartition {m : ℕ} (x : U → Bool) (M : Finset (Edge U))
    (hM : IsMatching M) (hcard : M.card = m) :
    supp (labelByBipartition x M hM hcard).toFun = M := by
  ext e
  simp [labelByBipartition, bipartitionEdgeLabel_ne_zero]

theorem mem_affineSubspace_labelByBipartition {m : ℕ} (x : U → Bool) (M : Finset (Edge U))
    (hM : IsMatching M) (hcard : M.card = m) :
    x ∈ affineSubspace (labelByBipartition x M hM hcard).toFun := by
  rw [mem_affineSubspace]
  intro e u v huv
  simp only [labelByBipartition]
  split_ifs with he
  · have hEq : e = ⟨s(u, v), by rw [← huv]; exact e.2⟩ := Subtype.ext huv
    rw [hEq, bipartitionEdgeLabel_mk]
    cases x u <;> cases x v <;> decide
  · simp

end AffineBipartition

/-! ### Partition Subspaces and Fourier Decay -/

/-- A partition `B = (B_0, …, B_{k-1})` of `U` into `k` nonempty blocks, represented by the
surjective block assignment `blockOf : U → Fin k` (`global_rectangle.tex:198-203`). -/
@[ext] structure VertexPartition (U : Type*) (k : ℕ) where
  /-- The block index of each vertex. -/
  blockOf : U → Fin k
  /-- Every block index is inhabited. -/
  surjective : Function.Surjective blockOf

section PartitionCore

variable {U : Type*}

/-- A partition `B'` refines `B` if vertices in the same block of `B'` lie in the same block of
`B` (`global_rectangle.tex:364`). -/
def VertexPartition.Refines {k k' : ℕ} (B' : VertexPartition U k') (B : VertexPartition U k) :
    Prop :=
  ∀ u v : U, B'.blockOf u = B'.blockOf v → B.blockOf u = B.blockOf v

theorem VertexPartition.refines_iff {k k' : ℕ} {B' : VertexPartition U k'}
    {B : VertexPartition U k} :
    B'.Refines B ↔ ∀ u v : U, B'.blockOf u = B'.blockOf v → B.blockOf u = B.blockOf v :=
  Iff.rfl

/-- Inverse of the canonical identification `id : V^{B, b} ≃ 𝔽₂^k`: maps `z : Fin k → Bool` to
`x_u = z_{blockOf u} ⊕ b_u` (`global_rectangle.tex:210-213`, `def:canonical_map`). -/
def fromCube {k : ℕ} (B : VertexPartition U k) (b : U → Bool) (z : Fin k → Bool) : U → Bool :=
  fun u => xor (z (B.blockOf u)) (b u)

@[simp] theorem fromCube_apply {k : ℕ} (B : VertexPartition U k) (b : U → Bool)
    (z : Fin k → Bool) (u : U) :
    fromCube B b z u = xor (z (B.blockOf u)) (b u) := by
  rfl

/-- Canonical identification `id : V^{B, b} → 𝔽₂^k` (`global_rectangle.tex:210-213`). -/
noncomputable def toCube {k : ℕ} (B : VertexPartition U k) (b : U → Bool)
    (x : U → Bool) : Fin k → Bool :=
  fun ℓ => xor (x (B.surjective ℓ).choose) (b (B.surjective ℓ).choose)

theorem toCube_apply {k : ℕ} (B : VertexPartition U k) (b : U → Bool)
    (x : U → Bool) (ℓ : Fin k) :
    toCube B b x ℓ = xor (x (B.surjective ℓ).choose) (b (B.surjective ℓ).choose) := by
  rfl

theorem toCube_fromCube {k : ℕ} (B : VertexPartition U k) (b : U → Bool) (z : Fin k → Bool) :
    toCube B b (fromCube B b z) = z := by
  funext ℓ
  simp only [toCube, fromCube, (B.surjective ℓ).choose_spec]
  cases z ℓ <;> cases b (B.surjective ℓ).choose <;> rfl

/-- The character `χ_S : V^{B, b} → {-1, 1}` on a partition subspace
(`global_rectangle.tex:220-225`, `def:Fourier-on-partition-subspaces`). -/
noncomputable def partChar {k : ℕ} (B : VertexPartition U k) (b : U → Bool)
    (S : Finset (Fin k)) (x : U → Bool) : ℝ :=
  Cslib.BitString.chi ℝ S (toCube B b x)

theorem partChar_eq {k : ℕ} (B : VertexPartition U k) (b : U → Bool)
    (S : Finset (Fin k)) (x : U → Bool) :
    partChar B b S x = Cslib.BitString.chi ℝ S (toCube B b x) := by
  rfl

/-- Fourier coefficient `f̂(S)` of `f : V^{B, b} → ℝ`
(`global_rectangle.tex:226-231`). -/
noncomputable def partFourierCoeff {k : ℕ} (B : VertexPartition U k) (b : U → Bool)
    (f : (U → Bool) → ℝ) (S : Finset (Fin k)) : ℝ :=
  Cslib.BitString.fourierCoeff (fun z => f (fromCube B b z)) S

theorem partFourierCoeff_eq {k : ℕ} (B : VertexPartition U k) (b : U → Bool)
    (f : (U → Bool) → ℝ) (S : Finset (Fin k)) :
    partFourierCoeff B b f S = Cslib.BitString.fourierCoeff (fun z => f (fromCube B b z)) S := by
  rfl

end PartitionCore

section PartitionSubspaces

variable {U : Type*} [Fintype U]

/-- The `ℓ`-th block `B_ℓ ⊆ U` of a partition `B`. -/
def VertexPartition.block {k : ℕ} (B : VertexPartition U k) (ℓ : Fin k) : Finset U :=
  univ.filter fun u => B.blockOf u = ℓ

@[simp] theorem VertexPartition.mem_block {k : ℕ} (B : VertexPartition U k) {ℓ : Fin k} {u : U} :
    u ∈ B.block ℓ ↔ B.blockOf u = ℓ := by
  simp [VertexPartition.block]

theorem VertexPartition.block_nonempty {k : ℕ} (B : VertexPartition U k) (ℓ : Fin k) :
    (B.block ℓ).Nonempty := by
  obtain ⟨u, hu⟩ := B.surjective ℓ
  exact ⟨u, B.mem_block.mpr hu⟩

end PartitionSubspaces

section PartitionSubspacesDec

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The affine subspace `V^{B, b} ⊆ 𝔽₂^U` determined by a partition `B` and shift `b : U → Bool`
(`global_rectangle.tex:198-203`, `def:subspace-using-partitions`). -/
def partitionSubspace {k : ℕ} (B : VertexPartition U k) (b : U → Bool) : Finset (U → Bool) :=
  univ.filter fun x => ∀ u v : U, B.blockOf u = B.blockOf v → (x u ^^ b u) = (x v ^^ b v)

@[simp] theorem mem_partitionSubspace {k : ℕ} {B : VertexPartition U k} {b x : U → Bool} :
    x ∈ partitionSubspace B b ↔
      ∀ u v : U, B.blockOf u = B.blockOf v → (x u ^^ b u) = (x v ^^ b v) := by
  simp [partitionSubspace]

theorem fromCube_mem_partitionSubspace {k : ℕ} (B : VertexPartition U k) (b : U → Bool)
    (z : Fin k → Bool) : fromCube B b z ∈ partitionSubspace B b := by
  rw [mem_partitionSubspace]
  intro u v huv
  simp only [fromCube, huv]
  cases z (B.blockOf v) <;> cases b u <;> cases b v <;> rfl

theorem fromCube_toCube {k : ℕ} (B : VertexPartition U k) (b : U → Bool)
    {x : U → Bool} (hx : x ∈ partitionSubspace B b) :
    fromCube B b (toCube B b x) = x := by
  funext u
  have h := (mem_partitionSubspace.mp hx) ((B.surjective (B.blockOf u)).choose) u
    ((B.surjective (B.blockOf u)).choose_spec)
  simp only [fromCube, toCube, h]
  cases x u <;> cases b u <;> rfl

end PartitionSubspacesDec

section DecayDefs

/-- The piecewise Fourier-decay bound `F(n, d, w)` (`global_rectangle.tex:246-252`). -/
noncomputable def decayBoundF (n d : ℕ) (w : ℝ) : ℝ :=
  if d = 0 then 1
  else if (d : ℝ) ≤ w then (w / (n : ℝ)) ^ d
  else ((d : ℝ) / (4 * (n : ℝ))) ^ d * (2 : ℝ) ^ (2 * w)

@[simp] theorem decayBoundF_zero (n : ℕ) (w : ℝ) : decayBoundF n 0 w = 1 := by
  simp [decayBoundF]

theorem decayBoundF_of_le {n d : ℕ} {w : ℝ} (hdw : (d : ℝ) ≤ w) :
    decayBoundF n d w = (w / (n : ℝ)) ^ d := by
  by_cases hd : d = 0
  · subst hd; simp [decayBoundF]
  · simp [decayBoundF, hd, hdw]

theorem decayBoundF_of_gt {n d : ℕ} {w : ℝ} (hdw : w < (d : ℝ)) (hd : d ≠ 0) :
    decayBoundF n d w = ((d : ℝ) / (4 * (n : ℝ))) ^ d * (2 : ℝ) ^ (2 * w) := by
  simp [decayBoundF, hd, not_le.mpr hdw]

/-- A function `f : 𝔽₂^ι → ℝ` is `(w, δ, c)`-decaying (`global_rectangle.tex:239-254`). -/
def IsDecaying {ι : Type*} [Fintype ι] [DecidableEq ι] (w δ c : ℝ) (f : (ι → Bool) → ℝ) : Prop :=
  Cslib.BitString.fourierCoeff f ∅ ^ 2 ≤ δ ∧
    (∀ d : ℕ, 1 ≤ d → Cslib.BitString.levelPart (2 * d - 1) f = 0) ∧
    (∀ d : ℕ, 1 ≤ d → 2 * d ≤ Fintype.card ι →
      Cslib.BitString.levelWeight (2 * d) f ≤ c⁻¹ ^ d * decayBoundF (Fintype.card ι) d w)

theorem isDecaying_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {w δ c : ℝ}
    {f : (ι → Bool) → ℝ} :
    IsDecaying w δ c f ↔
      Cslib.BitString.fourierCoeff f ∅ ^ 2 ≤ δ ∧
        (∀ d : ℕ, 1 ≤ d → Cslib.BitString.levelPart (2 * d - 1) f = 0) ∧
        (∀ d : ℕ, 1 ≤ d → 2 * d ≤ Fintype.card ι →
          Cslib.BitString.levelWeight (2 * d) f ≤ c⁻¹ ^ d * decayBoundF (Fintype.card ι) d w) :=
  Iff.rfl

end DecayDefs

/-! ### Multiparty NIH Protocols, `DIHP(n, α, K)`, and Global Protocols -/

/-- A deterministic `K`-player number-in-hand (NIH) communication protocol where player `i` holds
private input `x i : X i` and players broadcast bits sequentially (`introduction.tex:169-174`). -/
inductive NIHProtocol {K : ℕ} (X : Fin K → Type*) (Z : Type*) : Type _ where
  /-- Leaf outputting `z : Z`. -/
  | output (z : Z)
  /-- Player `i` broadcasts `send (x i)` and the protocol branches accordingly. -/
  | speak (i : Fin K) (send : X i → Bool) (ifFalse ifTrue : NIHProtocol X Z)

namespace NIHProtocol

variable {K : ℕ} {X : Fin K → Type*} {Z : Type*}

/-- Output of an NIH protocol on input tuple `x : ∀ i, X i`. -/
@[expose] def run : NIHProtocol X Z → (∀ i, X i) → Z
  | output z, _ => z
  | speak i send p₀ p₁, x => cond (send (x i)) (p₁.run x) (p₀.run x)

/-- Worst-case communication cost (tree depth, i.e. total bits broadcast). -/
@[expose] def depth : NIHProtocol X Z → ℕ
  | output _ => 0
  | speak _ _ p₀ p₁ => max p₀.depth p₁.depth + 1

@[simp] theorem run_output (z : Z) (x : ∀ i, X i) : (output z : NIHProtocol X Z).run x = z := rfl

@[simp] theorem run_speak (i : Fin K) (send : X i → Bool) (p₀ p₁ : NIHProtocol X Z)
    (x : ∀ j, X j) :
    (speak i send p₀ p₁).run x = cond (send (x i)) (p₁.run x) (p₀.run x) := rfl

@[simp] theorem depth_output (z : Z) : (output z : NIHProtocol X Z).depth = 0 := rfl

@[simp] theorem depth_speak (i : Fin K) (send : X i → Bool) (p₀ p₁ : NIHProtocol X Z) :
    (speak i send p₀ p₁).depth = max p₀.depth p₁.depth + 1 := rfl

/-- Player `i` broadcasts `b` bits computed from their private input `x i`. -/
def sendBits (i : Fin K) : (b : ℕ) → (X i → Cslib.BitString b) →
    (Cslib.BitString b → NIHProtocol X Z) → NIHProtocol X Z
  | 0, _, cont => cont (fun j => j.elim0)
  | b + 1, enc, cont =>
      speak i (fun xi => enc xi 0)
        (sendBits i b (fun xi j => enc xi j.succ) fun w =>
          cont (Fin.cons false w))
        (sendBits i b (fun xi j => enc xi j.succ) fun w =>
          cont (Fin.cons true w))

theorem run_sendBits (i : Fin K) (b : ℕ) (enc : X i → Cslib.BitString b)
    (cont : Cslib.BitString b → NIHProtocol X Z) (x : ∀ j, X j) :
    (sendBits i b enc cont).run x = (cont (enc (x i))).run x := by
  induction b with
  | zero =>
    simp only [sendBits]
    congr 2
    funext j
    exact j.elim0
  | succ b ih =>
    simp only [sendBits, run_speak]
    cases h : enc (x i) 0
    · simp only [Bool.cond_false, ih]
      congr 2
      funext j
      refine Fin.cases ?_ (fun k => rfl) j
      exact h.symm
    · simp only [Bool.cond_true, ih]
      congr 2
      funext j
      refine Fin.cases ?_ (fun k => rfl) j
      exact h.symm

theorem depth_sendBits_le (i : Fin K) (b : ℕ) (enc : X i → Cslib.BitString b)
    (cont : Cslib.BitString b → NIHProtocol X Z) {d : ℕ}
    (hcont : ∀ w, (cont w).depth ≤ d) :
    (sendBits i b enc cont).depth ≤ b + d := by
  induction b with
  | zero =>
    simpa [sendBits] using hcont _
  | succ b ih =>
    simp only [sendBits, depth_speak]
    have h0 := ih (fun xi j => enc xi j.succ) (fun w => cont (Fin.cons false w))
      (fun w => hcont _)
    have h1 := ih (fun xi j => enc xi j.succ) (fun w => cont (Fin.cons true w))
      (fun w => hcont _)
    omega

end NIHProtocol

/-- A public-coin randomized `K`-player NIH protocol: a probability distribution over deterministic
protocols (`introduction.tex:169-174`). -/
abbrev RandNIHProtocol {K : ℕ} (X : Fin K → Type*) (Z : Type*) : Type _ :=
  PMF (NIHProtocol X Z)

/-- Every deterministic protocol in the support of `μ` has communication complexity at most `c`. -/
def RandNIHProtocol.CostLE {K : ℕ} {X : Fin K → Type*} {Z : Type*}
    (μ : RandNIHProtocol X Z) (c : ℕ) : Prop :=
  ∀ prot ∈ μ.support, prot.depth ≤ c

theorem RandNIHProtocol.costLE_iff {K : ℕ} {X : Fin K → Type*} {Z : Type*}
    {μ : RandNIHProtocol X Z} {c : ℕ} :
    μ.CostLE c ↔ ∀ prot ∈ μ.support, prot.depth ≤ c :=
  Iff.rfl

section DIHP

/-- The `NO` distribution `𝒟_no` on `(Ω^{[n], m})^K`: uniform distribution over `K`-tuples of
labeled matchings (`introduction.tex:142`). -/
noncomputable def distNo (n m K : ℕ) [Nonempty (LabeledMatching (Fin n) m)] :
    PMF (Fin K → LabeledMatching (Fin n) m) :=
  Cslib.Probability.PMF.uniformOfFintype (Fin K → LabeledMatching (Fin n) m)

theorem distNo_eq (n m K : ℕ) [Nonempty (LabeledMatching (Fin n) m)] :
    distNo n m K = Cslib.Probability.PMF.uniformOfFintype (Fin K → LabeledMatching (Fin n) m) := by
  rfl

/-- The `YES` distribution `𝒟_yes` on `(Ω^{[n], m})^K`: sample a uniformly random bipartition
`x ∈ 𝔽₂^n` and `K` independent uniformly random matchings of size `m`, and label each edge
`{u, v}` by `(-1)^{x_u + x_v}` (`introduction.tex:143-145`). -/
noncomputable def distYes (n m K : ℕ)
    [Nonempty {M : Finset (Edge (Fin n)) // M ∈ matchings (Fin n) m}] :
    PMF (Fin K → LabeledMatching (Fin n) m) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).bind fun x =>
    (Cslib.Probability.PMF.uniformOfFintype
      (Fin K → {M : Finset (Edge (Fin n)) // M ∈ matchings (Fin n) m})).map fun M i =>
        labelByBipartition x (M i).1 (mem_matchings.mp (M i).2).1 (mem_matchings.mp (M i).2).2

theorem distYes_eq (n m K : ℕ)
    [Nonempty {M : Finset (Edge (Fin n)) // M ∈ matchings (Fin n) m}] :
    distYes n m K =
      (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).bind fun x =>
        (Cslib.Probability.PMF.uniformOfFintype
          (Fin K → {M : Finset (Edge (Fin n)) // M ∈ matchings (Fin n) m})).map fun M i =>
            labelByBipartition x (M i).1 (mem_matchings.mp (M i).2).1
              (mem_matchings.mp (M i).2).2 := by
  rfl

/-- The advantage `adv(prot)` of a deterministic protocol for distinguishing two distributions
`D₁` and `D₀` (`introduction.tex:172`, `def:DIHP`). -/
noncomputable def detAdv {K : ℕ} {X : Fin K → Type*} (D₁ D₀ : PMF (∀ i, X i))
    (prot : NIHProtocol X Bool) : ℝ :=
  |(D₁.toOuterMeasure {y | prot.run y = true}).toReal -
    (D₀.toOuterMeasure {y | prot.run y = true}).toReal|

theorem detAdv_eq {K : ℕ} {X : Fin K → Type*} (D₁ D₀ : PMF (∀ i, X i))
    (prot : NIHProtocol X Bool) :
    detAdv D₁ D₀ prot =
      |(D₁.toOuterMeasure {y | prot.run y = true}).toReal -
        (D₀.toOuterMeasure {y | prot.run y = true}).toReal| := by
  rfl

/-- The advantage `adv(μ)` of a randomized protocol for distinguishing `D₁` and `D₀`. -/
noncomputable def randAdv {K : ℕ} {X : Fin K → Type*} (D₁ D₀ : PMF (∀ i, X i))
    (μ : RandNIHProtocol X Bool) : ℝ :=
  |((μ.bind fun prot => D₁.map prot.run).toOuterMeasure {true}).toReal -
    ((μ.bind fun prot => D₀.map prot.run).toOuterMeasure {true}).toReal|

theorem randAdv_eq {K : ℕ} {X : Fin K → Type*} (D₁ D₀ : PMF (∀ i, X i))
    (μ : RandNIHProtocol X Bool) :
    randAdv D₁ D₀ μ =
      |((μ.bind fun prot => D₁.map prot.run).toOuterMeasure {true}).toReal -
        ((μ.bind fun prot => D₀.map prot.run).toOuterMeasure {true}).toReal| := by
  rfl

/-- Potential `p(ζ, R) = ∑_{i=1}^K (|supp(z^{(i)})| + log₂(|Ω_{z^{(i)}}| / |A^{(i)}|))`
(`structure_vs_randomness.tex:142-148`). -/
noncomputable def potential {U : Type*} [Fintype U] [DecidableEq U] {K m : ℕ}
    (ζ : Fin K → SignedGraph U) (R : Fin K → Finset (LabeledMatching U m)) : ℝ :=
  ∑ i : Fin K, (((supp (ζ i)).card : ℝ) +
    Real.logb 2 (((restrictedSpace m (ζ i)).card : ℝ) / ((R i).card : ℝ)))

theorem potential_eq {U : Type*} [Fintype U] [DecidableEq U] {K m : ℕ}
    (ζ : Fin K → SignedGraph U) (R : Fin K → Finset (LabeledMatching U m)) :
    potential ζ R = ∑ i : Fin K, (((supp (ζ i)).card : ℝ) +
      Real.logb 2 (((restrictedSpace m (ζ i)).card : ℝ) / ((R i).card : ℝ))) := by
  rfl

/-- A global protocol node/tree of bounded round depth (`structure_vs_randomness.tex:150-160`,
`def:global_protocol`). -/
inductive GlobalProtocol (U : Type*) [Fintype U] [DecidableEq U] (m K : ℕ) :
    (Fin K → SignedGraph U) → (Fin K → Finset (LabeledMatching U m)) → Type _ where
  /-- Leaf rectangle with output bit `ans`. -/
  | leaf {ζ : Fin K → SignedGraph U} {R : Fin K → Finset (LabeledMatching U m)}
      (hglob : IsGlobalRect ζ R) (hne : ∀ i, (R i).Nonempty) (ans : Bool) :
      GlobalProtocol U m K ζ R
  /-- One communication round where a single player `speaker` refines their side of the rectangle
  into nonempty global subrectangles satisfying the potential inequality. -/
  | round {ζ : Fin K → SignedGraph U} {R : Fin K → Finset (LabeledMatching U m)}
      (hglob : IsGlobalRect ζ R) (hne : ∀ i, (R i).Nonempty)
      (speaker : Fin K)
      (k : ℕ)
      (subZ : Fin k → SignedGraph U)
      (subA : Fin k → Finset (LabeledMatching U m))
      (hsub : ∀ j, Subsumes (subZ j) (ζ speaker))
      (hdisj : Pairwise fun j₁ j₂ => Disjoint (subA j₁) (subA j₂))
      (hcover : univ.biUnion subA = R speaker)
      (hpot : ∑ j : Fin k,
        (((rectSet (Function.update R speaker (subA j))).card : ℝ) /
          ((rectSet R).card : ℝ)) *
          potential (Function.update ζ speaker (subZ j))
            (Function.update R speaker (subA j)) ≤
        potential ζ R + 3)
      (children : ∀ j : Fin k,
        GlobalProtocol U m K (Function.update ζ speaker (subZ j))
          (Function.update R speaker (subA j))) :
      GlobalProtocol U m K ζ R

namespace GlobalProtocol

variable {U : Type*} [Fintype U] [DecidableEq U] {m K : ℕ}

/-- Round depth of a global protocol. -/
@[expose] def rounds : {ζ : Fin K → SignedGraph U} →
    {R : Fin K → Finset (LabeledMatching U m)} →
    GlobalProtocol U m K ζ R → ℕ
  | _, _, leaf _ _ _ => 0
  | _, _, round _ _ _ _ _ _ _ _ _ _ children =>
      (univ.sup fun j => (children j).rounds) + 1

@[simp] theorem rounds_leaf {ζ : Fin K → SignedGraph U}
    {R : Fin K → Finset (LabeledMatching U m)} (hglob : IsGlobalRect ζ R)
    (hne : ∀ i, (R i).Nonempty) (ans : Bool) :
    (leaf hglob hne ans).rounds = 0 := rfl

@[simp] theorem rounds_round {ζ : Fin K → SignedGraph U}
    {R : Fin K → Finset (LabeledMatching U m)} (hglob : IsGlobalRect ζ R)
    (hne : ∀ i, (R i).Nonempty) (speaker : Fin K) (k : ℕ)
    (subZ : Fin k → SignedGraph U) (subA : Fin k → Finset (LabeledMatching U m))
    (hsub : ∀ j, Subsumes (subZ j) (ζ speaker))
    (hdisj : Pairwise fun j₁ j₂ => Disjoint (subA j₁) (subA j₂))
    (hcover : univ.biUnion subA = R speaker)
    (hpot : ∑ j : Fin k,
      (((rectSet (Function.update R speaker (subA j))).card : ℝ) /
        ((rectSet R).card : ℝ)) *
        potential (Function.update ζ speaker (subZ j))
          (Function.update R speaker (subA j)) ≤
      potential ζ R + 3)
    (children : ∀ j : Fin k, GlobalProtocol U m K
      (Function.update ζ speaker (subZ j)) (Function.update R speaker (subA j))) :
    (round hglob hne speaker k subZ subA hsub hdisj hcover hpot children).rounds =
      (univ.sup fun j => (children j).rounds) + 1 := rfl

/-- Output of a global protocol on an input `y ∈ rectSet R`. -/
@[expose] noncomputable def run : {ζ : Fin K → SignedGraph U} →
    {R : Fin K → Finset (LabeledMatching U m)} →
    GlobalProtocol U m K ζ R → (Fin K → LabeledMatching U m) → Bool
  | _, _, leaf _ _ ans, _ => ans
  | _, _, round _ _ speaker _ _ subA _ _ _ _ children, y =>
      if h : ∃ j, y speaker ∈ subA j then
        (children h.choose).run y
      else false

@[simp] theorem run_leaf {ζ : Fin K → SignedGraph U}
    {R : Fin K → Finset (LabeledMatching U m)} (hglob : IsGlobalRect ζ R)
    (hne : ∀ i, (R i).Nonempty) (ans : Bool) (y : Fin K → LabeledMatching U m) :
    (leaf hglob hne ans).run y = ans := rfl

theorem run_round {ζ : Fin K → SignedGraph U}
    {R : Fin K → Finset (LabeledMatching U m)} (hglob : IsGlobalRect ζ R)
    (hne : ∀ i, (R i).Nonempty) (speaker : Fin K) (k : ℕ)
    (subZ : Fin k → SignedGraph U) (subA : Fin k → Finset (LabeledMatching U m))
    (hsub : ∀ j, Subsumes (subZ j) (ζ speaker))
    (hdisj : Pairwise fun j₁ j₂ => Disjoint (subA j₁) (subA j₂))
    (hcover : univ.biUnion subA = R speaker)
    (hpot : ∑ j : Fin k,
      (((rectSet (Function.update R speaker (subA j))).card : ℝ) /
        ((rectSet R).card : ℝ)) *
        potential (Function.update ζ speaker (subZ j))
          (Function.update R speaker (subA j)) ≤
      potential ζ R + 3)
    (children : ∀ j : Fin k, GlobalProtocol U m K
      (Function.update ζ speaker (subZ j)) (Function.update R speaker (subA j)))
    (y : Fin K → LabeledMatching U m) :
    (round hglob hne speaker k subZ subA hsub hdisj hcover hpot children).run y =
      if h : ∃ j, y speaker ∈ subA j then (children h.choose).run y else false := rfl

end GlobalProtocol

end DIHP

/-! ### Streaming Max-Cut and Maximum Directed Cut -/

section StreamingMaxCut

/-- Whether an undirected edge `e` crosses the bipartition `x : Fin n → Bool`. -/
def edgeCrosses {n : ℕ} (x : Fin n → Bool) (e : Edge (Fin n)) : Bool :=
  Sym2.lift ⟨fun u v => x u != x v, fun a b => by dsimp only; cases x a <;> cases x b <;> rfl⟩ e.1

theorem edgeCrosses_mk {n : ℕ} (x : Fin n → Bool) {u v : Fin n} (h : ¬(s(u, v)).IsDiag) :
    edgeCrosses x ⟨s(u, v), h⟩ = (x u != x v) := by
  simp [edgeCrosses]

/-- Number of edges in an undirected edge stream `s` cut by bipartition `x : Fin n → Bool`. -/
def cutValue {n : ℕ} (s : List (Edge (Fin n))) (x : Fin n → Bool) : ℕ :=
  (s.filter (edgeCrosses x)).length

theorem cutValue_eq {n : ℕ} (s : List (Edge (Fin n))) (x : Fin n → Bool) :
    cutValue s x = (s.filter (edgeCrosses x)).length := by
  rfl

/-- Maximum cut value of an undirected multigraph edge stream `s` on `Fin n`
(`introduction.tex:13`). -/
def maxCut {n : ℕ} (s : List (Edge (Fin n))) : ℕ :=
  univ.sup fun x : Fin n → Bool => cutValue s x

theorem maxCut_eq {n : ℕ} (s : List (Edge (Fin n))) :
    maxCut s = univ.sup fun x : Fin n → Bool => cutValue s x := by
  rfl

/-- Directed edge on `Fin n` with distinct endpoints. -/
abbrev DirEdge (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 ≠ p.2}

/-- Number of directed edges `(u, v)` in stream `s` going from `L = {x = false}` to
`R = {x = true}` (`introduction.tex:80-82`). -/
def diCutValue {n : ℕ} (s : List (DirEdge n)) (x : Fin n → Bool) : ℕ :=
  (s.filter fun e => !x e.1.1 && x e.1.2).length

theorem diCutValue_eq {n : ℕ} (s : List (DirEdge n)) (x : Fin n → Bool) :
    diCutValue s x = (s.filter fun e => !x e.1.1 && x e.1.2).length := by
  rfl

/-- Maximum directed cut value of a directed multigraph edge stream `s` on `Fin n`
(`introduction.tex:80-82`). -/
def maxDiCut {n : ℕ} (s : List (DirEdge n)) : ℕ :=
  univ.sup fun x : Fin n → Bool => diCutValue s x

theorem maxDiCut_eq {n : ℕ} (s : List (DirEdge n)) :
    maxDiCut s = univ.sup fun x : Fin n → Bool => diCutValue s x := by
  rfl

/-- A randomized `k`-pass streaming algorithm `μ` achieves a `ρ`-approximation to Max-Cut with
probability at least `1 - δ` on streams of length at most `M` (`introduction.tex:74-76`,
`main.tex:82`). -/
def ApproximatesMaxCut {σ : Type*} {n : ℕ}
    (μ : Cslib.Streaming.MultiPass.Randomized σ (Edge (Fin n)) ℝ)
    (k M : ℕ) (ρ δ : ℝ) : Prop :=
  ∀ s : List (Edge (Fin n)), s.length ≤ M →
    (μ.toOuterMeasure {A |
      ¬(ρ * (maxCut s : ℝ) ≤ A.run k s ∧ A.run k s ≤ (maxCut s : ℝ))}).toReal ≤ δ

theorem approximatesMaxCut_iff {σ : Type*} {n : ℕ}
    {μ : Cslib.Streaming.MultiPass.Randomized σ (Edge (Fin n)) ℝ} {k M : ℕ} {ρ δ : ℝ} :
    ApproximatesMaxCut μ k M ρ δ ↔
      ∀ s : List (Edge (Fin n)), s.length ≤ M →
        (μ.toOuterMeasure {A |
          ¬(ρ * (maxCut s : ℝ) ≤ A.run k s ∧ A.run k s ≤ (maxCut s : ℝ))}).toReal ≤ δ :=
  Iff.rfl

/-- A randomized `k`-pass streaming algorithm `μ` achieves a `ρ`-approximation to Maximum Directed
Cut with probability at least `1 - δ` on streams of length at most `M`
(`introduction.tex:89-93`). -/
def ApproximatesMaxDiCut {σ : Type*} {n : ℕ}
    (μ : Cslib.Streaming.MultiPass.Randomized σ (DirEdge n) ℝ)
    (k M : ℕ) (ρ δ : ℝ) : Prop :=
  ∀ s : List (DirEdge n), s.length ≤ M →
    (μ.toOuterMeasure {A |
      ¬(ρ * (maxDiCut s : ℝ) ≤ A.run k s ∧ A.run k s ≤ (maxDiCut s : ℝ))}).toReal ≤ δ

theorem approximatesMaxDiCut_iff {σ : Type*} {n : ℕ}
    {μ : Cslib.Streaming.MultiPass.Randomized σ (DirEdge n) ℝ} {k M : ℕ} {ρ δ : ℝ} :
    ApproximatesMaxDiCut μ k M ρ δ ↔
      ∀ s : List (DirEdge n), s.length ≤ M →
        (μ.toOuterMeasure {A |
          ¬(ρ * (maxDiCut s : ℝ) ≤ A.run k s ∧ A.run k s ≤ (maxDiCut s : ℝ))}).toReal ≤ δ :=
  Iff.rfl

end StreamingMaxCut

end Papers.arxiv_2503_23404
