module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-Chao Ban, Jyy-I Hong, Cheng-Yu Tsai,
   Yu-Liang Wu, "Projected Spread Models", arXiv:2501.01091, https://arxiv.org/abs/2501.01091.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.MultitypeSubstitution
public import Papers.arxiv_2501_01091.Patterns

import Mathlib.Probability.Independence.InfinitePi

/-!
# Canonical Random `d`-Tree Realizations and Potential `k`-Patterns

This module constructs the canonical Ulam–Harris random `d`-tree probability space on
`FreeMonoid (Fin d)` for random `1`-spread models, proves that the generation population process
forms a multitype stochastic substitution process via a reusable shell-transition criterion, and
develops potential `k`-patterns and their occurrence probabilities from *Projected Spread Models*
(`arXiv:2501.01091v1`).

## Main declarations

* `Papers.arxiv_2501_01091.RootedOnePattern`, `onePatternOffspring`,
  `sum_onePatternOffspring_le`: prefix-closed `1`-patterns with prescribed root symbol and their
  bounded child-multiplicity vectors.
* `Papers.arxiv_2501_01091.RandomTreeSample`, `randomTreeFiltration`, `randomTreeMeasure`,
  `realizedLabel`, `realizedLabel_prefix_closed`: canonical `Measure.infinitePi` sample space,
  depth filtration, probability measure, and prefix-closed random tree labeling.
* `Papers.arxiv_2501_01091.realizedSubpatternOpt`, `patternOccurProb`,
  `patternOccurProb_eq_prod`, `IsPotentialPattern`, `PotentialPattern`, `PotentialPatternAt`,
  `card_potentialPattern_eq_sum`, `exists_potentialPattern_with_root`,
  `ae_isPotentialPattern_of_realizedSubpatternOpt`: realized `k`-subpatterns, explicit product
  occurrence probabilities, potential `k`-patterns `\mathbf{B}^{[k]}` and root fibers
  `\mathbf{B}^{[k]}_{b_i}`, fiber cardinality decomposition, nonemptiness, and almost-sure
  potentiality at every alive node.
* `Papers.arxiv_2501_01091.card_filter_sigmaShell_succ`,
  `isStochasticSubstitutionProcess_of_treeShell`, `treePop`,
  `isStochasticSubstitutionProcess_treePop`: parent-child shell decomposition, general shell-based
  criterion for multitype stochastic substitution processes on `RandomTreeSample`, and
  specialization to the base generation population process `\{\mathbf{Z}_n\}_{n \ge 0}`.

## Source correspondence

* `arXiv:2501.01091v1`, Sections 3.1–3.2:
  - Canonical `d`-tree realization of a random `1`-spread model `\{\mathbf{Z}_n\}_{n \ge 0}`.
  - Potential `k`-patterns `\mathbf{B}^{[k]}`, root fibers `\mathbf{B}^{[k]}_{b_i}`, and finite
    cardinality formula `K^\# = \sum_i n_i`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2501_01091

/-! ### 1. Rooted `1`-patterns and canonical random `d`-tree sample space -/

section CanonicalRandomTree

/-- A prefix-closed `1`-pattern on the `d`-tree over `B` whose root label equals `b`. -/
@[expose]
def RootedOnePattern (d : ℕ) (B : Type*) (b : B) : Type _ :=
  {q : TreePattern d 1 B // q.root = b}

/-- Canonical bijection between `RootedOnePattern d B b` and child labelings `Fin d → Option B`. -/
def RootedOnePattern.equivChildren (d : ℕ) (B : Type*) (b : B) :
    RootedOnePattern d B b ≃ (Fin d → Option B) where
  toFun q i := q.1.label (FreeMonoid.of i)
  invFun c := ⟨TreePattern.ofChildren b c, TreePattern.ofChildren_root b c⟩
  left_inv q := by
    refine Subtype.ext (TreePattern.ext_deltaLe fun g hg ↦ ?_)
    rw [mem_deltaLe, wordLen_def] at hg
    have hof : FreeMonoid.ofList g.toList = g := FreeMonoid.ofList_toList g
    rw [← hof]
    cases h : g.toList with
    | nil =>
      change (TreePattern.ofChildren b _).label 1 = q.1.label 1
      rw [TreePattern.label_one, TreePattern.ofChildren_root, TreePattern.label_one, q.2]
    | cons i l =>
      rw [h] at hg
      cases l with
      | nil =>
        change (TreePattern.ofChildren b _).label (FreeMonoid.of i) =
          q.1.label (FreeMonoid.of i)
        exact TreePattern.ofChildren_of b _ i
      | cons _ _ => simp at hg
  right_inv c := funext fun i ↦ TreePattern.ofChildren_of b c i

instance instInhabitedRootedOnePattern {d : ℕ} {B : Type*} {b : B} :
    Inhabited (RootedOnePattern d B b) :=
  ⟨(RootedOnePattern.equivChildren d B b).symm fun _ ↦ none⟩

instance instDecidableEqRootedOnePattern {d : ℕ} {B : Type*} [DecidableEq B] {b : B} :
    DecidableEq (RootedOnePattern d B b) :=
  inferInstanceAs (DecidableEq {q : TreePattern d 1 B // q.root = b})

instance instFiniteRootedOnePattern {d : ℕ} {B : Type*} [Finite B] {b : B} :
    Finite (RootedOnePattern d B b) :=
  Finite.of_equiv (Fin d → Option B) (RootedOnePattern.equivChildren d B b).symm

instance instFintypeRootedOnePattern {d : ℕ} {B : Type*} [Fintype B] {b : B} :
    Fintype (RootedOnePattern d B b) :=
  Fintype.ofEquiv (Fin d → Option B) (RootedOnePattern.equivChildren d B b).symm

instance instMeasurableSpaceRootedOnePattern {d : ℕ} {B : Type*} {b : B} :
    MeasurableSpace (RootedOnePattern d B b) := ⊤

instance instDiscreteMeasurableSpaceRootedOnePattern {d : ℕ} {B : Type*} {b : B} :
    DiscreteMeasurableSpace (RootedOnePattern d B b) := ⟨fun _ ↦ trivial⟩

/-- Child multiplicity vector of a `1`-pattern `q`, counting children of each symbol `c : B` among
the `d` tree directions `FreeMonoid.of i`. -/
def onePatternOffspring {d : ℕ} {B : Type*} [DecidableEq B] (q : TreePattern d 1 B) (c : B) : ℕ :=
  (Finset.univ.filter fun i : Fin d ↦ q.label (FreeMonoid.of i) = some c).card

theorem onePatternOffspring_def {d : ℕ} {B : Type*} [DecidableEq B]
    (q : TreePattern d 1 B) :
    onePatternOffspring q = fun c ↦
      (Finset.univ.filter fun i : Fin d ↦ q.label (FreeMonoid.of i) = some c).card := by rfl

@[simp, grind =]
theorem onePatternOffspring_apply {d : ℕ} {B : Type*} [DecidableEq B]
    (q : TreePattern d 1 B) (c : B) :
    onePatternOffspring q c =
      (Finset.univ.filter fun i : Fin d ↦ q.label (FreeMonoid.of i) = some c).card := by rfl

/-- The total number of children across all types in any `1`-pattern on the `d`-tree is at most
`d`. -/
theorem sum_onePatternOffspring_le {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (q : TreePattern d 1 B) :
    ∑ c : B, onePatternOffspring q c ≤ d := by
  simp only [onePatternOffspring_apply]
  rw [← Finset.card_biUnion]
  · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
  · intro c₁ _ c₂ _ hne
    exact Finset.disjoint_left.mpr fun i h₁ h₂ ↦ by
      simp only [Finset.mem_filter] at h₁ h₂
      exact hne (Option.some.inj (h₁.2.symm.trans h₂.2))

/-- Discrete wrapper on `B` equipping the root coordinate of `RandomTreeSample` with the discrete
measurable space without requiring a `MeasurableSpace` structure on `B`. -/
@[ext]
structure RootSymbol (B : Type*) where
  /-- Underlying root label in `B`. -/
  val : B

instance instDecidableEqRootSymbol {B : Type*} [DecidableEq B] : DecidableEq (RootSymbol B) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) ⟨RootSymbol.ext, congrArg RootSymbol.val⟩

instance instFiniteRootSymbol {B : Type*} [Finite B] : Finite (RootSymbol B) :=
  Finite.of_injective RootSymbol.val fun _ _ ↦ RootSymbol.ext

instance instFintypeRootSymbol {B : Type*} [Fintype B] : Fintype (RootSymbol B) :=
  Fintype.ofEquiv B ⟨RootSymbol.mk, RootSymbol.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instMeasurableSpaceRootSymbol {B : Type*} : MeasurableSpace (RootSymbol B) := ⊤

instance instDiscreteMeasurableSpaceRootSymbol {B : Type*} :
    DiscreteMeasurableSpace (RootSymbol B) := ⟨fun _ ↦ trivial⟩

/-- Coordinate fiber of the canonical random `d`-tree sample space: `RootSymbol B` at `none` and
the independent `1`-pattern table `∀ b : B, RootedOnePattern d B b` at `some u`. -/
abbrev TreeCoord (d : ℕ) (B : Type*) : Option (FreeMonoid (Fin d)) → Type _
  | none => RootSymbol B
  | some _ => ∀ b : B, RootedOnePattern d B b

instance instMeasurableSpaceTreeCoord {d : ℕ} {B : Type*} (idx : Option (FreeMonoid (Fin d))) :
    MeasurableSpace (TreeCoord d B idx) :=
  match idx with
  | none => inferInstanceAs (MeasurableSpace (RootSymbol B))
  | some _ => inferInstanceAs (MeasurableSpace (∀ b : B, RootedOnePattern d B b))

/-- Canonical Ulam–Harris sample space for a random `1`-spread model on the `d`-tree over `B`. -/
abbrev RandomTreeSample (d : ℕ) (B : Type*) : Type _ :=
  ∀ idx : Option (FreeMonoid (Fin d)), TreeCoord d B idx

/-- Initial root symbol `(ω none).val` of a sample `ω : RandomTreeSample d B`. -/
def rootLabel {d : ℕ} {B : Type*} (ω : RandomTreeSample d B) : B := (ω none).val

theorem rootLabel_def {d : ℕ} {B : Type*} (ω : RandomTreeSample d B) :
    rootLabel ω = (ω none).val := by rfl

private def treeIndexBelow (d t : ℕ) : Set (Option (FreeMonoid (Fin d))) :=
  {idx | match idx with | none => True | some u => wordLen u < t}

/-- Canonical depth filtration on `RandomTreeSample d B`: level `t` is generated by the root
coordinate `none` together with `{some u | wordLen u < t}`. -/
def randomTreeFiltration (d : ℕ) (B : Type*) :
    Filtration ℕ (inferInstance : MeasurableSpace (RandomTreeSample d B)) where
  seq t := ⨆ idx ∈ ({idx : Option (FreeMonoid (Fin d)) |
      match idx with | none => True | some u => wordLen u < t}),
    MeasurableSpace.comap (fun ω : RandomTreeSample d B ↦ ω idx) inferInstance
  mono' s t hst := biSup_mono fun idx hidx ↦ by
    cases idx with
    | none => trivial
    | some u => exact Nat.lt_of_lt_of_le hidx hst
  le' t := iSup₂_le fun idx _ ↦ (measurable_pi_apply idx).comap_le

theorem randomTreeFiltration_def (d : ℕ) (B : Type*) (t : ℕ) :
    randomTreeFiltration d B t =
      ⨆ idx ∈ ({idx : Option (FreeMonoid (Fin d)) |
        match idx with | none => True | some u => wordLen u < t}),
        MeasurableSpace.comap (fun ω : RandomTreeSample d B ↦ ω idx) inferInstance := by rfl

/-- Marginal probability measure on coordinate `idx` of `RandomTreeSample d B`. -/
def treeCoordMeasure {d : ℕ} {B : Type*} [Fintype B]
    (p₀ : PMF B) (p : ∀ b : B, PMF (RootedOnePattern d B b)) :
    ∀ idx : Option (FreeMonoid (Fin d)), Measure (TreeCoord d B idx)
  | none => (p₀.map RootSymbol.mk).toMeasure
  | some _ => Measure.pi fun b ↦ (p b).toMeasure

@[simp]
theorem treeCoordMeasure_none {d : ℕ} {B : Type*} [Fintype B]
    (p₀ : PMF B) (p : ∀ b : B, PMF (RootedOnePattern d B b)) :
    treeCoordMeasure p₀ p none = (p₀.map RootSymbol.mk).toMeasure := by rfl

@[simp]
theorem treeCoordMeasure_some {d : ℕ} {B : Type*} [Fintype B]
    (p₀ : PMF B) (p : ∀ b : B, PMF (RootedOnePattern d B b)) (u : FreeMonoid (Fin d)) :
    treeCoordMeasure p₀ p (some u) = Measure.pi fun b ↦ (p b).toMeasure := by rfl

instance instIsProbabilityMeasureTreeCoordMeasure {d : ℕ} {B : Type*} [Fintype B]
    (p₀ : PMF B) (p : ∀ b : B, PMF (RootedOnePattern d B b))
    (idx : Option (FreeMonoid (Fin d))) :
    IsProbabilityMeasure (treeCoordMeasure p₀ p idx) := by
  cases idx with
  | none => exact PMF.toMeasure.isProbabilityMeasure _
  | some _ => exact Measure.pi.instIsProbabilityMeasure _

/-- Canonical product probability measure on `RandomTreeSample d B` with initial root law `p₀` and
node `1`-pattern laws `p`. -/
def randomTreeMeasure {d : ℕ} {B : Type*} [Fintype B]
    (p₀ : PMF B) (p : ∀ b : B, PMF (RootedOnePattern d B b)) :
    Measure (RandomTreeSample d B) :=
  Measure.infinitePi (treeCoordMeasure p₀ p)

theorem randomTreeMeasure_def {d : ℕ} {B : Type*} [Fintype B]
    (p₀ : PMF B) (p : ∀ b : B, PMF (RootedOnePattern d B b)) :
    randomTreeMeasure p₀ p = Measure.infinitePi (treeCoordMeasure p₀ p) := by rfl

instance instIsProbabilityMeasureRandomTreeMeasure {d : ℕ} {B : Type*} [Fintype B]
    (p₀ : PMF B) (p : ∀ b : B, PMF (RootedOnePattern d B b)) :
    IsProbabilityMeasure (randomTreeMeasure p₀ p) := by
  rw [randomTreeMeasure_def]
  infer_instance

private def realizedStep {d : ℕ} {B : Type*} (ω : RandomTreeSample d B) :
    (FreeMonoid (Fin d) × Option B) → Fin d → (FreeMonoid (Fin d) × Option B)
  | (u, none), i => (u * FreeMonoid.of i, none)
  | (u, some b), i => (u * FreeMonoid.of i, (ω (some u) b).1.label (FreeMonoid.of i))

private lemma realizedStep_foldl_fst {d : ℕ} {B : Type*} (ω : RandomTreeSample d B)
    (l : List (Fin d)) (u : FreeMonoid (Fin d)) (opt : Option B) :
    (l.foldl (realizedStep ω) (u, opt)).1 = u * FreeMonoid.ofList l := by
  induction l generalizing u opt with
  | nil => simp
  | cons i l ih =>
    cases opt with
    | none =>
      dsimp only [List.foldl_cons, realizedStep]
      rw [ih, FreeMonoid.ofList_cons, mul_assoc]
    | some b =>
      dsimp only [List.foldl_cons, realizedStep]
      rw [ih, FreeMonoid.ofList_cons, mul_assoc]

/-- Realized partial labeling `FreeMonoid (Fin d) → Option B` on the `d`-tree traced top-down from
`rootLabel ω` along the node `1`-pattern tables of `ω`. -/
def realizedLabel {d : ℕ} {B : Type*} (ω : RandomTreeSample d B) (g : FreeMonoid (Fin d)) :
    Option B :=
  (g.toList.foldl (realizedStep ω) (1, some (rootLabel ω))).2

@[simp, grind =]
theorem realizedLabel_one {d : ℕ} {B : Type*} (ω : RandomTreeSample d B) :
    realizedLabel ω 1 = some (rootLabel ω) := by rfl

@[simp, grind =]
theorem realizedLabel_mul_of {d : ℕ} {B : Type*} (ω : RandomTreeSample d B)
    (u : FreeMonoid (Fin d)) (i : Fin d) :
    realizedLabel ω (u * FreeMonoid.of i) =
      match realizedLabel ω u with
      | none => none
      | some b => (ω (some u) b).1.label (FreeMonoid.of i) := by
  change ((u * FreeMonoid.of i).toList.foldl (realizedStep ω) (1, some (rootLabel ω))).2 = _
  rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.foldl_append]
  have hfst : (u.toList.foldl (realizedStep ω) (1, some (rootLabel ω))).1 = u := by
    rw [realizedStep_foldl_fst, one_mul, FreeMonoid.ofList_toList]
  have hpair : u.toList.foldl (realizedStep ω) (1, some (rootLabel ω)) = (u, realizedLabel ω u) :=
    Prod.ext hfst rfl
  rw [hpair]
  cases realizedLabel ω u <;> rfl

/-- The support of `realizedLabel ω` is prefix-closed in `FreeMonoid (Fin d)`. -/
theorem realizedLabel_prefix_closed {d : ℕ} {B : Type*} (ω : RandomTreeSample d B)
    (u : FreeMonoid (Fin d)) (i : Fin d)
    (hu : (realizedLabel ω (u * FreeMonoid.of i)).isSome) :
    (realizedLabel ω u).isSome := by
  rw [realizedLabel_mul_of] at hu
  cases h : realizedLabel ω u with
  | none =>
    rw [h] at hu
    simp at hu
  | some _ => rfl

private lemma exists_eq_mul_of_of_wordLen_pos {d : ℕ} {w : FreeMonoid (Fin d)}
    (hw : 0 < wordLen w) :
    ∃ (u : FreeMonoid (Fin d)) (i : Fin d),
      w = u * FreeMonoid.of i ∧ wordLen u + 1 = wordLen w := by
  have hne : w.toList ≠ [] := by
    intro h
    rw [wordLen_def, h] at hw
    exact Nat.lt_irrefl 0 hw
  refine ⟨FreeMonoid.ofList w.toList.dropLast, w.toList.getLast hne, ?_, ?_⟩
  · refine FreeMonoid.ext_iff.mpr ?_
    simp [List.dropLast_append_getLast hne]
  · rw [wordLen_ofList, wordLen_def, List.length_dropLast]
    have hpos : 0 < w.toList.length := by rwa [wordLen_def] at hw
    omega

/-- `realizedLabel ω g` depends only on `ω none` and `{ω (some u) | wordLen u < wordLen g}`. -/
theorem realizedLabel_eq_of_agree {d : ℕ} {B : Type*} {ω₁ ω₂ : RandomTreeSample d B}
    {g : FreeMonoid (Fin d)} (h0 : ω₁ none = ω₂ none)
    (hu : ∀ u : FreeMonoid (Fin d), wordLen u < wordLen g → ω₁ (some u) = ω₂ (some u)) :
    realizedLabel ω₁ g = realizedLabel ω₂ g := by
  suffices ∀ m : ℕ, ∀ w : FreeMonoid (Fin d), wordLen w = m →
      (∀ u, wordLen u < m → ω₁ (some u) = ω₂ (some u)) →
      realizedLabel ω₁ w = realizedLabel ω₂ w from
    this (wordLen g) g rfl hu
  intro m
  induction m with
  | zero =>
    intro w hw _
    rw [wordLen_eq_zero_iff.mp hw]
    simp [rootLabel_def, h0]
  | succ m ih =>
    intro w hw hlt
    obtain ⟨u, i, hwu, hlen⟩ := exists_eq_mul_of_of_wordLen_pos (by omega : 0 < wordLen w)
    subst hwu
    have hum : wordLen u = m := by omega
    rw [realizedLabel_mul_of, realizedLabel_mul_of,
      ih u hum (fun v hv ↦ hlt v (Nat.lt_succ_of_lt hv)),
      hlt u (hum ▸ Nat.lt_succ_self m)]

/-- Level-set measurability of `realizedLabel · g` with respect to `randomTreeFiltration d B n`
whenever `wordLen g ≤ n`. -/
theorem measurableSet_realizedLabel_eq {d : ℕ} {B : Type*} [Countable B]
    {g : FreeMonoid (Fin d)} {n : ℕ} (hg : wordLen g ≤ n) (opt : Option B) :
    MeasurableSet[randomTreeFiltration d B n] {ω | realizedLabel ω g = opt} := by
  suffices ∀ m : ℕ, m ≤ n → ∀ w : FreeMonoid (Fin d), wordLen w = m → ∀ opt : Option B,
      MeasurableSet[randomTreeFiltration d B n] {ω | realizedLabel ω w = opt} from
    this (wordLen g) hg g rfl opt
  intro m hmn
  induction m with
  | zero =>
    intro w hw opt
    rw [wordLen_eq_zero_iff.mp hw]
    have hle : MeasurableSpace.comap (fun ω : RandomTreeSample d B ↦ ω none) inferInstance ≤
        randomTreeFiltration d B n :=
      le_biSup (fun idx ↦ MeasurableSpace.comap (fun ω : RandomTreeSample d B ↦ ω idx)
        inferInstance) (show none ∈ treeIndexBelow d n from trivial)
    refine hle _ ⟨{r : TreeCoord d B none | some r.val = opt}, trivial, ?_⟩
    ext ω; simp [rootLabel_def]
  | succ m ih =>
    intro w hw opt
    obtain ⟨u, i, hwu, hlen⟩ := exists_eq_mul_of_of_wordLen_pos (by omega : 0 < wordLen w)
    subst hwu
    have hum : wordLen u = m := by omega
    have hu_lt : wordLen u < n := by omega
    have hle_u : MeasurableSpace.comap (fun ω : RandomTreeSample d B ↦ ω (some u)) inferInstance ≤
        randomTreeFiltration d B n :=
      le_biSup (fun idx ↦ MeasurableSpace.comap (fun ω : RandomTreeSample d B ↦ ω idx)
        inferInstance) (show some u ∈ treeIndexBelow d n from hu_lt)
    have hm_coord (b : B) (o : Option B) :
        MeasurableSet[randomTreeFiltration d B n]
          {ω : RandomTreeSample d B | (ω (some u) b).1.label (FreeMonoid.of i) = o} := by
      refine hle_u _ ⟨(Function.eval b) ⁻¹'
        {q : RootedOnePattern d B b | q.1.label (FreeMonoid.of i) = o},
        measurable_pi_apply b trivial, rfl⟩
    cases opt with
    | some c =>
      have heq : {ω : RandomTreeSample d B | realizedLabel ω (u * FreeMonoid.of i) = some c} =
          ⋃ b : B, ({ω | realizedLabel ω u = some b} ∩
            {ω | (ω (some u) b).1.label (FreeMonoid.of i) = some c}) := by
        ext ω
        simp only [mem_ofPred_eq, realizedLabel_mul_of, Set.mem_iUnion, Set.mem_inter_iff]
        cases h : realizedLabel ω u with
        | none => simp
        | some b => simp
      rw [heq]
      exact MeasurableSet.iUnion fun b ↦ (ih (by omega) u hum (some b)).inter (hm_coord b (some c))
    | none =>
      have heq : {ω : RandomTreeSample d B | realizedLabel ω (u * FreeMonoid.of i) = none} =
          {ω | realizedLabel ω u = none} ∪
            ⋃ b : B, ({ω | realizedLabel ω u = some b} ∩
              {ω | (ω (some u) b).1.label (FreeMonoid.of i) = none}) := by
        ext ω
        simp only [mem_ofPred_eq, realizedLabel_mul_of, Set.mem_union, Set.mem_iUnion,
          Set.mem_inter_iff]
        cases h : realizedLabel ω u with
        | none => simp
        | some b => simp
      rw [heq]
      exact (ih (by omega) u hum none).union
        (MeasurableSet.iUnion fun b ↦ (ih (by omega) u hum (some b)).inter (hm_coord b none))

/-- Shifted subtree sample rooted at `u` with prescribed root label `b`. -/
private def shiftSample {d : ℕ} {B : Type*} (ω : RandomTreeSample d B)
    (u : FreeMonoid (Fin d)) (b : B) : RandomTreeSample d B
  | none => (⟨b⟩ : RootSymbol B)
  | some g => ω (some (u * g))

private lemma realizedLabel_mul_eq_shiftSample {d : ℕ} {B : Type*} (ω : RandomTreeSample d B)
    (u v : FreeMonoid (Fin d)) {b : B} (hb : realizedLabel ω u = some b) :
    realizedLabel ω (u * v) = realizedLabel (shiftSample ω u b) v := by
  suffices ∀ l : List (Fin d), ∀ (g : FreeMonoid (Fin d)) (o : Option B),
      (l.foldl (realizedStep ω) (u * g, o)).2 =
        (l.foldl (realizedStep (shiftSample ω u b)) (g, o)).2 by
    change ((u * v).toList.foldl (realizedStep ω) (1, some (rootLabel ω))).2 = _
    rw [FreeMonoid.toList_mul, List.foldl_append]
    have hfst : (u.toList.foldl (realizedStep ω) (1, some (rootLabel ω))).1 = u := by
      rw [realizedStep_foldl_fst, one_mul, FreeMonoid.ofList_toList]
    have hpair : u.toList.foldl (realizedStep ω) (1, some (rootLabel ω)) = (u, some b) :=
      Prod.ext hfst hb
    have h1 := this v.toList 1 (some b)
    rw [mul_one] at h1
    rw [hpair, h1]
    rfl
  intro l
  induction l with
  | nil => intro g o; rfl
  | cons i l ih =>
    intro g o
    cases o with
    | none =>
      simpa [realizedStep, mul_assoc] using ih (g * FreeMonoid.of i) none
    | some c =>
      simpa [realizedStep, shiftSample, mul_assoc] using
        ih (g * FreeMonoid.of i) ((ω (some (u * g)) c).1.label (FreeMonoid.of i))

private lemma freeMonoid_mul_left_injective {d : ℕ} (u : FreeMonoid (Fin d)) :
    Function.Injective (fun g : FreeMonoid (Fin d) ↦ u * g) := by
  intro g₁ g₂ h
  have hl : (u * g₁).toList = (u * g₂).toList := FreeMonoid.ext_iff.mp h
  simp only [FreeMonoid.toList_mul] at hl
  exact FreeMonoid.ext_iff.mpr (List.append_cancel_left hl)

private lemma measurable_shiftSample {d : ℕ} {B : Type*} (u : FreeMonoid (Fin d)) (b : B) :
    Measurable (fun ω : RandomTreeSample d B ↦ shiftSample ω u b) := by
  rw [measurable_pi_iff]
  intro idx
  cases idx with
  | none => exact measurable_const
  | some g => exact measurable_pi_apply (some (u * g))

private lemma map_shiftSample_eq {d : ℕ} {B : Type*} [Fintype B]
    (p₀ : PMF B) (p : ∀ b : B, PMF (RootedOnePattern d B b))
    (u : FreeMonoid (Fin d)) (b : B) :
    (randomTreeMeasure p₀ p).map (fun ω ↦ shiftSample ω u b) =
      randomTreeMeasure (PMF.pure b) p := by
  classical
  have hm_shift := measurable_shiftSample (B := B) u b
  rw [randomTreeMeasure_def, randomTreeMeasure_def]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply hm_shift (.pi s.countable_toSet fun idx _ ↦ ht idx)]
  by_cases hnone : none ∈ s ∧ (⟨b⟩ : RootSymbol B) ∉ t none
  · have hemp : (fun ω : RandomTreeSample d B ↦ shiftSample ω u b) ⁻¹' ((s : Set _).pi t) = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_empty_iff_false, iff_false,
        not_forall]
      exact ⟨none, hnone.1, hnone.2⟩
    have hzero : treeCoordMeasure (PMF.pure b) p none (t none) = 0 := by
      change ((PMF.pure b).map RootSymbol.mk).toMeasure (t none) = 0
      rw [PMF.pure_map, PMF.toMeasure_pure, Measure.dirac_apply' _ (ht none),
        Set.indicator_of_notMem hnone.2]
    rw [hemp, measure_empty, eq_comm]
    exact Finset.prod_eq_zero hnone.1 hzero
  · have hnone_ok : none ∈ s → (⟨b⟩ : RootSymbol B) ∈ t none := fun hn ↦
      by_contra fun hnb ↦ hnone ⟨hn, hnb⟩
    let s₀ : Finset (FreeMonoid (Fin d)) :=
      s.biUnion fun idx ↦ match idx with | none => ∅ | some g => {g}
    have hs₀ (g : FreeMonoid (Fin d)) : g ∈ s₀ ↔ some g ∈ s := by
      simp only [s₀, Finset.mem_biUnion]
      constructor
      · rintro ⟨idx, hidx, hg⟩
        cases idx with
        | none => simp at hg
        | some g' => simp only [Finset.mem_singleton] at hg; exact hg ▸ hidx
      · intro hg; exact ⟨some g, hg, Finset.mem_singleton_self g⟩
    let emb : FreeMonoid (Fin d) ↪ Option (FreeMonoid (Fin d)) :=
      ⟨fun g ↦ some (u * g), fun _ _ h ↦ freeMonoid_mul_left_injective u (Option.some.inj h)⟩
    let s' : Finset (Option (FreeMonoid (Fin d))) := s₀.map emb
    let t' : ∀ idx : Option (FreeMonoid (Fin d)), Set (TreeCoord d B idx) := fun idx ↦
      match idx with
      | none => Set.univ
      | some w =>
          if h : ∃ g, some g ∈ s ∧ w = u * g then
            t (some (Classical.choose h))
          else Set.univ
    have ht'_eq (g : FreeMonoid (Fin d)) (hg : some g ∈ s) :
        t' (some (u * g)) = t (some g) := by
      have hex : ∃ g', some g' ∈ s ∧ u * g = u * g' := ⟨g, hg, rfl⟩
      simp only [t', hex, ↓reduceDIte]
      have hspec : Classical.choose hex = g :=
        (freeMonoid_mul_left_injective u (Classical.choose_spec hex).2).symm
      rw [hspec]
    have hpre : (fun ω : RandomTreeSample d B ↦ shiftSample ω u b) ⁻¹' ((s : Set _).pi t) =
        (s' : Set _).pi t' := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
      constructor
      · intro hω idx hidx
        rcases Finset.mem_map.mp hidx with ⟨g, hg₀, rfl⟩
        change ω (some (u * g)) ∈ t' (some (u * g))
        rw [ht'_eq g ((hs₀ g).mp hg₀)]
        exact hω (some g) ((hs₀ g).mp hg₀)
      · intro hω idx hidx
        cases idx with
        | none => exact hnone_ok hidx
        | some g =>
          have hmem' : emb g ∈ s' := Finset.mem_map.mpr ⟨g, (hs₀ g).mpr hidx, rfl⟩
          have hval : ω (some (u * g)) ∈ t' (some (u * g)) := hω (emb g) hmem'
          rwa [ht'_eq g hidx] at hval
    have hmt' : ∀ idx ∈ s', MeasurableSet (t' idx) := by
      intro idx hidx
      rcases Finset.mem_map.mp hidx with ⟨g, hg₀, rfl⟩
      change MeasurableSet (t' (some (u * g)))
      rw [ht'_eq g ((hs₀ g).mp hg₀)]
      exact ht (some g)
    rw [hpre, Measure.infinitePi_pi _ hmt', Finset.prod_map]
    have hbij : ∏ g ∈ s₀, treeCoordMeasure p₀ p (emb g) (t' (emb g)) =
        ∏ idx ∈ s.erase none, treeCoordMeasure (PMF.pure b) p idx (t idx) := by
      refine Finset.prod_bij (fun g _ ↦ some g)
        (fun g hg ↦ Finset.mem_erase.mpr ⟨by simp, (hs₀ g).mp hg⟩)
        (fun _ _ _ _ h ↦ Option.some.inj h)
        (fun idx hidx ↦ by
          rcases Finset.mem_erase.mp hidx with ⟨hne, hmem⟩
          cases idx with
          | none => exact absurd rfl hne
          | some g => exact ⟨g, (hs₀ g).mpr hmem, rfl⟩)
        fun g hg ↦ ?_
      change treeCoordMeasure p₀ p (some (u * g)) (t' (some (u * g))) =
        treeCoordMeasure (PMF.pure b) p (some g) (t (some g))
      rw [ht'_eq g ((hs₀ g).mp hg)]
      rfl
    rw [hbij]
    by_cases hn : none ∈ s
    · rw [← Finset.mul_prod_erase s _ hn]
      have h1 : treeCoordMeasure (PMF.pure b) p none (t none) = 1 := by
        change ((PMF.pure b).map RootSymbol.mk).toMeasure (t none) = 1
        rw [PMF.pure_map, PMF.toMeasure_pure, Measure.dirac_apply' _ (ht none),
          Set.indicator_of_mem (hnone_ok hn), Pi.one_apply]
      rw [h1, one_mul]
    · rw [Finset.erase_eq_of_notMem hn]

end CanonicalRandomTree

/-! ### 2. Potential `k`-patterns `\mathbf{B}^{[k]}` and occurrence probabilities -/

section PotentialPatterns

/-- Realized depth-`k` subpattern rooted at `u`, returning `some` iff `u` belongs to the support
of `realizedLabel ω`. -/
def realizedSubpatternOpt {d : ℕ} {B : Type*} (k : ℕ) (ω : RandomTreeSample d B)
    (u : FreeMonoid (Fin d)) : Option (TreePattern d k B) :=
  if hu : (realizedLabel ω u).isSome then
    some (infSubpattern (realizedLabel ω) (realizedLabel_prefix_closed ω) u hu k)
  else none

theorem realizedSubpatternOpt_def {d : ℕ} {B : Type*} (k : ℕ) (ω : RandomTreeSample d B)
    (u : FreeMonoid (Fin d)) :
    realizedSubpatternOpt k ω u =
      if hu : (realizedLabel ω u).isSome then
        some (infSubpattern (realizedLabel ω) (realizedLabel_prefix_closed ω) u hu k)
      else none := by rfl

@[simp, grind =]
theorem realizedSubpatternOpt_isSome {d : ℕ} {B : Type*} (k : ℕ) (ω : RandomTreeSample d B)
    (u : FreeMonoid (Fin d)) :
    (realizedSubpatternOpt k ω u).isSome = (realizedLabel ω u).isSome := by
  rw [realizedSubpatternOpt_def]
  split_ifs with hu <;> simp [hu]

theorem realizedSubpatternOpt_eq_none_iff {d : ℕ} {B : Type*} (k : ℕ) (ω : RandomTreeSample d B)
    (u : FreeMonoid (Fin d)) :
    realizedSubpatternOpt k ω u = none ↔ realizedLabel ω u = none := by
  rw [realizedSubpatternOpt_def]
  split_ifs with hu
  · simp [Option.isSome_iff_ne_none.mp hu]
  · simp [Option.not_isSome_iff_eq_none.mp hu]

theorem realizedSubpatternOpt_eq_some_iff {d : ℕ} {B : Type*} (k : ℕ) (ω : RandomTreeSample d B)
    (u : FreeMonoid (Fin d)) (η : TreePattern d k B) :
    realizedSubpatternOpt k ω u = some η ↔
      ∀ g ∈ deltaLe d k, realizedLabel ω (u * g) = η.label g := by
  rw [realizedSubpatternOpt_def]
  constructor
  · intro h
    split_ifs at h with hu
    cases h
    intro g hg
    simp [infSubpattern_label, mem_deltaLe.mp hg]
  · intro h
    have h1 := h 1 (one_mem_deltaLe d k)
    rw [mul_one, TreePattern.label_one] at h1
    have hu : (realizedLabel ω u).isSome := by simp [h1]
    simp only [hu, ↓reduceDIte, Option.some.injEq]
    refine TreePattern.ext_deltaLe fun g hg ↦ ?_
    simp [infSubpattern_label, mem_deltaLe.mp hg, h g hg]

/-- Level-set measurability of `realizedSubpatternOpt k · u` with respect to
`randomTreeFiltration d B n` whenever `wordLen u + k ≤ n`. -/
theorem measurableSet_realizedSubpatternOpt_eq {d : ℕ} {B : Type*} [Countable B]
    {k n : ℕ} {u : FreeMonoid (Fin d)} (hu : wordLen u + k ≤ n)
    (opt : Option (TreePattern d k B)) :
    MeasurableSet[randomTreeFiltration d B n] {ω | realizedSubpatternOpt k ω u = opt} := by
  cases opt with
  | none =>
    have heq : {ω : RandomTreeSample d B | realizedSubpatternOpt k ω u = none} =
        {ω | realizedLabel ω u = none} := by
      ext ω; exact realizedSubpatternOpt_eq_none_iff k ω u
    rw [heq]
    exact measurableSet_realizedLabel_eq (by omega) none
  | some η =>
    have heq : {ω : RandomTreeSample d B | realizedSubpatternOpt k ω u = some η} =
        ⋂ g ∈ deltaLe d k, {ω | realizedLabel ω (u * g) = η.label g} := by
      ext ω
      simp [realizedSubpatternOpt_eq_some_iff]
    rw [heq]
    exact (deltaLe d k).measurableSet_biInter fun g hg ↦
      measurableSet_realizedLabel_eq
        (by rw [wordLen_mul]; exact Nat.add_le_add_left (mem_deltaLe.mp hg) _ |>.trans hu)
        (η.label g)

/-- Occurrence probability of a `k`-pattern `η` when the random `1`-spread model is initiated at
`η.root`. -/
def patternOccurProb {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) {k : ℕ} (η : TreePattern d k B) : ℝ≥0∞ :=
  randomTreeMeasure (PMF.pure η.root) p {ω | realizedSubpatternOpt k ω 1 = some η}

theorem patternOccurProb_def {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) {k : ℕ} (η : TreePattern d k B) :
    patternOccurProb p η =
      randomTreeMeasure (PMF.pure η.root) p {ω | realizedSubpatternOpt k ω 1 = some η} := by rfl

private lemma pi_eval_singleton_eq_pmf {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (b : B) (q : RootedOnePattern d B b) :
    (Measure.pi fun c ↦ (p c).toMeasure) {f : ∀ c : B, RootedOnePattern d B c | f b = q} =
      p b q := by
  have hpre : {f : ∀ c : B, RootedOnePattern d B c | f b = q} = (Function.eval b) ⁻¹' {q} := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply b) (measurableSet_singleton q),
    (measurePreserving_eval (fun c ↦ (p c).toMeasure) b).map_eq,
    (p b).toMeasure_apply_singleton q (measurableSet_singleton q)]

/-- Explicit product formula for `patternOccurProb p η` over internal support nodes in
`deltaLt d k`. -/
theorem patternOccurProb_eq_prod {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) {k : ℕ} (η : TreePattern d k B) :
    patternOccurProb p η =
      ∏ g ∈ deltaLt d k, match η.label g with
        | none => 1
        | some b =>
            p b ⟨TreePattern.ofChildren b (fun i ↦ η.label (g * FreeMonoid.of i)),
              TreePattern.ofChildren_root _ _⟩ := by
  classical
  let suppLt : Finset (FreeMonoid (Fin d)) := (deltaLt d k).filter fun g ↦ (η.label g).isSome
  let s : Finset (Option (FreeMonoid (Fin d))) :=
    insert none (suppLt.map ⟨some, Option.some_injective _⟩)
  let t : ∀ idx : Option (FreeMonoid (Fin d)), Set (TreeCoord d B idx) := fun idx ↦
    match idx with
    | none => {⟨η.root⟩}
    | some g =>
        match η.label g with
        | none => Set.univ
        | some b =>
            {f : ∀ c : B, RootedOnePattern d B c |
              f b = (⟨TreePattern.ofChildren b (fun i ↦ η.label (g * FreeMonoid.of i)),
                TreePattern.ofChildren_root _ _⟩ : RootedOnePattern d B b)}
  have hev : {ω : RandomTreeSample d B | realizedSubpatternOpt k ω 1 = some η} =
      (s : Set _).pi t := by
    ext ω
    simp only [mem_ofPred_eq, realizedSubpatternOpt_eq_some_iff, one_mul, Set.mem_pi,
      Finset.mem_coe]
    constructor
    · intro hω idx hidx
      simp only [s, Finset.mem_insert, Finset.mem_map, suppLt, Finset.mem_filter,
        mem_deltaLt] at hidx
      rcases hidx with rfl | ⟨g, ⟨hgk, hsome⟩, rfl⟩
      · have h1 := hω 1 (one_mem_deltaLe d k)
        rw [realizedLabel_one, TreePattern.label_one, Option.some.injEq] at h1
        exact Set.mem_singleton_iff.mpr (RootSymbol.ext h1)
      · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
        change ω (some g) ∈ t (some g)
        dsimp only [t]
        rw [hb]
        dsimp only
        rw [mem_ofPred_eq]
        apply (RootedOnePattern.equivChildren d B b).injective
        funext i
        change (ω (some g) b).1.label (FreeMonoid.of i) =
          (TreePattern.ofChildren b _).label (FreeMonoid.of i)
        rw [TreePattern.ofChildren_of]
        have hg_eq := hω g (mem_deltaLe.mpr hgk.le)
        rw [hb] at hg_eq
        have hgi_eq := hω (g * FreeMonoid.of i)
          (mem_deltaLe.mpr (by rw [wordLen_mul, wordLen_of]; omega))
        rw [realizedLabel_mul_of, hg_eq] at hgi_eq
        exact hgi_eq
    · intro hω
      suffices ∀ m : ℕ, m ≤ k → ∀ w : FreeMonoid (Fin d), wordLen w = m →
          realizedLabel ω w = η.label w from
        fun w hw ↦ this (wordLen w) (mem_deltaLe.mp hw) w rfl
      intro m hmk
      induction m with
      | zero =>
        intro w hw
        rw [wordLen_eq_zero_iff.mp hw, realizedLabel_one, TreePattern.label_one]
        have h0 := hω none (Finset.mem_insert_self _ _)
        exact congrArg (fun r : RootSymbol B ↦ some r.val) (Set.mem_singleton_iff.mp h0)
      | succ m ih =>
        intro w hw
        obtain ⟨g, i, hwg, hlen⟩ := exists_eq_mul_of_of_wordLen_pos (by omega : 0 < wordLen w)
        subst hwg
        have hgm : wordLen g = m := by omega
        have hgk : wordLen g < k := by omega
        rw [realizedLabel_mul_of, ih (by omega) g hgm]
        cases hb : η.label g with
        | none =>
          cases hgi : η.label (g * FreeMonoid.of i) with
          | none => rfl
          | some c =>
            have hcl := η.prefix_closed g i (by simp [hgi])
            simp [hb] at hcl
        | some b =>
          have hmem : some g ∈ s := Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨g, Finset.mem_filter.mpr ⟨mem_deltaLt.mpr hgk, by simp [hb]⟩,
              rfl⟩)
          have hval := hω (some g) hmem
          dsimp only [t] at hval
          rw [hb] at hval
          dsimp only at hval ⊢
          rw [mem_ofPred_eq] at hval
          have hl := congrArg (fun q : RootedOnePattern d B b ↦ q.1.label (FreeMonoid.of i)) hval
          exact hl.trans (TreePattern.ofChildren_of _ _ _)
  have hmt : ∀ idx ∈ s, MeasurableSet (t idx) := by
    intro idx _
    cases idx with
    | none => exact measurableSet_singleton _
    | some g =>
      dsimp only [t]
      cases η.label g with
      | none => exact MeasurableSet.univ
      | some b => exact measurable_pi_apply b (measurableSet_singleton _)
  rw [patternOccurProb_def, randomTreeMeasure_def, hev, Measure.infinitePi_pi _ hmt,
    Finset.prod_insert (by simp), Finset.prod_map]
  have hnone : treeCoordMeasure (PMF.pure η.root) p none (t none) = 1 := by
    change ((PMF.pure η.root).map RootSymbol.mk).toMeasure {⟨η.root⟩} = 1
    rw [PMF.pure_map, PMF.toMeasure_pure, Measure.dirac_apply_of_mem (Set.mem_singleton _)]
  rw [hnone, one_mul]
  have hprod_eq :
      (∏ g ∈ deltaLt d k, match η.label g with
        | none => (1 : ℝ≥0∞)
        | some b =>
            p b ⟨TreePattern.ofChildren b (fun i ↦ η.label (g * FreeMonoid.of i)),
              TreePattern.ofChildren_root _ _⟩) =
      ∏ g ∈ suppLt, match η.label g with
        | none => (1 : ℝ≥0∞)
        | some b =>
            p b ⟨TreePattern.ofChildren b (fun i ↦ η.label (g * FreeMonoid.of i)),
              TreePattern.ofChildren_root _ _⟩ := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun g hg hnot ↦ ?_
    simp only [suppLt, Finset.mem_filter, hg, true_and] at hnot
    have hnone_g : η.label g = none := Option.not_isSome_iff_eq_none.mp hnot
    rw [hnone_g]
  rw [hprod_eq]
  refine Finset.prod_congr rfl fun g hg ↦ ?_
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hg).2
  change treeCoordMeasure (PMF.pure η.root) p (some g) (t (some g)) = _
  dsimp only [t, treeCoordMeasure]
  rw [hb]
  exact pi_eval_singleton_eq_pmf p b
    (⟨TreePattern.ofChildren b (fun i ↦ η.label (g * FreeMonoid.of i)),
      TreePattern.ofChildren_root _ _⟩ : RootedOnePattern d B b)

/-- For `k = 1`, the occurrence probability of `q : TreePattern d 1 B` equals `p q.root ⟨q, rfl⟩`.
-/
@[simp]
theorem patternOccurProb_one {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (q : TreePattern d 1 B) :
    patternOccurProb p q = p q.root ⟨q, rfl⟩ := by
  have hd1 : deltaLt d 1 = {1} := deltaLe_zero d
  rw [patternOccurProb_eq_prod, hd1, Finset.prod_singleton, TreePattern.label_one]
  dsimp only
  congr 1
  exact (RootedOnePattern.equivChildren d B q.root).left_inv ⟨q, rfl⟩

/-- A `k`-pattern `η` is a potential `k`-pattern under spread law `p` when its occurrence
probability initiated from `η.root` is strictly positive (`patternOccurProb p η ≠ 0`). -/
def IsPotentialPattern {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) {k : ℕ} (η : TreePattern d k B) : Prop :=
  patternOccurProb p η ≠ 0

theorem isPotentialPattern_def {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) {k : ℕ} (η : TreePattern d k B) :
    IsPotentialPattern p η = (patternOccurProb p η ≠ 0) := by rfl

@[simp, grind =]
theorem isPotentialPattern_iff {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) {k : ℕ} (η : TreePattern d k B) :
    IsPotentialPattern p η ↔ patternOccurProb p η ≠ 0 := by rfl

/-- Local characterization: `η` is a potential `k`-pattern iff at every internal support node
`g ∈ deltaLt d k`, the induced child `1`-pattern has nonzero mass under `p`. -/
theorem isPotentialPattern_iff_forall_deltaLt {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) {k : ℕ} (η : TreePattern d k B) :
    IsPotentialPattern p η ↔
      ∀ g ∈ deltaLt d k, ∀ b : B, η.label g = some b →
        p b ⟨TreePattern.ofChildren b (fun i ↦ η.label (g * FreeMonoid.of i)),
          TreePattern.ofChildren_root _ _⟩ ≠ 0 := by
  rw [isPotentialPattern_iff, patternOccurProb_eq_prod, Finset.prod_ne_zero_iff]
  constructor
  · intro h g hg b hb
    have hg' := h g hg
    rwa [hb] at hg'
  · intro h g hg
    cases hb : η.label g with
    | none => exact one_ne_zero
    | some b => exact h g hg b hb

/-- Any subpattern of depth `m` at `h` inside a potential `k`-pattern (`wordLen h + m ≤ k`) is
itself a potential `m`-pattern. -/
theorem IsPotentialPattern.subpattern {d k m : ℕ} {B : Type*} [Fintype B]
    {p : ∀ b : B, PMF (RootedOnePattern d B b)} {η : TreePattern d k B}
    (hη : IsPotentialPattern p η) (h : FreeMonoid (Fin d)) (hh : (η.label h).isSome)
    (hm : wordLen h + m ≤ k) :
    IsPotentialPattern p (η.subpattern h hh m) := by
  rw [isPotentialPattern_iff_forall_deltaLt] at hη ⊢
  intro g hg b hb
  have hgm : wordLen g ≤ m := (mem_deltaLt.mp hg).le
  simp only [TreePattern.subpattern_label, hgm, ↓reduceIte] at hb
  have hhg : h * g ∈ deltaLt d k := mem_deltaLt.mpr (by
    have := mem_deltaLt.mp hg; rw [wordLen_mul]; omega)
  have hchild : (fun i : Fin d ↦ (η.subpattern h hh m).label (g * FreeMonoid.of i)) =
      fun i ↦ η.label (h * g * FreeMonoid.of i) := by
    ext i
    have hgi : wordLen (g * FreeMonoid.of i) ≤ m := by
      have := mem_deltaLt.mp hg; rw [wordLen_mul, wordLen_of]; omega
    simp only [TreePattern.subpattern_label, hgi, ↓reduceIte, mul_assoc]
  rw [hchild]
  exact hη (h * g) hhg b hb

/-- Type `\mathbf{B}^{[k]}` of all potential `k`-patterns under spread law `p`. -/
@[expose]
def PotentialPattern {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) : Type _ :=
  {η : TreePattern d k B // IsPotentialPattern p η}

/-- Fiber `\mathbf{B}^{[k]}_b` of potential `k`-patterns whose root symbol equals `b`. -/
@[expose]
def PotentialPatternAt {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) (b : B) : Type _ :=
  {η : PotentialPattern p k // η.1.root = b}

instance instDecidableEqPotentialPattern {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) :
    DecidableEq (PotentialPattern p k) :=
  inferInstanceAs (DecidableEq {η : TreePattern d k B // IsPotentialPattern p η})

instance instFinitePotentialPattern {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) :
    Finite (PotentialPattern p k) := Subtype.finite

instance instFintypePotentialPattern {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) :
    Fintype (PotentialPattern p k) := Fintype.ofFinite _

instance instDecidableEqPotentialPatternAt {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) (b : B) :
    DecidableEq (PotentialPatternAt p k b) :=
  inferInstanceAs (DecidableEq {η : PotentialPattern p k // η.1.root = b})

instance instFinitePotentialPatternAt {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) (b : B) :
    Finite (PotentialPatternAt p k b) := Subtype.finite

instance instFintypePotentialPatternAt {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) (b : B) :
    Fintype (PotentialPatternAt p k b) := Fintype.ofFinite _

/-- Root-fiber cardinality decomposition `|\mathbf{B}^{[k]}| = \sum_{b \in B} |\mathbf{B}^{[k]}_b|`.
-/
theorem card_potentialPattern_eq_sum {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) :
    Fintype.card (PotentialPattern p k) =
      ∑ b : B, Fintype.card (PotentialPatternAt p k b) := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv fun η : PotentialPattern p k ↦ η.1.root).symm

/-- For every depth `k` and root symbol `b : B`, at least one potential `k`-pattern has root `b`. -/
theorem exists_potentialPattern_with_root {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) (b : B) :
    ∃ η : PotentialPattern p k, η.1.root = b := by
  let μ := randomTreeMeasure (PMF.pure b) p
  have hroot : μ {ω | rootLabel ω = b} = 1 := by
    have hpre : {ω : RandomTreeSample d B | rootLabel ω = b} =
        (fun ω : RandomTreeSample d B ↦ ω none) ⁻¹' ({⟨b⟩} : Set (RootSymbol B)) := by
      ext ω
      simp only [mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, rootLabel_def]
      exact ⟨RootSymbol.ext, congrArg RootSymbol.val⟩
    rw [hpre, ← Measure.map_apply (measurable_pi_apply none) (measurableSet_singleton _)]
    dsimp only [μ]
    rw [randomTreeMeasure_def, Measure.infinitePi_map_eval]
    change ((PMF.pure b).map RootSymbol.mk).toMeasure {⟨b⟩} = 1
    rw [PMF.pure_map, PMF.toMeasure_pure, Measure.dirac_apply_of_mem (Set.mem_singleton _)]
  have hcov : {ω : RandomTreeSample d B | rootLabel ω = b} ⊆
      ⋃ η : {η : TreePattern d k B // η.root = b},
        {ω | realizedSubpatternOpt k ω 1 = some η.1} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω
    have h1 : (realizedLabel ω 1).isSome := by simp
    let η₀ := infSubpattern (realizedLabel ω) (realizedLabel_prefix_closed ω) 1 h1 k
    have hη₀_root : η₀.root = b := by
      have hl := TreePattern.label_one η₀
      simp only [η₀, infSubpattern_label, wordLen_one, Nat.zero_le, ↓reduceIte, mul_one,
        realizedLabel_one, hω, Option.some.injEq] at hl
      exact hl.symm
    exact Set.mem_iUnion.mpr ⟨⟨η₀, hη₀_root⟩, by simp [realizedSubpatternOpt_def, η₀]⟩
  by_contra hnone
  push Not at hnone
  have hnull : μ (⋃ η : {η : TreePattern d k B // η.root = b},
      {ω | realizedSubpatternOpt k ω 1 = some η.1}) = 0 := by
    refine measure_iUnion_null fun η ↦ ?_
    have h0 : ¬ IsPotentialPattern p η.1 := fun hp ↦ hnone ⟨η.1, hp⟩ η.2
    rw [isPotentialPattern_iff, not_not, patternOccurProb_def, η.2] at h0
    exact h0
  exact one_ne_zero (hroot.symm.trans (measure_mono_null hcov hnull))

instance instNonemptyPotentialPatternAt {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) (b : B) :
    Nonempty (PotentialPatternAt p k b) :=
  let ⟨η, hη⟩ := exists_potentialPattern_with_root p k b
  ⟨⟨η, hη⟩⟩

instance instNonemptyPotentialPattern {d : ℕ} {B : Type*} [Fintype B] [Nonempty B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) :
    Nonempty (PotentialPattern p k) :=
  let ⟨b⟩ := ‹Nonempty B›
  let ⟨η, _⟩ := exists_potentialPattern_with_root p k b
  ⟨η⟩

/-- Almost surely under `randomTreeMeasure p₀ p`, at every node `u : FreeMonoid (Fin d)`, any
realized `k`-subpattern satisfies `IsPotentialPattern p`. -/
theorem ae_isPotentialPattern_of_realizedSubpatternOpt {d : ℕ} {B : Type*} [Fintype B]
    (p₀ : PMF B) (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) :
    ∀ᵐ ω ∂(randomTreeMeasure p₀ p), ∀ (u : FreeMonoid (Fin d)) (η : TreePattern d k B),
      realizedSubpatternOpt k ω u = some η → IsPotentialPattern p η := by
  have : Countable (FreeMonoid (Fin d)) :=
    Function.Injective.countable (f := FreeMonoid.toList) fun _ _ h ↦ FreeMonoid.ext_iff.mpr h
  rw [ae_all_iff]
  intro u
  rw [ae_all_iff]
  intro η
  by_cases hpot : IsPotentialPattern p η
  · exact Filter.Eventually.of_forall fun _ _ ↦ hpot
  · rw [eventually_iff, mem_ae_iff]
    have hprob0 : patternOccurProb p η = 0 := by rwa [isPotentialPattern_iff, not_not] at hpot
    have hsub : {ω : RandomTreeSample d B |
          ¬ (realizedSubpatternOpt k ω u = some η → IsPotentialPattern p η)} ⊆
        (fun ω ↦ shiftSample ω u η.root) ⁻¹'
          {ω' | realizedSubpatternOpt k ω' 1 = some η} := by
      intro ω hω
      simp only [mem_ofPred_eq, not_imp] at hω
      have h_eq := hω.1
      rw [realizedSubpatternOpt_eq_some_iff] at h_eq
      have hroot : realizedLabel ω u = some η.root := by
        simpa using h_eq 1 (one_mem_deltaLe d k)
      rw [Set.mem_preimage, mem_ofPred_eq, realizedSubpatternOpt_eq_some_iff]
      intro g hg
      rw [one_mul, ← realizedLabel_mul_eq_shiftSample ω u g hroot]
      exact h_eq g hg
    have hm_shift := measurable_shiftSample (B := B) u η.root
    have hm_ev : MeasurableSet {ω' : RandomTreeSample d B |
        realizedSubpatternOpt k ω' 1 = some η} :=
      Filtration.le (randomTreeFiltration d B) k _
        (measurableSet_realizedSubpatternOpt_eq (by simp) (some η))
    have hmeas0 : randomTreeMeasure p₀ p
        ((fun ω ↦ shiftSample ω u η.root) ⁻¹'
          {ω' | realizedSubpatternOpt k ω' 1 = some η}) = 0 := by
      rw [← Measure.map_apply hm_shift hm_ev, map_shiftSample_eq, ← patternOccurProb_def, hprob0]
    exact measure_mono_null hsub hmeas0

end PotentialPatterns

/-! ### 3. Base random `1`-spread model `\{\mathbf{Z}_n\}_{n \ge 0}` (`treePop`) -/

section BaseTreePop

private lemma measurableSet_piNat_singleton {ι : Type*} [Finite ι] (z : ι → ℕ) :
    MeasurableSet ({z} : Set (ι → ℕ)) := by
  rw [show ({z} : Set (ι → ℕ)) = Set.univ.pi fun i ↦ {z i} by ext x; simp [funext_iff]]
  exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (z i)

private lemma measure_piNat_ext {ι : Type*} [Finite ι] {ν₁ ν₂ : Measure (ι → ℕ)}
    (h : ∀ z : ι → ℕ, ν₁ {z} = ν₂ {z}) : ν₁ = ν₂ := by
  have : Countable (ι → ℕ) := inferInstance
  refine Measure.ext fun s _ ↦ ?_
  have hs : s = ⋃ z ∈ s, ({z} : Set (ι → ℕ)) := by ext x; simp
  have hdisj : s.PairwiseDisjoint (fun z : ι → ℕ ↦ ({z} : Set (ι → ℕ))) :=
    fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
  rw [hs, measure_biUnion (Set.to_countable s) hdisj (fun z _ ↦ measurableSet_piNat_singleton z),
    measure_biUnion (Set.to_countable s) hdisj (fun z _ ↦ measurableSet_piNat_singleton z)]
  exact tsum_congr fun z ↦ h z.1

private lemma map_add_eq_addConvPMF_toMeasure {Ω ι : Type*} [Finite ι]
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : Ω → (ι → ℕ)} (hU : Measurable U) (hV : Measurable V) (hUV : U ⟂ᵢ[μ] V)
    {ν₁ ν₂ : PMF (ι → ℕ)} (hμU : μ.map U = ν₁.toMeasure) (hμV : μ.map V = ν₂.toMeasure) :
    μ.map (fun ω ↦ U ω + V ω) = (addConvPMF ν₁ ν₂).toMeasure := by
  have : Countable (ι → ℕ) := inferInstance
  refine measure_piNat_ext fun z ↦ ?_
  have hS : MeasurableSet ({p : (ι → ℕ) × (ι → ℕ) | p.1 + p.2 = z}) :=
    (measurable_fst.add measurable_snd) (measurableSet_piNat_singleton z)
  change (μ.map (U + V)) {z} = _
  rw [Measure.map_apply (hU.add hV) (measurableSet_piNat_singleton z)]
  change μ ((fun ω ↦ (U ω, V ω)) ⁻¹' {p : (ι → ℕ) × (ι → ℕ) | p.1 + p.2 = z}) = _
  rw [← Measure.map_apply (hU.prodMk hV) hS,
    hUV.map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable, hμU, hμV, Measure.prod_apply hS]
  change ∫⁻ x, ν₂.toMeasure {y | x + y = z} ∂ν₁.toMeasure = _
  rw [lintegral_countable', PMF.toMeasure_apply_singleton _ _ (measurableSet_piNat_singleton z),
    addConvPMF_def, PMF.bind_apply]
  refine tsum_congr fun x ↦ ?_
  rw [ν₁.toMeasure_apply_singleton x (measurableSet_piNat_singleton x), mul_comm]
  congr 1
  rw [PMF.toMeasure_apply_eq_tsum, PMF.map_apply]
  exact tsum_congr fun y ↦ by by_cases hxy : x + y = z <;> simp [hxy, eq_comm, Ne.symm]

private lemma freeMonoid_mul_of_right_inj {d : ℕ} {u v : FreeMonoid (Fin d)} {i j : Fin d}
    (h : u * FreeMonoid.of i = v * FreeMonoid.of j) : u = v ∧ i = j := by
  have hl : (u * FreeMonoid.of i).toList.reverse = (v * FreeMonoid.of j).toList.reverse :=
    congrArg List.reverse (FreeMonoid.ext_iff.mp h)
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.cons.injEq, List.reverse_inj] at hl
  exact ⟨FreeMonoid.ext_iff.mpr hl.2, hl.1⟩

private def childShellEmb {d : ℕ} (u : FreeMonoid (Fin d)) : Fin d ↪ FreeMonoid (Fin d) :=
  ⟨fun i ↦ u * FreeMonoid.of i, fun _ _ h ↦ (freeMonoid_mul_of_right_inj h).2⟩

private lemma pairwiseDisjoint_map_childShellEmb (d n : ℕ) :
    ((sigmaShell d n : Set (FreeMonoid (Fin d)))).PairwiseDisjoint
      (fun u ↦ Finset.univ.map (childShellEmb u)) :=
  fun u _ v _ huv ↦ Finset.disjoint_left.mpr fun w hwu hwv ↦ by
    rcases Finset.mem_map.mp hwu with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hwv with ⟨j, _, hmul⟩
    have hv : v * FreeMonoid.of j = u * FreeMonoid.of i := hmul
    exact huv (freeMonoid_mul_of_right_inj hv).1.symm

private lemma sigmaShell_succ_eq_disjiUnion (d n : ℕ) :
    sigmaShell d (n + 1) =
      (sigmaShell d n).disjiUnion
        (fun u ↦ Finset.univ.map (childShellEmb u))
        (pairwiseDisjoint_map_childShellEmb d n) := by
  ext w
  rw [mem_sigmaShell, Finset.mem_disjiUnion]
  constructor
  · intro hw
    obtain ⟨u, i, rfl, hlen⟩ := exists_eq_mul_of_of_wordLen_pos (by omega : 0 < wordLen w)
    refine ⟨u, mem_sigmaShell.mpr (by omega), Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  · rintro ⟨u, hu, hw⟩
    rcases Finset.mem_map.mp hw with ⟨i, _, rfl⟩
    change wordLen (u * FreeMonoid.of i) = n + 1
    rw [wordLen_mul, wordLen_of, mem_sigmaShell.mp hu]

/-- Counting nodes in `sigmaShell d (n + 1)` satisfying `P` decomposes as the sum over parents
`u ∈ sigmaShell d n` of the number of child directions `i : Fin d` with `P (u * FreeMonoid.of i)`.
-/
theorem card_filter_sigmaShell_succ {d n : ℕ} (P : FreeMonoid (Fin d) → Prop) [DecidablePred P] :
    ((sigmaShell d (n + 1)).filter P).card =
      ∑ u ∈ sigmaShell d n, (Finset.univ.filter fun i : Fin d ↦ P (u * FreeMonoid.of i)).card := by
  rw [sigmaShell_succ_eq_disjiUnion, Finset.filter_disjiUnion, Finset.card_disjiUnion]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.filter_map, Finset.card_map]
  rfl

/-- General shell-level criterion showing that a generation-count process `α` on
`RandomTreeSample d B` forms a multitype stochastic substitution process whenever node types at
depth `t` are `ℱ t`-measurable and next-generation offspring counts decompose almost surely along
pairwise disjoint fresh coordinate blocks independent of `ℱ t`. -/
theorem isStochasticSubstitutionProcess_of_treeShell {d : ℕ} {B : Type*} [Fintype B]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, MeasurableSpace (κ i)] [∀ i, MeasurableSingletonClass (κ i)]
    [∀ i, Countable (κ i)]
    (p₀ : PMF B) (p_tree : ∀ b : B, PMF (RootedOnePattern d B b))
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (RandomTreeSample d B)))
    (p_law : ∀ i, PMF (κ i)) (off : ∀ i, κ i → (ι → ℕ))
    (nodeType : ℕ → FreeMonoid (Fin d) → RandomTreeSample d B → Option ι)
    (choice : ℕ → FreeMonoid (Fin d) → ∀ i : ι, RandomTreeSample d B → κ i)
    (coordSet : ℕ → FreeMonoid (Fin d) → Set (Option (FreeMonoid (Fin d))))
    (α : ℕ → RandomTreeSample d B → (ι → ℕ))
    (hα_eq : ∀ t ω i, α t ω i = ((sigmaShell d t).filter fun u ↦ nodeType t u ω = some i).card)
    (hm_node : ∀ t, ∀ u ∈ sigmaShell d t, ∀ opt : Option ι,
      MeasurableSet[ℱ t] {ω | nodeType t u ω = opt})
    (hℱ_sub : ∀ t, ℱ t ≤ ⨆ idx ∈ (⋃ u ∈ sigmaShell d t, coordSet t u)ᶜ,
      MeasurableSpace.comap (fun ω : RandomTreeSample d B ↦ ω idx)
        (instMeasurableSpaceTreeCoord idx))
    (hdisj_coord : ∀ t, ∀ u₁ ∈ sigmaShell d t, ∀ u₂ ∈ sigmaShell d t, u₁ ≠ u₂ →
      Disjoint (coordSet t u₁) (coordSet t u₂))
    (hm_choice : ∀ t, ∀ u ∈ sigmaShell d t, ∀ i : ι,
      Measurable[⨆ idx ∈ coordSet t u,
        MeasurableSpace.comap (fun ω : RandomTreeSample d B ↦ ω idx)
          (instMeasurableSpaceTreeCoord idx)]
        (choice t u i))
    (hlaw_choice : ∀ t, ∀ u ∈ sigmaShell d t, ∀ i : ι,
      (randomTreeMeasure p₀ p_tree).map (choice t u i) = (p_law i).toMeasure)
    (hstep_ae : ∀ t, ∀ᵐ ω ∂(randomTreeMeasure p₀ p_tree),
      α (t + 1) ω = ∑ u ∈ sigmaShell d t,
        match nodeType t u ω with | none => 0 | some i => off i (choice t u i ω)) :
    IsStochasticSubstitutionProcess ℱ (randomTreeMeasure p₀ p_tree) p_law off α := by
  classical
  let μ := randomTreeMeasure p₀ p_tree
  let comapEval := fun idx : Option (FreeMonoid (Fin d)) ↦
    MeasurableSpace.comap (fun ω : RandomTreeSample d B ↦ ω idx)
      (instMeasurableSpaceTreeCoord idx)
  have hcoord_le (idx : Option (FreeMonoid (Fin d))) :
      comapEval idx ≤ (inferInstance : MeasurableSpace (RandomTreeSample d B)) :=
    (measurable_pi_apply idx).comap_le
  have hcoord_indep : iIndep comapEval μ := by
    dsimp only [μ]; rw [randomTreeMeasure_def]
    exact (iIndepFun_infinitePi (P := treeCoordMeasure p₀ p_tree)
      (X := fun _ x ↦ x) (fun _ ↦ measurable_id)).iIndep
  let cfg (t : ℕ) (ω : RandomTreeSample d B) : ↥(sigmaShell d t) → Option ι :=
    fun u ↦ nodeType t u.1 ω
  let unitOpt : Option ι → (ι → ℕ) | none => 0 | some i => Pi.single i 1
  let countCfg {t : ℕ} (τ : ↥(sigmaShell d t) → Option ι) : ι → ℕ :=
    ∑ u : ↥(sigmaShell d t), unitOpt (τ u)
  have hα_cfg (t : ℕ) (ω : RandomTreeSample d B) : α t ω = countCfg (cfg t ω) := by
    ext i
    simp only [hα_eq, countCfg, Finset.sum_apply]
    have hsum : (∑ u : ↥(sigmaShell d t), unitOpt (cfg t ω u) i) =
        ∑ u ∈ sigmaShell d t, if nodeType t u ω = some i then 1 else 0 := by
      dsimp only [cfg]
      rw [← Finset.sum_coe_sort (sigmaShell d t)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      cases h : nodeType t u.1 ω with
      | none => simp [unitOpt]
      | some j =>
        simp only [unitOpt, Pi.single_apply, Option.some.injEq]
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij, Ne.symm hij]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hm_cfg (t : ℕ) (τ : ↥(sigmaShell d t) → Option ι) :
      MeasurableSet[ℱ t] {ω | cfg t ω = τ} := by
    have heq : {ω : RandomTreeSample d B | cfg t ω = τ} =
        ⋂ u : ↥(sigmaShell d t), {ω | nodeType t u.1 ω = τ u} := by
      ext ω; simp [funext_iff, cfg]
    rw [heq]
    exact MeasurableSet.iInter fun u ↦ hm_node t u.1 u.2 (τ u)
  have hadapt (t : ℕ) : Measurable[ℱ t] (α t) := fun s _ ↦ by
    have : Countable (ι → ℕ) := inferInstance
    rw [show α t ⁻¹' s = ⋃ y ∈ s, {ω | α t ω = y} by ext ω; simp]
    refine MeasurableSet.biUnion (Set.to_countable s) fun y _ ↦ ?_
    have hy : {ω | α t ω = y} =
        ⋃ τ ∈ Finset.univ.filter (fun τ : ↥(sigmaShell d t) → Option ι ↦ countCfg τ = y),
          {ω | cfg t ω = τ} := by
      ext ω; simp [hα_cfg]
    rw [hy]
    exact (Finset.univ.filter _).measurableSet_biUnion fun τ _ ↦ hm_cfg t τ
  refine ⟨hadapt, fun t B_set hB n y ↦ ?_⟩
  let F_n := Finset.univ.filter (fun τ : ↥(sigmaShell d t) → Option ι ↦ countCfg τ = n)
  have hpart1 : B_set ∩ {ω | α t ω = n} = ⋃ τ ∈ F_n, (B_set ∩ {ω | cfg t ω = τ}) := by
    ext ω; simp [F_n, hα_cfg]
  have hpart2 : B_set ∩ {ω | α t ω = n} ∩ {ω | α (t + 1) ω = y} =
      ⋃ τ ∈ F_n, (B_set ∩ {ω | cfg t ω = τ} ∩ {ω | α (t + 1) ω = y}) := by
    ext ω; simp [F_n, hα_cfg, and_assoc]
  have hdisj1 : (F_n : Set _).PairwiseDisjoint (fun τ ↦ B_set ∩ {ω | cfg t ω = τ}) :=
    fun τ₁ _ τ₂ _ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  have hdisj2 : (F_n : Set _).PairwiseDisjoint
      (fun τ ↦ B_set ∩ {ω | cfg t ω = τ} ∩ {ω | α (t + 1) ω = y}) :=
    fun τ₁ _ τ₂ _ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.1.2.symm.trans h₂.1.2)
  have hmA (τ : ↥(sigmaShell d t) → Option ι) : MeasurableSet (B_set ∩ {ω | cfg t ω = τ}) :=
    Filtration.le ℱ t _ (hB.inter (hm_cfg t τ))
  have hmAy (τ : ↥(sigmaShell d t) → Option ι) :
      MeasurableSet (B_set ∩ {ω | cfg t ω = τ} ∩ {ω | α (t + 1) ω = y}) :=
    (hmA τ).inter (Filtration.le ℱ (t + 1) _ ((hadapt (t + 1)) (measurableSet_piNat_singleton y)))
  change μ _ = μ _ * _
  rw [hpart2, hpart1, measure_biUnion_finset hdisj1 (fun τ _ ↦ hmA τ),
    measure_biUnion_finset hdisj2 (fun τ _ ↦ hmAy τ), Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  have hτ_eq : countCfg τ = n := (Finset.mem_filter.mp hτ).2
  let Z (u : ↥(sigmaShell d t)) (ω : RandomTreeSample d B) : ι → ℕ :=
    match τ u with | none => 0 | some i => off i (choice t u.1 i ω)
  have hae_eq : (B_set ∩ {ω | cfg t ω = τ} ∩ {ω | α (t + 1) ω = y} : Set _) =ᵐ[μ]
      (B_set ∩ {ω | cfg t ω = τ} ∩ {ω | (∑ u : ↥(sigmaShell d t), Z u ω) = y}) := by
    filter_upwards [hstep_ae t] with ω hω
    simp only [mem_inter_iff, mem_ofPred_eq]
    refine and_congr_right fun ⟨_, hcfg⟩ ↦ ?_
    rw [hω, ← Finset.sum_coe_sort (sigmaShell d t)]
    have hsum_eq : (∑ u : ↥(sigmaShell d t),
        match nodeType t u.1 ω with | none => 0 | some i => off i (choice t u.1 i ω)) =
        ∑ u : ↥(sigmaShell d t), Z u ω := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hu_eq : nodeType t u.1 ω = τ u := congrFun hcfg u
      simp [Z, hu_eq]
    rw [hsum_eq]
  rw [measure_congr hae_eq]
  let S_all : Set (Option (FreeMonoid (Fin d))) := ⋃ u ∈ sigmaShell d t, coordSet t u
  have hm_Z (u : ↥(sigmaShell d t)) :
      Measurable[⨆ idx ∈ coordSet t u.1, comapEval idx] (Z u) := by
    dsimp only [Z]
    cases τ u with
    | none => exact measurable_const
    | some i => exact (measurable_of_countable (off i)).comp (hm_choice t u.1 u.2 i)
  have hm_sum_all :
      Measurable[⨆ idx ∈ S_all, comapEval idx]
        (fun ω ↦ ∑ u : ↥(sigmaShell d t), Z u ω) := by
    refine Finset.measurable_sum Finset.univ fun u _ ↦ (hm_Z u).mono ?_ le_rfl
    exact biSup_mono (Set.subset_biUnion_of_mem u.2)
  have hind_FG : Indep (⨆ idx ∈ S_allᶜ, comapEval idx) (⨆ idx ∈ S_all, comapEval idx) μ :=
    indep_iSup_of_disjoint hcoord_le hcoord_indep disjoint_compl_left
  have hmA_sub : MeasurableSet[⨆ idx ∈ S_allᶜ, comapEval idx] (B_set ∩ {ω | cfg t ω = τ}) :=
    hℱ_sub t _ (hB.inter (hm_cfg t τ))
  have hmY_sub : MeasurableSet[⨆ idx ∈ S_all, comapEval idx]
      {ω | (∑ u : ↥(sigmaShell d t), Z u ω) = y} :=
    hm_sum_all (measurableSet_piNat_singleton y)
  rw [(Indep_iff _ _ μ).mp hind_FG _ _ hmA_sub hmY_sub]
  congr 1
  have hm_sum_amb : Measurable (fun ω ↦ ∑ u : ↥(sigmaShell d t), Z u ω) :=
    hm_sum_all.mono (iSup₂_le fun idx _ ↦ hcoord_le idx) le_rfl
  change μ ((fun ω ↦ ∑ u : ↥(sigmaShell d t), Z u ω) ⁻¹' {y}) = _
  rw [← Measure.map_apply hm_sum_amb (measurableSet_piNat_singleton y)]
  have hfold_law (s : Finset ↥(sigmaShell d t)) :
      μ.map (fun ω ↦ ∑ u ∈ s, Z u ω) =
        (branchStepPMF p_law off (∑ u ∈ s, unitOpt (τ u))).toMeasure := by
    induction s using Finset.induction_on with
    | empty => simp [Measure.map_const, PMF.toMeasure_pure]
    | @insert a s ha ih =>
      rw [show (fun ω ↦ ∑ u ∈ insert a s, Z u ω) =
          fun ω ↦ Z a ω + ∑ u ∈ s, Z u ω by ext ω j; simp [Finset.sum_insert ha],
        Finset.sum_insert ha, branchStepPMF_add]
      have hlaw_a : μ.map (Z a) = (branchStepPMF p_law off (unitOpt (τ a))).toMeasure := by
        dsimp only [Z, unitOpt]
        cases τ a with
        | none => simp [Measure.map_const, PMF.toMeasure_pure]
        | some i =>
          rw [branchStepPMF_single_one]
          have hm_ch : Measurable (choice t a.1 i) :=
            (hm_choice t a.1 a.2 i).mono (iSup₂_le fun idx _ ↦ hcoord_le idx) le_rfl
          have hm_off : Measurable (off i) := measurable_of_countable _
          change μ.map (off i ∘ choice t a.1 i) = _
          rw [← Measure.map_map hm_off hm_ch, hlaw_choice t a.1 a.2 i,
            ← (p_law i).toMeasure_map (off i) hm_off]
      let T_s : Set (Option (FreeMonoid (Fin d))) := ⋃ u ∈ s, coordSet t u.1
      have hdisj_as : Disjoint (coordSet t a.1) T_s := by
        rw [Set.disjoint_iUnion₂_right]
        intro u hu
        have hne : a.1 ≠ u.1 := fun heq ↦ ha (Subtype.ext heq ▸ hu)
        exact hdisj_coord t a.1 a.2 u.1 u.2 hne
      have hm_Za_amb : Measurable (Z a) :=
        (hm_Z a).mono (iSup₂_le fun idx _ ↦ hcoord_le idx) le_rfl
      have hm_Zs_sub : Measurable[⨆ idx ∈ T_s, comapEval idx] (fun ω ↦ ∑ u ∈ s, Z u ω) :=
        Finset.measurable_sum s fun u hu ↦
          (hm_Z u).mono (biSup_mono fun idx hidx ↦ Set.mem_biUnion hu hidx) le_rfl
      have hm_Zs_amb : Measurable (fun ω ↦ ∑ u ∈ s, Z u ω) :=
        hm_Zs_sub.mono (iSup₂_le fun idx _ ↦ hcoord_le idx) le_rfl
      have hind_as : Z a ⟂ᵢ[μ] (fun ω ↦ ∑ u ∈ s, Z u ω) := by
        rw [IndepFun_iff_Indep, Indep_iff]
        intro t1 t2 ht1 ht2
        exact (Indep_iff _ _ μ).mp (indep_iSup_of_disjoint hcoord_le hcoord_indep hdisj_as)
          t1 t2 ((hm_Z a).comap_le t1 ht1) (hm_Zs_sub.comap_le t2 ht2)
      exact map_add_eq_addConvPMF_toMeasure hm_Za_amb hm_Zs_amb hind_as hlaw_a ih
  rw [show (fun ω ↦ ∑ u : ↥(sigmaShell d t), Z u ω) = fun ω ↦ ∑ u ∈ Finset.univ, Z u ω from rfl,
    hfold_law Finset.univ, show (∑ u ∈ Finset.univ, unitOpt (τ u)) = n from hτ_eq,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_piNat_singleton y)]

/-- Generation-`n` population count vector `\mathbf{Z}_n(\omega)` on `RandomTreeSample d B`. -/
def treePop (d : ℕ) {B : Type*} [DecidableEq B] (n : ℕ)
    (ω : RandomTreeSample d B) (b : B) : ℕ :=
  ((sigmaShell d n).filter fun u ↦ realizedLabel ω u = some b).card

theorem treePop_def (d : ℕ) {B : Type*} [DecidableEq B] (n : ℕ)
    (ω : RandomTreeSample d B) :
    treePop d n ω = fun b ↦ ((sigmaShell d n).filter fun u ↦ realizedLabel ω u = some b).card := by
  rfl

@[simp, grind =]
theorem treePop_apply (d : ℕ) {B : Type*} [DecidableEq B] (n : ℕ)
    (ω : RandomTreeSample d B) (b : B) :
    treePop d n ω b = ((sigmaShell d n).filter fun u ↦ realizedLabel ω u = some b).card := by rfl

/-- `treePop d n ω b` agrees with the shell occurrence count `occCount (realizedLabel ω)` on
`sigmaShell d n`. -/
theorem treePop_eq_occCount (d : ℕ) {B : Type*} [DecidableEq B] (n : ℕ)
    (ω : RandomTreeSample d B) (b : B) :
    treePop d n ω b = occCount (realizedLabel ω) (sigmaShell d n) b := by
  rw [treePop_apply, occCount_def]

/-- At generation `0`, `treePop d 0 ω` is the unit vector `Pi.single (rootLabel ω) 1`. -/
@[simp]
theorem treePop_zero (d : ℕ) {B : Type*} [DecidableEq B]
    (ω : RandomTreeSample d B) :
    treePop d 0 ω = Pi.single (rootLabel ω) 1 := by
  ext b
  rw [treePop_apply, sigmaShell_zero]
  by_cases hb : rootLabel ω = b
  · subst hb
    rw [Pi.single_eq_same]
    have hf : (({1} : Finset (FreeMonoid (Fin d))).filter
        fun u ↦ realizedLabel ω u = some (rootLabel ω)) = {1} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩
    simp [hf]
  · rw [Pi.single_eq_of_ne (Ne.symm hb)]
    have hf : (({1} : Finset (FreeMonoid (Fin d))).filter
        fun u ↦ realizedLabel ω u = some b) = ∅ := by
      ext u; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and]
      rintro rfl; simp [hb]
    simp [hf]

theorem treePop_zero_eq_single_iff (d : ℕ) {B : Type*} [DecidableEq B]
    (ω : RandomTreeSample d B) (b₀ : B) :
    treePop d 0 ω = Pi.single b₀ 1 ↔ rootLabel ω = b₀ := by
  rw [treePop_zero]
  constructor
  · intro h
    by_contra hne
    have hval := congrFun h b₀
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at hval
    exact zero_ne_one hval
  · rintro rfl; rfl

/-- `treePop d` forms a multitype stochastic substitution process on `RandomTreeSample d B` with
respect to `randomTreeFiltration d B` and `randomTreeMeasure p₀ p`. -/
theorem isStochasticSubstitutionProcess_treePop (d : ℕ) {B : Type*} [Fintype B] [DecidableEq B]
    (p₀ : PMF B) (p : ∀ b : B, PMF (RootedOnePattern d B b)) :
    IsStochasticSubstitutionProcess (randomTreeFiltration d B) (randomTreeMeasure p₀ p)
      p (fun _ q ↦ onePatternOffspring q.1) (treePop d) := by
  refine isStochasticSubstitutionProcess_of_treeShell p₀ p (randomTreeFiltration d B) p
    (fun _ q ↦ onePatternOffspring q.1)
    (fun _ u ω ↦ realizedLabel ω u)
    (fun _ u b ω ↦ ω (some u) b)
    (fun _ u ↦ {some u})
    (treePop d)
    (fun t ω b ↦ treePop_apply d t ω b)
    (fun t u hu opt ↦ measurableSet_realizedLabel_eq (mem_sigmaShell.mp hu).le opt)
    (fun t ↦ by
      rw [randomTreeFiltration_def]
      refine biSup_mono fun idx hidx ↦ ?_
      simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff, not_exists]
      rintro u hu rfl
      exact (mem_sigmaShell.mp hu).not_lt hidx)
    (fun t u₁ _ u₂ _ hne ↦ Set.disjoint_singleton.mpr fun h ↦ hne (Option.some.inj h))
    (fun t u _ b ↦ (measurable_pi_apply b).comp
      (measurable_iff_comap_le.mpr
        (le_biSup (fun idx ↦ MeasurableSpace.comap (fun ω : RandomTreeSample d B ↦ ω idx)
          inferInstance) (Set.mem_singleton _))))
    (fun t u _ b ↦ by
      have hm1 : Measurable (Function.eval b : (∀ c : B, RootedOnePattern d B c) → _) :=
        measurable_pi_apply b
      have hm2 : Measurable (fun ω : RandomTreeSample d B ↦ ω (some u)) :=
        measurable_pi_apply (some u)
      change (randomTreeMeasure p₀ p).map (Function.eval b ∘ fun ω ↦ ω (some u)) = _
      rw [← Measure.map_map hm1 hm2, randomTreeMeasure_def, Measure.infinitePi_map_eval]
      exact (measurePreserving_eval (fun c ↦ (p c).toMeasure) b).map_eq)
    (fun t ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
  ext c
  rw [treePop_apply, card_filter_sigmaShell_succ, Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  cases h : realizedLabel ω u with
  | none =>
    simp [realizedLabel_mul_of, h]
  | some b =>
    simp only [onePatternOffspring_apply]
    congr 1
    ext i
    simp [realizedLabel_mul_of, h]

end BaseTreePop

end Papers.arxiv_2501_01091

