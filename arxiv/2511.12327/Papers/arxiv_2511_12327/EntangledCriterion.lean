module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Szeptycki, Hongwei Wen, "Normality in
   the square of the Sorgenfrey line", arXiv:2511.12327, https://arxiv.org/abs/2511.12327v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.Topology.ContinuousMap.Defs
public import Papers.arxiv_2511_12327.SetProperties

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Sequences
import Papers.arxiv_2511_12327.MonotoneExtension

/-!
# Todorčević's Entangledness Criteria

This module formalizes Todorčević's continuous non-projection and $G_\delta$-closure criteria for
entangled subsets of $\mathbb{R}$, proved under standard Lean axioms:

- `HasNoUncountableDisjointContInj` and `isEntangled_of_hasNoUncountableDisjointContInj`: if a
  subset $E \subseteq \mathbb{R}$ admits no continuous injective function $g : A \to \mathbb{R}$
  with $g(z) \in E \setminus \mathrm{range}(z)$ on any uncountable pairwise disjoint family
  $A \subseteq E^n$ of injective $n$-tuples, then $E$ is entangled (`IsEntangled E`). Monotone-map
  consequences follow immediately.
- `HasTodorcevicClosureProp`: the $G_\delta$-closure property for an enumeration
  $r : \kappa.\mathrm{ord}.\mathrm{ToType} \to \mathbb{R}$ of $E \subseteq \mathbb{R}$, requiring
  that for every continuous map $f : U \to \mathbb{R}$ on a $G_\delta$ subset
  $U \subseteq \mathbb{R}^n$ there exists $\alpha < \kappa$ such that
  $f(\{r_\gamma : \gamma < \beta\}^n) \cap E \subseteq \{r_\gamma : \gamma < \beta\}$ for all
  $\beta \ge \alpha$.
- `isEntangled_of_hasTodorcevicClosureProp_aleph_one`: in ZFC, any $\omega_1$-enumeration
  $r : \omega_1 \to \mathbb{R}$ with range $E \subseteq \mathbb{R}$ satisfying
  `HasTodorcevicClosureProp (Cardinal.aleph 1) E r` forces $E$ to be entangled.
- `isEntangled_of_hasTodorcevicClosureProp_continuum_of_ch` and
  `isEntangled_of_hasTodorcevicClosureProp_continuum_of_ch_of_range`: under
  `Cardinal.ContinuumHypothesis`, any continuum-length enumeration
  $r : \mathfrak{c}.\mathrm{ord}.\mathrm{ToType} \to \mathbb{R}$ with range $E$ (or bijection
  $\mathfrak{c}.\mathrm{ord}.\mathrm{ToType} \simeq E$) satisfying
  `HasTodorcevicClosureProp Cardinal.continuum E` forces $E$ to be entangled.
- `exists_not_isEntangled_hasTodorcevicClosureProp_continuum_of_not_ch`: under
  `¬ Cardinal.ContinuumHypothesis`, there exists a continuum-length enumeration
  $r : \mathfrak{c}.\mathrm{ord}.\mathrm{ToType} \simeq E$ satisfying
  `HasTodorcevicClosureProp Cardinal.continuum E` such that $E$ is neither $2$-entangled nor
  entangled, showing that the continuum-indexed formulation of `\label{lem:entangled}` genuinely
  requires `CH`.

## Main declarations

- `Papers.arxiv_2511_12327.HasNoUncountableDisjointContInj`,
  `Papers.arxiv_2511_12327.hasNoUncountableDisjointContInj_def`,
  `Papers.arxiv_2511_12327.hasNoUncountableDisjointContInj_iff`,
  `Papers.arxiv_2511_12327.Set.Countable.hasNoUncountableDisjointContInj`
- `Papers.arxiv_2511_12327.isEntangled_of_hasNoUncountableDisjointContInj`,
  `Papers.arxiv_2511_12327.HasNoUncountableDisjointContInj.countable_of_strictAnti`,
  `Papers.arxiv_2511_12327.HasNoUncountableDisjointContInj.countable_nonfixed_of_strictMono`
- `Papers.arxiv_2511_12327.HasTodorcevicClosureProp`,
  `Papers.arxiv_2511_12327.hasTodorcevicClosureProp_def`,
  `Papers.arxiv_2511_12327.hasTodorcevicClosureProp_iff`
- `Papers.arxiv_2511_12327.isEntangled_of_hasTodorcevicClosureProp_aleph_one`,
  `Papers.arxiv_2511_12327.isEntangled_of_hasTodorcevicClosureProp_continuum_of_ch`,
  `Papers.arxiv_2511_12327.isEntangled_of_hasTodorcevicClosureProp_continuum_of_ch_of_range`,
  `Papers.arxiv_2511_12327.exists_not_isEntangled_hasTodorcevicClosureProp_continuum_of_not_ch`

## Source correspondence

- `\label{lem:entangled}` (`main.tex`, lines 388–395):
  `HasTodorcevicClosureProp`, `isEntangled_of_hasTodorcevicClosureProp_aleph_one`,
  `isEntangled_of_hasTodorcevicClosureProp_continuum_of_ch`,
  `isEntangled_of_hasTodorcevicClosureProp_continuum_of_ch_of_range`, and the `¬ CH`
  counterexample `exists_not_isEntangled_hasTodorcevicClosureProp_continuum_of_not_ch`, together
  with the accompanying disjoint non-projection criterion `HasNoUncountableDisjointContInj` and
  `isEntangled_of_hasNoUncountableDisjointContInj`.

## Formalization notes

- **Enumeration assumptions in `\label{lem:entangled}` (`main.tex:388-395`,
  `arXiv:2511.12327v2`)**: the statement omits explicit enumeration hypotheses on $\{r_\gamma\}$
  and uses continuum indexing $\alpha < 2^\omega$, which holds in ZFC for
  $\omega_1$-enumerations (`isEntangled_of_hasTodorcevicClosureProp_aleph_one`) and under `CH` for
  $2^\omega$-enumerations (`isEntangled_of_hasTodorcevicClosureProp_continuum_of_ch` and
  `isEntangled_of_hasTodorcevicClosureProp_continuum_of_ch_of_range`), whereas under `¬ CH`
  `exists_not_isEntangled_hasTodorcevicClosureProp_continuum_of_not_ch` provides a counterexample.
-/

public section

namespace Papers.arxiv_2511_12327

open Filter _root_.Set Topology
open scoped Cardinal

/-! ### Uncountability and Tuple-Projection Helpers -/

private lemma nonempty_of_not_countable {α : Type*} {s : Set α} (hs : ¬ s.Countable) :
    s.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun h ↦ hs (h ▸ Set.countable_empty)

private lemma not_countable_image_of_injOn {α β : Type*} {s : Set α} {f : α → β}
    (hf : Set.InjOn f s) (hs : ¬ s.Countable) : ¬ (f '' s).Countable :=
  fun hc ↦ hs (Set.MapsTo.countable_of_injOn (Set.mapsTo_image f s) hf hc)

private lemma exists_uncountable_subtype_fiber {α β : Type*} [Countable β] {s : Set α}
    (hs : ¬ s.Countable) (f : s → β) :
    ∃ b : β, ¬ (Subtype.val '' {x : s | f x = b}).Countable := by
  have huniv : ¬ (Set.univ : Set s).Countable := by
    rwa [Set.countable_univ_iff, Set.countable_coe_iff]
  obtain ⟨b, hb⟩ := Set.exists_uncountable_fiber_of_countable huniv f
  refine ⟨b, fun hc ↦ hb ?_⟩
  have hsub : {x ∈ (Set.univ : Set s) | f x = b} = {x : s | f x = b} := by ext x; simp
  rw [hsub]
  exact not_not.mp fun hnc ↦ not_countable_image_of_injOn Subtype.coe_injective.injOn hnc hc

/-- Removing coordinate $i_0$ from an `IsDisjointInjTupleFamily (m + 1) E A` when $0 < m$ is
injective on $A$ and preserves `IsDisjointInjTupleFamily`. -/
private lemma injOn_and_isDisjointInjTupleFamily_removeNth {m : ℕ} (hm : 0 < m)
    (i₀ : Fin (m + 1)) {E : Set ℝ} {A : Set (Fin (m + 1) → ℝ)}
    (hfam : IsDisjointInjTupleFamily (m + 1) E A) :
    Set.InjOn (Fin.removeNth i₀) A ∧ IsDisjointInjTupleFamily m E (Fin.removeNth i₀ '' A) := by
  have hfam' := isDisjointInjTupleFamily_iff.mp hfam
  have hinjOn : Set.InjOn (Fin.removeNth i₀) A := by
    intro x hx y hy hrem
    by_contra hne
    let j₀ : Fin m := ⟨0, hm⟩
    exact hfam.ne_of_ne hx hy hne (i₀.succAbove j₀) (i₀.succAbove j₀) (congrFun hrem j₀)
  refine ⟨hinjOn, isDisjointInjTupleFamily_iff.mpr ⟨?_, ?_⟩⟩
  · rintro _ ⟨x, hxA, rfl⟩
    refine ⟨fun j ↦ (hfam'.1 x hxA).1 (i₀.succAbove j), fun j₁ j₂ hj ↦ ?_⟩
    exact Fin.succAbove_right_injective ((hfam'.1 x hxA).2 hj)
  · rintro _ ⟨x, hxA, rfl⟩ _ ⟨y, hyA, rfl⟩ hne
    have hxy : x ≠ y := fun h ↦ hne (congrArg (Fin.removeNth i₀) h)
    refine (hfam'.2 hxA hyA hxy).mono ?_ ?_
    · rintro _ ⟨j, rfl⟩; exact ⟨i₀.succAbove j, rfl⟩
    · rintro _ ⟨j, rfl⟩; exact ⟨i₀.succAbove j, rfl⟩

/-! ### Todorčević's Disjoint Non-Projection Property and Continuity Extraction -/

/-- A subset $E \subseteq \mathbb{R}$ satisfies Todorčević's disjoint non-projection property if for
every $n \in \mathbb{N}$ and every uncountable pairwise disjoint family $A \subseteq E^n$ of
injective $n$-tuples, no continuous map $g : A \to \mathbb{R}$ with
$g(z) \in E \setminus \mathrm{range}(z)$ for all $z \in A$ is injective. -/
def HasNoUncountableDisjointContInj (E : Set ℝ) : Prop :=
  ∀ (n : ℕ) (A : Set (Fin n → ℝ)),
    IsDisjointInjTupleFamily n E A → ¬ A.Countable →
    ∀ g : A → ℝ, (∀ z : A, g z ∈ E) → (∀ z : A, g z ∉ Set.range z.1) →
      Continuous g → ¬ Function.Injective g

lemma hasNoUncountableDisjointContInj_def (E : Set ℝ) :
    HasNoUncountableDisjointContInj E =
      (∀ (n : ℕ) (A : Set (Fin n → ℝ)),
        IsDisjointInjTupleFamily n E A → ¬ A.Countable →
        ∀ g : A → ℝ, (∀ z : A, g z ∈ E) → (∀ z : A, g z ∉ Set.range z.1) →
          Continuous g → ¬ Function.Injective g) := by rfl

@[simp, grind =] lemma hasNoUncountableDisjointContInj_iff {E : Set ℝ} :
    HasNoUncountableDisjointContInj E ↔
      ∀ (n : ℕ) (A : Set (Fin n → ℝ)),
        IsDisjointInjTupleFamily n E A → ¬ A.Countable →
        ∀ g : A → ℝ, (∀ z : A, g z ∈ E) → (∀ z : A, g z ∉ Set.range z.1) →
          Continuous g → ¬ Function.Injective g := by rfl

/-- Every countable subset $E \subseteq \mathbb{R}$ vacuously satisfies
`HasNoUncountableDisjointContInj`. -/
theorem Set.Countable.hasNoUncountableDisjointContInj {E : Set ℝ} (hE : E.Countable) :
    HasNoUncountableDisjointContInj E := by
  rw [hasNoUncountableDisjointContInj_iff]
  intro n A hfam hAunc
  exfalso
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hAunc Set.subsingleton_of_subsingleton.countable
  · let i₀ : Fin n := ⟨0, hn⟩
    have hfam' := isDisjointInjTupleFamily_iff.mp hfam
    let φ : A → E := fun z ↦ ⟨z.1 i₀, (hfam'.1 z.1 z.2).1 i₀⟩
    have hφ_inj : Function.Injective φ := fun z₁ z₂ h ↦ by
      by_contra hne
      exact hfam.ne_of_ne z₁.2 z₂.2 (fun heq ↦ hne (Subtype.ext heq)) i₀ i₀ (Subtype.ext_iff.mp h)
    have : Countable E := hE.to_subtype
    have : Countable A := hφ_inj.countable
    exact hAunc (Set.to_countable A)

/-- Neighborhood cluster set $\omega(p) = \bigcap_{U \ni p\text{ open}} \overline{f(U)}$ of a real
map $f : X \to \mathbb{R}$ at $p \in X$. -/
private def nhdsClusterSet {X : Type*} [TopologicalSpace X] (f : X → ℝ) (p : X) : Set ℝ :=
  ⋂ U : {U : Set X // IsOpen U ∧ p ∈ U}, closure (f '' U.1)

private lemma nhdsClusterSet_subset_of_isOpen {X : Type*} [TopologicalSpace X] (f : X → ℝ)
    {p : X} {U : Set X} (hU : IsOpen U) (hp : p ∈ U) :
    nhdsClusterSet f p ⊆ closure (f '' U) :=
  Set.iInter_subset (fun V : {V : Set X // IsOpen V ∧ p ∈ V} ↦ closure (f '' V.1)) ⟨U, hU, hp⟩

/-- If $f : X \to [-N, N]$ takes values in a compact interval and its neighborhood cluster set at
$p$ is contained in $\{f(p)\}$, then $f$ is continuous at $p$. -/
private lemma continuousAt_of_nhdsClusterSet_subset_singleton {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {N : ℝ} (hbdd : ∀ q : X, f q ∈ Set.Icc (-N) N) {p : X}
    (hsub : nhdsClusterSet f p ⊆ {f p}) : ContinuousAt f p := by
  by_contra hnc
  rw [ContinuousAt, (Metric.nhds_basis_ball (x := f p)).tendsto_right_iff, not_forall] at hnc
  rcases hnc with ⟨ε, hnc⟩
  rw [not_imp] at hnc
  rcases hnc with ⟨hε, hnot⟩
  let K : {U : Set X // IsOpen U ∧ p ∈ U} → Set ℝ :=
    fun U ↦ closure (f '' U.1) ∩ (Metric.ball (f p) ε)ᶜ
  have hK_closed : ∀ U, IsClosed (K U) :=
    fun _ ↦ isClosed_closure.inter Metric.isOpen_ball.isClosed_compl
  have hK_fip : ∀ t : Finset {U : Set X // IsOpen U ∧ p ∈ U},
      (Set.Icc (-N) N ∩ ⋂ U ∈ t, K U).Nonempty := by
    intro t
    let W : Set X := ⋂ U ∈ t, U.1
    have hW_nhds : W ∈ 𝓝 p :=
      (isOpen_biInter_finset fun U _ ↦ U.2.1).mem_nhds (Set.mem_biInter fun U _ ↦ U.2.2)
    have hex : ∃ q ∈ W, f q ∉ Metric.ball (f p) ε := by
      by_contra! hall
      exact hnot (Filter.mem_of_superset hW_nhds hall)
    rcases hex with ⟨q, hqW, hfq⟩
    refine ⟨f q, hbdd q, Set.mem_biInter fun U hUt ↦ ⟨?_, hfq⟩⟩
    exact subset_closure ⟨q, Set.mem_iInter₂.mp hqW U hUt, rfl⟩
  obtain ⟨r, -, hrK⟩ := (isCompact_Icc (a := -N) (b := N)).inter_iInter_nonempty K hK_closed hK_fip
  have hr_eq : r = f p :=
    Set.mem_singleton_iff.mp (hsub (Set.mem_iInter.mpr fun U ↦ (Set.mem_iInter.mp hrK U).1))
  exact (Set.mem_iInter.mp hrK ⟨Set.univ, isOpen_univ, trivial⟩).2
    (hr_eq ▸ Metric.mem_ball_self hε)

/-- Flipping every entry of a Boolean order type reverses tuple order comparisons on distinct tuples
of a pairwise disjoint family. -/
private lemma hasTupleOrderType_not_iff {n : ℕ} {E : Set ℝ} {A : Set (Fin n → ℝ)}
    (hfam : IsDisjointInjTupleFamily n E A) {x y : Fin n → ℝ} (hx : x ∈ A) (hy : y ∈ A)
    (hne : x ≠ y) (s : Fin n → Bool) :
    HasTupleOrderType (fun i ↦ !s i) x y ↔ HasTupleOrderType s y x := by
  simp only [hasTupleOrderType_iff]
  refine forall_congr' fun i ↦ ?_
  have hxy : x i ≠ y i := hfam.ne_of_ne hx hy hne i i
  cases hs : s i
  · simp only [Bool.not_false, Bool.true_eq_false, iff_false, iff_true, not_lt]
    exact ⟨fun hle ↦ lt_of_le_of_ne hle hxy.symm, fun hlt ↦ hlt.le⟩
  · simp only [Bool.not_true, iff_true, Bool.true_eq_false, iff_false, not_lt]
    exact ⟨fun hlt ↦ hlt.le, fun hle ↦ lt_of_le_of_ne hle hxy⟩

/-- Open orthant around $u \in \mathbb{R}^m$ realizing the strict inequalities prescribed by a
Boolean pattern $t : \mathrm{Fin}\, m \to \mathrm{Bool}$ with $u$ on the left (`dir = false`) or on
the right (`dir = true`). -/
private def tupleOrthant {m : ℕ} (t : Fin m → Bool) (dir : Bool) (u : Fin m → ℝ) :
    Set (Fin m → ℝ) :=
  {w : Fin m → ℝ | ∀ i : Fin m,
    if dir = false then (if t i = false then u i < w i else w i < u i)
    else (if t i = false then w i < u i else u i < w i)}

private lemma isOpen_tupleOrthant {m : ℕ} (t : Fin m → Bool) (dir : Bool) (u : Fin m → ℝ) :
    IsOpen (tupleOrthant t dir u) := by
  have heq : tupleOrthant t dir u = ⋂ i : Fin m,
      {w : Fin m → ℝ |
        if dir = false then (if t i = false then u i < w i else w i < u i)
        else (if t i = false then w i < u i else u i < w i)} := by
    ext w; simp [tupleOrthant]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  cases dir <;> cases t i <;> simp only [↓reduceIte, Bool.true_eq_false]
  · exact isOpen_lt continuous_const (continuous_apply i)
  · exact isOpen_lt (continuous_apply i) continuous_const
  · exact isOpen_lt (continuous_apply i) continuous_const
  · exact isOpen_lt continuous_const (continuous_apply i)

/-- Core continuity extraction lemma: if $E$ is $m$-entangled ($m > 0$) and $B \subseteq E^{m+1}$
is an uncountable pairwise disjoint family of injective tuples missing a Boolean order type $s$,
then for every coordinate $j : \mathrm{Fin}\,(m + 1)$ there exists an uncountable subfamily
$B' \subseteq B$ on which the $j$-th coordinate is a continuous injective function of
`Fin.removeNth j`. -/
private lemma exists_uncountable_subset_continuous_removeNth {m : ℕ} (hm : 0 < m)
    {E : Set ℝ} (ih : IsNEntangled m E) {B : Set (Fin (m + 1) → ℝ)}
    (hfam : IsDisjointInjTupleFamily (m + 1) E B) (hB_unc : ¬ B.Countable)
    {s₀ : Fin (m + 1) → Bool}
    (hmiss₀ : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ HasTupleOrderType s₀ x y) (j : Fin (m + 1)) :
    ∃ (B' : Set (Fin (m + 1) → ℝ)) (g : (Fin.removeNth j '' B' : Set (Fin m → ℝ)) → ℝ),
      B' ⊆ B ∧ ¬ B'.Countable ∧ Continuous g ∧ Function.Injective g ∧
      (∀ z, g z ∈ E) ∧ (∀ z, g z ∉ Set.range z.1) ∧
      ∀ x (hx : x ∈ B'), g ⟨Fin.removeNth j x, ⟨x, hx, rfl⟩⟩ = x j := by
  let s : Fin (m + 1) → Bool := if s₀ j = false then s₀ else fun i ↦ !s₀ i
  have hs_j : s j = false := by
    dsimp only [s]
    split_ifs with h
    · exact h
    · simp [Bool.eq_true_of_not_eq_false h]
  have hmiss : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ HasTupleOrderType s x y := by
    intro x hx y hy hne ht
    dsimp only [s] at ht
    split_ifs at ht with h
    · exact hmiss₀ x hx y hy hne ht
    · exact hmiss₀ y hy x hx hne.symm
        ((hasTupleOrderType_not_iff hfam hx hy hne s₀).mp ht)
  obtain ⟨hπ_injOn, hfamD₀⟩ := injOn_and_isDisjointInjTupleFamily_removeNth hm j hfam
  let D₀ : Set (Fin m → ℝ) := Fin.removeNth j '' B
  have hD₀_unc : ¬ D₀.Countable := not_countable_image_of_injOn hπ_injOn hB_unc
  let liftB : D₀ → B := fun z ↦ ⟨z.2.choose, z.2.choose_spec.1⟩
  have hlift_rem : ∀ z : D₀, Fin.removeNth j (liftB z).1 = z.1 := fun z ↦ z.2.choose_spec.2
  have hlift_inj : Function.Injective liftB := fun z₁ z₂ h ↦
    Subtype.ext ((hlift_rem z₁).symm.trans
      ((congrArg (fun a : B ↦ Fin.removeNth j a.1) h).trans (hlift_rem z₂)))
  let f₀ : D₀ → ℝ := fun z ↦ (liftB z).1 j
  have hfamB := isDisjointInjTupleFamily_iff.mp hfam
  have hf₀_mem : ∀ z : D₀, f₀ z ∈ E :=
    fun z ↦ (hfamB.1 (liftB z).1 (liftB z).2).1 j
  have hf₀_not_range : ∀ z : D₀, f₀ z ∉ Set.range z.1 := by
    rintro z ⟨i, hi⟩
    have h1 : (liftB z).1 (j.succAbove i) = z.1 i := congrFun (hlift_rem z) i
    exact Fin.succAbove_ne j i ((hfamB.1 (liftB z).1 (liftB z).2).2 (h1.trans hi))
  have hf₀_inj : Function.Injective f₀ := fun z₁ z₂ h ↦ by
    by_contra hne
    have hneB : (liftB z₁).1 ≠ (liftB z₂).1 := fun heq ↦ hne (hlift_inj (Subtype.ext heq))
    exact hfam.ne_of_ne (liftB z₁).2 (liftB z₂).2 hneB j j h
  have hf₀_order : ∀ z₁ z₂ : D₀, z₁ ≠ z₂ →
      HasTupleOrderType (Fin.removeNth j s) z₁.1 z₂.1 → f₀ z₂ < f₀ z₁ := by
    intro z₁ z₂ hne htype
    rcases lt_or_gt_of_ne (hf₀_inj.ne hne) with hlt | hgt
    · exfalso
      have hneB : (liftB z₁).1 ≠ (liftB z₂).1 := fun heq ↦ hne (hlift_inj (Subtype.ext heq))
      refine hmiss (liftB z₁).1 (liftB z₁).2 (liftB z₂).1 (liftB z₂).2 hneB ?_
      rw [hasTupleOrderType_iff]
      intro i
      by_cases hij : i = j
      · subst hij
        simp only [f₀] at hlt
        simp [hs_j, hlt]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
        have hi := (hasTupleOrderType_iff.mp htype) k
        have hz₁ : (liftB z₁).1 (j.succAbove k) = z₁.1 k := congrFun (hlift_rem z₁) k
        have hz₂ : (liftB z₂).1 (j.succAbove k) = z₂.1 k := congrFun (hlift_rem z₂) k
        simpa [Fin.removeNth, hz₁, hz₂] using hi
    · exact hgt
  -- Truncate to an uncountable bounded-value piece `D ⊆ D₀`
  have hex_bdd : ∀ z : D₀, ∃ N : ℕ, |f₀ z| ≤ (N : ℝ) := fun z ↦ exists_nat_ge |f₀ z|
  choose natBound hnatBound using hex_bdd
  obtain ⟨N, hD_unc⟩ := exists_uncountable_subtype_fiber hD₀_unc natBound
  let D : Set (Fin m → ℝ) := Subtype.val '' {z : D₀ | natBound z = N}
  have hDD₀ : D ⊆ D₀ := Subtype.coe_image_subset D₀ _
  have hfamD : IsDisjointInjTupleFamily m E D := hfamD₀.mono Subset.rfl hDD₀
  let ιD : D → D₀ := fun z ↦ ⟨z.1, hDD₀ z.2⟩
  have hιD_inj : Function.Injective ιD := fun _ _ h ↦ Subtype.ext (congrArg (fun x : D₀ ↦ x.1) h)
  let f : D → ℝ := fun z ↦ f₀ (ιD z)
  have hf_inj : Function.Injective f := hf₀_inj.comp hιD_inj
  have hf_bdd : ∀ z : D, f z ∈ Set.Icc (-(N : ℝ)) N := by
    intro z
    rcases z.2 with ⟨z₀, hzN, hval⟩
    have hzN' : natBound z₀ = N := hzN
    have heq : f z = f₀ z₀ := congrArg f₀ (Subtype.ext hval.symm)
    exact abs_le.mp (by rw [heq, ← hzN']; exact hnatBound z₀)
  have hf_order : ∀ z₁ z₂ : D, z₁ ≠ z₂ →
      HasTupleOrderType (Fin.removeNth j s) z₁.1 z₂.1 → f z₂ < f z₁ :=
    fun z₁ z₂ hne htype ↦ hf₀_order (ιD z₁) (ιD z₂) (hιD_inj.ne hne) htype
  -- Show the continuity locus `C` is uncountable
  let C : Set D := {p : D | nhdsClusterSet f p ⊆ {f p}}
  have hC_unc : ¬ C.Countable := by
    intro hC_cnt
    let Bbad : Set (Fin m → ℝ) := D \ (Subtype.val '' C)
    have hBD : Bbad ⊆ D := Set.sdiff_subset
    have hBbad_unc : ¬ Bbad.Countable := fun hcnt ↦
      hD_unc ((hcnt.union (hC_cnt.image Subtype.val)).mono (Set.subset_sdiff_union D _))
    have hex_cl : ∀ z : Bbad,
        ∃ (r : ℝ) (qb : ℚ × Bool), r ∈ nhdsClusterSet f ⟨z.1, hBD z.2⟩ ∧
          (if qb.2 = false then f ⟨z.1, hBD z.2⟩ < (qb.1 : ℝ) ∧ (qb.1 : ℝ) < r
           else r < (qb.1 : ℝ) ∧ (qb.1 : ℝ) < f ⟨z.1, hBD z.2⟩) := by
      intro z
      have hnotC : (⟨z.1, hBD z.2⟩ : D) ∉ C := fun hmem ↦ z.2.2 ⟨⟨z.1, hBD z.2⟩, hmem, rfl⟩
      obtain ⟨r, hr_mem, hr_ne⟩ := Set.not_subset.mp hnotC
      rw [Set.mem_singleton_iff] at hr_ne
      rcases lt_or_gt_of_ne hr_ne with hlt | hgt
      · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
        exact ⟨r, (q, true), hr_mem, hq₁, hq₂⟩
      · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hgt
        exact ⟨r, (q, false), hr_mem, hq₁, hq₂⟩
    choose rCl qbCl hrCl hqbCl using hex_cl
    obtain ⟨⟨q, dir⟩, hB₀_unc⟩ := exists_uncountable_subtype_fiber hBbad_unc qbCl
    let B₀ : Set (Fin m → ℝ) := Subtype.val '' {z : Bbad | qbCl z = (q, dir)}
    have hB₀D : B₀ ⊆ D := (Subtype.coe_image_subset Bbad _).trans hBD
    obtain ⟨x, hxB₀, y, hyB₀, hxy_ne, hxy_type⟩ :=
      isNEntangled_iff_uncountable_inj.mp ih B₀ (hfamD.mono Subset.rfl hB₀D) hB₀_unc
        (Fin.removeNth j s)
    rcases hxB₀ with ⟨zx, hzx_eq, rfl⟩
    rcases hyB₀ with ⟨zy, hzy_eq, rfl⟩
    have hzx' : qbCl zx = (q, dir) := hzx_eq
    have hzy' : qbCl zy = (q, dir) := hzy_eq
    let px : D := ⟨zx.1, hBD zx.2⟩
    let py : D := ⟨zy.1, hBD zy.2⟩
    let i₀ : Fin m := ⟨0, hm⟩
    cases dir
    · have hpx_ineq : f px < (q : ℝ) ∧ (q : ℝ) < rCl zx := by simpa [hzx', px] using hqbCl zx
      have hpy_ineq : f py < (q : ℝ) ∧ (q : ℝ) < rCl zy := by simpa [hzy', py] using hqbCl zy
      let I : Set (Fin m → ℝ) := tupleOrthant (Fin.removeNth j s) false px.1
      have hpy_mem : py.1 ∈ I := by
        intro i
        have hne_i : px.1 i ≠ py.1 i := hfamD.ne_of_ne px.2 py.2 hxy_ne i i
        have hti := (hasTupleOrderType_iff.mp hxy_type) i
        simp only [↓reduceIte]
        cases hs_i : Fin.removeNth j s i
        · exact hti.mpr hs_i
        · exact lt_of_le_of_ne (not_lt.mp (by simpa [hs_i] using hti)) hne_i.symm
      have himg_sub : f '' {w : D | w.1 ∈ I} ⊆ Set.Iic (q : ℝ) := by
        rintro _ ⟨w, hwI, rfl⟩
        have hw_ne : w ≠ px := fun heq ↦ by
          have hi₀ := hwI i₀; rw [heq] at hi₀; cases Fin.removeNth j s i₀ <;> simp at hi₀
        have hw_type : HasTupleOrderType (Fin.removeNth j s) px.1 w.1 := by
          rw [hasTupleOrderType_iff]
          intro i; have hi := hwI i; simp only [↓reduceIte] at hi
          cases hs_i : Fin.removeNth j s i
          · simp only [hs_i, ↓reduceIte, iff_true] at hi ⊢; exact hi
          · simp only [hs_i, Bool.true_eq_false, ↓reduceIte, iff_false, not_lt] at hi ⊢; exact hi.le
        exact (lt_trans (hf_order px w hw_ne.symm hw_type) hpx_ineq.1).le
      exact not_lt_of_ge (closure_minimal himg_sub isClosed_Iic
        (nhdsClusterSet_subset_of_isOpen f
          ((isOpen_tupleOrthant (Fin.removeNth j s) false px.1).preimage continuous_subtype_val)
          hpy_mem (hrCl zy))) hpy_ineq.2
    · have hpx_ineq : rCl zx < (q : ℝ) ∧ (q : ℝ) < f px := by simpa [hzx', px] using hqbCl zx
      have hpy_ineq : rCl zy < (q : ℝ) ∧ (q : ℝ) < f py := by simpa [hzy', py] using hqbCl zy
      let I' : Set (Fin m → ℝ) := tupleOrthant (Fin.removeNth j s) true py.1
      have hpx_mem : px.1 ∈ I' := by
        intro i
        have hne_i : px.1 i ≠ py.1 i := hfamD.ne_of_ne px.2 py.2 hxy_ne i i
        have hti := (hasTupleOrderType_iff.mp hxy_type) i
        simp only [Bool.true_eq_false, ↓reduceIte]
        cases hs_i : Fin.removeNth j s i
        · exact hti.mpr hs_i
        · exact lt_of_le_of_ne (not_lt.mp (by simpa [hs_i] using hti)) hne_i.symm
      have himg_sub : f '' {w : D | w.1 ∈ I'} ⊆ Set.Ici (q : ℝ) := by
        rintro _ ⟨w, hwI', rfl⟩
        have hw_ne : w ≠ py := fun heq ↦ by
          have hi₀ := hwI' i₀; rw [heq] at hi₀; cases Fin.removeNth j s i₀ <;> simp at hi₀
        have hw_type : HasTupleOrderType (Fin.removeNth j s) w.1 py.1 := by
          rw [hasTupleOrderType_iff]
          intro i; have hi := hwI' i; simp only [Bool.true_eq_false, ↓reduceIte] at hi
          cases hs_i : Fin.removeNth j s i
          · simp only [hs_i, ↓reduceIte, iff_true] at hi ⊢; exact hi
          · simp only [hs_i, Bool.true_eq_false, ↓reduceIte, iff_false, not_lt] at hi ⊢; exact hi.le
        exact (lt_trans hpy_ineq.2 (hf_order w py hw_ne hw_type)).le
      exact not_lt_of_ge (closure_minimal himg_sub isClosed_Ici
        (nhdsClusterSet_subset_of_isOpen f
          ((isOpen_tupleOrthant (Fin.removeNth j s) true py.1).preimage continuous_subtype_val)
          hpx_mem (hrCl zx))) hpx_ineq.1
  -- Lift `C' = Subtype.val '' C` back to an uncountable subfamily `B' ⊆ B`
  let C' : Set (Fin m → ℝ) := Subtype.val '' C
  have hC'D : C' ⊆ D := Subtype.coe_image_subset D C
  have hC'_unc : ¬ C'.Countable :=
    not_countable_image_of_injOn Subtype.coe_injective.injOn hC_unc
  let B' : Set (Fin (m + 1) → ℝ) := {x ∈ B | Fin.removeNth j x ∈ C'}
  have hB'B : B' ⊆ B := fun _ hx ↦ hx.1
  have hremB' : Fin.removeNth j '' B' = C' := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · intro hz
      rcases hDD₀ (hC'D hz) with ⟨x, hxB, rfl⟩
      exact ⟨x, ⟨hxB, hz⟩, rfl⟩
  have hB'_unc : ¬ B'.Countable := fun hcnt ↦ hC'_unc (hremB' ▸ hcnt.image (Fin.removeNth j))
  let ιC : (Fin.removeNth j '' B' : Set (Fin m → ℝ)) → D := fun z ↦ ⟨z.1, hC'D (hremB' ▸ z.2)⟩
  have hιC_inj : Function.Injective ιC := fun _ _ h ↦ Subtype.ext (congrArg (fun x : D ↦ x.1) h)
  have hιC_cont : Continuous ιC := continuous_subtype_val.subtype_mk _
  let g : (Fin.removeNth j '' B' : Set (Fin m → ℝ)) → ℝ := fun z ↦ f (ιC z)
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro z
    have hzC' : z.1 ∈ C' := hremB' ▸ z.2
    rcases hzC' with ⟨p, hpC, hpz⟩
    have hp_eq : p = ιC z := Subtype.ext hpz
    exact (continuousAt_of_nhdsClusterSet_subset_singleton hf_bdd (hp_eq ▸ hpC)).comp
      hιC_cont.continuousAt
  refine ⟨B', g, hB'B, hB'_unc, hg_cont, hf_inj.comp hιC_inj,
    fun z ↦ hf₀_mem (ιD (ιC z)), fun z ↦ hf₀_not_range (ιD (ιC z)), ?_⟩
  intro x hx
  have hlift_eq : (liftB (ιD (ιC ⟨Fin.removeNth j x, ⟨x, hx, rfl⟩⟩))).1 = x := by
    apply hπ_injOn (liftB _).2 hx.1
    exact hlift_rem _
  change (liftB (ιD (ιC ⟨Fin.removeNth j x, ⟨x, hx, rfl⟩⟩))).1 j = x j
  rw [hlift_eq]

/-- **Todorčević's Entangledness Criterion**: every subset $E \subseteq \mathbb{R}$ satisfying
`HasNoUncountableDisjointContInj E` is entangled (`IsEntangled E`). -/
theorem isEntangled_of_hasNoUncountableDisjointContInj {E : Set ℝ}
    (hE : HasNoUncountableDisjointContInj E) :
    IsEntangled E := by
  rw [isEntangled_iff]
  intro n
  induction n with
  | zero => exact isNEntangled_zero E
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact isNEntangled_one E
    by_contra hnot
    rw [isNEntangled_iff_uncountable_inj] at hnot
    push Not at hnot
    rcases hnot with ⟨A, hfam, hA_unc, s, hmiss⟩
    obtain ⟨B', g, hB'A, hB'_unc, hg_cont, hg_inj, hg_mem, hg_not_range, -⟩ :=
      exists_uncountable_subset_continuous_removeNth hm ih hfam hA_unc hmiss (Fin.last m)
    obtain ⟨hrem_injOn, hfam_rem⟩ :=
      injOn_and_isDisjointInjTupleFamily_removeNth hm (Fin.last m) (hfam.mono Subset.rfl hB'A)
    have hrem_unc : ¬ (Fin.removeNth (Fin.last m) '' B').Countable :=
      not_countable_image_of_injOn hrem_injOn hB'_unc
    exact (hasNoUncountableDisjointContInj_iff.mp hE) m _ hfam_rem hrem_unc g hg_mem hg_not_range
      hg_cont hg_inj

/-- On any subset $E \subseteq \mathbb{R}$ satisfying `HasNoUncountableDisjointContInj E`, every
subset $D \subseteq E$ admitting a strictly decreasing map $g : D \to \mathbb{R}$ with
$g(D) \subseteq E$ is countable. -/
theorem HasNoUncountableDisjointContInj.countable_of_strictAnti {E D : Set ℝ}
    (hE : HasNoUncountableDisjointContInj E) (hDE : D ⊆ E) (g : D → ℝ)
    (hgE : ∀ x : D, g x ∈ E) (hg : StrictAnti g) : D.Countable :=
  ((isEntangled_iff.mp
    (isEntangled_of_hasNoUncountableDisjointContInj hE)) 2).countable_of_strictAnti hDE g hgE hg

/-- On any subset $E \subseteq \mathbb{R}$ satisfying `HasNoUncountableDisjointContInj E`, for
every $D \subseteq E$ and every strictly increasing map $g : D \to \mathbb{R}$ with
$g(D) \subseteq E$, the non-fixed locus $\{x \in D \mid g(x) \neq x\}$ is countable. -/
theorem HasNoUncountableDisjointContInj.countable_nonfixed_of_strictMono {E D : Set ℝ}
    (hE : HasNoUncountableDisjointContInj E) (hDE : D ⊆ E) (g : D → ℝ)
    (hgE : ∀ x : D, g x ∈ E) (hg : StrictMono g) : {x : D | g x ≠ x.1}.Countable :=
  ((isEntangled_iff.mp
    (isEntangled_of_hasNoUncountableDisjointContInj hE)) 2).countable_nonfixed_of_strictMono
    hDE g hgE hg

/-! ### Todorčević's $G_\delta$-Closure Criterion -/

/-- Todorčević's $G_\delta$-closure property for an indexing
$r : \kappa.\mathrm{ord}.\mathrm{ToType} \to \mathbb{R}$ of a set $E \subseteq \mathbb{R}$: for
every $n \in \mathbb{N}$, every $G_\delta$ subset $U \subseteq \mathbb{R}^n$, and every continuous
map $f : C(U, \mathbb{R})$, there exists an ordinal stage $\alpha < \kappa$ such that for all
$\beta \ge \alpha$,
$f(\{r_\gamma : \gamma < \beta\}^n) \cap E \subseteq \{r_\gamma : \gamma < \beta\}$. -/
def HasTodorcevicClosureProp (κ : Cardinal.{0}) (E : Set ℝ) (r : κ.ord.ToType → ℝ) : Prop :=
  ∀ (n : ℕ) (U : Set (Fin n → ℝ)), IsGδ U → ∀ f : C(U, ℝ),
    ∃ α : κ.ord.ToType, ∀ β : κ.ord.ToType, α ≤ β →
      ∀ w : U, (∀ i : Fin n, w.1 i ∈ r '' Set.Iio β) →
        f w ∈ E → f w ∈ r '' Set.Iio β

lemma hasTodorcevicClosureProp_def (κ : Cardinal.{0}) (E : Set ℝ) (r : κ.ord.ToType → ℝ) :
    HasTodorcevicClosureProp κ E r =
      (∀ (n : ℕ) (U : Set (Fin n → ℝ)), IsGδ U → ∀ f : C(U, ℝ),
        ∃ α : κ.ord.ToType, ∀ β : κ.ord.ToType, α ≤ β →
          ∀ w : U, (∀ i : Fin n, w.1 i ∈ r '' Set.Iio β) →
            f w ∈ E → f w ∈ r '' Set.Iio β) := by rfl

@[simp, grind =] lemma hasTodorcevicClosureProp_iff {κ : Cardinal.{0}} {E : Set ℝ}
    {r : κ.ord.ToType → ℝ} :
    HasTodorcevicClosureProp κ E r ↔
      ∀ (n : ℕ) (U : Set (Fin n → ℝ)), IsGδ U → ∀ f : C(U, ℝ),
        ∃ α : κ.ord.ToType, ∀ β : κ.ord.ToType, α ≤ β →
          ∀ w : U, (∀ i : Fin n, w.1 i ∈ r '' Set.Iio β) →
            f w ∈ E → f w ∈ r '' Set.Iio β := by rfl

/-- Every proper initial segment of `κ.ord.ToType` has cardinality strictly below `κ`. -/
private lemma mk_Iio_ord_toType_lt {κ : Cardinal.{0}} (α : κ.ord.ToType) :
    Cardinal.mk (Set.Iio α) < κ := by
  let o : Ordinal.{0} := (Ordinal.ToType.toOrd α).1
  have ho : o.card < κ := Cardinal.lt_ord.mp (Ordinal.ToType.toOrd α).2
  let ψ : Set.Iio α → o.ToType := fun β ↦
    Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd β.1).1,
      (Ordinal.ToType.mk.symm.lt_iff_lt).mpr β.2⟩
  have hψ_inj : Function.Injective ψ := fun β₁ β₂ h ↦ by
    have h1 := Subtype.ext_iff.mp (Ordinal.ToType.mk.injective h)
    exact Subtype.ext (Ordinal.ToType.mk.symm.injective (Subtype.ext h1))
  calc
    Cardinal.mk (Set.Iio α) ≤ Cardinal.mk o.ToType := Cardinal.mk_le_of_injective hψ_inj
    _ = o.card := Cardinal.mk_toType o
    _ < κ := ho

/-- Every proper initial segment of `(Cardinal.aleph.{0} 1).ord.ToType` is countable. -/
private lemma countable_Iio_aleph_one (α : (Cardinal.aleph.{0} 1).ord.ToType) :
    (Set.Iio α).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable]
  exact not_lt.mp fun hlt ↦
    not_le_of_gt (mk_Iio_ord_toType_lt α) (Cardinal.aleph_one_le_iff.mpr hlt)

/-- Iteratively shrinking an uncountable family $A \subseteq E^{m+1}$ missing an order type $s$
yields an uncountable subfamily $A' \subseteq A$ on which every coordinate $j : \mathrm{Fin}\,(m+1)$
extends to a continuous function on a $G_\delta$ subset of $\mathbb{R}^m$. -/
private lemma exists_uncountable_subset_forall_gdelta_extension {m : ℕ} (hm : 0 < m)
    {E : Set ℝ} (ih : IsNEntangled m E) {A : Set (Fin (m + 1) → ℝ)}
    (hfam : IsDisjointInjTupleFamily (m + 1) E A) (hA_unc : ¬ A.Countable)
    {s : Fin (m + 1) → Bool}
    (hmiss : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ HasTupleOrderType s x y) :
    ∃ A' : Set (Fin (m + 1) → ℝ), A' ⊆ A ∧ ¬ A'.Countable ∧
      ∀ j : Fin (m + 1), ∃ (U : Set (Fin m → ℝ)) (_ : IsGδ U) (f : C(U, ℝ)),
        ∀ x ∈ A', ∃ hx : Fin.removeNth j x ∈ U, f ⟨Fin.removeNth j x, hx⟩ = x j := by
  have hstep : ∀ k : ℕ, k ≤ m + 1 →
      ∃ B : Set (Fin (m + 1) → ℝ), B ⊆ A ∧ ¬ B.Countable ∧
        ∀ j : Fin (m + 1), j.1 < k →
          ∃ (U : Set (Fin m → ℝ)) (_ : IsGδ U) (f : C(U, ℝ)),
            ∀ x ∈ B, ∃ hx : Fin.removeNth j x ∈ U, f ⟨Fin.removeNth j x, hx⟩ = x j := by
    intro k
    induction k with
    | zero => exact fun _ ↦ ⟨A, Subset.rfl, hA_unc, fun j hj ↦ absurd hj (Nat.not_lt_zero j.1)⟩
    | succ k ihk =>
      intro hk
      obtain ⟨B, hBA, hB_unc, hB_ext⟩ := ihk (Nat.le_of_succ_le hk)
      let j₀ : Fin (m + 1) := ⟨k, hk⟩
      have hmissB : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ HasTupleOrderType s x y :=
        fun x hx y hy hne ↦ hmiss x (hBA hx) y (hBA hy) hne
      obtain ⟨B', g, hB'B, hB'_unc, hg_cont, -, -, -, hg_eq⟩ :=
        exists_uncountable_subset_continuous_removeNth hm ih (hfam.mono Subset.rfl hBA)
          hB_unc hmissB j₀
      obtain ⟨U₀, hsub₀, f₀, hU₀, hf₀⟩ := exists_isGδ_continuous_extension_pi ⟨g, hg_cont⟩
      refine ⟨B', hB'B.trans hBA, hB'_unc, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · obtain ⟨U, hU, f, hf⟩ := hB_ext j hlt
        exact ⟨U, hU, f, fun x hx ↦ hf x (hB'B hx)⟩
      · have hj_eq : j = j₀ := Fin.ext heq
        rw [hj_eq]
        refine ⟨U₀, hU₀, f₀, fun x hx ↦ ⟨hsub₀ ⟨x, hx, rfl⟩, ?_⟩⟩
        exact (hf₀ ⟨Fin.removeNth j₀ x, ⟨x, hx, rfl⟩⟩).trans (hg_eq x hx)
  obtain ⟨A', hA'A, hA'_unc, hA'_ext⟩ := hstep (m + 1) le_rfl
  exact ⟨A', hA'A, hA'_unc, fun j ↦ hA'_ext j j.2⟩

/-- **Todorčević's $G_\delta$-closure criterion in ZFC (for $\omega_1$-enumerations)**: if
$r : \omega_1 \to \mathbb{R}$ has range $E$ and satisfies
`HasTodorcevicClosureProp (Cardinal.aleph 1) E r`, then $E$ is entangled. -/
theorem isEntangled_of_hasTodorcevicClosureProp_aleph_one {E : Set ℝ}
    {r : (Cardinal.aleph 1).ord.ToType → ℝ} (hr_range : Set.range r = E)
    (hprop : HasTodorcevicClosureProp (Cardinal.aleph 1) E r) :
    IsEntangled E := by
  rw [isEntangled_iff]
  intro n
  induction n with
  | zero => exact isNEntangled_zero E
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact isNEntangled_one E
    by_contra hnot
    rw [isNEntangled_iff_uncountable_inj] at hnot
    push Not at hnot
    rcases hnot with ⟨A, hfam, hA_unc, s, hmiss⟩
    obtain ⟨A', hA'A, hA'_unc, hA'_ext⟩ :=
      exists_uncountable_subset_forall_gdelta_extension hm ih hfam hA_unc hmiss
    choose U hU f hf using hA'_ext
    have hex_α : ∀ j : Fin (m + 1), ∃ α : (Cardinal.aleph 1).ord.ToType,
        ∀ β : (Cardinal.aleph 1).ord.ToType, α ≤ β →
          ∀ w : U j, (∀ i : Fin m, w.1 i ∈ r '' Set.Iio β) →
            f j w ∈ E → f j w ∈ r '' Set.Iio β :=
      fun j ↦ (hasTodorcevicClosureProp_iff.mp hprop) m (U j) (hU j) (f j)
    choose αj hαj using hex_α
    obtain ⟨jmax, hjmax⟩ := Finite.exists_max αj
    let α : (Cardinal.aleph 1).ord.ToType := αj jmax
    let S : Set ℝ := r '' Set.Iio α
    have hS_cnt : S.Countable := (countable_Iio_aleph_one α).image r
    have hfamA' : IsDisjointInjTupleFamily (m + 1) E A' := hfam.mono Subset.rfl hA'A
    have hmeet_cnt : {x ∈ A' | ∃ i : Fin (m + 1), x i ∈ S}.Countable := by
      have heq : {x ∈ A' | ∃ i : Fin (m + 1), x i ∈ S} =
          ⋃ i : Fin (m + 1), {x ∈ A' | x i ∈ S} := by ext x; simp
      rw [heq]
      refine Set.countable_iUnion fun i ↦ Set.MapsTo.countable_of_injOn (fun _ hx ↦ hx.2) ?_ hS_cnt
      intro x hx y hy hxy
      by_contra hne
      exact hfamA'.ne_of_ne hx.1 hy.1 hne i i hxy
    have hdiff_unc : ¬ (A' \ {x ∈ A' | ∃ i : Fin (m + 1), x i ∈ S}).Countable := fun hcnt ↦
      hA'_unc ((hcnt.union hmeet_cnt).mono (Set.subset_sdiff_union A' _))
    obtain ⟨x, hxA', hxnot⟩ := nonempty_of_not_countable hdiff_unc
    have hfamA'_mem := (isDisjointInjTupleFamily_iff.mp hfamA').1 x hxA'
    let Sx : Fin (m + 1) → Set (Cardinal.aleph 1).ord.ToType := fun i ↦ {δ | r δ = x i}
    have hSx_ne : ∀ i : Fin (m + 1), (Sx i).Nonempty := fun i ↦ by
      have hxiE : x i ∈ E := hfamA'_mem.1 i; rwa [← hr_range] at hxiE
    let γ : Fin (m + 1) → (Cardinal.aleph 1).ord.ToType := fun i ↦
      WellFounded.min wellFounded_lt (Sx i) (hSx_ne i)
    have hγ : ∀ i : Fin (m + 1), r (γ i) = x i := fun i ↦
      WellFounded.min_mem wellFounded_lt (Sx i) (hSx_ne i)
    have hα_le_γ : ∀ i : Fin (m + 1), α ≤ γ i := fun i ↦ by
      by_contra hlt; push Not at hlt; exact hxnot ⟨hxA', i, γ i, hlt, hγ i⟩
    obtain ⟨j₀, hj₀⟩ := Finite.exists_max γ
    let β : (Cardinal.aleph 1).ord.ToType := γ j₀
    obtain ⟨hw_mem, hfw_eq⟩ := hf j₀ x hxA'
    have hw_in : ∀ i : Fin m, (Fin.removeNth j₀ x) i ∈ r '' Set.Iio β := by
      intro i
      refine ⟨γ (j₀.succAbove i), lt_of_le_of_ne (hj₀ (j₀.succAbove i)) fun heq ↦ ?_,
        hγ (j₀.succAbove i)⟩
      have hx_eq : x (j₀.succAbove i) = x j₀ := by
        rw [← hγ (j₀.succAbove i), ← hγ j₀, heq]
      exact Fin.succAbove_ne j₀ i (hfamA'_mem.2 hx_eq)
    have hfw_in : f j₀ ⟨Fin.removeNth j₀ x, hw_mem⟩ ∈ r '' Set.Iio β :=
      hαj j₀ β (le_trans (hjmax j₀) (hα_le_γ j₀)) ⟨Fin.removeNth j₀ x, hw_mem⟩ hw_in
        (hfw_eq ▸ hfamA'_mem.1 j₀)
    rw [hfw_eq] at hfw_in
    rcases hfw_in with ⟨δ, hδ_lt, hδ_eq⟩
    exact WellFounded.not_lt_min wellFounded_lt (Sx j₀) hδ_eq hδ_lt

/-- **Continuum-indexed `\label{lem:entangled}` under CH (arbitrary enumeration)**: under
`Cardinal.ContinuumHypothesis`, if $r : \mathfrak{c}.\mathrm{ord}.\mathrm{ToType} \to \mathbb{R}$
has range $E$ and satisfies `HasTodorcevicClosureProp Cardinal.continuum E r`, then $E$ is
entangled. -/
theorem isEntangled_of_hasTodorcevicClosureProp_continuum_of_ch_of_range
    (hCH : Cardinal.ContinuumHypothesis) {E : Set ℝ}
    {r : (Cardinal.continuum.{0}).ord.ToType → ℝ} (hr_range : Set.range r = E)
    (hprop : HasTodorcevicClosureProp Cardinal.continuum E r) :
    IsEntangled E := by
  have heq : Cardinal.aleph 1 = Cardinal.continuum.{0} :=
    (Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.{0}.mp hCH).symm
  have haux : ∀ {κ₁ κ₂ : Cardinal.{0}}, κ₁ = κ₂ →
      ∀ (r' : κ₂.ord.ToType → ℝ), Set.range r' = E →
        HasTodorcevicClosureProp κ₂ E r' →
        ∃ r₁ : κ₁.ord.ToType → ℝ, Set.range r₁ = E ∧
          HasTodorcevicClosureProp κ₁ E r₁ := by
    rintro κ _ rfl r' hr' heprop
    exact ⟨r', hr', heprop⟩
  obtain ⟨r₁, hr₁_range, hr₁_prop⟩ := haux heq r hr_range hprop
  exact isEntangled_of_hasTodorcevicClosureProp_aleph_one hr₁_range hr₁_prop

/-- **Continuum-indexed `\label{lem:entangled}` under CH**: under `Cardinal.ContinuumHypothesis`,
if $r : \mathfrak{c}.\mathrm{ord}.\mathrm{ToType} \simeq E$ satisfies
`HasTodorcevicClosureProp Cardinal.continuum E`, then $E$ is entangled. -/
theorem isEntangled_of_hasTodorcevicClosureProp_continuum_of_ch
    (hCH : Cardinal.ContinuumHypothesis) {E : Set ℝ}
    (r : (Cardinal.continuum.{0}).ord.ToType ≃ E)
    (hprop : HasTodorcevicClosureProp Cardinal.continuum E (fun γ ↦ (r γ : ℝ))) :
    IsEntangled E := by
  have hr_range : Set.range (fun γ ↦ (r γ : ℝ)) = E := by
    ext x
    constructor
    · rintro ⟨γ, rfl⟩
      exact (r γ).2
    · intro hx
      exact ⟨r.symm ⟨x, hx⟩, by simp⟩
  exact isEntangled_of_hasTodorcevicClosureProp_continuum_of_ch_of_range hCH hr_range hprop

/-! ### Counterexample to Continuum-Indexed `\label{lem:entangled}` under `¬ CH` -/

private abbrev ContIdx : Type := (Cardinal.continuum.{0}).ord.ToType

private abbrev GδMapCode : Type :=
  Σ (n : ℕ) (U : {U : Set (Fin n → ℝ) // IsGδ U}), C(U.1, ℝ)

private lemma mk_contIdx : Cardinal.mk ContIdx = Cardinal.continuum.{0} := by
  rw [Cardinal.mk_toType, Cardinal.card_ord]

private lemma exists_contIdx_surjective_gdeltaMapCode :
    ∃ enum : ContIdx → GδMapCode, Function.Surjective enum := by
  have hne : Nonempty GδMapCode := ⟨⟨0, ⟨Set.univ, IsGδ.univ⟩, ContinuousMap.const _ 0⟩⟩
  have hle : Cardinal.mk GδMapCode ≤ Cardinal.mk ContIdx := by
    rw [mk_contIdx]
    exact card_sigma_nat_gdelta_continuousMap_pi_le_continuum
  obtain ⟨f⟩ := hle
  exact ⟨Function.invFun f, fun t ↦ ⟨f t, Function.leftInverse_invFun f.injective t⟩⟩

/-- Every closed initial segment of `ContIdx` has cardinality strictly below the continuum. -/
private lemma mk_Iic_contIdx_lt (γ : ContIdx) :
    Cardinal.mk (Set.Iic γ) < Cardinal.continuum.{0} := by
  have hsub : Set.Iic γ = insert γ (Set.Iio γ) := by
    ext β; simp [le_iff_eq_or_lt, eq_comm]
  rw [hsub]
  have hle : Cardinal.mk (insert γ (Set.Iio γ) : Set ContIdx) ≤
      Cardinal.mk (Set.Iio γ) + 1 := by
    rw [Set.insert_eq, add_comm]
    exact (Cardinal.mk_union_le ({γ} : Set ContIdx) (Set.Iio γ)).trans (by simp)
  refine lt_of_le_of_lt hle (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
    (mk_Iio_ord_toType_lt γ)
    (lt_trans (Cardinal.natCast_lt_aleph0 (n := 1)) Cardinal.aleph0_lt_continuum))

/-- Cardinality bound for the forbidden set at stage `γ` of the `¬ CH` transfinite recursion. -/
private lemma exists_not_mem_forb_stage (funcEnum : ContIdx → GδMapCode) (γ : ContIdx)
    (prev : ∀ β < γ, ℝ) :
    let X : Set ℝ := Set.range (fun β : Set.Iio γ ↦ prev β.1 β.2)
    let Img : Set.Iic γ → Set ℝ := fun δ ↦
      {y : ℝ | ∃ w : (funcEnum δ.1).2.1.1,
        (∀ i : Fin (funcEnum δ.1).1, w.1 i ∈ X) ∧ (funcEnum δ.1).2.2 w = y}
    ∃ y : ℝ, y ∉ X ∪ ⋃ δ : Set.Iic γ, Img δ := by
  intro X Img
  let κ : Cardinal.{0} := max (Cardinal.mk (Set.Iic γ)) Cardinal.aleph0
  have hκ_inf : Cardinal.aleph0 ≤ κ := le_max_right _ _
  have hκ_lt : κ < Cardinal.continuum.{0} :=
    max_lt (mk_Iic_contIdx_lt γ) Cardinal.aleph0_lt_continuum
  have hX_le : Cardinal.mk X ≤ κ :=
    le_trans (le_trans Cardinal.mk_range_le
      (Cardinal.mk_le_mk_of_subset Set.Iio_subset_Iic_self)) (le_max_left _ _)
  have hpow_le : ∀ n : ℕ, κ ^ (n : Cardinal.{0}) ≤ κ := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, Cardinal.power_zero]
      exact le_trans Cardinal.one_le_aleph0 hκ_inf
    | succ k ihk =>
      rw [Nat.cast_succ, Cardinal.power_add, Cardinal.power_one]
      exact le_trans (mul_le_mul' ihk le_rfl) (Cardinal.mul_eq_self hκ_inf).le
  have hImg_le : ∀ δ : Set.Iic γ, Cardinal.mk (Img δ) ≤ κ := by
    intro δ
    let n : ℕ := (funcEnum δ.1).1
    let U : {U : Set (Fin n → ℝ) // IsGδ U} := (funcEnum δ.1).2.1
    let f : C(U.1, ℝ) := (funcEnum δ.1).2.2
    let Dom : Type := {w : U.1 // ∀ i : Fin n, w.1 i ∈ X}
    let evalDom : Dom → ℝ := fun w ↦ f w.1
    have hImg_sub : Img δ ⊆ Set.range evalDom := fun _ ⟨w, hwX, hfw⟩ ↦ ⟨⟨w, hwX⟩, hfw⟩
    let toTuple : Dom → (Fin n → X) := fun w i ↦ ⟨w.1.1 i, w.2 i⟩
    have htoTuple_inj : Function.Injective toTuple := fun _ _ h ↦
      Subtype.ext (Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i)))
    calc
      Cardinal.mk (Img δ) ≤ Cardinal.mk (Set.range evalDom) := Cardinal.mk_le_mk_of_subset hImg_sub
      _ ≤ Cardinal.mk Dom := Cardinal.mk_range_le
      _ ≤ Cardinal.mk (Fin n → X) := Cardinal.mk_le_of_injective htoTuple_inj
      _ = Cardinal.mk X ^ (n : Cardinal.{0}) := by simp
      _ ≤ κ ^ (n : Cardinal.{0}) := Cardinal.power_le_power_right hX_le
      _ ≤ κ := hpow_le n
  let UImg : Set ℝ := ⋃ δ : Set.Iic γ, Img δ
  have hUnion_le : Cardinal.mk UImg ≤ κ := by
    calc
      Cardinal.mk UImg ≤ Cardinal.sum (fun δ : Set.Iic γ ↦ Cardinal.mk (Img δ)) :=
        Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : Set.Iic γ ↦ κ) := Cardinal.sum_le_sum _ _ hImg_le
      _ = Cardinal.mk (Set.Iic γ) * κ := Cardinal.sum_const' _ _
      _ ≤ κ * κ := mul_le_mul' (le_max_left _ _) le_rfl
      _ = κ := Cardinal.mul_eq_self hκ_inf
  let Forb : Set ℝ := X ∪ UImg
  have hForb_lt : Cardinal.mk Forb < Cardinal.mk ℝ := by
    rw [Cardinal.mk_real]
    calc
      Cardinal.mk Forb ≤ Cardinal.mk X + Cardinal.mk UImg := Cardinal.mk_union_le X UImg
      _ ≤ κ + κ := add_le_add hX_le hUnion_le
      _ = κ := Cardinal.add_eq_self hκ_inf
      _ < Cardinal.continuum.{0} := hκ_lt
  by_contra hall
  push Not at hall
  have huniv : (Set.univ : Set ℝ) ⊆ Forb := fun y _ ↦ hall y
  have hle : Cardinal.mk ℝ ≤ Cardinal.mk Forb := by
    simpa [Cardinal.mk_univ] using Cardinal.mk_le_mk_of_subset huniv
  exact not_le_of_gt hForb_lt hle

/-- **Counterexample to continuum-indexed `\label{lem:entangled}` under `¬ CH`**: when
`¬ Cardinal.ContinuumHypothesis` holds ($\aleph_1 < \mathfrak{c}$), there exists a subset
$E \subseteq \mathbb{R}$ and a bijection $r : \mathfrak{c}.\mathrm{ord}.\mathrm{ToType} \simeq E$
satisfying `HasTodorcevicClosureProp Cardinal.continuum E` such that $E$ is not $2$-entangled
(hence not entangled). -/
theorem exists_not_isEntangled_hasTodorcevicClosureProp_continuum_of_not_ch
    (hnotCH : ¬ Cardinal.ContinuumHypothesis) :
    ∃ (E : Set ℝ) (r : (Cardinal.continuum.{0}).ord.ToType ≃ E),
      HasTodorcevicClosureProp Cardinal.continuum E (fun γ ↦ (r γ : ℝ)) ∧
        ¬ IsNEntangled 2 E ∧ ¬ IsEntangled E := by
  have h_lt : Cardinal.aleph 1 < Cardinal.continuum.{0} :=
    lt_of_le_of_ne Cardinal.aleph_one_le_continuum fun heq ↦
      hnotCH (Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.{0}.mpr heq.symm)
  have hord_lt : (Cardinal.aleph 1).ord < (Cardinal.continuum.{0}).ord :=
    Cardinal.lt_ord.mpr (by rw [Cardinal.card_ord]; exact h_lt)
  let γ₀ : ContIdx := Ordinal.ToType.mk ⟨(Cardinal.aleph 1).ord, hord_lt⟩
  -- Build an initial set `S = D ∪ (D + 1)` of size `ℵ₁` witnessing `¬ IsNEntangled 2`
  have hD_le : Cardinal.aleph 1 ≤ Cardinal.mk (Set.Ioo (-1 : ℝ) 0) :=
    (Cardinal.mk_Ioo_real (a := -1) (b := 0) (by norm_num)) ▸ Cardinal.aleph_one_le_continuum
  obtain ⟨D, hDsub, hDmk⟩ := Cardinal.le_mk_iff_exists_subset.mp hD_le
  let S : Set ℝ := D ∪ (· + 1) '' D
  have hSmk : Cardinal.mk S = Cardinal.aleph 1 := by
    apply le_antisymm
    · calc
        Cardinal.mk S ≤ Cardinal.mk D + Cardinal.mk ((· + 1) '' D) := Cardinal.mk_union_le _ _
        _ ≤ Cardinal.mk D + Cardinal.mk D := add_le_add le_rfl Cardinal.mk_image_le
        _ = Cardinal.aleph 1 + Cardinal.aleph 1 := by rw [hDmk]
        _ = Cardinal.aleph 1 := Cardinal.add_eq_self Cardinal.aleph0_lt_aleph_one.le
    · rw [← hDmk]
      exact Cardinal.mk_le_mk_of_subset Set.subset_union_left
  -- Identify `{γ : ContIdx // γ < γ₀}` with `(Cardinal.aleph 1).ord.ToType`, hence with `S`
  let toω₁ : {γ : ContIdx // γ < γ₀} ≃ (Cardinal.aleph 1).ord.ToType :=
    { toFun := fun γ ↦ Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd γ.1).1, by
        have hlt : Ordinal.ToType.toOrd γ.1 < Ordinal.ToType.toOrd γ₀ :=
          Ordinal.ToType.mk.symm.lt_iff_lt.mpr γ.2
        simpa [γ₀] using Subtype.mk_lt_mk.mp hlt⟩
      invFun := fun α ↦ ⟨Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd α).1,
        lt_trans (Ordinal.ToType.toOrd α).2 hord_lt⟩, by
        change Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd α).1, _⟩ <
          Ordinal.ToType.mk ⟨(Cardinal.aleph 1).ord, hord_lt⟩
        exact Ordinal.ToType.mk.lt_iff_lt.mpr (Ordinal.ToType.toOrd α).2⟩
      left_inv := fun γ ↦ by
        apply Subtype.ext
        simp
      right_inv := fun α ↦ by
        simp }
  have hmk_init : Cardinal.mk {γ : ContIdx // γ < γ₀} = Cardinal.mk S := by
    rw [Cardinal.mk_congr toω₁, Cardinal.mk_toType, Cardinal.card_ord, hSmk]
  obtain ⟨initMap⟩ := Cardinal.eq.mp hmk_init
  obtain ⟨funcEnum, hfuncSurj⟩ := exists_contIdx_surjective_gdeltaMapCode
  -- Define `rFun : ContIdx → ℝ` by transfinite recursion along `<` on `ContIdx`
  let step : ∀ γ : ContIdx, (∀ β < γ, ℝ) → ℝ := fun γ prev ↦
    if h : γ < γ₀ then (initMap ⟨γ, h⟩ : ℝ)
    else Classical.choose (exists_not_mem_forb_stage funcEnum γ prev)
  let rFun : ContIdx → ℝ := WellFounded.fix wellFounded_lt step
  have hrFun_lt : ∀ {γ : ContIdx} (h : γ < γ₀), rFun γ = (initMap ⟨γ, h⟩ : ℝ) := by
    intro γ h
    rw [show rFun γ = step γ (fun β _ ↦ rFun β) from WellFounded.fix_eq wellFounded_lt step γ]
    simp [step, h]
  have hrFun_ge : ∀ {γ : ContIdx}, γ₀ ≤ γ →
      rFun γ ∉ Set.range (fun β : Set.Iio γ ↦ rFun β.1) ∪
        ⋃ δ : Set.Iic γ, {y : ℝ | ∃ w : (funcEnum δ.1).2.1.1,
          (∀ i : Fin (funcEnum δ.1).1, w.1 i ∈ Set.range (fun β : Set.Iio γ ↦ rFun β.1)) ∧
          (funcEnum δ.1).2.2 w = y} := by
    intro γ hge
    have hnotlt : ¬ γ < γ₀ := not_lt.mpr hge
    rw [show rFun γ = step γ (fun β _ ↦ rFun β) from WellFounded.fix_eq wellFounded_lt step γ]
    simp only [step, hnotlt, ↓reduceDIte]
    exact Classical.choose_spec (exists_not_mem_forb_stage funcEnum γ (fun β _ ↦ rFun β))
  have hrFun_inj : Function.Injective rFun := by
    intro β γ heq
    rcases lt_trichotomy β γ with hlt | rfl | hgt
    · exfalso
      by_cases hγ : γ < γ₀
      · have hβ : β < γ₀ := lt_trans hlt hγ
        rw [hrFun_lt hβ, hrFun_lt hγ] at heq
        have hsub : (⟨β, hβ⟩ : {x : ContIdx // x < γ₀}) = ⟨γ, hγ⟩ :=
          initMap.injective (Subtype.ext heq)
        exact hlt.ne (congrArg Subtype.val hsub)
      · exact hrFun_ge (not_lt.mp hγ) (Or.inl ⟨⟨β, hlt⟩, heq⟩)
    · rfl
    · exfalso
      by_cases hβ : β < γ₀
      · have hγ : γ < γ₀ := lt_trans hgt hβ
        rw [hrFun_lt hβ, hrFun_lt hγ] at heq
        have hsub : (⟨β, hβ⟩ : {x : ContIdx // x < γ₀}) = ⟨γ, hγ⟩ :=
          initMap.injective (Subtype.ext heq)
        exact hgt.ne' (congrArg Subtype.val hsub)
      · exact hrFun_ge (not_lt.mp hβ) (Or.inl ⟨⟨γ, hgt⟩, heq.symm⟩)
  let E : Set ℝ := Set.range rFun
  let r : ContIdx ≃ E := Equiv.ofBijective (fun γ ↦ ⟨rFun γ, ⟨γ, rfl⟩⟩)
    ⟨fun _ _ h ↦ hrFun_inj (congrArg Subtype.val h), fun ⟨_, γ, hγ⟩ ↦ ⟨γ, Subtype.ext hγ⟩⟩
  have hclosure : HasTodorcevicClosureProp Cardinal.continuum E (fun γ ↦ (r γ : ℝ)) := by
    rw [hasTodorcevicClosureProp_iff]
    intro n U hU f
    obtain ⟨δ, hδ⟩ := hfuncSurj ⟨n, ⟨U, hU⟩, f⟩
    refine ⟨max γ₀ δ, fun β hβ w hw hfwE ↦ ?_⟩
    rcases hfwE with ⟨η, hη⟩
    rw [← hη]
    change rFun η ∈ rFun '' Set.Iio β
    by_contra hnot
    have hβη : β ≤ η := by
      by_contra hlt
      push Not at hlt
      exact hnot ⟨η, hlt, rfl⟩
    have hγ₀η : γ₀ ≤ η := le_trans (le_trans (le_max_left γ₀ δ) hβ) hβη
    have hδη : δ ≤ η := le_trans (le_trans (le_max_right γ₀ δ) hβ) hβη
    apply hrFun_ge hγ₀η
    refine Or.inr (Set.mem_iUnion.mpr ⟨⟨δ, hδη⟩, ?_⟩)
    have hcast : ∃ w' : (funcEnum δ).2.1.1,
        (∀ i : Fin (funcEnum δ).1, w'.1 i ∈ Set.range (fun β' : Set.Iio η ↦ rFun β'.1)) ∧
        (funcEnum δ).2.2 w' = rFun η := by
      have hmemX : ∀ i : Fin n, w.1 i ∈ Set.range (fun β' : Set.Iio η ↦ rFun β'.1) := by
        intro i
        rcases hw i with ⟨β', hβ'lt, hβ'eq⟩
        exact ⟨⟨β', lt_of_lt_of_le hβ'lt hβη⟩, hβ'eq⟩
      generalize hcode : funcEnum δ = c at hδ ⊢
      rw [hδ]
      exact ⟨w, hmemX, hη.symm⟩
    exact hcast
  have hSE : S ⊆ E := by
    intro y hy
    let idx := initMap.symm ⟨y, hy⟩
    refine ⟨idx.1, ?_⟩
    rw [hrFun_lt idx.2]
    exact congrArg Subtype.val (initMap.apply_symm_apply ⟨y, hy⟩)
  have hnot2 : ¬ IsNEntangled 2 E := by
    intro hent
    let φ : ℝ → (Fin 2 → ℝ) := fun t ↦ ![t, t + 1]
    have hφ_inj : Function.Injective φ := fun t₁ t₂ h ↦ congrFun h 0
    let A : Set (Fin 2 → ℝ) := φ '' D
    have hAmk : Cardinal.mk A = Cardinal.aleph 1 := (Cardinal.mk_image_eq hφ_inj).trans hDmk
    have hfam : IsDisjointIncTupleFamily 2 E A := by
      rw [isDisjointIncTupleFamily_iff]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨t, htD, rfl⟩
        refine ⟨Fin.forall_fin_two.mpr ⟨hSE (Or.inl htD), hSE (Or.inr ⟨t, htD, rfl⟩)⟩,
          fun i j hij ↦ ?_⟩
        fin_cases i <;> fin_cases j <;> dsimp [φ] at hij ⊢ <;>
          first | exact absurd rfl hij.ne | exact absurd hij (by omega) | linarith
      · rintro _ ⟨t₁, ht₁D, rfl⟩ _ ⟨t₂, ht₂D, rfl⟩ hne
        have htne : t₁ ≠ t₂ := fun h ↦ hne (congrArg φ h)
        have ht₁ := hDsub ht₁D
        have ht₂ := hDsub ht₂D
        rw [Set.disjoint_left]
        rintro _ ⟨i, rfl⟩ ⟨j, hij⟩
        fin_cases i <;> fin_cases j <;> dsimp [φ] at hij <;>
          first | exact htne hij.symm | exact htne (by linarith) | linarith [ht₁.1, ht₁.2, ht₂.1,
            ht₂.2]
    rcases (isNEntangled_iff.mp hent) A hfam hAmk ![false, true] with
      ⟨_, ⟨t₁, _, rfl⟩, _, ⟨t₂, _, rfl⟩, _, htype⟩
    have h0 : t₁ < t₂ := by simpa [φ] using (hasTupleOrderType_iff.mp htype 0).mpr rfl
    have h1 : ¬ (t₁ + 1 < t₂ + 1) := by simpa [φ] using (hasTupleOrderType_iff.mp htype 1).mp
    linarith
  exact ⟨E, r, hclosure, hnot2, fun h ↦ hnot2 (isEntangled_iff.mp h 2)⟩

end Papers.arxiv_2511_12327
