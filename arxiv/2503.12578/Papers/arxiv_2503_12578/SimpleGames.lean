module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismar Volic, Leah Valentiner, "The topology
   of simple games", arXiv:2503.12578 (v1), https://arxiv.org/abs/2503.12578. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.UpperLower.CompleteLattice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simple Games

Section 2 of *The topology of simple games* (`arXiv:2503.12578v1`) under standard Lean axioms:
simple games, downward monotonicity, `losingIdeal`, minimal winning / maximal losing / blocking
coalitions, proper / strong / constant-sum games, player roles, disjoint and overlapping sums and
products, duals, homomorphisms, block quotients, weighted/symmetric games, and Section 2 examples.

- Labels: `D:SimpleGame`, `E:DownMonotonicity`, `D:Coalitions`, `D:Blocking`, `D:KindsOfGames`,
  `D:KindsOfPlayers`, `D:SumProduct`, `D:DualGame`, `P:SelfDualGame`, `Ex:SelfdualGame`,
  `P:DualitySumProduct`, `D:Homomorphism`, Section 2.5–2.6.
- Notes (`arXiv:2503.12578v1`): `{p_i} \in S` and `S \in N \cup N'` denote `p_i \in S` and
  `S \subseteq N \cup N'`; vetoer singletons `{p_i}` block when `¬ IsPasser p_i`; `IsBlocking`
  requires `IsLosing S ∧ dual.Wins S`; and `Ex:SelfdualGame` (`V(7; 4, 4, 1, 1, 1, 1)`) is proper
  (`selfDualSixEx`) but not strong/self-dual (`{0, 2, 3}` and `{1, 4, 5}` lose with weight `6`),
  whereas `repairedSelfDualSixEx` (`V(7; 4, 4, 2, 1, 1, 1)`) is constant sum and self-dual.
-/

@[expose] public section

namespace Papers.arxiv_2503_12578

/-- A simple (voting) game on a player type `ι`, given by an upward-monotone predicate `Wins`. -/
@[ext]
structure SimpleGame (ι : Type*) where
  /-- Predicate deciding whether a coalition wins in the simple game. -/
  Wins : Finset ι → Prop
  /-- Upward monotonicity: every superset of a winning coalition is winning. -/
  wins_mono' : ∀ ⦃S T : Finset ι⦄, Wins S → S ⊆ T → Wins T

namespace SimpleGame

section Core

variable {ι : Type*}

/-- Upward monotonicity of winning coalitions. -/
theorem wins_mono (G : SimpleGame ι) ⦃S T : Finset ι⦄ (hS : G.Wins S) (hST : S ⊆ T) :
    G.Wins T := G.wins_mono' hS hST

/-- A coalition is losing when it is not winning. -/
def IsLosing (G : SimpleGame ι) (S : Finset ι) : Prop := ¬ G.Wins S
lemma isLosing_def (G : SimpleGame ι) : G.IsLosing = fun S ↦ ¬ G.Wins S := rfl
@[simp, grind =] lemma isLosing_iff (G : SimpleGame ι) (S : Finset ι) :
    G.IsLosing S ↔ ¬ G.Wins S := Iff.rfl

/-- Negating `IsLosing` recovers `Wins`. -/
theorem not_isLosing_iff (G : SimpleGame ι) (S : Finset ι) : ¬ G.IsLosing S ↔ G.Wins S := not_not

/-- Downward monotonicity of losing coalitions: every subset of a losing coalition is losing. -/
theorem isLosing_mono (G : SimpleGame ι) ⦃S T : Finset ι⦄ (hS : G.IsLosing S) (hTS : T ⊆ S) :
    G.IsLosing T := fun hT ↦ hS (G.wins_mono hT hTS)

/-- The empty coalition wins iff every coalition wins. -/
theorem wins_empty_iff (G : SimpleGame ι) : G.Wins ∅ ↔ ∀ S : Finset ι, G.Wins S :=
  ⟨fun h S ↦ G.wins_mono h (Finset.empty_subset S), fun h ↦ h ∅⟩

/-- Over a finite player type, the grand coalition loses iff every coalition loses. -/
theorem isLosing_univ_iff [Fintype ι] (G : SimpleGame ι) :
    G.IsLosing Finset.univ ↔ ∀ S : Finset ι, G.IsLosing S :=
  ⟨fun h S ↦ G.isLosing_mono h (Finset.subset_univ S), fun h ↦ h Finset.univ⟩

/-- The downward-closed set ideal of subsets all of whose finite subsets lose in `G`. -/
def losingIdeal (G : SimpleGame ι) : LowerSet (Set ι) :=
  ⟨{S : Set ι | ∀ ⦃σ : Finset ι⦄, (σ : Set ι) ⊆ S → G.IsLosing σ},
    fun _ _ hTS hS _ hσT ↦ hS (hσT.trans hTS)⟩
lemma losingIdeal_def (G : SimpleGame ι) :
    (G.losingIdeal : Set (Set ι)) =
      {S : Set ι | ∀ ⦃σ : Finset ι⦄, (σ : Set ι) ⊆ S → G.IsLosing σ} := rfl
@[simp, grind =] lemma mem_losingIdeal_iff {G : SimpleGame ι} {S : Set ι} :
    S ∈ G.losingIdeal ↔ ∀ ⦃σ : Finset ι⦄, (σ : Set ι) ⊆ S → G.IsLosing σ := Iff.rfl

/-- A coerced finite coalition lies in `G.losingIdeal` iff it is losing in `G`. -/
theorem coe_mem_losingIdeal_iff {G : SimpleGame ι} {σ : Finset ι} :
    (σ : Set ι) ∈ G.losingIdeal ↔ G.IsLosing σ :=
  ⟨fun h ↦ h Set.Subset.rfl, fun h _ hτσ ↦ G.isLosing_mono h (Finset.coe_subset.mp hτσ)⟩

/-- The empty set lies in `G.losingIdeal` iff `∅` is losing in `G`. -/
theorem empty_mem_losingIdeal_iff {G : SimpleGame ι} :
    (∅ : Set ι) ∈ G.losingIdeal ↔ G.IsLosing ∅ := by
  simpa only [Finset.coe_empty] using (coe_mem_losingIdeal_iff (G := G) (σ := ∅))

/-- A winning coalition is minimal if all of its proper subsets are losing. -/
def IsMinimalWinning (G : SimpleGame ι) (S : Finset ι) : Prop :=
  G.Wins S ∧ ∀ ⦃T : Finset ι⦄, T ⊂ S → G.IsLosing T
lemma isMinimalWinning_def (G : SimpleGame ι) :
    G.IsMinimalWinning = fun S ↦ G.Wins S ∧ ∀ ⦃T : Finset ι⦄, T ⊂ S → G.IsLosing T := rfl
@[simp, grind =] lemma isMinimalWinning_iff (G : SimpleGame ι) (S : Finset ι) :
    G.IsMinimalWinning S ↔ G.Wins S ∧ ∀ ⦃T : Finset ι⦄, T ⊂ S → G.IsLosing T := Iff.rfl

/-- A losing coalition is maximal if all of its proper supersets are winning. -/
def IsMaximalLosing (G : SimpleGame ι) (S : Finset ι) : Prop :=
  G.IsLosing S ∧ ∀ ⦃T : Finset ι⦄, S ⊂ T → G.Wins T
lemma isMaximalLosing_def (G : SimpleGame ι) :
    G.IsMaximalLosing = fun S ↦ G.IsLosing S ∧ ∀ ⦃T : Finset ι⦄, S ⊂ T → G.Wins T := rfl
@[simp, grind =] lemma isMaximalLosing_iff (G : SimpleGame ι) (S : Finset ι) :
    G.IsMaximalLosing S ↔ G.IsLosing S ∧ ∀ ⦃T : Finset ι⦄, S ⊂ T → G.Wins T := Iff.rfl

/-- Every winning coalition contains a minimal winning coalition. -/
theorem exists_isMinimalWinning_subset (G : SimpleGame ι) {S : Finset ι} (hS : G.Wins S) :
    ∃ T ⊆ S, G.IsMinimalWinning T := by
  have aux : ∀ n (U : Finset ι), U.card = n → G.Wins U → ∃ T ⊆ U, G.IsMinimalWinning T := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro U hcard hU
    by_cases hmin : ∀ ⦃T : Finset ι⦄, T ⊂ U → G.IsLosing T
    · exact ⟨U, Finset.Subset.rfl, hU, hmin⟩
    · obtain ⟨T, hTU, hTW⟩ : ∃ T ⊂ U, G.Wins T := by
        by_contra hnone; exact hmin fun T hTU hTW ↦ hnone ⟨T, hTU, hTW⟩
      obtain ⟨M, hMT, hM⟩ := ih T.card (hcard ▸ Finset.card_lt_card hTU) T rfl hTW
      exact ⟨M, hMT.trans hTU.subset, hM⟩
  exact aux S.card S rfl hS

/-- A coalition wins iff it contains a minimal winning coalition. -/
theorem wins_iff_exists_isMinimalWinning (G : SimpleGame ι) (S : Finset ι) :
    G.Wins S ↔ ∃ T ⊆ S, G.IsMinimalWinning T :=
  ⟨G.exists_isMinimalWinning_subset, fun ⟨_, hTS, hT, _⟩ ↦ G.wins_mono hT hTS⟩

/-- Over a finite player type, every losing coalition is contained in a maximal losing one. -/
theorem exists_subset_isMaximalLosing [Finite ι] (G : SimpleGame ι) {S : Finset ι}
    (hS : G.IsLosing S) : ∃ T : Finset ι, S ⊆ T ∧ G.IsMaximalLosing T := by
  have hfin : Fintype ι := Fintype.ofFinite ι
  have aux : ∀ n (U : Finset ι), Fintype.card ι - U.card = n → G.IsLosing U →
      ∃ T : Finset ι, U ⊆ T ∧ G.IsMaximalLosing T := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro U hcard hU
    by_cases hmax : ∀ ⦃T : Finset ι⦄, U ⊂ T → G.Wins T
    · exact ⟨U, Finset.Subset.rfl, hU, hmax⟩
    · obtain ⟨T, hUT, hTL⟩ : ∃ T : Finset ι, U ⊂ T ∧ G.IsLosing T := by
        by_contra hnone; exact hmax fun T hUT ↦ not_not.mp fun hTL ↦ hnone ⟨T, hUT, hTL⟩
      have hlt := Finset.card_lt_card hUT; have hle := Finset.card_le_univ T
      obtain ⟨M, hTM, hM⟩ := ih (Fintype.card ι - T.card) (by omega) T rfl hTL
      exact ⟨M, hUT.subset.trans hTM, hM⟩
  exact aux (Fintype.card ι - S.card) S rfl hS

/-- Over a finite player type, a coalition loses iff it is contained in a maximal losing one. -/
theorem isLosing_iff_exists_subset_isMaximalLosing [Finite ι] (G : SimpleGame ι) (S : Finset ι) :
    G.IsLosing S ↔ ∃ T : Finset ι, S ⊆ T ∧ G.IsMaximalLosing T :=
  ⟨G.exists_subset_isMaximalLosing, fun ⟨_, hST, hT, _⟩ ↦ G.isLosing_mono hT hST⟩

/-- A losing coalition `S` is blocking if its complement `Sᶜ` is also losing. -/
def IsBlocking [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) (S : Finset ι) : Prop :=
  G.IsLosing S ∧ G.IsLosing Sᶜ
lemma isBlocking_def [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) :
    G.IsBlocking = fun S ↦ G.IsLosing S ∧ G.IsLosing Sᶜ := rfl
@[simp, grind =] lemma isBlocking_iff [Fintype ι] [DecidableEq ι] (G : SimpleGame ι)
    (S : Finset ι) : G.IsBlocking S ↔ G.IsLosing S ∧ G.IsLosing Sᶜ := Iff.rfl

/-- Taking complements preserves the blocking property. -/
theorem isBlocking_compl_iff [Fintype ι] [DecidableEq ι] (G : SimpleGame ι)
    (S : Finset ι) : G.IsBlocking Sᶜ ↔ G.IsBlocking S := by simp [and_comm]

end Core

section KindsOfGamesAndPlayers

variable {ι : Type*}

/-- A game is proper if the complement of every winning coalition is losing. -/
def IsProper [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) : Prop :=
  ∀ ⦃S : Finset ι⦄, G.Wins S → G.IsLosing Sᶜ
lemma isProper_def [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) :
    G.IsProper = ∀ ⦃S : Finset ι⦄, G.Wins S → G.IsLosing Sᶜ := rfl
@[simp, grind =] lemma isProper_iff [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) :
    G.IsProper ↔ ∀ ⦃S : Finset ι⦄, G.Wins S → G.IsLosing Sᶜ := Iff.rfl

/-- A game is strong if the complement of every losing coalition is winning. -/
def IsStrong [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) : Prop :=
  ∀ ⦃S : Finset ι⦄, G.IsLosing S → G.Wins Sᶜ
lemma isStrong_def [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) :
    G.IsStrong = ∀ ⦃S : Finset ι⦄, G.IsLosing S → G.Wins Sᶜ := rfl
@[simp, grind =] lemma isStrong_iff [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) :
    G.IsStrong ↔ ∀ ⦃S : Finset ι⦄, G.IsLosing S → G.Wins Sᶜ := Iff.rfl

/-- A game is constant sum if it is both proper and strong. -/
def IsConstantSum [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) : Prop :=
  G.IsProper ∧ G.IsStrong
lemma isConstantSum_def [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) :
    G.IsConstantSum = (G.IsProper ∧ G.IsStrong) := rfl
@[simp, grind =] lemma isConstantSum_iff [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) :
    G.IsConstantSum ↔ G.IsProper ∧ G.IsStrong := Iff.rfl

/-- A game is proper iff no two disjoint coalitions both win. -/
theorem isProper_iff_disjoint [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) :
    G.IsProper ↔ ∀ ⦃S T : Finset ι⦄, Disjoint S T → G.Wins S → G.IsLosing T :=
  ⟨fun h _ _ hdisj hS ↦ G.isLosing_mono (h hS) fun _ hx ↦
     Finset.mem_compl.mpr (Finset.disjoint_right.mp hdisj hx),
   fun h _ hS ↦ h disjoint_compl_right hS⟩

/-- A game is proper iff no partition of the grand coalition consists of two winning sets. -/
theorem isProper_iff_disjoint_union [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) :
    G.IsProper ↔
      ∀ ⦃S T : Finset ι⦄, Disjoint S T → S ∪ T = Finset.univ → G.Wins S → G.IsLosing T :=
  ⟨fun h _ _ hdisj _ hS ↦ G.isProper_iff_disjoint.mp h hdisj hS,
   fun h _ hS ↦ h disjoint_compl_right (Finset.union_compl _) hS⟩

/-- A game is strong iff no partition of the grand coalition consists of two losing sets. -/
theorem isStrong_iff_disjoint_union [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) :
    G.IsStrong ↔
      ∀ ⦃S T : Finset ι⦄, Disjoint S T → S ∪ T = Finset.univ → G.IsLosing S → G.Wins T :=
  ⟨fun h _ _ _ hunion hS ↦ G.wins_mono (h hS) fun x hx ↦
     (Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ x)).resolve_left
       (Finset.mem_compl.mp hx),
   fun h _ hS ↦ h disjoint_compl_right (Finset.union_compl _) hS⟩

/-- A game is constant sum iff every bipartition pairs one winning and one losing coalition. -/
theorem isConstantSum_iff_wins_iff_isLosing_compl [Fintype ι] [DecidableEq ι]
    (G : SimpleGame ι) : G.IsConstantSum ↔ ∀ S : Finset ι, G.Wins S ↔ G.IsLosing Sᶜ :=
  ⟨fun ⟨hp, hs⟩ S ↦ ⟨fun h ↦ hp h, fun h ↦ by have hcc := hs h; rwa [compl_compl] at hcc⟩,
   fun h ↦ ⟨fun _ hS ↦ (h _).mp hS, fun S hS ↦ by
     by_contra hnot; exact hnot ((h Sᶜ).mpr (by simpa using hS))⟩⟩

/-- The unanimity game on a nontrivial finite player set is not strong. -/
theorem unanimity_not_isStrong [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    ¬ (⟨fun S : Finset ι ↦ S = Finset.univ, fun _ _ h hST ↦
        Finset.Subset.antisymm (Finset.subset_univ _) (h ▸ hST)⟩ : SimpleGame ι).IsStrong := by
  intro hs; obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  have h1 : ({a} : Finset ι) ≠ Finset.univ := fun heq ↦
    hab (Finset.mem_singleton.mp (heq ▸ Finset.mem_univ b)).symm
  have h2 : ({a} : Finset ι)ᶜ = Finset.univ := hs (by simp [h1])
  exact (Finset.mem_compl.mp (h2 ▸ Finset.mem_univ a)) (Finset.mem_singleton_self a)

/-- The game where only `∅` loses on a nontrivial finite player set is not proper. -/
theorem emptyOnlyLosing_not_isProper [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    ¬ (⟨fun S : Finset ι ↦ S.Nonempty, fun _ _ h hST ↦ h.mono hST⟩ : SimpleGame ι).IsProper := by
  intro hp; obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  exact hp (Finset.singleton_nonempty a) ⟨b, Finset.mem_compl.mpr (by simp [hab.symm])⟩

/-- Player `p` is a dummy if removing `p` from any winning coalition keeps it winning. -/
def IsDummy [DecidableEq ι] (G : SimpleGame ι) (p : ι) : Prop :=
  ∀ ⦃S : Finset ι⦄, G.Wins S → G.Wins (S.erase p)
lemma isDummy_def [DecidableEq ι] (G : SimpleGame ι) :
    G.IsDummy = fun p ↦ ∀ ⦃S : Finset ι⦄, G.Wins S → G.Wins (S.erase p) := rfl
@[simp, grind =] lemma isDummy_iff [DecidableEq ι] (G : SimpleGame ι) (p : ι) :
    G.IsDummy p ↔ ∀ ⦃S : Finset ι⦄, G.Wins S → G.Wins (S.erase p) := Iff.rfl

/-- Adding a dummy player to a losing coalition yields a losing coalition. -/
theorem isLosing_insert_of_isDummy [DecidableEq ι] {G : SimpleGame ι} {p : ι}
    (hp : G.IsDummy p) {S : Finset ι} (hS : G.IsLosing S) : G.IsLosing (insert p S) :=
  fun hwin ↦ hS (G.wins_mono (hp hwin) (Finset.erase_insert_subset p S))

/-- A player `p` is dummy iff erasing `p` never changes whether a coalition wins. -/
theorem isDummy_iff_wins_erase [DecidableEq ι] (G : SimpleGame ι) (p : ι) :
    G.IsDummy p ↔ ∀ S : Finset ι, G.Wins (S.erase p) ↔ G.Wins S :=
  ⟨fun hp S ↦ ⟨fun h ↦ G.wins_mono h (Finset.erase_subset p S), fun h ↦ hp h⟩,
   fun h _ hS ↦ (h _).mpr hS⟩

/-- A player `p` is dummy iff inserting `p` never changes whether a coalition wins. -/
theorem isDummy_iff_wins_insert [DecidableEq ι] (G : SimpleGame ι) (p : ι) :
    G.IsDummy p ↔ ∀ S : Finset ι, G.Wins (insert p S) ↔ G.Wins S :=
  ⟨fun hp S ↦ ⟨fun h ↦ G.wins_mono (hp h) (Finset.erase_insert_subset p S),
     fun h ↦ G.wins_mono h (Finset.subset_insert p S)⟩,
   fun h S hS ↦ if hp : p ∈ S then (h (S.erase p)).mp ((Finset.insert_erase hp).symm ▸ hS)
     else by rwa [Finset.erase_eq_of_notMem hp]⟩

/-- Player `p` is a vetoer if every coalition excluding `p` is losing. -/
def IsVetoer (G : SimpleGame ι) (p : ι) : Prop := ∀ ⦃S : Finset ι⦄, p ∉ S → G.IsLosing S
lemma isVetoer_def (G : SimpleGame ι) :
    G.IsVetoer = fun p ↦ ∀ ⦃S : Finset ι⦄, p ∉ S → G.IsLosing S := rfl
@[simp, grind =] lemma isVetoer_iff (G : SimpleGame ι) (p : ι) :
    G.IsVetoer p ↔ ∀ ⦃S : Finset ι⦄, p ∉ S → G.IsLosing S := Iff.rfl

/-- Player `p` is a passer if every coalition containing `p` is winning. -/
def IsPasser (G : SimpleGame ι) (p : ι) : Prop := ∀ ⦃S : Finset ι⦄, p ∈ S → G.Wins S
lemma isPasser_def (G : SimpleGame ι) :
    G.IsPasser = fun p ↦ ∀ ⦃S : Finset ι⦄, p ∈ S → G.Wins S := rfl
@[simp, grind =] lemma isPasser_iff (G : SimpleGame ι) (p : ι) :
    G.IsPasser p ↔ ∀ ⦃S : Finset ι⦄, p ∈ S → G.Wins S := Iff.rfl

/-- Player `p` is a dictator if a coalition wins iff it contains `p`. -/
def IsDictator (G : SimpleGame ι) (p : ι) : Prop := ∀ S : Finset ι, G.Wins S ↔ p ∈ S
lemma isDictator_def (G : SimpleGame ι) :
    G.IsDictator = fun p ↦ ∀ S : Finset ι, G.Wins S ↔ p ∈ S := rfl
@[simp, grind =] lemma isDictator_iff (G : SimpleGame ι) (p : ι) :
    G.IsDictator p ↔ ∀ S : Finset ι, G.Wins S ↔ p ∈ S := Iff.rfl

/-- A player is a passer iff their singleton coalition is winning. -/
theorem isPasser_iff_wins_singleton (G : SimpleGame ι) (p : ι) : G.IsPasser p ↔ G.Wins {p} :=
  ⟨fun h ↦ h (Finset.mem_singleton_self p), fun h _ hp ↦ G.wins_mono h (by simpa using hp)⟩

/-- A player is a dictator iff they are both a vetoer and a passer. -/
theorem isDictator_iff_isVetoer_and_isPasser (G : SimpleGame ι) (p : ι) :
    G.IsDictator p ↔ G.IsVetoer p ∧ G.IsPasser p :=
  ⟨fun h ↦ ⟨fun _ hp hW ↦ hp ((h _).mp hW), fun _ hp ↦ (h _).mpr hp⟩,
   fun ⟨hv, hp⟩ S ↦ ⟨fun hW ↦ by by_contra hnot; exact hv hnot hW, fun hm ↦ hp hm⟩⟩

/-- The complement of a vetoer's singleton coalition is losing. -/
theorem isLosing_compl_singleton_of_isVetoer [Fintype ι] [DecidableEq ι] {G : SimpleGame ι}
    {p : ι} (hp : G.IsVetoer p) : G.IsLosing ({p}ᶜ) := hp (by simp)

/-- A vetoer who is not a passer forms a blocking singleton coalition. -/
theorem isBlocking_singleton_of_isVetoer [Fintype ι] [DecidableEq ι] {G : SimpleGame ι}
    {p : ι} (hp : G.IsVetoer p) (hnp : ¬ G.IsPasser p) : G.IsBlocking {p} :=
  ⟨fun hwin ↦ hnp ((G.isPasser_iff_wins_singleton p).mpr hwin),
    isLosing_compl_singleton_of_isVetoer hp⟩

/-- When two distinct vetoers exist, either vetoer's singleton is a blocking coalition. -/
theorem isBlocking_singleton_of_ne_isVetoer [Fintype ι] [DecidableEq ι] {G : SimpleGame ι}
    {p q : ι} (hne : p ≠ q) (hp : G.IsVetoer p) (hq : G.IsVetoer q) : G.IsBlocking {p} :=
  isBlocking_singleton_of_isVetoer hp fun hpass ↦
    hq (Finset.mem_singleton.not.mpr hne.symm) ((G.isPasser_iff_wins_singleton p).mp hpass)

/-- The dictator game on `ι` with dictator `p`: a coalition wins iff it contains `p`. -/
def dictatorGame (ι : Type*) (p : ι) : SimpleGame ι where
  Wins S := p ∈ S
  wins_mono' _ _ hS hST := hST hS
lemma dictatorGame_def (ι : Type*) (p : ι) : (dictatorGame ι p).Wins = fun S ↦ p ∈ S := rfl
@[simp, grind =] lemma dictatorGame_wins_iff (p : ι) (S : Finset ι) :
    (dictatorGame ι p).Wins S ↔ p ∈ S := Iff.rfl

/-- In `dictatorGame ι p`, player `p` is a dictator. -/
theorem isDictator_dictatorGame (p : ι) : (dictatorGame ι p).IsDictator p := fun _ ↦ Iff.rfl

/-- A dictator is a vetoer whose singleton coalition is winning and therefore not blocking. -/
theorem dictator_isVetoer_not_isBlocking [Fintype ι] [DecidableEq ι] (p : ι) :
    (dictatorGame ι p).IsVetoer p ∧ ¬ (dictatorGame ι p).IsBlocking {p} :=
  ⟨fun _ hp ↦ by simp [hp], fun h ↦ h.1 (by simp)⟩

end KindsOfGamesAndPlayers

section SumProductAndDual

variable {α β γ ι : Type*}

/-- Disjoint sum of two simple games on `α ⊕ β`: wins iff at least one summand wins. -/
def disjSum (G₁ : SimpleGame α) (G₂ : SimpleGame β) : SimpleGame (α ⊕ β) where
  Wins S := G₁.Wins S.toLeft ∨ G₂.Wins S.toRight
  wins_mono' _ _ h hST :=
    h.imp (fun h₁ ↦ G₁.wins_mono h₁ (Finset.toLeft_monotone hST))
          (fun h₂ ↦ G₂.wins_mono h₂ (Finset.toRight_monotone hST))
lemma disjSum_def (G₁ : SimpleGame α) (G₂ : SimpleGame β) :
    (G₁.disjSum G₂).Wins = fun S ↦ G₁.Wins S.toLeft ∨ G₂.Wins S.toRight := rfl
@[simp, grind =] lemma disjSum_wins_iff (G₁ : SimpleGame α) (G₂ : SimpleGame β)
    (S : Finset (α ⊕ β)) : (G₁.disjSum G₂).Wins S ↔ G₁.Wins S.toLeft ∨ G₂.Wins S.toRight := Iff.rfl

/-- Characterization of losing coalitions in `G₁.disjSum G₂`. -/
theorem disjSum_isLosing_iff (G₁ : SimpleGame α) (G₂ : SimpleGame β) (S : Finset (α ⊕ β)) :
    (G₁.disjSum G₂).IsLosing S ↔ G₁.IsLosing S.toLeft ∧ G₂.IsLosing S.toRight := by simp [not_or]

/-- Disjoint product of two simple games on `α ⊕ β`: wins iff both factors win. -/
def disjProd (G₁ : SimpleGame α) (G₂ : SimpleGame β) : SimpleGame (α ⊕ β) where
  Wins S := G₁.Wins S.toLeft ∧ G₂.Wins S.toRight
  wins_mono' _ _ h hST :=
    ⟨G₁.wins_mono h.1 (Finset.toLeft_monotone hST), G₂.wins_mono h.2 (Finset.toRight_monotone hST)⟩
lemma disjProd_def (G₁ : SimpleGame α) (G₂ : SimpleGame β) :
    (G₁.disjProd G₂).Wins = fun S ↦ G₁.Wins S.toLeft ∧ G₂.Wins S.toRight := rfl
@[simp, grind =] lemma disjProd_wins_iff (G₁ : SimpleGame α) (G₂ : SimpleGame β)
    (S : Finset (α ⊕ β)) : (G₁.disjProd G₂).Wins S ↔ G₁.Wins S.toLeft ∧ G₂.Wins S.toRight := Iff.rfl

/-- Characterization of losing coalitions in `G₁.disjProd G₂`. -/
theorem disjProd_isLosing_iff (G₁ : SimpleGame α) (G₂ : SimpleGame β) (S : Finset (α ⊕ β)) :
    (G₁.disjProd G₂).IsLosing S ↔ G₁.IsLosing S.toLeft ∨ G₂.IsLosing S.toRight := by
  rw [isLosing_iff, disjProd_wins_iff, not_and_or]; rfl

/-- Restrict a coalition on `N₂` along an inclusion `N₁ ⊆ N₂` to a coalition on `N₁`. -/
noncomputable def restrictCoalition {N₁ N₂ : Finset γ} (h : N₁ ⊆ N₂) (S : Finset ↥N₂) :
    Finset ↥N₁ :=
  S.preimage (Set.inclusion (Finset.coe_subset.mpr h)) (Set.inclusion_injective _).injOn
lemma restrictCoalition_def {N₁ N₂ : Finset γ} (h : N₁ ⊆ N₂) (S : Finset ↥N₂) :
    restrictCoalition h S =
      S.preimage (Set.inclusion (Finset.coe_subset.mpr h)) (Set.inclusion_injective _).injOn := rfl
@[simp, grind =] lemma mem_restrictCoalition {N₁ N₂ : Finset γ} (h : N₁ ⊆ N₂)
    (S : Finset ↥N₂) (x : ↥N₁) :
    x ∈ restrictCoalition h S ↔ Set.inclusion (Finset.coe_subset.mpr h) x ∈ S := Finset.mem_preimage

/-- Restriction of coalitions is monotone under inclusion. -/
theorem restrictCoalition_mono {N₁ N₂ : Finset γ} (h : N₁ ⊆ N₂) {S T : Finset ↥N₂}
    (hST : S ⊆ T) : restrictCoalition h S ⊆ restrictCoalition h T :=
  Finset.monotone_preimage (Set.inclusion_injective _) hST

/-- Restriction of coalitions commutes with taking complements. -/
@[simp] theorem restrictCoalition_compl [DecidableEq γ] {N₁ N₂ : Finset γ} (h : N₁ ⊆ N₂)
    (S : Finset ↥N₂) : restrictCoalition h Sᶜ = (restrictCoalition h S)ᶜ := by ext x; simp

/-- Sum of two simple games on possibly overlapping finite player sets `N₁` and `N₂`. -/
noncomputable def unionSum [DecidableEq γ] {N₁ N₂ : Finset γ} (G₁ : SimpleGame ↥N₁)
    (G₂ : SimpleGame ↥N₂) : SimpleGame ↥(N₁ ∪ N₂) where
  Wins S := G₁.Wins (restrictCoalition Finset.subset_union_left S) ∨
    G₂.Wins (restrictCoalition Finset.subset_union_right S)
  wins_mono' _ _ h hST := h.imp (fun h₁ ↦ G₁.wins_mono h₁ (restrictCoalition_mono _ hST))
    (fun h₂ ↦ G₂.wins_mono h₂ (restrictCoalition_mono _ hST))
lemma unionSum_def [DecidableEq γ] {N₁ N₂ : Finset γ} (G₁ : SimpleGame ↥N₁)
    (G₂ : SimpleGame ↥N₂) :
    (unionSum G₁ G₂).Wins = fun S ↦ G₁.Wins (restrictCoalition Finset.subset_union_left S) ∨
      G₂.Wins (restrictCoalition Finset.subset_union_right S) := rfl
@[simp, grind =] lemma unionSum_wins_iff [DecidableEq γ] {N₁ N₂ : Finset γ} (G₁ : SimpleGame ↥N₁)
    (G₂ : SimpleGame ↥N₂) (S : Finset ↥(N₁ ∪ N₂)) :
    (unionSum G₁ G₂).Wins S ↔ G₁.Wins (restrictCoalition Finset.subset_union_left S) ∨
      G₂.Wins (restrictCoalition Finset.subset_union_right S) := Iff.rfl

/-- Characterization of losing coalitions in `unionSum G₁ G₂`. -/
theorem unionSum_isLosing_iff [DecidableEq γ] {N₁ N₂ : Finset γ} (G₁ : SimpleGame ↥N₁)
    (G₂ : SimpleGame ↥N₂) (S : Finset ↥(N₁ ∪ N₂)) :
    (unionSum G₁ G₂).IsLosing S ↔ G₁.IsLosing (restrictCoalition Finset.subset_union_left S) ∧
      G₂.IsLosing (restrictCoalition Finset.subset_union_right S) := by simp [not_or]

/-- Product of two simple games on possibly overlapping finite player sets `N₁` and `N₂`. -/
noncomputable def unionProd [DecidableEq γ] {N₁ N₂ : Finset γ} (G₁ : SimpleGame ↥N₁)
    (G₂ : SimpleGame ↥N₂) : SimpleGame ↥(N₁ ∪ N₂) where
  Wins S := G₁.Wins (restrictCoalition Finset.subset_union_left S) ∧
    G₂.Wins (restrictCoalition Finset.subset_union_right S)
  wins_mono' _ _ h hST := ⟨G₁.wins_mono h.1 (restrictCoalition_mono _ hST),
    G₂.wins_mono h.2 (restrictCoalition_mono _ hST)⟩
lemma unionProd_def [DecidableEq γ] {N₁ N₂ : Finset γ} (G₁ : SimpleGame ↥N₁)
    (G₂ : SimpleGame ↥N₂) :
    (unionProd G₁ G₂).Wins = fun S ↦ G₁.Wins (restrictCoalition Finset.subset_union_left S) ∧
      G₂.Wins (restrictCoalition Finset.subset_union_right S) := rfl
@[simp, grind =] lemma unionProd_wins_iff [DecidableEq γ] {N₁ N₂ : Finset γ} (G₁ : SimpleGame ↥N₁)
    (G₂ : SimpleGame ↥N₂) (S : Finset ↥(N₁ ∪ N₂)) :
    (unionProd G₁ G₂).Wins S ↔ G₁.Wins (restrictCoalition Finset.subset_union_left S) ∧
      G₂.Wins (restrictCoalition Finset.subset_union_right S) := Iff.rfl

/-- Characterization of losing coalitions in `unionProd G₁ G₂`. -/
theorem unionProd_isLosing_iff [DecidableEq γ] {N₁ N₂ : Finset γ} (G₁ : SimpleGame ↥N₁)
    (G₂ : SimpleGame ↥N₂) (S : Finset ↥(N₁ ∪ N₂)) :
    (unionProd G₁ G₂).IsLosing S ↔ G₁.IsLosing (restrictCoalition Finset.subset_union_left S) ∨
      G₂.IsLosing (restrictCoalition Finset.subset_union_right S) := by
  rw [isLosing_iff, unionProd_wins_iff, not_and_or]; rfl

/-- The dual simple game `G*`, where `S` wins iff `Sᶜ` loses in `G`. -/
def dual [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) : SimpleGame ι where
  Wins S := G.IsLosing Sᶜ
  wins_mono' _ _ hS hST := G.isLosing_mono hS (Finset.compl_subset_compl.mpr hST)
lemma dual_def [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) :
    G.dual.Wins = fun S ↦ G.IsLosing Sᶜ := rfl
@[simp, grind =] lemma dual_wins_iff [Fintype ι] [DecidableEq ι] (G : SimpleGame ι)
    (S : Finset ι) : G.dual.Wins S ↔ G.IsLosing Sᶜ := Iff.rfl

/-- Characterization of losing coalitions in the dual game. -/
theorem dual_isLosing_iff [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) (S : Finset ι) :
    G.dual.IsLosing S ↔ G.Wins Sᶜ := by rw [isLosing_iff, dual_wins_iff, isLosing_iff, not_not]

/-- A coalition is blocking in `G` iff it loses in `G` and wins in `G.dual`. -/
theorem isBlocking_iff_isLosing_and_dual_wins [Fintype ι] [DecidableEq ι] (G : SimpleGame ι)
    (S : Finset ι) : G.IsBlocking S ↔ G.IsLosing S ∧ G.dual.Wins S := Iff.rfl

/-- In any simple game where `∅` loses and `Finset.univ` wins, the grand coalition wins in
`G.dual` without being blocking in `G`. -/
theorem dual_wins_univ_not_isBlocking [Fintype ι] [DecidableEq ι] {G : SimpleGame ι}
    (h0 : G.IsLosing ∅) (hU : G.Wins Finset.univ) :
    G.dual.Wins Finset.univ ∧ ¬ G.IsBlocking Finset.univ :=
  ⟨by simpa [dual_wins_iff] using h0, fun hblk ↦ hblk.1 hU⟩

/-- Dualizing twice recovers the original game. -/
@[simp] theorem dual_dual [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) : G.dual.dual = G := by
  ext S; simp

/-- Dualization is injective. -/
@[simp] theorem dual_inj [Fintype ι] [DecidableEq ι] {G₁ G₂ : SimpleGame ι} :
    G₁.dual = G₂.dual ↔ G₁ = G₂ := ⟨fun h ↦ by simpa using congrArg dual h, fun h ↦ h ▸ rfl⟩

/-- A simple game is constant sum iff it equals its own dual. -/
theorem isConstantSum_iff_dual_eq_self [Fintype ι] [DecidableEq ι] (G : SimpleGame ι) :
    G.IsConstantSum ↔ G.dual = G := by
  rw [isConstantSum_iff_wins_iff_isLosing_compl]
  exact ⟨fun h ↦ by ext S; exact (h S).symm, fun h S ↦ by
    simpa [dual_wins_iff] using (congrArg (fun H : SimpleGame ι ↦ H.Wins S) h).symm⟩

/-- De Morgan duality for disjoint sums: `(G₁ + G₂)* = G₁* × G₂*`. -/
@[simp] theorem dual_disjSum [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G₁ : SimpleGame α) (G₂ : SimpleGame β) : (G₁.disjSum G₂).dual = G₁.dual.disjProd G₂.dual := by
  ext S; have hl : Sᶜ.toLeft = S.toLeftᶜ := by ext x; simp
  have hr : Sᶜ.toRight = S.toRightᶜ := by ext y; simp
  simp [hl, hr, not_or]

/-- De Morgan duality for disjoint products: `(G₁ × G₂)* = G₁* + G₂*`. -/
@[simp] theorem dual_disjProd [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G₁ : SimpleGame α) (G₂ : SimpleGame β) : (G₁.disjProd G₂).dual = G₁.dual.disjSum G₂.dual := by
  rw [← dual_inj, dual_dual, dual_disjSum, dual_dual, dual_dual]

/-- De Morgan duality for overlapping sums: `(G₁ + G₂)* = G₁* × G₂*`. -/
@[simp] theorem dual_unionSum [DecidableEq γ] {N₁ N₂ : Finset γ} (G₁ : SimpleGame ↥N₁)
    (G₂ : SimpleGame ↥N₂) : (unionSum G₁ G₂).dual = unionProd G₁.dual G₂.dual := by
  ext S; simp [not_or]

/-- De Morgan duality for overlapping products: `(G₁ × G₂)* = G₁* + G₂*`. -/
@[simp] theorem dual_unionProd [DecidableEq γ] {N₁ N₂ : Finset γ} (G₁ : SimpleGame ↥N₁)
    (G₂ : SimpleGame ↥N₂) : (unionProd G₁ G₂).dual = unionSum G₁.dual G₂.dual := by
  rw [← dual_inj, dual_dual, dual_unionSum, dual_dual, dual_dual]

end SumProductAndDual

end SimpleGame

section MapsAndQuotients

variable {α β γ : Type*}

/-- A homomorphism of simple games sends every winning coalition to a winning coalition. -/
@[ext]
structure SimpleGameHom [DecidableEq β] (G₁ : SimpleGame α) (G₂ : SimpleGame β) where
  /-- Underlying map on player sets. -/
  toFun : α → β
  /-- Forward preservation of winning coalitions. -/
  map_winning' : ∀ ⦃S : Finset α⦄, G₁.Wins S → G₂.Wins (S.image toFun)

namespace SimpleGameHom

/-- Coercion of a simple game homomorphism to its underlying player map. -/
instance instCoeFun [DecidableEq β] {G₁ : SimpleGame α} {G₂ : SimpleGame β} :
    CoeFun (SimpleGameHom G₁ G₂) (fun _ ↦ α → β) := ⟨SimpleGameHom.toFun⟩

/-- Homomorphisms map winning coalitions to winning coalitions. -/
theorem map_winning [DecidableEq β] {G₁ : SimpleGame α} {G₂ : SimpleGame β}
    (φ : SimpleGameHom G₁ G₂) ⦃S : Finset α⦄ (hS : G₁.Wins S) : G₂.Wins (S.image φ) :=
  φ.map_winning' hS

/-- Identity homomorphism on a simple game. -/
def id [DecidableEq α] (G : SimpleGame α) : SimpleGameHom G G where
  toFun := _root_.id
  map_winning' _ hS := by simpa using hS

/-- Composition of simple game homomorphisms. -/
def comp [DecidableEq β] [DecidableEq γ] {G₁ : SimpleGame α} {G₂ : SimpleGame β}
    {G₃ : SimpleGame γ} (ψ : SimpleGameHom G₂ G₃) (φ : SimpleGameHom G₁ G₂) :
    SimpleGameHom G₁ G₃ where
  toFun := ψ ∘ φ
  map_winning' _ hS := by rw [← Finset.image_image]; exact ψ.map_winning (φ.map_winning hS)

end SimpleGameHom

/-- An isomorphism of simple games is a player bijection preserving winning and losing sets. -/
@[ext]
structure SimpleGameIso (G₁ : SimpleGame α) (G₂ : SimpleGame β) where
  /-- Underlying bijection of player sets. -/
  toEquiv : α ≃ β
  /-- Bidirectional preservation of winning coalitions. -/
  map_wins_iff' : ∀ S : Finset α, G₂.Wins (S.map toEquiv.toEmbedding) ↔ G₁.Wins S

namespace SimpleGameIso

/-- Coercion of a simple game isomorphism to its underlying player bijection. -/
instance instCoeFun {G₁ : SimpleGame α} {G₂ : SimpleGame β} :
    CoeFun (SimpleGameIso G₁ G₂) (fun _ ↦ α → β) := ⟨fun e ↦ e.toEquiv⟩

@[simp, grind =] theorem map_wins_iff {G₁ : SimpleGame α} {G₂ : SimpleGame β}
    (e : SimpleGameIso G₁ G₂) (S : Finset α) :
    G₂.Wins (S.map e.toEquiv.toEmbedding) ↔ G₁.Wins S := e.map_wins_iff' S

/-- Isomorphisms preserve losing coalitions in both directions. -/
theorem map_isLosing_iff {G₁ : SimpleGame α} {G₂ : SimpleGame β} (e : SimpleGameIso G₁ G₂)
    (S : Finset α) : G₂.IsLosing (S.map e.toEquiv.toEmbedding) ↔ G₁.IsLosing S := by simp

/-- Identity isomorphism on a simple game. -/
def refl (G : SimpleGame α) : SimpleGameIso G G where
  toEquiv := Equiv.refl α
  map_wins_iff' S := by simp

/-- Inverse of a simple game isomorphism. -/
def symm {G₁ : SimpleGame α} {G₂ : SimpleGame β} (e : SimpleGameIso G₁ G₂) :
    SimpleGameIso G₂ G₁ where
  toEquiv := e.toEquiv.symm
  map_wins_iff' T := by
    simpa [Finset.map_map] using (e.map_wins_iff (T.map e.toEquiv.symm.toEmbedding)).symm

/-- Composition of simple game isomorphisms. -/
def trans {G₁ : SimpleGame α} {G₂ : SimpleGame β} {G₃ : SimpleGame γ}
    (e₁ : SimpleGameIso G₁ G₂) (e₂ : SimpleGameIso G₂ G₃) : SimpleGameIso G₁ G₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_wins_iff' S := by
    have hmap : S.map (e₁.toEquiv.trans e₂.toEquiv).toEmbedding =
        (S.map e₁.toEquiv.toEmbedding).map e₂.toEquiv.toEmbedding := by rw [Finset.map_map]; rfl
    rw [hmap, e₂.map_wins_iff, e₁.map_wins_iff]

/-- Forgetful conversion from an isomorphism to a homomorphism. -/
def toHom [DecidableEq β] {G₁ : SimpleGame α} {G₂ : SimpleGame β}
    (e : SimpleGameIso G₁ G₂) : SimpleGameHom G₁ G₂ where
  toFun := e.toEquiv
  map_winning' S hS := by
    have himg : S.image e.toEquiv = S.map e.toEquiv.toEmbedding := by
      ext; simp only [Finset.mem_image, Finset.mem_map]; rfl
    exact himg ▸ (e.map_wins_iff S).mpr hS

end SimpleGameIso

namespace SimpleGame

/-- Adjoin a dummy player (`none`) to a simple game `G` on `α`. -/
noncomputable def addDummy (G : SimpleGame α) : SimpleGame (Option α) where
  Wins S := G.Wins (S.preimage some (@Option.some_injective α).injOn)
  wins_mono' _ _ hS hST := G.wins_mono hS (Finset.monotone_preimage (@Option.some_injective α) hST)
lemma addDummy_def (G : SimpleGame α) :
    G.addDummy.Wins = fun S ↦ G.Wins (S.preimage some (@Option.some_injective α).injOn) := rfl
@[simp, grind =] lemma addDummy_wins_iff (G : SimpleGame α) (S : Finset (Option α)) :
    G.addDummy.Wins S ↔ G.Wins (S.preimage some (@Option.some_injective α).injOn) := Iff.rfl

/-- The added player `none` is a dummy in `G.addDummy`. -/
theorem isDummy_none_addDummy (G : SimpleGame α) [DecidableEq α] : G.addDummy.IsDummy none := by
  intro S hS; rw [addDummy_wins_iff]
  have hpre : (S.erase none).preimage some (@Option.some_injective α).injOn =
      S.preimage some (@Option.some_injective α).injOn := by
    ext x; simp [Option.some_ne_none x]
  exact hpre ▸ hS

/-- A homomorphism can preserve both winning and losing coalitions without being surjective. -/
theorem exists_hom_preserves_wins_iff_not_surjective [DecidableEq α] (G : SimpleGame α) :
    ∃ φ : SimpleGameHom G G.addDummy,
      (∀ S : Finset α, G.addDummy.Wins (S.image φ) ↔ G.Wins S) ∧ ¬ Function.Surjective φ := by
  have hpre : ∀ S : Finset α,
      (S.image some).preimage some (@Option.some_injective α).injOn = S := fun S ↦ by
    ext x; simp
  refine ⟨⟨some, fun S hS ↦ by simp [hpre, hS]⟩, fun S ↦ by simp [hpre], ?_⟩
  intro hsurj; obtain ⟨_, ha⟩ := hsurj none; cases ha

/-- Block quotient (pullback) game along `f : α → β`: `S` wins iff `f ⁻¹' S` wins in `G`. -/
def blockQuotientGame [Fintype α] [DecidableEq β] (G : SimpleGame α) (f : α → β) :
    SimpleGame β where
  Wins S := G.Wins (Finset.univ.filter fun a ↦ f a ∈ S)
  wins_mono' _ _ hS hST := G.wins_mono hS fun a ha ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ a, hST (Finset.mem_filter.mp ha).2⟩
lemma blockQuotientGame_def [Fintype α] [DecidableEq β] (G : SimpleGame α) (f : α → β) :
    (G.blockQuotientGame f).Wins = fun S ↦ G.Wins (Finset.univ.filter fun a ↦ f a ∈ S) := rfl
@[simp, grind =] lemma blockQuotientGame_wins_iff [Fintype α] [DecidableEq β] (G : SimpleGame α)
    (f : α → β) (S : Finset β) :
    (G.blockQuotientGame f).Wins S ↔ G.Wins (Finset.univ.filter fun a ↦ f a ∈ S) := Iff.rfl

/-- Characterization of losing coalitions in `G.blockQuotientGame f`. -/
theorem blockQuotientGame_isLosing_iff [Fintype α] [DecidableEq β] (G : SimpleGame α) (f : α → β)
    (S : Finset β) :
    (G.blockQuotientGame f).IsLosing S ↔ G.IsLosing (Finset.univ.filter fun a ↦ f a ∈ S) := Iff.rfl

/-- Any map `f : α → β` defines a homomorphism from `G` to `G.blockQuotientGame f`. -/
def blockQuotientHom [Fintype α] [DecidableEq β] (G : SimpleGame α) (f : α → β) :
    SimpleGameHom G (G.blockQuotientGame f) where
  toFun := f
  map_winning' _ hS := G.wins_mono hS fun a ha ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ a, Finset.mem_image_of_mem f ha⟩

/-- Dualization commutes with taking block quotients. -/
theorem dual_blockQuotientGame [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (G : SimpleGame α) (f : α → β) :
    (G.blockQuotientGame f).dual = G.dual.blockQuotientGame f := by
  ext S; simp only [dual_wins_iff, isLosing_iff, blockQuotientGame_wins_iff]
  have hcomp : (Finset.univ.filter fun a ↦ f a ∈ Sᶜ) =
      (Finset.univ.filter fun a ↦ f a ∈ S)ᶜ := by ext; simp
  rw [hcomp]

/-- `G₂` lies below `G₁` in the Rudin–Keisler ordering (`RudinKeislerLe G₂ G₁`) if `G₂` arises as
a block quotient of `G₁` along some surjection `f : α → β`. -/
def RudinKeislerLe [Fintype α] [DecidableEq β] (G₂ : SimpleGame β) (G₁ : SimpleGame α) : Prop :=
  ∃ f : α → β, Function.Surjective f ∧ G₂ = G₁.blockQuotientGame f

/-- Reflexivity of the Rudin–Keisler ordering on simple games. -/
theorem rudinKeislerLe_refl [Fintype α] [DecidableEq α] (G : SimpleGame α) :
    RudinKeislerLe G G := by
  refine ⟨_root_.id, Function.surjective_id, ?_⟩
  ext S; simp

/-- Transitivity of the Rudin–Keisler ordering on simple games. -/
theorem rudinKeislerLe_trans [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]
    {G₃ : SimpleGame γ} {G₂ : SimpleGame β} {G₁ : SimpleGame α}
    (h₃₂ : RudinKeislerLe G₃ G₂) (h₂₁ : RudinKeislerLe G₂ G₁) :
    RudinKeislerLe G₃ G₁ := by
  rcases h₃₂ with ⟨g, hg, rfl⟩
  rcases h₂₁ with ⟨f, hf, rfl⟩
  refine ⟨g ∘ f, hg.comp hf, ?_⟩
  ext S; simp [Function.comp_apply]

end SimpleGame

end MapsAndQuotients

section WeightedAndSymmetric

variable {ι : Type*}

/-- Weighted simple game `V(q; w)` on `ι` with quota `q` and nonnegative weights `w`. -/
def weightedGame (q : ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) : SimpleGame ι where
  Wins S := q ≤ ∑ i ∈ S, w i
  wins_mono' _ _ hS hST := hS.trans (Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ ↦ hw i)
lemma weightedGame_def (q : ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (weightedGame q w hw).Wins = fun S ↦ q ≤ ∑ i ∈ S, w i := rfl
@[simp, grind =] lemma weightedGame_wins_iff (q : ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (S : Finset ι) : (weightedGame q w hw).Wins S ↔ q ≤ ∑ i ∈ S, w i := Iff.rfl

/-- Characterization of losing coalitions in a weighted game. -/
theorem weightedGame_isLosing_iff (q : ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (S : Finset ι) :
    (weightedGame q w hw).IsLosing S ↔ ∑ i ∈ S, w i < q := by simp [not_le]

/-- Symmetric simple game on `ι` with quota `q : ℕ`, where a coalition wins iff `#S ≥ q`. -/
def symmetricGame (ι : Type*) (q : ℕ) : SimpleGame ι where
  Wins S := q ≤ S.card
  wins_mono' _ _ hS hST := hS.trans (Finset.card_le_card hST)
lemma symmetricGame_def (ι : Type*) (q : ℕ) :
    (symmetricGame ι q).Wins = fun S ↦ q ≤ S.card := rfl
@[simp, grind =] lemma symmetricGame_wins_iff (q : ℕ) (S : Finset ι) :
    (symmetricGame ι q).Wins S ↔ q ≤ S.card := Iff.rfl

/-- Characterization of losing coalitions in a symmetric game. -/
theorem symmetricGame_isLosing_iff (q : ℕ) (S : Finset ι) :
    (symmetricGame ι q).IsLosing S ↔ S.card < q := by simp [not_le]

/-- A symmetric game with quota `q : ℕ` equals the unit-weight weighted game with quota `q`. -/
theorem symmetricGame_eq_weightedGame (ι : Type*) (q : ℕ) :
    symmetricGame ι q = weightedGame (q : ℝ) (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) := by
  ext S; simp

/-- Concrete counterexample showing winning coalitions of `G.dual` need not be blocking in `G`: in
`symmetricGame (Fin 3) 2` (which satisfies `IsLosing ∅` and `Wins Finset.univ`), `{0, 1}` wins in
the dual game while winning (hence not blocking) in `symmetricGame (Fin 3) 2`. -/
theorem symmetricGame_dual_wins_not_isBlocking :
    let G := symmetricGame (Fin 3) 2
    G.IsLosing ∅ ∧ G.Wins Finset.univ ∧
      G.dual.Wins ({0, 1} : Finset (Fin 3)) ∧ ¬ G.IsBlocking ({0, 1} : Finset (Fin 3)) := by
  intro G
  refine ⟨by simp [G], by simp [G], ?_, fun hblk ↦ hblk.1 (by simp [G])⟩
  rw [SimpleGame.dual_wins_iff, SimpleGame.isLosing_iff]
  simp [G, show ({0, 1} : Finset (Fin 3))ᶜ = {2} by decide]

/-- Any weighted game whose quota strictly exceeds half the total weight is proper. -/
theorem isProper_weightedGame_of_half_lt_quota [Fintype ι] [DecidableEq ι]
    {q : ℝ} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hq : (∑ i, w i) / 2 < q) :
    (weightedGame q w hw).IsProper := by
  intro S hS hSc; rw [weightedGame_wins_iff] at hS hSc
  have hsum : ∑ i ∈ S, w i + ∑ i ∈ Sᶜ, w i = ∑ i, w i := Finset.sum_add_sum_compl S w
  linarith

/-- Any weighted game with natural-number weights summing to `2 * m + 1` and quota `m + 1` is
constant sum (hence self-dual). -/
theorem isConstantSum_weightedGame_odd_nat [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) {m : ℕ} (hsum : ∑ i, w i = 2 * m + 1) :
    (weightedGame ((m + 1 : ℕ) : ℝ) (fun i ↦ (w i : ℝ))
      (fun _ ↦ Nat.cast_nonneg _)).IsConstantSum := by
  refine ⟨isProper_weightedGame_of_half_lt_quota _ ?_, fun S hS ↦ ?_⟩
  · rw [← Nat.cast_sum, hsum]; push_cast; linarith
  · rw [SimpleGame.isLosing_iff, weightedGame_wins_iff, not_le, ← Nat.cast_sum, Nat.cast_lt] at hS
    rw [weightedGame_wins_iff, ← Nat.cast_sum, Nat.cast_le]
    have hnat : ∑ i ∈ S, w i + ∑ i ∈ Sᶜ, w i = 2 * m + 1 :=
      (Finset.sum_add_sum_compl S w).trans hsum
    omega

end WeightedAndSymmetric

section Section2Examples

/-- Four-player simple game with minimal winning coalitions `{0, 1}` and `{1, 2, 3}`. -/
def exampleMinimalFour : SimpleGame (Fin 4) where
  Wins S := ({0, 1} : Finset (Fin 4)) ⊆ S ∨ ({1, 2, 3} : Finset (Fin 4)) ⊆ S
  wins_mono' _ _ h hST := h.imp (fun h1 ↦ h1.trans hST) (fun h2 ↦ h2.trans hST)
@[simp, grind =] lemma exampleMinimalFour_wins_iff (S : Finset (Fin 4)) :
    exampleMinimalFour.Wins S ↔
      ({0, 1} : Finset (Fin 4)) ⊆ S ∨ ({1, 2, 3} : Finset (Fin 4)) ⊆ S := Iff.rfl

/-- The minimal winning coalitions of `exampleMinimalFour` are `{0, 1}` and `{1, 2, 3}`. -/
theorem exampleMinimalFour_isMinimalWinning_iff (S : Finset (Fin 4)) :
    exampleMinimalFour.IsMinimalWinning S ↔ S = {0, 1} ∨ S = {1, 2, 3} := by
  refine ⟨fun ⟨hwin, hmin⟩ ↦ hwin.elim
    (fun h01 ↦ Or.inl (by_contra fun hne ↦
      hmin (Finset.ssubset_iff_subset_ne.mpr ⟨h01, Ne.symm hne⟩) (Or.inl Finset.Subset.rfl)))
    (fun h123 ↦ Or.inr (by_contra fun hne ↦
      hmin (Finset.ssubset_iff_subset_ne.mpr ⟨h123, Ne.symm hne⟩) (Or.inr Finset.Subset.rfl))), ?_⟩
  rintro (rfl | rfl)
  · exact ⟨Or.inl Finset.Subset.rfl, fun T hT hTW ↦ hTW.elim
      (fun h01 ↦ hT.ne (Finset.Subset.antisymm hT.subset h01))
      (fun h123 ↦ absurd (hT.subset (h123 (by decide) : (2 : Fin 4) ∈ T)) (by decide))⟩
  · exact ⟨Or.inr Finset.Subset.rfl, fun T hT hTW ↦ hTW.elim
      (fun h01 ↦ absurd (hT.subset (h01 (by decide) : (0 : Fin 4) ∈ T)) (by decide))
      (fun h123 ↦ hT.ne (Finset.Subset.antisymm hT.subset h123))⟩

/-- `exampleMinimalFour` has exactly five winning coalitions. -/
theorem exampleMinimalFour_winning_card :
    ∃ W : Finset (Finset (Fin 4)),
      W.card = 5 ∧ ∀ S : Finset (Fin 4), exampleMinimalFour.Wins S ↔ S ∈ W := by
  refine ⟨{{0, 1}, {1, 2, 3}, {0, 1, 2}, {0, 1, 3}, {0, 1, 2, 3}}, by decide, fun S ↦ ?_⟩
  rw [exampleMinimalFour_wins_iff]
  by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
    by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
    · have hS : S = (if (0 : Fin 4) ∈ S then {0} else ∅) ∪ (if (1 : Fin 4) ∈ S then {1} else ∅) ∪
          (if (2 : Fin 4) ∈ S then {2} else ∅) ∪ (if (3 : Fin 4) ∈ S then {3} else ∅) := by
        ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      simp only [h0, h1, h2, h3, ↓reduceIte] at hS; subst hS; decide

/-- Four-player game winning iff at least one of `{0, 1}` and one of `{2, 3}` participate. -/
def notConstantSumEx : SimpleGame (Fin 4) where
  Wins S := (0 ∈ S ∨ 1 ∈ S) ∧ (2 ∈ S ∨ 3 ∈ S)
  wins_mono' _ _ h hST :=
    ⟨h.1.imp (fun h0 ↦ hST h0) (fun h1 ↦ hST h1), h.2.imp (fun h2 ↦ hST h2) (fun h3 ↦ hST h3)⟩
@[simp, grind =] lemma notConstantSumEx_wins_iff (S : Finset (Fin 4)) :
    notConstantSumEx.Wins S ↔ (0 ∈ S ∨ 1 ∈ S) ∧ (2 ∈ S ∨ 3 ∈ S) := Iff.rfl

/-- `{0, 1}` is a blocking coalition in `notConstantSumEx`. -/
theorem notConstantSumEx_isBlocking : notConstantSumEx.IsBlocking {0, 1} := by simp

/-- `{0, 2}` and `{1, 3}` are disjoint winning coalitions in `notConstantSumEx`. -/
theorem notConstantSumEx_disjoint_winning :
    Disjoint ({0, 2} : Finset (Fin 4)) {1, 3} ∧
      notConstantSumEx.Wins {0, 2} ∧ notConstantSumEx.Wins {1, 3} := by
  rw [notConstantSumEx_wins_iff, notConstantSumEx_wins_iff]; decide

/-- `notConstantSumEx` is neither proper, nor strong, nor constant sum. -/
theorem notConstantSumEx_not_kinds :
    ¬ notConstantSumEx.IsProper ∧ ¬ notConstantSumEx.IsStrong ∧ ¬ notConstantSumEx.IsConstantSum :=
  ⟨fun hp ↦ (notConstantSumEx.isProper_iff_disjoint.mp hp notConstantSumEx_disjoint_winning.1
      notConstantSumEx_disjoint_winning.2.1) notConstantSumEx_disjoint_winning.2.2,
   fun hs ↦ notConstantSumEx_isBlocking.2 (hs notConstantSumEx_isBlocking.1),
   fun hc ↦ notConstantSumEx_isBlocking.2 (hc.2 notConstantSumEx_isBlocking.1)⟩

/-- Six-player game with minimal winning coalitions `{0, 1}` and `{0}` or `{1}` with any 3 of
`{2, 3, 4, 5}`. -/
def selfDualSixEx : SimpleGame (Fin 6) where
  Wins S := ({0, 1} : Finset (Fin 6)) ⊆ S ∨ ((0 ∈ S ∨ 1 ∈ S) ∧ 3 ≤ (S ∩ {2, 3, 4, 5}).card)
  wins_mono' _ _ h hST := h.imp (fun h01 ↦ h01.trans hST) fun ⟨h01, hcard⟩ ↦
    ⟨h01.imp (fun h0 ↦ hST h0) (fun h1 ↦ hST h1),
      hcard.trans (Finset.card_le_card (Finset.inter_subset_inter hST Finset.Subset.rfl))⟩
@[simp, grind =] lemma selfDualSixEx_wins_iff (S : Finset (Fin 6)) :
    selfDualSixEx.Wins S ↔
      ({0, 1} : Finset (Fin 6)) ⊆ S ∨ ((0 ∈ S ∨ 1 ∈ S) ∧ 3 ≤ (S ∩ {2, 3, 4, 5}).card) := Iff.rfl

private lemma selfDualSixEx_sum_formula (S : Finset (Fin 6)) :
    ∑ i ∈ S, (![4, 4, 1, 1, 1, 1] : Fin 6 → ℝ) i =
      (if (0 : Fin 6) ∈ S then 4 else 0) + (if (1 : Fin 6) ∈ S then 4 else 0) +
        ((S ∩ {2, 3, 4, 5}).card : ℝ) := by
  have hcard : ((S ∩ {2, 3, 4, 5}).card : ℝ) =
      ∑ i ∈ ({2, 3, 4, 5} : Finset (Fin 6)), if i ∈ S then (1 : ℝ) else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_comm, Finset.card_eq_sum_ones]; simp
  conv_lhs => rw [← Finset.univ_inter S, ← Finset.sum_ite_mem, Fin.sum_univ_six]
  rw [hcard, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num; ring

/-- `selfDualSixEx` equals the weighted voting game `V(7; 4, 4, 1, 1, 1, 1)`. -/
theorem selfDualSixEx_eq_weightedGame :
    selfDualSixEx = weightedGame 7 ![4, 4, 1, 1, 1, 1] (fun i ↦ by fin_cases i <;> norm_num) := by
  ext S; rw [selfDualSixEx_wins_iff, weightedGame_wins_iff, selfDualSixEx_sum_formula]
  have hle : (S ∩ {2, 3, 4, 5}).card ≤ 4 := by
    simpa using Finset.card_le_card
      (Finset.inter_subset_right : S ∩ {2, 3, 4, 5} ⊆ ({2, 3, 4, 5} : Finset (Fin 6)))
  have hmid : 3 ≤ (S ∩ {2, 3, 4, 5}).card ↔ 7 ≤ 4 + ((S ∩ {2, 3, 4, 5}).card : ℝ) :=
    ⟨fun hk ↦ by have : (3 : ℝ) ≤ _ := Nat.cast_le.mpr hk; linarith,
     fun hs ↦ by exact_mod_cast (by linarith : (3 : ℝ) ≤ ((S ∩ {2, 3, 4, 5}).card : ℝ))⟩
  have hnonneg : (0 : ℝ) ≤ ((S ∩ {2, 3, 4, 5}).card : ℝ) := Nat.cast_nonneg _
  by_cases h0 : (0 : Fin 6) ∈ S <;> by_cases h1 : (1 : Fin 6) ∈ S
  · have h01 : ({0, 1} : Finset (Fin 6)) ⊆ S := by simp [Finset.insert_subset_iff, h0, h1]
    simpa [h0, h1, h01] using (by linarith : (7 : ℝ) ≤ 4 + 4 + ((S ∩ {2, 3, 4, 5}).card : ℝ))
  · have h01 : ¬ ({0, 1} : Finset (Fin 6)) ⊆ S := fun h ↦ h1 (h (by decide))
    simpa [h0, h1, h01] using hmid
  · have h01 : ¬ ({0, 1} : Finset (Fin 6)) ⊆ S := fun h ↦ h0 (h (by decide))
    simpa [h0, h1, h01] using hmid
  · have h01 : ¬ ({0, 1} : Finset (Fin 6)) ⊆ S := fun h ↦ h0 (h (by decide))
    simpa [h0, h1, h01] using (by omega : (S ∩ {2, 3, 4, 5}).card < 7)

/-- `selfDualSixEx` is proper, but not strong, not constant sum, and not equal to its dual. -/
theorem selfDualSixEx_properties :
    selfDualSixEx.IsProper ∧ ¬ selfDualSixEx.IsStrong ∧
      ¬ selfDualSixEx.IsConstantSum ∧ selfDualSixEx.dual ≠ selfDualSixEx := by
  have hp : selfDualSixEx.IsProper := by
    rw [selfDualSixEx_eq_weightedGame]
    refine isProper_weightedGame_of_half_lt_quota _ ?_; rw [Fin.sum_univ_six]; norm_num
  have hL1 : selfDualSixEx.IsLosing ({0, 2, 3} : Finset (Fin 6)) := by simp
  have hL2 : selfDualSixEx.IsLosing ({0, 2, 3} : Finset (Fin 6))ᶜ := by
    rw [show ({0, 2, 3} : Finset (Fin 6))ᶜ = {1, 4, 5} by decide, SimpleGame.isLosing_iff,
      selfDualSixEx_wins_iff]; decide
  have hns : ¬ selfDualSixEx.IsStrong := fun hs ↦ hL2 (hs hL1)
  have hnc : ¬ selfDualSixEx.IsConstantSum := fun hc ↦ hns hc.2
  exact ⟨hp, hns, hnc, by rwa [ne_eq, ← SimpleGame.isConstantSum_iff_dual_eq_self]⟩

/-- Repaired 6-player self-dual weighted game `V(7; 4, 4, 2, 1, 1, 1)` with odd weight `13`. -/
def repairedSelfDualSixEx : SimpleGame (Fin 6) :=
  weightedGame 7 (fun i : Fin 6 ↦ ((![4, 4, 2, 1, 1, 1] : Fin 6 → ℕ) i : ℝ))
    (fun _ ↦ Nat.cast_nonneg _)

/-- `repairedSelfDualSixEx` is constant sum and self-dual. -/
theorem repairedSelfDualSixEx_selfDual :
    repairedSelfDualSixEx.IsConstantSum ∧ repairedSelfDualSixEx.dual = repairedSelfDualSixEx := by
  have hcs : repairedSelfDualSixEx.IsConstantSum :=
    isConstantSum_weightedGame_odd_nat (![4, 4, 2, 1, 1, 1] : Fin 6 → ℕ) (m := 6)
      (by rw [Fin.sum_univ_six]; decide)
  exact ⟨hcs, (SimpleGame.isConstantSum_iff_dual_eq_self _).mp hcs⟩

/-- The weighted game `V(5; 4, 3, 2)` equals the symmetric 2-of-3 game `V(2; 1, 1, 1)`. -/
theorem weightedFiveFourThreeTwo_eq_symmetricGame :
    weightedGame 5 ![4, 3, 2] (fun i ↦ by fin_cases i <;> norm_num) =
      symmetricGame (Fin 3) 2 := by
  ext S; rw [weightedGame_wins_iff, symmetricGame_wins_iff]
  rw [← Finset.univ_inter S, ← Finset.sum_ite_mem, Finset.card_eq_sum_ones,
    ← Finset.univ_inter S, ← Finset.sum_ite_mem, Fin.sum_univ_three, Fin.sum_univ_three]
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S <;> simp [h0, h1, h2] <;> norm_num

/-- Explicit isomorphism between `V(5; 4, 3, 2)` and `V(2; 1, 1, 1)`. -/
def weightedIsoSymmetricEx :
    SimpleGameIso (weightedGame 5 ![4, 3, 2] (fun i ↦ by fin_cases i <;> norm_num))
      (symmetricGame (Fin 3) 2) where
  toEquiv := Equiv.refl (Fin 3)
  map_wins_iff' S := by
    simpa using (congrArg (fun G : SimpleGame (Fin 3) ↦ G.Wins S)
      weightedFiveFourThreeTwo_eq_symmetricGame).symm

/-- `V(3; 1, 1, 1, 1)` is proper (`3 > 4 / 2`) but not strong (`{0, 1}` and `{2, 3}` lose). -/
theorem weightedProperNotStrongEx :
    (weightedGame 3 ![1, 1, 1, 1] (fun i ↦ by fin_cases i <;> norm_num)).IsProper ∧
      ¬ (weightedGame 3 ![1, 1, 1, 1] (fun i ↦ by fin_cases i <;> norm_num)).IsStrong := by
  refine ⟨isProper_weightedGame_of_half_lt_quota _ (by rw [Fin.sum_univ_four]; norm_num), ?_⟩
  intro hs
  have hL : (weightedGame 3 ![1, 1, 1, 1]
      (fun i ↦ by fin_cases i <;> norm_num)).IsLosing {0, 1} := by
    rw [weightedGame_isLosing_iff, Finset.sum_pair (by decide)]; norm_num
  have hW := hs hL; have hc : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
  rw [hc, weightedGame_wins_iff, Finset.sum_pair (by decide)] at hW; norm_num at hW

/-- Four-player simple game generated by minimal winning coalitions `{0, 1}` and `{2, 3}`. -/
def nonWeightedFourEx : SimpleGame (Fin 4) where
  Wins S := ({0, 1} : Finset (Fin 4)) ⊆ S ∨ ({2, 3} : Finset (Fin 4)) ⊆ S
  wins_mono' _ _ h hST := h.imp (fun h1 ↦ h1.trans hST) (fun h2 ↦ h2.trans hST)
@[simp, grind =] lemma nonWeightedFourEx_wins_iff (S : Finset (Fin 4)) :
    nonWeightedFourEx.Wins S ↔
      ({0, 1} : Finset (Fin 4)) ⊆ S ∨ ({2, 3} : Finset (Fin 4)) ⊆ S := Iff.rfl

/-- `nonWeightedFourEx` cannot be represented as a weighted game (even for arbitrary weights). -/
theorem nonWeightedFourEx_not_weighted_real :
    ¬ ∃ (q : ℝ) (w : Fin 4 → ℝ),
      ∀ S : Finset (Fin 4), nonWeightedFourEx.Wins S ↔ q ≤ ∑ i ∈ S, w i := by
  rintro ⟨q, w, hw⟩
  have h01 := (hw {0, 1}).mp (Or.inl Finset.Subset.rfl)
  have h23 := (hw {2, 3}).mp (Or.inr Finset.Subset.rfl)
  have h02 := not_le.mp (mt (hw {0, 2}).mpr (by rw [nonWeightedFourEx_wins_iff]; decide))
  have h13 := not_le.mp (mt (hw {1, 3}).mpr (by rw [nonWeightedFourEx_wins_iff]; decide))
  rw [Finset.sum_pair (by decide)] at h01 h23 h02 h13; linarith

/-- `nonWeightedFourEx` is not a weighted simple game. -/
theorem nonWeightedFourEx_not_weighted :
    ¬ ∃ (q : ℝ) (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i), nonWeightedFourEx = weightedGame q w hw := by
  rintro ⟨q, w, hw, heq⟩; refine nonWeightedFourEx_not_weighted_real ⟨q, w, fun S ↦ ?_⟩
  simpa [weightedGame_wins_iff] using congrArg (fun G : SimpleGame (Fin 4) ↦ G.Wins S) heq

end Section2Examples

end Papers.arxiv_2503_12578
