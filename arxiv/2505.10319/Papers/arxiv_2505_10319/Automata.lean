module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Nicol, Markus Frohme, "Deconstructing
   Subset Construction -- Reducing While Determinizing", arXiv:2505.10319,
   https://arxiv.org/abs/2505.10319. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.DA.ToNA
public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Computability.Automata.NA.Reverse
public import Cslib.Computability.Automata.NA.ToDA
public import Cslib.Computability.Languages.MyhillNerode
public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Cslib.Foundations.Semantics.LTS.SetImage
public import Cslib.Foundations.Semantics.LTS.Simulation
public import Mathlib.Computability.MyhillNerode

import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.Tauto

/-!
# Finite Automata, Simulation, Bisimulation, and Quotienting

Formalizes Section 2.1 (Finite Automata) and Section 2.2 (Simulation and Bisimulation) of
John Nicol and Markus Frohme, *Deconstructing Subset Construction -- Reducing While Determinizing*
(`arXiv:2505.10319`, `main.tex:151-204`), together with the NFA quotienting and trimming
preprocessing results referenced in Section 4.2 (`main.tex:492-493`) and Section 5.1.2
(`main.tex:547-548`).

## Main definitions

* `Papers.arxiv_2505_10319.stateLang`: the language `L(s)` accepted from a state `s` of an FA.
* `Papers.arxiv_2505_10319.metastateLang`: the language `L(Q) = ⋃ q ∈ Q, L(q)` of a metastate.
* `Papers.arxiv_2505_10319.IsDFA`: determinism predicate (`|S₀| = 1` and `|δ(s, i)| ≤ 1`).
* `Papers.arxiv_2505_10319.IsFASimulation`, `Papers.arxiv_2505_10319.IsFABisimulation`:
  automaton simulation and bisimulation relations (`main.tex:184-196`).
* `Papers.arxiv_2505_10319.FASimilarity`, `Papers.arxiv_2505_10319.FASimulationEquiv`,
  `Papers.arxiv_2505_10319.FABisimilarity`: coarsest simulation, simulation equivalence, and
  coarsest bisimulation.
* `Papers.arxiv_2505_10319.quotientNA`, `Papers.arxiv_2505_10319.trimNA`: quotienting by a
  state equivalence and trimming to accessible and co-accessible states.

## Main results

* `Papers.arxiv_2505_10319.IsFASimulation.stateLang_subset`: simulation implies language
  inclusion (`main.tex:201`).
* `Papers.arxiv_2505_10319.IsFABisimulation.stateLang_eq`: bisimulation implies language
  equivalence (`main.tex:201`).
* `Papers.arxiv_2505_10319.exists_faSimulationEquiv_not_faBisimilarity`: bisimulation is
  strictly finer than simulation equivalence (`main.tex:198`).
* `Papers.arxiv_2505_10319.quotientNA_language_eq`: quotienting an NFA by any equivalence
  refining state-language equivalence (in particular bisimilarity or simulation equivalence)
  preserves its language (`main.tex:202`).
* `Papers.arxiv_2505_10319.faSimilarity_simQuotient_antisymm`: after quotienting by simulation
  equivalence, similarity is a partial order (`main.tex:492-493`).
* `Papers.arxiv_2505_10319.da_faBisimilarity_iff_stateLang_eq` and
  `Papers.arxiv_2505_10319.da_bisimQuotient_isMinimal`: for total reachable DFAs, bisimulation
  quotienting coincides with minimization (`main.tex:203`).
* `Papers.arxiv_2505_10319.trimNA_language_eq`: trimming preserves the accepted language
  (`main.tex:547-548`).
-/

public section

namespace Papers.arxiv_2505_10319

open Cslib Cslib.Automata Cslib.Automata.Acceptor Cslib.LTS

section FiniteAutomata

variable {S α : Type*}

/-- A finite automaton (`main.tex:155-164`) is represented directly by Cslib's
`Cslib.Automata.NA.FinAcc S α`, whose fields are the transition relation `Tr : S → α → S → Prop`,
initial states `start : Set S`, and final states `accept : Set S`. -/
abbrev FiniteAutomaton (S α : Type*) := NA.FinAcc S α

/-- The set of words accepted from a single state `s` of an FA (`main.tex:171-172`):
`w ∈ stateLang A s ↔ (δ(s, w) ∩ F).Nonempty`. -/
@[expose]
def stateLang (A : NA.FinAcc S α) (s : S) : Language α :=
  {w | (A.setImageMultistep {s} w ∩ A.accept).Nonempty}

/-- The language of a metastate `Q ⊆ S` (`main.tex:173`): `L(Q) = ⋃ q ∈ Q, L(q)`. -/
@[expose]
def metastateLang (A : NA.FinAcc S α) (Q : Set S) : Language α :=
  {w | ∃ q ∈ Q, w ∈ stateLang A q}

/-- Two finite automata are language-equivalent iff they accept the same language
(`main.tex:175`). -/
@[expose]
def IsLanguageEquiv {S₁ S₂ : Type*} (A : NA.FinAcc S₁ α) (B : NA.FinAcc S₂ α) : Prop :=
  language A = language B

/-- A finite automaton is deterministic (`main.tex:176`) iff it has a unique initial state
(`|S₀| = 1`) and at most one outgoing transition per state and input symbol (`|δ(s, i)| ≤ 1`). -/
@[expose]
def IsDFA (A : NA.FinAcc S α) : Prop :=
  (∃! s, s ∈ A.start) ∧ A.toLTS.Deterministic

/-- A word `w` is in `stateLang A s` iff there is an accepting multistep transition from `s`. -/
theorem mem_stateLang_iff {A : NA.FinAcc S α} {s : S} {w : List α} :
    w ∈ stateLang A s ↔ ∃ t ∈ A.accept, A.MTr s w t := by
  simp only [stateLang, Set.Nonempty, Set.mem_inter_iff,
    LTS.mem_setImageMultistep, Set.mem_singleton_iff, exists_eq_left]
  exact ⟨fun ⟨t, ht, hacc⟩ ↦ ⟨t, hacc, ht⟩, fun ⟨t, hacc, ht⟩ ↦ ⟨t, ht, hacc⟩⟩

/-- The empty word is accepted from `s` iff `s` is an accepting state. -/
@[simp]
theorem nil_mem_stateLang_iff {A : NA.FinAcc S α} {s : S} :
    [] ∈ stateLang A s ↔ s ∈ A.accept := by
  simp [mem_stateLang_iff, LTS.MTr.nil_iff]

/-- One-step unfolding of `stateLang` on a nonempty word `i :: w`. -/
theorem cons_mem_stateLang_iff {A : NA.FinAcc S α} {s : S} {i : α} {w : List α} :
    (i :: w) ∈ stateLang A s ↔ ∃ s', A.Tr s i s' ∧ w ∈ stateLang A s' := by
  simp only [mem_stateLang_iff, LTS.MTr.cons_iff]
  exact ⟨fun ⟨t, ht, s', htr, hmtr⟩ ↦ ⟨s', htr, t, ht, hmtr⟩,
    fun ⟨s', htr, t, ht, hmtr⟩ ↦ ⟨t, ht, s', htr, hmtr⟩⟩

/-- Membership in `metastateLang A Q` via an accepting state reachable from `Q`. -/
theorem mem_metastateLang_iff_exists {A : NA.FinAcc S α} {Q : Set S} {w : List α} :
    w ∈ metastateLang A Q ↔ ∃ q ∈ Q, w ∈ stateLang A q :=
  Iff.rfl

/-- Characterization of `metastateLang A Q` via `setImageMultistep`. -/
theorem mem_metastateLang_iff {A : NA.FinAcc S α} {Q : Set S} {w : List α} :
    w ∈ metastateLang A Q ↔ (A.setImageMultistep Q w ∩ A.accept).Nonempty := by
  simp only [mem_metastateLang_iff_exists, mem_stateLang_iff, Set.Nonempty, Set.mem_inter_iff,
    LTS.mem_setImageMultistep]
  exact ⟨fun ⟨q, hq, t, hacc, hmtr⟩ ↦ ⟨t, ⟨q, hq, hmtr⟩, hacc⟩,
    fun ⟨t, ⟨q, hq, hmtr⟩, hacc⟩ ↦ ⟨q, hq, t, hacc, hmtr⟩⟩

/-- The empty word is accepted from metastate `Q` iff `Q ∩ F ≠ ∅`. -/
@[simp]
theorem nil_mem_metastateLang_iff {A : NA.FinAcc S α} {Q : Set S} :
    [] ∈ metastateLang A Q ↔ (Q ∩ A.accept).Nonempty := by
  simp [mem_metastateLang_iff_exists, Set.Nonempty]

/-- One-step transition law for `metastateLang`: `i :: w ∈ L(Q) ↔ w ∈ L(δ(Q, i))`. -/
@[simp]
theorem cons_mem_metastateLang_iff {A : NA.FinAcc S α} {Q : Set S} {i : α} {w : List α} :
    (i :: w) ∈ metastateLang A Q ↔ w ∈ metastateLang A (A.setImage Q i) := by
  simp only [mem_metastateLang_iff_exists, cons_mem_stateLang_iff, LTS.mem_setImage]
  exact ⟨fun ⟨q, hq, s', htr, hw⟩ ↦ ⟨s', ⟨q, hq, htr⟩, hw⟩,
    fun ⟨s', ⟨q, hq, htr⟩, hw⟩ ↦ ⟨q, hq, s', htr, hw⟩⟩

/-- Left quotient of a metastate language equals the language of its `setImage` successor. -/
theorem leftQuotient_metastateLang_singleton {A : NA.FinAcc S α} {Q : Set S} {i : α} :
    (metastateLang A Q).leftQuotient [i] = metastateLang A (A.setImage Q i) := by
  ext w
  simp [Language.mem_leftQuotient]

/-- Append law for `metastateLang`: `x ++ y ∈ L(Q) ↔ y ∈ L(δ(Q, x))`. -/
theorem append_mem_metastateLang_iff {A : NA.FinAcc S α} {Q : Set S} {x y : List α} :
    (x ++ y) ∈ metastateLang A Q ↔ y ∈ metastateLang A (A.setImageMultistep Q x) := by
  induction x generalizing Q with
  | nil => simp [LTS.setImageMultistep_nil]
  | cons i xs ih =>
    rw [List.cons_append, cons_mem_metastateLang_iff, ih, LTS.setImageMultistep_setImage_head]

/-- The empty metastate accepts the empty language. -/
@[simp]
theorem metastateLang_empty (A : NA.FinAcc S α) : metastateLang A ∅ = 0 := by
  ext w
  simp [mem_metastateLang_iff_exists]

/-- A singleton metastate `{s}` has language `stateLang A s`. -/
@[simp]
theorem metastateLang_singleton (A : NA.FinAcc S α) (s : S) :
    metastateLang A {s} = stateLang A s := by
  ext w
  simp [mem_metastateLang_iff_exists]

/-- Language of a union of two metastates (`main.tex:402`, Bonchi–Pous observation):
`L(Q₁ ∪ Q₂) = L(Q₁) ⊔ L(Q₂)`. -/
@[simp]
theorem metastateLang_union (A : NA.FinAcc S α) (Q₁ Q₂ : Set S) :
    metastateLang A (Q₁ ∪ Q₂) = metastateLang A Q₁ ⊔ metastateLang A Q₂ := by
  ext w
  simp only [mem_metastateLang_iff_exists, Set.mem_union]
  change (∃ q, (q ∈ Q₁ ∨ q ∈ Q₂) ∧ w ∈ stateLang A q) ↔
    (∃ q ∈ Q₁, w ∈ stateLang A q) ∨ (∃ q ∈ Q₂, w ∈ stateLang A q)
  exact ⟨fun ⟨q, hq, hw⟩ ↦ hq.elim (fun h ↦ Or.inl ⟨q, h, hw⟩) (fun h ↦ Or.inr ⟨q, h, hw⟩),
    fun h ↦ h.elim (fun ⟨q, hq, hw⟩ ↦ ⟨q, Or.inl hq, hw⟩) (fun ⟨q, hq, hw⟩ ↦ ⟨q, Or.inr hq, hw⟩)⟩

/-- `metastateLang` is monotone with respect to subset inclusion. -/
@[gcongr]
theorem metastateLang_mono {A : NA.FinAcc S α} {Q₁ Q₂ : Set S} (h : Q₁ ⊆ Q₂) :
    metastateLang A Q₁ ≤ metastateLang A Q₂ := by
  intro w hw
  rcases mem_metastateLang_iff_exists.mp hw with ⟨q, hq, hqw⟩
  exact mem_metastateLang_iff_exists.mpr ⟨q, h hq, hqw⟩

/-- The language of a finite automaton `A` equals `L(S₀)` (`main.tex:174`). -/
theorem language_eq_metastateLang_start (A : NA.FinAcc S α) :
    language A = metastateLang A A.start := by
  ext w
  simp only [Acceptor.mem_language, Acceptor.Accepts, mem_metastateLang_iff_exists,
    mem_stateLang_iff]

/-- Every total deterministic automaton `DA.FinAcc` satisfies `IsDFA` when viewed as an
`NA.FinAcc`. -/
theorem isDFA_toNAFinAcc (M : DA.FinAcc S α) : IsDFA M.toNAFinAcc := by
  refine ⟨⟨M.start, Set.mem_singleton M.start, fun s hs ↦ hs⟩, ⟨fun s i s₁ s₂ h₁ h₂ ↦ ?_⟩⟩
  change M.tr s i = s₁ at h₁
  change M.tr s i = s₂ at h₂
  exact h₁.symm.trans h₂

/-- Membership characterization of the state language of a total deterministic automaton. -/
theorem mem_stateLang_daFinAcc (M : DA.FinAcc S α) (s : S) (w : List α) :
    w ∈ stateLang M.toNAFinAcc s ↔ M.mtr s w ∈ M.accept := by
  simp only [mem_stateLang_iff]
  change (∃ t ∈ M.accept, M.toLTS.MTr s w t) ↔ M.mtr s w ∈ M.accept
  simp only [FLTS.toLTS_mtr]
  exact ⟨fun ⟨t, ht, heq⟩ ↦ heq ▸ ht, fun h ↦ ⟨M.mtr s w, h, rfl⟩⟩

/-- State language of a total deterministic automaton `DA.FinAcc`. -/
theorem stateLang_daFinAcc (M : DA.FinAcc S α) (s : S) :
    stateLang M.toNAFinAcc s = {w | M.mtr s w ∈ M.accept} := by
  ext w
  exact mem_stateLang_daFinAcc M s w

/-- Classic Rabin–Scott subset construction preserves language (`main.tex:112`), recalled directly
from `Cslib.Automata.NA.FinAcc.toDAFinAcc_language_eq`. -/
theorem subset_construction_language_eq (A : NA.FinAcc S α) :
    language A.toDAFinAcc = language A :=
  NA.FinAcc.toDAFinAcc_language_eq

/-- Uniqueness of the minimal canonical DFA up to unique isomorphism (`main.tex:115`), recalled
directly from `Cslib.Automata.DA.FinAcc.unique_minimal`. -/
theorem canonical_minimal_dfa_unique {α State : Type} [Finite State]
    {M : DA.FinAcc State α} (l : Language α) (hr : l.IsRegular)
    (hm : M.IsMinimalAutomaton l) :
    ∃! φ : State ≃ l.NerodeQuotient, ∀ x, φ (M.mtr M.start x) = ⟦x⟧ :=
  DA.FinAcc.unique_minimal l hr hm

end FiniteAutomata

section SimulationAndBisimulation

variable {S α : Type*}

/-- Definition of a simulation relation on an FA `A` (`main.tex:184-191`):
`R` preserves acceptance (`x ∈ F → y ∈ F`) and is a homogeneous LTS simulation on `A.toLTS`. -/
@[expose]
def IsFASimulation (A : NA.FinAcc S α) (R : S → S → Prop) : Prop :=
  (∀ ⦃x y⦄, R x y → x ∈ A.accept → y ∈ A.accept) ∧ IsHomSimulation A.toLTS R

/-- Definition of a bisimulation relation on an FA `A` (`main.tex:193-196`):
both `R` and its inverse `R⁻¹` are simulation relations for `A`. -/
@[expose]
def IsFABisimulation (A : NA.FinAcc S α) (R : S → S → Prop) : Prop :=
  IsFASimulation A R ∧ IsFASimulation A (Function.swap R)

/-- Coarsest simulation relation (*similarity*) on an FA `A` (`main.tex:200`). -/
@[expose]
def FASimilarity (A : NA.FinAcc S α) (x y : S) : Prop :=
  ∃ R, IsFASimulation A R ∧ R x y

/-- Mutual similarity (*simulation equivalence*) on an FA `A` (`main.tex:198, 202`). -/
@[expose]
def FASimulationEquiv (A : NA.FinAcc S α) (x y : S) : Prop :=
  FASimilarity A x y ∧ FASimilarity A y x

/-- Coarsest bisimulation relation (*bisimilarity*) on an FA `A` (`main.tex:200`). -/
@[expose]
def FABisimilarity (A : NA.FinAcc S α) (x y : S) : Prop :=
  ∃ R, IsFABisimulation A R ∧ R x y

/-- Characterization of `IsFABisimulation` via acceptance preservation and Cslib's
`IsHomBisimulation`. -/
theorem isFABisimulation_iff_lts {A : NA.FinAcc S α} {R : S → S → Prop} :
    IsFABisimulation A R ↔
      (∀ ⦃x y⦄, R x y → (x ∈ A.accept ↔ y ∈ A.accept)) ∧ IsHomBisimulation A.toLTS R := by
  constructor
  · rintro ⟨⟨hacc₁, hsim₁⟩, ⟨hacc₂, hsim₂⟩⟩
    exact ⟨fun x y hxy ↦ ⟨hacc₁ hxy, hacc₂ hxy⟩,
      IsBisimulation.isSimulation_iff.mpr ⟨hsim₁, hsim₂⟩⟩
  · rintro ⟨hacc, hbisim⟩
    obtain ⟨hsim₁, hsim₂⟩ := IsBisimulation.isSimulation_iff.mp hbisim
    exact ⟨⟨fun x y hxy hx ↦ (hacc hxy).mp hx, hsim₁⟩,
      ⟨fun x y hxy hx ↦ (hacc hxy).mpr hx, hsim₂⟩⟩

/-- Equality is an FA-simulation. -/
theorem isFASimulation_eq (A : NA.FinAcc S α) : IsFASimulation A Eq :=
  ⟨fun _ _ h ↦ h ▸ id, fun _ _ h _ s' htr ↦ ⟨s', h ▸ htr, rfl⟩⟩

/-- Equality is an FA-bisimulation. -/
theorem isFABisimulation_eq (A : NA.FinAcc S α) : IsFABisimulation A Eq :=
  ⟨isFASimulation_eq A, ⟨fun _ _ h ↦ h ▸ id, fun _ _ h _ s' htr ↦ ⟨s', h.symm ▸ htr, rfl⟩⟩⟩

/-- Relational composition of two FA-simulations is an FA-simulation. -/
theorem IsFASimulation.comp {A : NA.FinAcc S α} {R₁ R₂ : S → S → Prop}
    (h₁ : IsFASimulation A R₁) (h₂ : IsFASimulation A R₂) :
    IsFASimulation A (Relation.Comp R₁ R₂) :=
  ⟨fun _ _ ⟨_, hr₁, hr₂⟩ hx ↦ h₂.1 hr₂ (h₁.1 hr₁ hx), IsSimulation.comp R₁ R₂ h₁.2 h₂.2⟩

/-- The inverse of an FA-bisimulation is an FA-bisimulation. -/
theorem IsFABisimulation.swap {A : NA.FinAcc S α} {R : S → S → Prop}
    (h : IsFABisimulation A R) : IsFABisimulation A (Function.swap R) :=
  ⟨h.2, h.1⟩

/-- Relational composition of two FA-bisimulations is an FA-bisimulation. -/
theorem IsFABisimulation.comp {A : NA.FinAcc S α} {R₁ R₂ : S → S → Prop}
    (h₁ : IsFABisimulation A R₁) (h₂ : IsFABisimulation A R₂) :
    IsFABisimulation A (Relation.Comp R₁ R₂) := by
  refine ⟨h₁.1.comp h₂.1, ?_⟩
  have hswap : Function.swap (Relation.Comp R₁ R₂) =
      Relation.Comp (Function.swap R₂) (Function.swap R₁) := by
    funext x y
    exact propext ⟨fun ⟨z, hxz, hzy⟩ ↦ ⟨z, hzy, hxz⟩, fun ⟨z, hxz, hzy⟩ ↦ ⟨z, hzy, hxz⟩⟩
  rw [hswap]
  exact h₂.2.comp h₁.2

/-- Similarity is reflexive. -/
theorem FASimilarity.refl (A : NA.FinAcc S α) (x : S) : FASimilarity A x x :=
  ⟨Eq, isFASimulation_eq A, rfl⟩

/-- Similarity is transitive. -/
theorem FASimilarity.trans {A : NA.FinAcc S α} {x y z : S}
    (hxy : FASimilarity A x y) (hyz : FASimilarity A y z) : FASimilarity A x z := by
  rcases hxy with ⟨R₁, hR₁, h₁⟩
  rcases hyz with ⟨R₂, hR₂, h₂⟩
  exact ⟨Relation.Comp R₁ R₂, hR₁.comp hR₂, y, h₁, h₂⟩

/-- Similarity is itself an FA-simulation (hence the coarsest simulation relation,
`main.tex:200`). -/
theorem isFASimulation_faSimilarity (A : NA.FinAcc S α) :
    IsFASimulation A (FASimilarity A) := by
  refine ⟨?_, ?_⟩
  · rintro x y ⟨R, hR, hxy⟩ hx
    exact hR.1 hxy hx
  · rintro x y ⟨R, hR, hxy⟩ i x' htr
    obtain ⟨y', htr', hxy'⟩ := hR.2 hxy i x' htr
    exact ⟨y', htr', R, hR, hxy'⟩

/-- Every FA-simulation is contained in `FASimilarity A`. -/
theorem IsFASimulation.le_faSimilarity {A : NA.FinAcc S α} {R : S → S → Prop}
    (hR : IsFASimulation A R) ⦃x y : S⦄ (hxy : R x y) : FASimilarity A x y :=
  ⟨R, hR, hxy⟩

/-- Simulation equivalence is an equivalence relation. -/
theorem faSimulationEquiv_equivalence (A : NA.FinAcc S α) :
    Equivalence (FASimulationEquiv A) where
  refl x := ⟨FASimilarity.refl A x, FASimilarity.refl A x⟩
  symm h := ⟨h.2, h.1⟩
  trans h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Bisimilarity is itself an FA-bisimulation (hence the coarsest bisimulation relation,
`main.tex:200`). -/
theorem isFABisimulation_faBisimilarity (A : NA.FinAcc S α) :
    IsFABisimulation A (FABisimilarity A) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro x y ⟨R, hR, hxy⟩ hx
    exact hR.1.1 hxy hx
  · rintro x y ⟨R, hR, hxy⟩ i x' htr
    obtain ⟨y', htr', hxy'⟩ := hR.1.2 hxy i x' htr
    exact ⟨y', htr', R, hR, hxy'⟩
  · rintro x y ⟨R, hR, hxy⟩ hx
    exact hR.2.1 hxy hx
  · rintro x y ⟨R, hR, hxy⟩ i x' htr
    obtain ⟨y', htr', hxy'⟩ := hR.2.2 hxy i x' htr
    exact ⟨y', htr', R, hR, hxy'⟩

/-- Every FA-bisimulation is contained in `FABisimilarity A`. -/
theorem IsFABisimulation.le_faBisimilarity {A : NA.FinAcc S α} {R : S → S → Prop}
    (hR : IsFABisimulation A R) ⦃x y : S⦄ (hxy : R x y) : FABisimilarity A x y :=
  ⟨R, hR, hxy⟩

/-- Bisimilarity is an equivalence relation. -/
theorem faBisimilarity_equivalence (A : NA.FinAcc S α) :
    Equivalence (FABisimilarity A) where
  refl _ := ⟨Eq, isFABisimulation_eq A, rfl⟩
  symm := fun ⟨R, hR, hxy⟩ ↦ ⟨Function.swap R, hR.swap, hxy⟩
  trans := fun ⟨R₁, hR₁, h₁⟩ ⟨R₂, hR₂, h₂⟩ ↦ ⟨Relation.Comp R₁ R₂, hR₁.comp hR₂, _, h₁, h₂⟩

/-- Bisimilarity implies simulation equivalence (`main.tex:198`). -/
theorem faBisimilarity_le_faSimulationEquiv {A : NA.FinAcc S α} {x y : S}
    (h : FABisimilarity A x y) : FASimulationEquiv A x y := by
  rcases h with ⟨R, hR, hxy⟩
  exact ⟨⟨R, hR.1, hxy⟩, ⟨Function.swap R, hR.2, hxy⟩⟩

/-- Simulation implies language inclusion (`main.tex:201`): if `R` is an FA-simulation and
`R x y`, then `L(x) ≤ L(y)`. -/
theorem IsFASimulation.stateLang_le {A : NA.FinAcc S α} {R : S → S → Prop}
    (hR : IsFASimulation A R) {x y : S} (hxy : R x y) :
    stateLang A x ≤ stateLang A y := by
  intro w hw
  rcases mem_stateLang_iff.mp hw with ⟨x', hx'acc, hmtr⟩
  obtain ⟨y', hmtr', hrel'⟩ := hR.2.sim_trace hxy w x' hmtr
  exact mem_stateLang_iff.mpr ⟨y', hR.1 hrel' hx'acc, hmtr'⟩

/-- Similarity implies language inclusion (`main.tex:201, 463`). -/
theorem FASimilarity.stateLang_le {A : NA.FinAcc S α} {x y : S}
    (h : FASimilarity A x y) : stateLang A x ≤ stateLang A y :=
  (isFASimulation_faSimilarity A).stateLang_le h

/-- Simulation equivalence implies state language equivalence (`main.tex:201-202`). -/
theorem FASimulationEquiv.stateLang_eq {A : NA.FinAcc S α} {x y : S}
    (h : FASimulationEquiv A x y) : stateLang A x = stateLang A y :=
  le_antisymm h.1.stateLang_le h.2.stateLang_le

/-- Bisimulation implies state language equivalence (`main.tex:201`). -/
theorem IsFABisimulation.stateLang_eq {A : NA.FinAcc S α} {R : S → S → Prop}
    (hR : IsFABisimulation A R) {x y : S} (hxy : R x y) :
    stateLang A x = stateLang A y :=
  le_antisymm (hR.1.stateLang_le hxy) (hR.2.stateLang_le hxy)

/-- Bisimilarity implies state language equivalence (`main.tex:201`). -/
theorem FABisimilarity.stateLang_eq {A : NA.FinAcc S α} {x y : S}
    (h : FABisimilarity A x y) : stateLang A x = stateLang A y :=
  (isFABisimulation_faBisimilarity A).stateLang_eq h

/-- Concrete counterexample showing that bisimulation is strictly stricter than simulation
equivalence (`main.tex:198`): two states with identical simulation preorders yet distinct
branching structure. -/
theorem exists_faSimulationEquiv_not_faBisimilarity :
    ∃ (A : NA.FinAcc (Fin 5) Bool) (x y : Fin 5),
      FASimulationEquiv A x y ∧ ¬ FABisimilarity A x y := by
  let A : NA.FinAcc (Fin 5) Bool :=
    { Tr := fun s a t ↦
        (s = 0 ∧ a = false ∧ (t = 2 ∨ t = 3)) ∨
        (s = 1 ∧ a = false ∧ t = 2) ∨
        (s = 2 ∧ a = true ∧ t = 4)
      start := {0}
      accept := {4} }
  refine ⟨A, 0, 1, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨fun u v ↦ u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 3 ∧ v = 2), ⟨?_, ?_⟩,
      Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · rintro u v (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hu
      · exact hu
      · exact ((by simp [A] at hu : False)).elim
      · exact ((by simp [A] at hu : False)).elim
    · rintro u v (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) a u' htr
      · exact ⟨u', htr, Or.inl rfl⟩
      · rcases htr with ⟨_, rfl, rfl | rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
        · exact ⟨2, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), Or.inl rfl⟩
        · exact ⟨2, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
        · exact ((by decide : (0 : Fin 5) ≠ 1) h).elim
        · exact ((by decide : (0 : Fin 5) ≠ 2) h).elim
      · rcases htr with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;>
          exact ((by decide : (3 : Fin 5) ≠ _) h).elim
  · refine ⟨fun u v ↦ u = v ∨ (u = 1 ∧ v = 0), ⟨?_, ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro u v (rfl | ⟨rfl, rfl⟩) hu
      · exact hu
      · exact ((by simp [A] at hu : False)).elim
    · rintro u v (rfl | ⟨rfl, rfl⟩) a u' htr
      · exact ⟨u', htr, Or.inl rfl⟩
      · rcases htr with ⟨h, _, _⟩ | ⟨_, rfl, rfl⟩ | ⟨h, _, _⟩
        · exact ((by decide : (1 : Fin 5) ≠ 0) h).elim
        · exact ⟨2, Or.inl ⟨rfl, rfl, Or.inl rfl⟩, Or.inl rfl⟩
        · exact ((by decide : (1 : Fin 5) ≠ 2) h).elim
  · rintro ⟨R, hR, h01⟩
    obtain ⟨v, h1v, hR3v⟩ := hR.1.2 h01 false 3 (Or.inl ⟨rfl, rfl, Or.inr rfl⟩)
    have hv2 : v = 2 := by
      rcases h1v with ⟨h, _, _⟩ | ⟨_, _, hv⟩ | ⟨h, _, _⟩
      · exact ((by decide : (1 : Fin 5) ≠ 0) h).elim
      · exact hv
      · exact ((by decide : (1 : Fin 5) ≠ 2) h).elim
    subst hv2
    obtain ⟨w, h3w, _⟩ := hR.2.2 hR3v true 4 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    rcases h3w with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;>
      exact ((by decide : (3 : Fin 5) ≠ _) h).elim

end SimulationAndBisimulation

section QuotientAndTrimming

variable {S α : Type*}

/-- Quotient of an NFA `A` by a setoid `eqv` on its states (`main.tex:202, 492`). -/
@[expose]
def quotientNA (A : NA.FinAcc S α) (eqv : Setoid S) : NA.FinAcc (Quotient eqv) α where
  Tr q₁ i q₂ := ∃ s₁ s₂, Quotient.mk eqv s₁ = q₁ ∧ Quotient.mk eqv s₂ = q₂ ∧ A.Tr s₁ i s₂
  start := {q | ∃ s ∈ A.start, Quotient.mk eqv s = q}
  accept := {q | ∃ s ∈ A.accept, Quotient.mk eqv s = q}

private lemma quotientNA_mtr_of_mtr (A : NA.FinAcc S α) (eqv : Setoid S)
    {s t : S} {w : List α} (h : A.MTr s w t) :
    (quotientNA A eqv).MTr ⟦s⟧ w ⟦t⟧ := by
  induction h with
  | refl => exact MTr.refl
  | stepL htr _ ih => exact MTr.stepL ⟨_, _, rfl, rfl, htr⟩ ih

private lemma stateLang_quotientNA_eq (A : NA.FinAcc S α) (eqv : Setoid S)
    (href : ∀ ⦃x y : S⦄, eqv.r x y → stateLang A x = stateLang A y) (s : S) :
    stateLang (quotientNA A eqv) ⟦s⟧ = stateLang A s := by
  ext w
  constructor
  · intro hw
    induction w generalizing s with
    | nil =>
      rcases nil_mem_stateLang_iff.mp hw with ⟨f, hf, hfq⟩
      have heq : eqv.r f s := Quotient.exact hfq
      exact nil_mem_stateLang_iff.mpr
        (nil_mem_stateLang_iff.mp (href heq ▸ nil_mem_stateLang_iff.mpr hf))
    | cons i xs ih =>
      rcases cons_mem_stateLang_iff.mp hw with ⟨q', ⟨s₁, s₂, hs₁, hs₂, htr⟩, hxs⟩
      have hxs' : xs ∈ stateLang (quotientNA A eqv) ⟦s₂⟧ := hs₂ ▸ hxs
      have hxs₂ : xs ∈ stateLang A s₂ := ih s₂ hxs'
      have hmem₁ : (i :: xs) ∈ stateLang A s₁ := cons_mem_stateLang_iff.mpr ⟨s₂, htr, hxs₂⟩
      exact (href (Quotient.exact hs₁)) ▸ hmem₁
  · intro hw
    rcases mem_stateLang_iff.mp hw with ⟨t, htacc, hmtr⟩
    exact mem_stateLang_iff.mpr ⟨⟦t⟧, ⟨t, htacc, rfl⟩, quotientNA_mtr_of_mtr A eqv hmtr⟩

/-- Quotienting an NFA by any equivalence relation refining state-language equivalence preserves
the accepted language (`main.tex:202`). -/
theorem quotientNA_language_eq (A : NA.FinAcc S α) (eqv : Setoid S)
    (href : ∀ ⦃x y : S⦄, eqv.r x y → stateLang A x = stateLang A y) :
    language (quotientNA A eqv) = language A := by
  ext w
  simp only [language_eq_metastateLang_start, mem_metastateLang_iff_exists]
  constructor
  · rintro ⟨q, ⟨s, hs, rfl⟩, hw⟩
    exact ⟨s, hs, (stateLang_quotientNA_eq A eqv href s) ▸ hw⟩
  · rintro ⟨s, hs, hw⟩
    exact ⟨⟦s⟧, ⟨s, hs, rfl⟩, (stateLang_quotientNA_eq A eqv href s).symm ▸ hw⟩

/-- Setoid induced by FA bisimilarity on `A`. -/
@[expose]
def bisimSetoid (A : NA.FinAcc S α) : Setoid S where
  r := FABisimilarity A
  iseqv := faBisimilarity_equivalence A

/-- Setoid induced by FA simulation equivalence on `A`. -/
@[expose]
def simEquivSetoid (A : NA.FinAcc S α) : Setoid S where
  r := FASimulationEquiv A
  iseqv := faSimulationEquiv_equivalence A

/-- Quotienting an NFA by bisimilarity preserves its language (`main.tex:202`). -/
theorem quotientNA_bisim_language_eq (A : NA.FinAcc S α) :
    language (quotientNA A (bisimSetoid A)) = language A :=
  quotientNA_language_eq A (bisimSetoid A) (fun _ _ h ↦ h.stateLang_eq)

/-- Quotienting an NFA by simulation equivalence preserves its language (`main.tex:202, 492`). -/
theorem quotientNA_simEquiv_language_eq (A : NA.FinAcc S α) :
    language (quotientNA A (simEquivSetoid A)) = language A :=
  quotientNA_language_eq A (simEquivSetoid A) (fun _ _ h ↦ h.stateLang_eq)

/-- Characterization of similarity on the simulation-equivalence quotient of `A`:
`⟦x⟧ ≤ ⟦y⟧` in `A / ≤≥` iff `x ≤ y` in `A`. -/
theorem faSimilarity_simQuotient_iff (A : NA.FinAcc S α) (x y : S) :
    FASimilarity (quotientNA A (simEquivSetoid A)) ⟦x⟧ ⟦y⟧ ↔ FASimilarity A x y := by
  let eqv := simEquivSetoid A
  let Q := quotientNA A eqv
  let Rlift : Quotient eqv → Quotient eqv → Prop :=
    Quotient.lift₂ (FASimilarity A) (fun a₁ b₁ a₂ b₂ ha hb ↦
      propext ⟨fun h ↦ ha.2.trans (h.trans hb.1), fun h ↦ ha.1.trans (h.trans hb.2)⟩)
  have hRlift : IsFASimulation Q Rlift := by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ hrel hacc
      induction q₁ using Quotient.inductionOn with | h a =>
      induction q₂ using Quotient.inductionOn with | h b =>
      rcases hacc with ⟨a', ha'acc, ha'q⟩
      have ha'a : FASimulationEquiv A a' a := Quotient.exact ha'q
      have hsim : FASimilarity A a' b := ha'a.1.trans hrel
      exact ⟨b, (isFASimulation_faSimilarity A).1 hsim ha'acc, rfl⟩
    · intro q₁ q₂ hrel i q₁' htr
      induction q₁ using Quotient.inductionOn with | h a =>
      induction q₂ using Quotient.inductionOn with | h b =>
      induction q₁' using Quotient.inductionOn with | h c =>
      rcases htr with ⟨a', c', ha'q, hc'q, htr'⟩
      have ha'b : FASimilarity A a' b := (Quotient.exact ha'q).1.trans hrel
      obtain ⟨d, hbd, hc'd⟩ := (isFASimulation_faSimilarity A).2 ha'b i c' htr'
      have hcd : FASimilarity A c d := (Quotient.exact hc'q).2.trans hc'd
      exact ⟨⟦d⟧, ⟨b, d, rfl, rfl, hbd⟩, hcd⟩
  constructor
  · intro hsimQ
    let Rpull : S → S → Prop := fun a b ↦ FASimilarity Q ⟦a⟧ ⟦b⟧
    have hRpull : IsFASimulation A Rpull := by
      refine ⟨?_, ?_⟩
      · intro a b hab haacc
        have hqb : ⟦b⟧ ∈ Q.accept := (isFASimulation_faSimilarity Q).1 hab ⟨a, haacc, rfl⟩
        rcases hqb with ⟨b', hb'acc, hb'q⟩
        exact (isFASimulation_faSimilarity A).1 (Quotient.exact hb'q).1 hb'acc
      · intro a b hab i a' htr
        obtain ⟨q', htrQ, hrel'⟩ :=
          (isFASimulation_faSimilarity Q).2 hab i ⟦a'⟧ ⟨a, a', rfl, rfl, htr⟩
        rcases htrQ with ⟨b', w', hb'q, hw'q, htr'⟩
        have hb'b : FASimilarity A b' b := (Quotient.exact hb'q).1
        obtain ⟨w'', hbw'', hw'w''⟩ := (isFASimulation_faSimilarity A).2 hb'b i w' htr'
        have hrel'' : FASimilarity Q ⟦w'⟧ ⟦w''⟧ := hRlift.le_faSimilarity hw'w''
        have hfinal : FASimilarity Q ⟦a'⟧ ⟦w''⟧ :=
          (hw'q ▸ hrel').trans hrel''
        exact ⟨w'', hbw'', hfinal⟩
    exact hRpull.le_faSimilarity hsimQ
  · intro hxy
    exact hRlift.le_faSimilarity hxy

/-- After quotienting by simulation equivalence, similarity is antisymmetric (hence a genuine
partial order, avoiding cyclic subset inclusions and tie-breaking; `main.tex:492-493`). -/
theorem faSimilarity_simQuotient_antisymm (A : NA.FinAcc S α)
    {q₁ q₂ : Quotient (simEquivSetoid A)}
    (h₁ : FASimilarity (quotientNA A (simEquivSetoid A)) q₁ q₂)
    (h₂ : FASimilarity (quotientNA A (simEquivSetoid A)) q₂ q₁) : q₁ = q₂ := by
  induction q₁ using Quotient.inductionOn with | h x =>
  induction q₂ using Quotient.inductionOn with | h y =>
  exact Quotient.sound ⟨(faSimilarity_simQuotient_iff A x y).mp h₁,
    (faSimilarity_simQuotient_iff A y x).mp h₂⟩

/-- On a total DFA `M : DA.FinAcc S α`, bisimilarity coincides with state-language equivalence
(`main.tex:203`). -/
theorem da_faBisimilarity_iff_stateLang_eq (M : DA.FinAcc S α) (s₁ s₂ : S) :
    FABisimilarity M.toNAFinAcc s₁ s₂ ↔
      stateLang M.toNAFinAcc s₁ = stateLang M.toNAFinAcc s₂ := by
  constructor
  · exact FABisimilarity.stateLang_eq
  · intro hEq
    refine ⟨fun x y ↦ stateLang M.toNAFinAcc x = stateLang M.toNAFinAcc y, ?_, hEq⟩
    have hsim : IsFASimulation M.toNAFinAcc
        (fun x y ↦ stateLang M.toNAFinAcc x = stateLang M.toNAFinAcc y) := by
      refine ⟨?_, ?_⟩
      · intro x y hxy hx
        exact nil_mem_stateLang_iff.mp (hxy ▸ nil_mem_stateLang_iff.mpr hx)
      · intro x y hxy i x' htr
        change M.tr x i = x' at htr
        subst htr
        refine ⟨M.tr y i, rfl, ?_⟩
        ext w
        have hstep : (i :: w) ∈ stateLang M.toNAFinAcc x ↔ (i :: w) ∈ stateLang M.toNAFinAcc y := by
          rw [hxy]
        rw [mem_stateLang_daFinAcc, mem_stateLang_daFinAcc] at hstep ⊢
        exact hstep
    refine ⟨hsim, ⟨fun x y hxy hx ↦ hsim.1 hxy.symm hx, fun x y hxy i x' htr ↦ ?_⟩⟩
    obtain ⟨y', htr', hrel'⟩ := hsim.2 hxy.symm i x' htr
    exact ⟨y', htr', hrel'.symm⟩

/-- The bisimulation-quotient total DFA of a total DFA `M : DA.FinAcc S α`. -/
@[expose]
def daBisimQuotient (M : DA.FinAcc S α) :
    DA.FinAcc (Quotient (bisimSetoid M.toNAFinAcc)) α where
  tr q i := Quotient.lift (fun s ↦ ⟦M.tr s i⟧) (fun s₁ s₂ h ↦ by
    apply Quotient.sound
    change FABisimilarity M.toNAFinAcc s₁ s₂ at h
    change FABisimilarity M.toNAFinAcc (M.tr s₁ i) (M.tr s₂ i)
    rw [da_faBisimilarity_iff_stateLang_eq] at h ⊢
    ext w
    have hstep : (i :: w) ∈ stateLang M.toNAFinAcc s₁ ↔ (i :: w) ∈ stateLang M.toNAFinAcc s₂ := by
      rw [h]
    rw [mem_stateLang_daFinAcc, mem_stateLang_daFinAcc] at hstep ⊢
    exact hstep) q
  start := ⟦M.start⟧
  accept := {q | ∃ s ∈ M.accept, Quotient.mk (bisimSetoid M.toNAFinAcc) s = q}

/-- Evaluating `daBisimQuotient M` commutes with the quotient projection. -/
theorem daBisimQuotient_mtr (M : DA.FinAcc S α) (s : S) (w : List α) :
    (daBisimQuotient M).mtr ⟦s⟧ w = ⟦M.mtr s w⟧ := by
  induction w generalizing s with
  | nil => rfl
  | cons i xs ih => exact ih (M.tr s i)

/-- The bisimulation quotient of a total DFA accepts the same language as `M`. -/
theorem daBisimQuotient_language_eq (M : DA.FinAcc S α) :
    language (daBisimQuotient M) = language M := by
  ext w
  simp only [Acceptor.mem_language, Acceptor.Accepts]
  change (daBisimQuotient M).mtr ⟦M.start⟧ w ∈ (daBisimQuotient M).accept ↔
    M.mtr M.start w ∈ M.accept
  rw [daBisimQuotient_mtr]
  constructor
  · rintro ⟨s, hs, hsq⟩
    have hlang := (da_faBisimilarity_iff_stateLang_eq M s (M.mtr M.start w)).mp (Quotient.exact hsq)
    have hmem : [] ∈ stateLang M.toNAFinAcc s := (mem_stateLang_daFinAcc M s []).mpr hs
    rw [hlang] at hmem
    exact (mem_stateLang_daFinAcc M (M.mtr M.start w) []).mp hmem
  · intro h
    exact ⟨M.mtr M.start w, h, rfl⟩

/-- For any reachable finite total DFA `M`, bisimulation quotienting coincides with minimization:
`daBisimQuotient M` is a minimal DFA for `language M` (`main.tex:203`). -/
theorem da_bisimQuotient_isMinimal {α State : Type} [Finite State]
    (M : DA.FinAcc State α) (hreach : ∀ s : State, ∃ w : List α, M.mtr M.start w = s) :
    (daBisimQuotient M).IsMinimalAutomaton (language M) := by
  refine ⟨daBisimQuotient_language_eq M, ?_⟩
  let Q := Quotient (bisimSetoid M.toNAFinAcc)
  have hQfin : Finite Q := Quotient.finite _
  have hle : Nat.card (language M).NerodeQuotient ≤ Nat.card Q := by
    rw [← daBisimQuotient_language_eq M]
    exact Language.dfa_num_state_min (M := daBisimQuotient M)
  classical
  let witness : State → List α := fun s ↦ Classical.choose (hreach s)
  have hwitness : ∀ s, M.mtr M.start (witness s) = s := fun s ↦ Classical.choose_spec (hreach s)
  let f : Q → (language M).NerodeQuotient :=
    Quotient.lift (fun s ↦ ⟦witness s⟧) (fun s₁ s₂ h ↦ by
      apply Quotient.sound
      change ((language M).NerodeCongruence).r (witness s₁) (witness s₂)
      rw [Language.da_nerodeCongruence_iff M, hwitness s₁, hwitness s₂]
      change FABisimilarity M.toNAFinAcc s₁ s₂ at h
      have hlang := (da_faBisimilarity_iff_stateLang_eq M s₁ s₂).mp h
      intro z
      have hz : z ∈ stateLang M.toNAFinAcc s₁ ↔ z ∈ stateLang M.toNAFinAcc s₂ := by rw [hlang]
      rwa [mem_stateLang_daFinAcc, mem_stateLang_daFinAcc] at hz)
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ hEq
    induction q₁ using Quotient.inductionOn with | h s₁ =>
    induction q₂ using Quotient.inductionOn with | h s₂ =>
    apply Quotient.sound
    change FABisimilarity M.toNAFinAcc s₁ s₂
    rw [da_faBisimilarity_iff_stateLang_eq]
    have hner : ((language M).NerodeCongruence).r (witness s₁) (witness s₂) := Quotient.exact hEq
    rw [Language.da_nerodeCongruence_iff M, hwitness s₁, hwitness s₂] at hner
    ext z
    rw [mem_stateLang_daFinAcc, mem_stateLang_daFinAcc]
    exact hner z
  have hge : Nat.card Q ≤ Nat.card (language M).NerodeQuotient := by
    have hreg : (language M).IsRegular :=
      Cslib.Language.IsRegular.iff_dfa.mpr ⟨State, ‹Finite State›, M, rfl⟩
    have : Finite (language M).NerodeQuotient := Language.IsRegular.finite_nerodeQuotient hreg
    exact Nat.card_le_card_of_injective f hf_inj
  exact le_antisymm hge hle

/-- Predicate for states that are both accessible (reachable from `A.start`) and co-accessible
(can reach `A.accept`), matching trimming in Section 5.1.2 (`main.tex:547-548`). -/
@[expose]
def IsTrimState (A : NA.FinAcc S α) (s : S) : Prop :=
  (∃ s₀ ∈ A.start, ∃ u : List α, A.MTr s₀ u s) ∧
  (∃ f ∈ A.accept, ∃ v : List α, A.MTr s v f)

/-- The trimmed NFA obtained by restricting `A` to accessible and co-accessible states
(`main.tex:547-548`). -/
@[expose]
def trimNA (A : NA.FinAcc S α) : NA.FinAcc {s : S // IsTrimState A s} α where
  Tr s i t := A.Tr s.val i t.val
  start := {s | s.val ∈ A.start}
  accept := {s | s.val ∈ A.accept}

private lemma trimNA_mtr_of_mtr {A : NA.FinAcc S α} {s t : S} {w : List α}
    (hreach : ∃ s₀ ∈ A.start, ∃ u : List α, A.MTr s₀ u s)
    (hco : ∃ f ∈ A.accept, ∃ v : List α, A.MTr t v f)
    (hmtr : A.MTr s w t) :
    (trimNA A).MTr ⟨s, hreach, by
      rcases hco with ⟨f, hf, v, hv⟩
      exact ⟨f, hf, w ++ v, LTS.MTr.comp A.toLTS hmtr hv⟩⟩
      w ⟨t, by
      rcases hreach with ⟨s₀, hs₀, u, hu⟩
      exact ⟨s₀, hs₀, u ++ w, LTS.MTr.comp A.toLTS hu hmtr⟩, hco⟩ := by
  induction hmtr with
  | refl => exact MTr.refl
  | @stepL a i b xs c htr hrest ih =>
    have hreach_b : ∃ s₀ ∈ A.start, ∃ u : List α, A.MTr s₀ u b := by
      rcases hreach with ⟨s₀, hs₀, u, hu⟩
      exact ⟨s₀, hs₀, u ++ [i], LTS.MTr.stepR A.toLTS hu htr⟩
    have hco_b : ∃ f ∈ A.accept, ∃ v : List α, A.MTr b v f := by
      rcases hco with ⟨f, hf, v, hv⟩
      exact ⟨f, hf, xs ++ v, LTS.MTr.comp A.toLTS hrest hv⟩
    exact MTr.stepL (lts := (trimNA A).toLTS) (s2 := ⟨b, hreach_b, hco_b⟩) htr (ih hreach_b hco)

private lemma mtr_of_trimNA_mtr {A : NA.FinAcc S α}
    {s t : {x : S // IsTrimState A x}} {w : List α}
    (hmtr : (trimNA A).MTr s w t) : A.MTr s.val w t.val := by
  induction hmtr with
  | refl => exact MTr.refl
  | stepL htr _ ih => exact MTr.stepL htr ih

/-- Trimming an NFA (removing non-accessible and non-co-accessible states) preserves the accepted
language (`main.tex:547-548`). -/
theorem trimNA_language_eq (A : NA.FinAcc S α) :
    language (trimNA A) = language A := by
  ext w
  simp only [Acceptor.mem_language, Acceptor.Accepts]
  constructor
  · rintro ⟨s, hs, t, ht, hmtr⟩
    exact ⟨s.val, hs, t.val, ht, mtr_of_trimNA_mtr hmtr⟩
  · rintro ⟨s, hs, t, ht, hmtr⟩
    have hreach : ∃ s₀ ∈ A.start, ∃ u : List α, A.MTr s₀ u s := ⟨s, hs, [], MTr.refl⟩
    have hco : ∃ f ∈ A.accept, ∃ v : List α, A.MTr t v f := ⟨t, ht, [], MTr.refl⟩
    exact ⟨_, hs, _, ht, trimNA_mtr_of_mtr hreach hco hmtr⟩

end QuotientAndTrimming

end Papers.arxiv_2505_10319
