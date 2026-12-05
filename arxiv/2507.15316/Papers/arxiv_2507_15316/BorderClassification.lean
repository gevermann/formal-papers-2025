module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Nagy, "A Myhill-Nerode Type
   Characterization of 2detLIN Languages", arXiv:2507.15316, https://arxiv.org/abs/2507.15316,
   DOI: https://doi.org/10.4204/EPTCS.422.6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15316.LinearAutomata

import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Border Classifications and the Main Characterization Theorems

This module formalizes Section 3 and the main border-classification theorems of Section 4 of
Benedek Nagy, *A Myhill-Nerode Type Characterization of 2detLIN Languages*
(`arXiv:2507.15316`, DOI `10.4204/EPTCS.422.6`):

- **Lemma 2 (`lem:pseudoBC`, `main.tex:323-328`)**: merging equivalent classes of a pseudo BC
  yields a BC on the same presus with index at most the number of classes in the pseudo BC
  (`mergePseudoBC`, `lem_pseudoBC`).
- **Algorithm 1 (`main.tex:360-394`)**, **Claim 1 (`main.tex:415-418`)**, and
  **Claim 2 (`main.tex:427-430`)**: breadth-first construction of the complete, crossing-free
  finite pseudo BC induced by a complete deterministic linear automaton.
- **Claim 3 (`main.tex:462-463`)** and **Claim 4 (`main.tex:471-473`)**: one-step extension
  and uniform head direction in complete crossing-free (pseudo) BCs.
- **Theorem 1 (`thm:1`, `main.tex:344-528`)**: `L` is in `2detLIN` if and only if `L` has a
  complete, crossing-free BC of finite index (`thm_1`), together with explicit state/index
  bounds (`main.tex:530-533`).
- **Theorem 2 (`thm:MN2`, `main.tex:677-690`)**: every `2detLIN` language admits a complete
  crossing-free finite BC and an accepting complete deterministic linear automaton with at
  most two states (one left-moving, one right-moving) per equivalence class (`thm_MN2`),
  together with the exact head-consistency hypothesis (`thm_MN2_of_headConsistent_bc`) and
  the counterexample showing that an arbitrary BC need not be matched by a 2-state-per-class
  automaton (`thm_MN2_arbitrary_BC_counterexample`).
- **Proposition 3 (`prop:complem`, `main.tex:755-762`)**: complementation preserves all
  (pseudo) BCs and Algorithm 1 classes.
-/

public section

namespace Papers.arxiv_2507_15316

universe u v

/-! ### Lemma 2 (`lem:pseudoBC`, `main.tex:323-328`) -/

/-- Merge equivalent classes of a family `Ω` of presu sets with respect to `L` into
a true border classification on the exact same set of presus (`main.tex:294,323-328`). -/
def mergePseudoBC {T : Type u} (L : Language T) (Ω : Set (Set (Presu T))) :
    Set (Set (Presu T)) :=
  { E | ∃ p ∈ bcPresus Ω, E = { p' ∈ bcPresus Ω | PresuEquiv L p p' } }

/-- Membership characterization for `mergePseudoBC`. -/
theorem mem_mergePseudoBC_iff {T : Type u} (L : Language T) (Ω : Set (Set (Presu T)))
    (E : Set (Presu T)) :
    E ∈ mergePseudoBC L Ω ↔ ∃ p ∈ bcPresus Ω, E = { p' ∈ bcPresus Ω | PresuEquiv L p p' } := by
  rfl

/-- Merging preserves the exact set of contained presus. -/
theorem bcPresus_mergePseudoBC {T : Type u} (L : Language T) (Ω : Set (Set (Presu T))) :
    bcPresus (mergePseudoBC L Ω) = bcPresus Ω := by
  ext p
  rw [mem_bcPresus_iff]
  constructor
  · rintro ⟨E, ⟨q, _, rfl⟩, hp, _⟩
    exact hp
  · intro hp
    exact ⟨{ p' ∈ bcPresus Ω | PresuEquiv L p p' }, ⟨p, hp, rfl⟩, hp, presuEquiv_refl L p⟩

/-- `mergePseudoBC L Ω` is always a border classification for `L`. -/
theorem isBC_mergePseudoBC {T : Type u} (L : Language T) (Ω : Set (Set (Presu T))) :
    IsBC L (mergePseudoBC L Ω) := by
  rw [isBC_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro E ⟨p, hp, rfl⟩
    exact ⟨p, hp, presuEquiv_refl L p⟩
  · rintro E ⟨p, _, rfl⟩ p₁ ⟨_, hp₁⟩ p₂ ⟨_, hp₂⟩
    exact presuEquiv_trans (presuEquiv_symm hp₁) hp₂
  · rintro E₁ ⟨p₁, hp₁, rfl⟩ E₂ ⟨p₂, hp₂, rfl⟩ hne q₁ ⟨_, hq₁⟩ q₂ ⟨_, hq₂⟩ heq
    apply hne
    ext r
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro _
    have hp₁₂ : PresuEquiv L p₁ p₂ :=
      presuEquiv_trans (presuEquiv_trans hq₁ heq) (presuEquiv_symm hq₂)
    exact ⟨fun hr ↦ presuEquiv_trans (presuEquiv_symm hp₁₂) hr,
      fun hr ↦ presuEquiv_trans hp₁₂ hr⟩

/-- Merging preserves completeness (`main.tex:438`). -/
theorem isCompleteBC_mergePseudoBC_iff {T : Type u} (L : Language T) (Ω : Set (Set (Presu T))) :
    IsCompleteBC (mergePseudoBC L Ω) ↔ IsCompleteBC Ω := by
  rw [isCompleteBC_iff, isCompleteBC_iff, bcPresus_mergePseudoBC]

/-- Merging preserves crossing-freeness (`main.tex:438`). -/
theorem hasCrossingPair_mergePseudoBC_iff {T : Type u} (L : Language T)
    (Ω : Set (Set (Presu T))) :
    HasCrossingPair (mergePseudoBC L Ω) ↔ HasCrossingPair Ω := by
  rw [hasCrossingPair_iff, hasCrossingPair_iff, bcPresus_mergePseudoBC]

/-- There is a surjection from the classes of a pseudo BC `Ω` onto `mergePseudoBC L Ω`. -/
theorem exists_surjOn_mergePseudoBC {T : Type u} {L : Language T} {Ω : Set (Set (Presu T))}
    (h : IsPseudoBC L Ω) :
    ∃ f : Set (Presu T) → Set (Presu T), Set.SurjOn f Ω (mergePseudoBC L Ω) := by
  classical
  rw [isPseudoBC_iff] at h
  let f : Set (Presu T) → Set (Presu T) := fun C ↦
    if hC : C.Nonempty then { p' ∈ bcPresus Ω | PresuEquiv L hC.some p' } else ∅
  refine ⟨f, ?_⟩
  rintro E ⟨p, hp, rfl⟩
  rw [mem_bcPresus_iff] at hp
  obtain ⟨C, hCΩ, hpC⟩ := hp
  refine ⟨C, hCΩ, ?_⟩
  have hne : C.Nonempty := ⟨p, hpC⟩
  dsimp only [f]
  split_ifs
  have heq : PresuEquiv L hne.some p := h.2.2 C hCΩ hne.some hne.some_mem p hpC
  ext r
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  exact ⟨fun hr ↦ presuEquiv_trans (presuEquiv_symm heq) hr,
    fun hr ↦ presuEquiv_trans heq hr⟩

/-- **Lemma 2 (`lem:pseudoBC`, `main.tex:323-328`)**: given any pseudo BC `Ω` for `L`,
there is a BC `Ω'` for `L` on the same presus (preserving completeness and crossing-freeness)
whose cardinality is at most that of `Ω`; in particular, if `Ω` is finite, then `Ω'` is
finite with `bcIndex Ω' ≤ bcIndex Ω`. -/
theorem lem_pseudoBC {T : Type u} {L : Language T} {Ω : Set (Set (Presu T))}
    (h : IsPseudoBC L Ω) :
    ∃ Ω' : Set (Set (Presu T)),
      IsBC L Ω' ∧
      bcPresus Ω' = bcPresus Ω ∧
      (IsCompleteBC Ω → IsCompleteBC Ω') ∧
      (¬ HasCrossingPair Ω → ¬ HasCrossingPair Ω') ∧
      (Ω.Finite → Ω'.Finite ∧ bcIndex Ω' ≤ bcIndex Ω) := by
  refine ⟨mergePseudoBC L Ω, isBC_mergePseudoBC L Ω, bcPresus_mergePseudoBC L Ω,
    (isCompleteBC_mergePseudoBC_iff L Ω).mpr,
    fun hnc hc ↦ hnc ((hasCrossingPair_mergePseudoBC_iff L Ω).mp hc), ?_⟩
  intro hfin
  obtain ⟨f, hsurj⟩ := exists_surjOn_mergePseudoBC h
  have hsub : mergePseudoBC L Ω ⊆ f '' Ω := hsurj
  have hfin' : (mergePseudoBC L Ω).Finite := (hfin.image f).subset hsub
  refine ⟨hfin', ?_⟩
  rw [bcIndex_eq_ncard, bcIndex_eq_ncard]
  exact (Set.ncard_le_ncard hsub (hfin.image f)).trans (Set.ncard_image_le hfin)

/-! ### Algorithm 1 (`main.tex:360-394`), Claim 1, and Claim 2 -/

/-- One breadth-first level of Algorithm 1 (`main.tex:360-394`): `algo1Level A k q` is the
set of presus `(u, v)` of total length `k` assigned to state `q` after `k` iterations. -/
def algo1Level {Q : Type v} {T : Type u} (A : LinearAutomaton Q T) :
    ℕ → Q → Set (Presu T)
  | 0, q => { p | q = A.start ∧ p = ([], []) }
  | k + 1, q =>
    { p | ∃ (qi : Q) (u v : List T) (a : T),
        (u, v) ∈ algo1Level A k qi ∧ q ∈ A.stepLeft qi a ∧ p = (u ++ [a], v) } ∪
    { p | ∃ (qi : Q) (u v : List T) (a : T),
        (u, v) ∈ algo1Level A k qi ∧ q ∈ A.stepRight qi a ∧ p = (u, a :: v) }

/-- The class `C_q` of presus assigned to state `q` by Algorithm 1 (`main.tex:360-394`). -/
def algo1Class {Q : Type v} {T : Type u} (A : LinearAutomaton Q T) (q : Q) : Set (Presu T) :=
  ⋃ k : ℕ, algo1Level A k q

/-- The family of nonempty classes produced by Algorithm 1 (`main.tex:360-394`). -/
def algo1PseudoBC {Q : Type v} {T : Type u} (A : LinearAutomaton Q T) : Set (Set (Presu T)) :=
  { C | ∃ q : Q, C = algo1Class A q ∧ C.Nonempty }

/-- Membership in level `0` of Algorithm 1. -/
theorem mem_algo1Level_zero_iff {Q : Type v} {T : Type u} (A : LinearAutomaton Q T)
    (q : Q) (p : Presu T) :
    p ∈ algo1Level A 0 q ↔ q = A.start ∧ p = ([], []) := by
  rfl

/-- Membership in level `k + 1` of Algorithm 1. -/
theorem mem_algo1Level_succ_iff {Q : Type v} {T : Type u} (A : LinearAutomaton Q T)
    (k : ℕ) (q : Q) (p : Presu T) :
    p ∈ algo1Level A (k + 1) q ↔
      (∃ (qi : Q) (u v : List T) (a : T),
        (u, v) ∈ algo1Level A k qi ∧ q ∈ A.stepLeft qi a ∧ p = (u ++ [a], v)) ∨
      (∃ (qi : Q) (u v : List T) (a : T),
        (u, v) ∈ algo1Level A k qi ∧ q ∈ A.stepRight qi a ∧ p = (u, a :: v)) := by
  rfl

/-- Membership of a class `C` in `algo1PseudoBC A`. -/
theorem mem_algo1PseudoBC_iff {Q : Type v} {T : Type u} (A : LinearAutomaton Q T)
    (C : Set (Presu T)) :
    C ∈ algo1PseudoBC A ↔ ∃ q : Q, C = algo1Class A q ∧ C.Nonempty := by
  rfl

private theorem traceSteps_cases_last {Q : Type v} {T : Type u} {A : LinearAutomaton Q T}
    {q₀ q : Q} {w u v : List T} (ht : A.TraceSteps q₀ w q [] u v)
    (hpos : 0 < u.length + v.length) :
    (∃ (u' : List T) (a : T) (qi : Q),
      u = u' ++ [a] ∧ A.TraceSteps q₀ (u' ++ v) qi [] u' v ∧ q ∈ A.stepLeft qi a) ∨
    (∃ (v' : List T) (a : T) (qi : Q),
      v = a :: v' ∧ A.TraceSteps q₀ (u ++ v') qi [] u v' ∧ q ∈ A.stepRight qi a) := by
  generalize hnil : ([] : List T) = r at ht
  induction ht with
  | refl =>
    simp at hpos
  | @leftStep q₁ q' q₂ b w₁ w₂ u₁ v₁ ha hrest ih =>
    subst hnil
    by_cases h0 : u₁.length + v₁.length = 0
    · have hu₁ : u₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv₁ : v₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu₁ hv₁
      have hw₁ : w₁ = [] := by simpa using hrest.word_eq_of_nil
      subst hw₁
      have hqeq : q' = q₂ := ((A.steps_nil_iff).mp hrest.toSteps).1
      subst hqeq
      exact Or.inl ⟨[], b, q₁, rfl, LinearAutomaton.TraceSteps.refl q₁ [], ha⟩
    · rcases ih (by omega) rfl with ⟨u', a, qi, rfl, htr, hmem⟩ | ⟨v', a, qi, rfl, htr, hmem⟩
      · exact Or.inl ⟨b :: u', a, qi, rfl,
          LinearAutomaton.TraceSteps.leftStep ha htr, hmem⟩
      · exact Or.inr ⟨v', a, qi, rfl,
          LinearAutomaton.TraceSteps.leftStep ha htr, hmem⟩
  | @rightStep q₁ q' q₂ b w₁ w₂ u₁ v₁ ha hrest ih =>
    subst hnil
    by_cases h0 : u₁.length + v₁.length = 0
    · have hu₁ : u₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv₁ : v₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu₁ hv₁
      have hw₁ : w₁ = [] := by simpa using hrest.word_eq_of_nil
      subst hw₁
      have hqeq : q' = q₂ := ((A.steps_nil_iff).mp hrest.toSteps).1
      subst hqeq
      exact Or.inr ⟨[], b, q₁, rfl, LinearAutomaton.TraceSteps.refl q₁ [], ha⟩
    · rcases ih (by omega) rfl with ⟨u', a, qi, rfl, htr, hmem⟩ | ⟨v', a, qi, rfl, htr, hmem⟩
      · exact Or.inl ⟨u', a, qi, rfl,
          by simpa [List.append_assoc] using LinearAutomaton.TraceSteps.rightStep ha htr, hmem⟩
      · exact Or.inr ⟨v' ++ [b], a, qi, rfl,
          by simpa [List.append_assoc] using LinearAutomaton.TraceSteps.rightStep ha htr, hmem⟩

/-- Exact characterization of level `k` of Algorithm 1: `(u, v) ∈ algo1Level A k q` iff
`|u| + |v| = k` and `A` has a traced computation `(q₀, u v) ⇒* (q, λ)` reading `(u, v)`. -/
theorem mem_algo1Level_iff {Q : Type v} {T : Type u} (A : LinearAutomaton Q T)
    (k : ℕ) (q : Q) (p : Presu T) :
    p ∈ algo1Level A k q ↔
      p.1.length + p.2.length = k ∧ A.TraceSteps A.start (p.1 ++ p.2) q [] p.1 p.2 := by
  induction k generalizing q p with
  | zero =>
    rcases p with ⟨u, v⟩
    constructor
    · rintro ⟨rfl, hp⟩
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      exact ⟨rfl, LinearAutomaton.TraceSteps.refl _ _⟩
    · rintro ⟨hlen, ht⟩
      dsimp only at hlen ht
      have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu hv
      have hq : A.start = q := ((A.steps_nil_iff).mp ht.toSteps).1
      exact ⟨hq.symm, rfl⟩
  | succ k ih =>
    rcases p with ⟨u, v⟩
    constructor
    · rintro (⟨qi, u', v', a, hp', hstep, heq⟩ | ⟨qi, u', v', a, hp', hstep, heq⟩)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        obtain ⟨hlen, ht⟩ := (ih qi (u', v)).mp hp'
        dsimp only at hlen ht ⊢
        refine ⟨by simp [← hlen]; omega, ?_⟩
        have ht1 := ht.insert_middle [a]
        have ht2 := LinearAutomaton.TraceSteps.leftStep hstep
          (LinearAutomaton.TraceSteps.refl q [])
        simpa [List.append_assoc] using ht1.trans ht2
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        obtain ⟨hlen, ht⟩ := (ih qi (u, v')).mp hp'
        dsimp only at hlen ht ⊢
        refine ⟨by simp [← hlen]; omega, ?_⟩
        have ht1 := ht.insert_middle [a]
        have ht2 := LinearAutomaton.TraceSteps.rightStep hstep
          (LinearAutomaton.TraceSteps.refl q [])
        simpa [List.append_assoc] using ht1.trans ht2
    · rintro ⟨hlen, ht⟩
      dsimp only at hlen ht
      rcases traceSteps_cases_last ht (by omega) with
        ⟨u', a, qi, rfl, htr, hstep⟩ | ⟨v', a, qi, rfl, htr, hstep⟩
      · left
        refine ⟨qi, u', v, a, (ih qi (u', v)).mpr ⟨?_, htr⟩, hstep, rfl⟩
        dsimp only
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      · right
        refine ⟨qi, u, v', a, (ih qi (u, v')).mpr ⟨?_, htr⟩, hstep, rfl⟩
        dsimp only
        simp only [List.length_cons] at hlen
        omega

/-- Exact characterization of Algorithm 1's class `algo1Class A q`: `(u, v) ∈ algo1Class A q`
iff `A` has a traced computation `(q₀, u v) ⇒* (q, λ)` reading `(u, v)`. -/
theorem mem_algo1Class_iff {Q : Type v} {T : Type u} (A : LinearAutomaton Q T)
    (q : Q) (p : Presu T) :
    p ∈ algo1Class A q ↔ A.TraceSteps A.start (p.1 ++ p.2) q [] p.1 p.2 := by
  constructor
  · intro hp
    rw [algo1Class, Set.mem_iUnion] at hp
    obtain ⟨k, hk⟩ := hp
    exact ((mem_algo1Level_iff A k q p).mp hk).2
  · intro ht
    rw [algo1Class, Set.mem_iUnion]
    exact ⟨p.1.length + p.2.length, (mem_algo1Level_iff A _ q p).mpr ⟨rfl, ht⟩⟩

/-- Exact characterization of the presus appearing in `algo1PseudoBC A`. -/
theorem mem_bcPresus_algo1PseudoBC_iff {Q : Type v} {T : Type u} (A : LinearAutomaton Q T)
    (p : Presu T) :
    p ∈ bcPresus (algo1PseudoBC A) ↔ ∃ q : Q, A.TraceSteps A.start (p.1 ++ p.2) q [] p.1 p.2 := by
  rw [mem_bcPresus_iff]
  constructor
  · rintro ⟨C, ⟨q, rfl, _⟩, hp⟩
    exact ⟨q, (mem_algo1Class_iff A q p).mp hp⟩
  · rintro ⟨q, ht⟩
    have hp : p ∈ algo1Class A q := (mem_algo1Class_iff A q p).mpr ht
    exact ⟨algo1Class A q, ⟨q, rfl, ⟨p, hp⟩⟩, hp⟩

/-- **Claim 1 (`main.tex:415-418`)**: for any complete one-head deterministic linear automaton
`A`, Algorithm 1 yields a complete pseudo BC for `A.language`, each presu `(u, v)` is
decided at level `|u| + |v|` with a unique class `C_q` if present, and if `Q` is finite
then the number of classes is at most `Nat.card Q`. -/
theorem claim1_algo1 {Q : Type v} {T : Type u} {A : LinearAutomaton Q T}
    (h : A.IsCompleteOneHead) :
    IsPseudoBC A.language (algo1PseudoBC A) ∧
    IsCompleteBC (algo1PseudoBC A) ∧
    (∀ p : Presu T, p ∈ bcPresus (algo1PseudoBC A) ↔
      ∃ q : Q, p ∈ algo1Level A (p.1.length + p.2.length) q) ∧
    (Finite Q → (algo1PseudoBC A).Finite ∧ bcIndex (algo1PseudoBC A) ≤ Nat.card Q) := by
  have hdet := h.isStepDeterministic
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isPseudoBC_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro C ⟨q, rfl, hne⟩
      exact hne
    · intro C₁ hC₁ C₂ hC₂ hne
      rcases hC₁ with ⟨q₁, rfl, _⟩
      rcases hC₂ with ⟨q₂, rfl, _⟩
      rw [Function.onFun, Set.disjoint_left]
      intro p hp₁ hp₂
      have ht₁ := (mem_algo1Class_iff A q₁ p).mp hp₁
      have ht₂ := (mem_algo1Class_iff A q₂ p).mp hp₂
      have hqeq : q₁ = q₂ := hdet.final_state_unique ht₁.toSteps ht₂.toSteps
      subst hqeq
      exact hne rfl
    · rintro C ⟨q, rfl, _⟩ p₁ hp₁ p₂ hp₂
      rw [presuEquiv_iff_twoSidedQuotient_eq]
      have ht₁ := (mem_algo1Class_iff A q p₁).mp hp₁
      have ht₂ := (mem_algo1Class_iff A q p₂).mp hp₂
      rw [hdet.twoSidedQuotient_eq_acceptsFrom ht₁, hdet.twoSidedQuotient_eq_acceptsFrom ht₂]
  · rw [isCompleteBC_iff]
    intro w
    obtain ⟨p₀, ⟨hp₀w, q₀, ht₀⟩, huniq⟩ := h.existsUnique_presu w
    refine ⟨p₀, ⟨(mem_bcPresus_algo1PseudoBC_iff A p₀).mpr ⟨q₀, by simpa [hp₀w] using ht₀⟩,
      hp₀w⟩, ?_⟩
    rintro p ⟨hp, hpw⟩
    obtain ⟨q, ht⟩ := (mem_bcPresus_algo1PseudoBC_iff A p).mp hp
    exact huniq p ⟨hpw, q, by simpa [hpw] using ht⟩
  · intro p
    rw [mem_bcPresus_algo1PseudoBC_iff]
    constructor
    · rintro ⟨q, ht⟩
      exact ⟨q, (mem_algo1Level_iff A _ q p).mpr ⟨rfl, ht⟩⟩
    · rintro ⟨q, hmem⟩
      exact ⟨q, ((mem_algo1Level_iff A _ q p).mp hmem).2⟩
  · intro hfin
    have hsub : algo1PseudoBC A ⊆ algo1Class A '' Set.univ := by
      rintro C ⟨q, rfl, _⟩
      exact ⟨q, trivial, rfl⟩
    have hfinImg : (algo1Class A '' Set.univ).Finite := Set.finite_univ.image _
    refine ⟨hfinImg.subset hsub, ?_⟩
    rw [bcIndex_eq_ncard]
    calc (algo1PseudoBC A).ncard
        ≤ (algo1Class A '' Set.univ).ncard := Set.ncard_le_ncard hsub hfinImg
      _ ≤ (Set.univ : Set Q).ncard := Set.ncard_image_le Set.finite_univ
      _ = Nat.card Q := Set.ncard_univ Q

/-- **Claim 2 (`main.tex:427-430`)**: for any complete one-head deterministic linear
automaton `A`, the pseudo BC produced by Algorithm 1 contains no crossing pairs. -/
theorem claim2_algo1_no_crossing {Q : Type v} {T : Type u} {A : LinearAutomaton Q T}
    (h : A.IsCompleteOneHead) : ¬ HasCrossingPair (algo1PseudoBC A) := by
  rw [hasCrossingPair_iff]
  rintro ⟨⟨u₁, v₁⟩, hp₁, ⟨u₂, v₂⟩, hp₂, hu, hv⟩
  dsimp only at hu hv
  obtain ⟨q₁, ht₁⟩ := (mem_bcPresus_algo1PseudoBC_iff A (u₁, v₁)).mp hp₁
  obtain ⟨q₂, ht₂⟩ := (mem_bcPresus_algo1PseudoBC_iff A (u₂, v₂)).mp hp₂
  dsimp only at ht₁ ht₂
  obtain ⟨x, _, hux⟩ := isProperPrefix_iff.mp hu
  obtain ⟨y, _, hvy⟩ := isProperSuffix_iff.mp hv
  have hrun₁ : A.TraceSteps A.start (u₂ ++ v₁) q₁ x u₁ v₁ := by
    have := ht₁.insert_middle x
    rwa [hux] at this
  have hrun₂ : A.TraceSteps A.start (u₂ ++ v₁) q₂ y u₂ v₂ := by
    have := ht₂.insert_middle y
    rwa [List.append_assoc, hvy] at this
  by_cases hle : u₁.length + v₁.length ≤ u₂.length + v₂.length
  · have hvsub := (h.trace_prefix_compat hrun₁ hrun₂ hle).2
    have hlen_le : v₁.length ≤ v₂.length := hvsub.length_le
    have hlen_lt : v₂.length < v₁.length := isProperSuffix_length_lt hv
    omega
  · have husub := (h.trace_prefix_compat hrun₂ hrun₁ (Nat.le_of_not_le hle)).1
    have hlen_le : u₂.length ≤ u₁.length := husub.length_le
    have hlen_lt : u₁.length < u₂.length := isProperPrefix_length_lt hu
    omega

/-! ### Claims 3 and 4 (`main.tex:462-473`) -/

/-- **Claim 3 (`main.tex:462-463`)**: in a complete crossing-free (pseudo) BC `Ω`,
if `(u, v)` belongs to `Ω`, then for every letter `a : T`, either `(u ++ [a], v)` or
`(u, a :: v)` belongs to `Ω` (and represents `u ++ [a] ++ v`). -/
theorem claim3_step_presu {T : Type u} {Ω : Set (Set (Presu T))}
    (hcomp : IsCompleteBC Ω) (hnc : ¬ HasCrossingPair Ω)
    {u v : List T} (huv : (u, v) ∈ bcPresus Ω) (a : T) :
    (u ++ [a], v) ∈ bcPresus Ω ∨ (u, a :: v) ∈ bcPresus Ω := by
  rw [isCompleteBC_iff] at hcomp
  obtain ⟨⟨u', v'⟩, ⟨hmem', hcat⟩, _⟩ := hcomp (u ++ [a] ++ v)
  dsimp only at hcat
  by_cases hlt : u'.length < u.length
  · exfalso
    apply hnc
    rw [hasCrossingPair_iff]
    refine ⟨(u', v'), hmem', (u, v), huv, ?_, ?_⟩
    · dsimp only
      rw [isProperPrefix_iff]
      refine ⟨u.drop u'.length, ?_, ?_⟩
      · intro hnil
        have := congrArg List.length hnil
        simp only [List.length_drop, List.length_nil] at this
        omega
      · have htake := congrArg (List.take u'.length) hcat
        have hle : u'.length ≤ u.length := Nat.le_of_lt hlt
        rw [List.take_left, List.append_assoc, List.take_append_of_le_length hle] at htake
        conv_lhs => arg 1; rw [htake]
        exact List.take_append_drop u'.length u
    · dsimp only
      have hlen_cat := congrArg List.length hcat
      simp only [List.length_append, List.length_singleton] at hlen_cat
      have hvlt : v.length < v'.length := by omega
      rw [isProperSuffix_iff]
      refine ⟨v'.take (u.length + 1 - u'.length), ?_, ?_⟩
      · intro hnil
        have := congrArg List.length hnil
        simp only [List.length_take, List.length_nil] at this
        omega
      · have hdrop := congrArg (List.drop (u.length + 1)) hcat
        have hge : u'.length ≤ u.length + 1 := by omega
        rw [List.drop_append, List.drop_eq_nil_of_le hge, List.nil_append] at hdrop
        have hrhs : List.drop (u.length + 1) (u ++ [a] ++ v) = v := by
          have hlen : (u ++ [a]).length = u.length + 1 := by simp
          rw [← hlen, List.drop_left]
        rw [hrhs] at hdrop
        rw [← hdrop, List.take_append_drop]
  · by_cases hgt : u.length + 1 < u'.length
    · exfalso
      apply hnc
      rw [hasCrossingPair_iff]
      refine ⟨(u, v), huv, (u', v'), hmem', ?_, ?_⟩
      · dsimp only
        rw [isProperPrefix_iff]
        refine ⟨u'.drop u.length, ?_, ?_⟩
        · intro hnil
          have := congrArg List.length hnil
          simp only [List.length_drop, List.length_nil] at this
          omega
        · have htake := congrArg (List.take u.length) hcat.symm
          have hle : u.length ≤ u'.length := by omega
          rw [List.append_assoc, List.take_left, List.take_append_of_le_length hle] at htake
          conv_lhs => arg 1; rw [htake]
          exact List.take_append_drop u.length u'
      · dsimp only
        have hlen_cat := congrArg List.length hcat
        simp only [List.length_append, List.length_singleton] at hlen_cat
        have hvlt : v'.length < v.length := by omega
        rw [isProperSuffix_iff]
        refine ⟨v.take (u'.length - (u.length + 1)), ?_, ?_⟩
        · intro hnil
          have := congrArg List.length hnil
          simp only [List.length_take, List.length_nil] at this
          omega
        · have hdrop := congrArg (List.drop u'.length) hcat.symm
          have hge : (u ++ [a]).length ≤ u'.length := by simp; omega
          rw [List.drop_left, List.drop_append, List.drop_eq_nil_of_le hge,
            List.nil_append] at hdrop
          have hsub : u'.length - (u ++ [a]).length = u'.length - (u.length + 1) := by simp
          rw [hsub] at hdrop
          rw [← hdrop, List.take_append_drop]
    · have hor : u'.length = u.length ∨ u'.length = u.length + 1 := by omega
      rcases hor with heq | heq
      · right
        have hcat' : u' ++ v' = u ++ (a :: v) := by simpa [List.append_assoc] using hcat
        rcases List.append_inj hcat' heq with ⟨rfl, rfl⟩
        exact hmem'
      · left
        have heq' : u'.length = (u ++ [a]).length := by simpa using heq
        rcases List.append_inj hcat heq' with ⟨rfl, rfl⟩
        exact hmem'

/-- **Claim 4 (`main.tex:471-473`)**: in a complete crossing-free (pseudo) BC `Ω`,
if `(u, v)` belongs to `Ω`, then either `(u ++ [a], v)` belongs to `Ω` for all `a : T`,
or `(u, a :: v)` belongs to `Ω` for all `a : T`. -/
theorem claim4_uniform_head {T : Type u} {Ω : Set (Set (Presu T))}
    (hcomp : IsCompleteBC Ω) (hnc : ¬ HasCrossingPair Ω)
    {u v : List T} (huv : (u, v) ∈ bcPresus Ω) :
    (∀ a : T, (u ++ [a], v) ∈ bcPresus Ω) ∨ (∀ a : T, (u, a :: v) ∈ bcPresus Ω) := by
  by_contra h
  push Not at h
  obtain ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ := h
  have h1 : (u, b :: v) ∈ bcPresus Ω :=
    (claim3_step_presu hcomp hnc huv b).resolve_left hb
  have h2 : (u ++ [a], v) ∈ bcPresus Ω :=
    (claim3_step_presu hcomp hnc huv a).resolve_right ha
  apply hnc
  rw [hasCrossingPair_iff]
  exact ⟨(u, b :: v), h1, (u ++ [a], v), h2,
    isProperPrefix_append_singleton u a, isProperSuffix_cons b v⟩

/-- In a complete BC, `(u ++ [a], v)` and `(u, a :: v)` cannot both belong to `Ω`. -/
theorem not_both_step_presu {T : Type u} {Ω : Set (Set (Presu T))}
    (hcomp : IsCompleteBC Ω) (u v : List T) (a : T)
    (hL : (u ++ [a], v) ∈ bcPresus Ω) (hR : (u, a :: v) ∈ bcPresus Ω) : False := by
  rw [isCompleteBC_iff] at hcomp
  obtain ⟨_, _, huniq⟩ := hcomp (u ++ [a] ++ v)
  have heq₁ := huniq (u ++ [a], v) ⟨hL, rfl⟩
  have heq₂ := huniq (u, a :: v) ⟨hR, by simp [List.append_assoc]⟩
  have hlen := congrArg (fun p : Presu T ↦ p.1.length) (heq₁.trans heq₂.symm)
  simp at hlen

/-- In a complete BC, the empty presu `([], [])` always belongs to `Ω` (`main.tex:456`). -/
theorem nil_mem_bcPresus_of_complete {T : Type u} {Ω : Set (Set (Presu T))}
    (hcomp : IsCompleteBC Ω) : (([], []) : Presu T) ∈ bcPresus Ω := by
  rw [isCompleteBC_iff] at hcomp
  obtain ⟨⟨u, v⟩, ⟨hmem, hcat⟩, _⟩ := hcomp []
  rcases List.append_eq_nil_iff.mp hcat with ⟨rfl, rfl⟩
  exact hmem

/-! ### Theorem 1 (`thm:1`, `main.tex:344-528`) -/

private noncomputable def bcRep {T : Type u} {L : Language T} {Ω : Set (Set (Presu T))}
    (hBC : IsBC L Ω) (C : Ω) : Presu T :=
  ((isBC_iff (L := L) (Ω := Ω)).mp hBC).1 C.1 C.2 |>.some

private theorem bcRep_mem {T : Type u} {L : Language T} {Ω : Set (Set (Presu T))}
    (hBC : IsBC L Ω) (C : Ω) : bcRep hBC C ∈ C.1 :=
  ((isBC_iff (L := L) (Ω := Ω)).mp hBC).1 C.1 C.2 |>.some_mem

private theorem bcRep_mem_bcPresus {T : Type u} {L : Language T} {Ω : Set (Set (Presu T))}
    (hBC : IsBC L Ω) (C : Ω) : bcRep hBC C ∈ bcPresus Ω :=
  (mem_bcPresus_iff).mpr ⟨C.1, C.2, bcRep_mem hBC C⟩

private noncomputable def bcClassOf {T : Type u} {Ω : Set (Set (Presu T))}
    (p : Presu T) (hp : p ∈ bcPresus Ω) : Ω :=
  ⟨((mem_bcPresus_iff).mp hp).choose, ((mem_bcPresus_iff).mp hp).choose_spec.1⟩

private theorem mem_bcClassOf {T : Type u} {Ω : Set (Set (Presu T))}
    (p : Presu T) (hp : p ∈ bcPresus Ω) : p ∈ (bcClassOf p hp).1 :=
  ((mem_bcPresus_iff).mp hp).choose_spec.2

/-- A complete one-head deterministic linear automaton constructed from a complete
crossing-free BC `Ω` for `L`, with one state per class `C ∈ Ω` (choosing one representative
presu per class and using its uniform head direction from Claim 4). -/
noncomputable def automatonOfBC {T : Type u} (L : Language T) (Ω : Set (Set (Presu T)))
    (hBC : IsBC L Ω) (hcomp : IsCompleteBC Ω) (hnc : ¬ HasCrossingPair Ω) :
    LinearAutomaton Ω T := by
  classical
  exact
    { start := bcClassOf ([], []) (nil_mem_bcPresus_of_complete hcomp)
      stepLeft := fun C a ↦
        if hL : ∀ b : T, ((bcRep hBC C).1 ++ [b], (bcRep hBC C).2) ∈ bcPresus Ω then
          {bcClassOf ((bcRep hBC C).1 ++ [a], (bcRep hBC C).2) (hL a)}
        else ∅
      stepRight := fun C a ↦
        if hL : ∀ b : T, ((bcRep hBC C).1 ++ [b], (bcRep hBC C).2) ∈ bcPresus Ω then ∅
        else
          {bcClassOf ((bcRep hBC C).1, a :: (bcRep hBC C).2)
            ((claim4_uniform_head hcomp hnc (bcRep_mem_bcPresus hBC C)).resolve_left hL a)}
      accept := { C | (bcRep hBC C).1 ++ (bcRep hBC C).2 ∈ L } }

/-- `automatonOfBC` is always complete one-head deterministic. -/
theorem isCompleteOneHead_automatonOfBC {T : Type u} (L : Language T) (Ω : Set (Set (Presu T)))
    (hBC : IsBC L Ω) (hcomp : IsCompleteBC Ω) (hnc : ¬ HasCrossingPair Ω) :
    (automatonOfBC L Ω hBC hcomp hnc).IsCompleteOneHead := by
  classical
  rw [LinearAutomaton.isCompleteOneHead_iff]
  intro C
  by_cases hL : ∀ b : T, ((bcRep hBC C).1 ++ [b], (bcRep hBC C).2) ∈ bcPresus Ω
  · right
    refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
    · dsimp only [automatonOfBC]
      split_ifs
      rfl
    · refine ⟨bcClassOf ((bcRep hBC C).1 ++ [a], (bcRep hBC C).2) (hL a), ?_, ?_⟩
      · dsimp only [automatonOfBC]
        split_ifs
        rfl
      · intro D hD
        dsimp only [automatonOfBC] at hD
        split_ifs at hD
        exact hD
  · left
    refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
    · dsimp only [automatonOfBC]
      split_ifs
      rfl
    · have hR := (claim4_uniform_head hcomp hnc (bcRep_mem_bcPresus hBC C)).resolve_left hL
      refine ⟨bcClassOf ((bcRep hBC C).1, a :: (bcRep hBC C).2) (hR a), ?_, ?_⟩
      · dsimp only [automatonOfBC]
        split_ifs
        rfl
      · intro D hD
        dsimp only [automatonOfBC] at hD
        split_ifs at hD
        exact hD

/-- For every state `C : Ω` of `automatonOfBC`, the language accepted from `C` equals
the two-sided quotient of `L` at any presu in `C`. -/
theorem acceptsFrom_automatonOfBC {T : Type u} (L : Language T) (Ω : Set (Set (Presu T)))
    (hBC : IsBC L Ω) (hcomp : IsCompleteBC Ω) (hnc : ¬ HasCrossingPair Ω)
    (C : Ω) {p : Presu T} (hp : p ∈ C.1) :
    (automatonOfBC L Ω hBC hcomp hnc).acceptsFrom C = twoSidedQuotient L p := by
  classical
  have hBC' := (isBC_iff (L := L) (Ω := Ω)).mp hBC
  let A := automatonOfBC L Ω hBC hcomp hnc
  have hcompA : A.IsCompleteOneHead := isCompleteOneHead_automatonOfBC L Ω hBC hcomp hnc
  have hdetA : A.IsStepDeterministic := hcompA.isStepDeterministic
  have hmain : ∀ (k : ℕ) (w : List T) (D : Ω), w.length = k →
      (w ∈ A.acceptsFrom D ↔ (bcRep hBC D).1 ++ w ++ (bcRep hBC D).2 ∈ L) := by
    intro k
    induction k with
    | zero =>
      intro w D hw
      have hnil : w = [] := List.eq_nil_of_length_eq_zero hw
      subst hnil
      rw [LinearAutomaton.mem_acceptsFrom_iff]
      constructor
      · rintro ⟨D', hacc, hsteps⟩
        have hEq : D = D' := ((A.steps_nil_iff).mp hsteps).1
        subst hEq
        simpa [A, automatonOfBC] using hacc
      · intro hmem
        refine ⟨D, ?_, A.steps_refl _⟩
        simpa [A, automatonOfBC] using hmem
    | succ k ih =>
      intro w D hw
      by_cases hL : ∀ b : T, ((bcRep hBC D).1 ++ [b], (bcRep hBC D).2) ∈ bcPresus Ω
      · cases w with
        | nil => simp at hw
        | cons a w' =>
          have hlen' : w'.length = k := by simpa using hw
          let D' : Ω := bcClassOf ((bcRep hBC D).1 ++ [a], (bcRep hBC D).2) (hL a)
          have hmemD' : ((bcRep hBC D).1 ++ [a], (bcRep hBC D).2) ∈ D'.1 :=
            mem_bcClassOf _ (hL a)
          have hstep : A.Step (D, a :: w') (D', w') := by
            apply A.step_left
            dsimp only [A, automatonOfBC]
            split_ifs
            rfl
          have hacc_iff : a :: w' ∈ A.acceptsFrom D ↔ w' ∈ A.acceptsFrom D' := by
            rw [LinearAutomaton.mem_acceptsFrom_iff, LinearAutomaton.mem_acceptsFrom_iff]
            constructor
            · rintro ⟨q, hq, hsteps⟩
              refine ⟨q, hq, ?_⟩
              rcases A.steps_cases_head hsteps with heq | ⟨c, hc, hrest⟩
              · simp at heq
              · have hceq : c = (D', w') :=
                  ((A.isStepDeterministic_iff).mp hdetA) D (a :: w') c (D', w') hc hstep
                subst hceq
                exact hrest
            · rintro ⟨q, hq, hsteps⟩
              exact ⟨q, hq, A.steps_head hstep hsteps⟩
          rw [hacc_iff, ih w' D' hlen']
          have heq : PresuEquiv L (bcRep hBC D') ((bcRep hBC D).1 ++ [a], (bcRep hBC D).2) :=
            hBC'.2.1 D'.1 D'.2 (bcRep hBC D') (bcRep_mem hBC D') _ hmemD'
          rw [presuEquiv_iff] at heq
          simpa [List.append_assoc] using heq w'
      · have hne : w ≠ [] := by
          intro hnil
          simp [hnil] at hw
        have hw_eq : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
        set w' := w.dropLast
        set a := w.getLast hne
        have hlen' : w'.length = k := by
          simpa [hw] using congrArg List.length hw_eq
        have hR := (claim4_uniform_head hcomp hnc (bcRep_mem_bcPresus hBC D)).resolve_left hL
        let D' : Ω := bcClassOf ((bcRep hBC D).1, a :: (bcRep hBC D).2) (hR a)
        have hmemD' : ((bcRep hBC D).1, a :: (bcRep hBC D).2) ∈ D'.1 :=
          mem_bcClassOf _ (hR a)
        have hstep : A.Step (D, w' ++ [a]) (D', w') := by
          apply A.step_right
          dsimp only [A, automatonOfBC]
          split_ifs
          rfl
        have hacc_iff : w' ++ [a] ∈ A.acceptsFrom D ↔ w' ∈ A.acceptsFrom D' := by
          rw [LinearAutomaton.mem_acceptsFrom_iff, LinearAutomaton.mem_acceptsFrom_iff]
          constructor
          · rintro ⟨q, hq, hsteps⟩
            refine ⟨q, hq, ?_⟩
            rcases A.steps_cases_head hsteps with heq | ⟨c, hc, hrest⟩
            · simp at heq
            · have hceq : c = (D', w') :=
                ((A.isStepDeterministic_iff).mp hdetA) D (w' ++ [a]) c (D', w') hc hstep
              subst hceq
              exact hrest
          · rintro ⟨q, hq, hsteps⟩
            exact ⟨q, hq, A.steps_head hstep hsteps⟩
        rw [← hw_eq, hacc_iff, ih w' D' hlen']
        have heq : PresuEquiv L (bcRep hBC D') ((bcRep hBC D).1, a :: (bcRep hBC D).2) :=
          hBC'.2.1 D'.1 D'.2 (bcRep hBC D') (bcRep_mem hBC D') _ hmemD'
        rw [presuEquiv_iff] at heq
        simpa [List.append_assoc] using heq w'
  ext w
  rw [mem_twoSidedQuotient, hmain w.length w C rfl]
  exact (presuEquiv_iff.mp (hBC'.2.1 C.1 C.2 (bcRep hBC C) (bcRep_mem hBC C) p hp)) w

/-- `automatonOfBC L Ω` accepts the exact language `L`. -/
theorem language_automatonOfBC {T : Type u} (L : Language T) (Ω : Set (Set (Presu T)))
    (hBC : IsBC L Ω) (hcomp : IsCompleteBC Ω) (hnc : ¬ HasCrossingPair Ω) :
    (automatonOfBC L Ω hBC hcomp hnc).language = L := by
  classical
  have hnil := nil_mem_bcPresus_of_complete hcomp
  have hmem : (([], []) : Presu T) ∈ (automatonOfBC L Ω hBC hcomp hnc).start.1 :=
    mem_bcClassOf ([], []) hnil
  rw [← LinearAutomaton.acceptsFrom_start,
    acceptsFrom_automatonOfBC L Ω hBC hcomp hnc _ hmem]
  ext w
  simp [mem_twoSidedQuotient]

/-- **Theorem 1 (`thm:1`, `main.tex:344-348`)**: a language `L` is in `2detLIN` if and only if
there is a complete border classification of finite index for `L` that contains no crossing
pairs. -/
theorem thm_1 {T : Type u} (L : Language T) :
    Is2detLIN L ↔
      ∃ Ω : Set (Set (Presu T)),
        IsBC L Ω ∧ IsCompleteBC Ω ∧ ¬ HasCrossingPair Ω ∧ Ω.Finite := by
  classical
  constructor
  · intro h2det
    obtain ⟨Q, hfinQ, A, hcompA, rfl⟩ := LinearAutomaton.is2detLIN_iff_completeOneHead.mp h2det
    obtain ⟨hpBC, hcompBC, _, hfinBC⟩ := claim1_algo1 hcompA
    have hnc := claim2_algo1_no_crossing hcompA
    obtain ⟨Ω', hBC', _, hcomp', hnc', hfin'⟩ := lem_pseudoBC hpBC
    exact ⟨Ω', hBC', hcomp' hcompBC, hnc' hnc, (hfin' (hfinBC (Finite.of_fintype Q)).1).1⟩
  · rintro ⟨Ω, hBC, hcomp, hnc, hfin⟩
    have : Finite Ω := hfin.to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Ω
    let A := (automatonOfBC L Ω hBC hcomp hnc).reindex e
    exact LinearAutomaton.is2detLIN_iff_completeOneHead.mpr
      ⟨Fin n, inferInstance, A,
        LinearAutomaton.isCompleteOneHead_reindex _ e
          (isCompleteOneHead_automatonOfBC L Ω hBC hcomp hnc),
        by rw [LinearAutomaton.language_reindex, language_automatonOfBC]⟩

/-- Quantitative index bound from the proof of Theorem 1 (`main.tex:530-533`):
every complete deterministic linear automaton with `Q` states induces a complete
crossing-free finite BC of index at most `Nat.card Q`. -/
theorem exists_bc_index_le_states {Q : Type v} {T : Type u} [Finite Q]
    {A : LinearAutomaton Q T} (h : A.IsCompleteOneHead) :
    ∃ Ω : Set (Set (Presu T)),
      IsBC A.language Ω ∧ IsCompleteBC Ω ∧ ¬ HasCrossingPair Ω ∧
      Ω.Finite ∧ bcIndex Ω ≤ Nat.card Q := by
  obtain ⟨hpBC, hcompBC, _, hfinBC⟩ := claim1_algo1 h
  have hnc := claim2_algo1_no_crossing h
  obtain ⟨hfinP, hleP⟩ := hfinBC inferInstance
  obtain ⟨Ω', hBC', _, hcomp', hnc', hfin'⟩ := lem_pseudoBC hpBC
  obtain ⟨hfinΩ', hleΩ'⟩ := hfin' hfinP
  exact ⟨Ω', hBC', hcomp' hcompBC, hnc' hnc, hfinΩ', hleΩ'.trans hleP⟩

/-! ### Theorem 2 (`thm:MN2`, `main.tex:677-690`) and Head-Consistent BCs -/

/-- A presu `p` in a complete crossing-free BC `Ω` is *left-stepping* if `(p.1 ++ [a], p.2)`
belongs to `Ω` for all `a : T`. -/
def IsLeftStepping {T : Type u} (Ω : Set (Set (Presu T))) (p : Presu T) : Prop :=
  ∀ a : T, (p.1 ++ [a], p.2) ∈ bcPresus Ω

/-- Characterization of `IsLeftStepping`. -/
theorem isLeftStepping_iff {T : Type u} (Ω : Set (Set (Presu T))) (p : Presu T) :
    IsLeftStepping Ω p ↔ ∀ a : T, (p.1 ++ [a], p.2) ∈ bcPresus Ω := by
  rfl

/-- A presu `p` in a complete crossing-free BC `Ω` is *right-stepping* if `(p.1, a :: p.2)`
belongs to `Ω` for all `a : T`. -/
def IsRightStepping {T : Type u} (Ω : Set (Set (Presu T))) (p : Presu T) : Prop :=
  ∀ a : T, (p.1, a :: p.2) ∈ bcPresus Ω

/-- Characterization of `IsRightStepping`. -/
theorem isRightStepping_iff {T : Type u} (Ω : Set (Set (Presu T))) (p : Presu T) :
    IsRightStepping Ω p ↔ ∀ a : T, (p.1, a :: p.2) ∈ bcPresus Ω := by
  rfl

/-- **Theorem 2 (`thm:MN2`, `main.tex:677-690`)**: every `2detLIN` language `L` admits a
complete crossing-free finite BC `Ω` and a complete deterministic linear automaton `A`
accepting `L` such that each equivalence class `C ∈ Ω` corresponds to at most two states
`q_C` (left-moving) and `p_C` (right-moving), every presu `(u₁, v₁) ∈ C` routes all words
`u₁ w v₁` through `q_C` or `p_C`, and whenever both states are present for `C`, both are
witnessed by presus in `C`. -/
theorem thm_MN2 {T : Type u} {L : Language T} (h2det : Is2detLIN L) :
    ∃ (Q : Type) (_ : Fintype Q) (A : LinearAutomaton Q T)
      (Ω : Set (Set (Presu T)))
      (leftState rightState : Set (Presu T) → Option Q),
      A.IsCompleteOneHead ∧
      A.AllStatesReachable ∧
      A.language = L ∧
      IsBC L Ω ∧ IsCompleteBC Ω ∧ ¬ HasCrossingPair Ω ∧ Ω.Finite ∧
      (∀ C ∈ Ω, ∀ q, leftState C = some q → ∀ a : T, A.stepRight q a = ∅) ∧
      (∀ C ∈ Ω, ∀ p, rightState C = some p → ∀ a : T, A.stepLeft p a = ∅) ∧
      (∀ q : Q, ∃ C ∈ Ω, leftState C = some q ∨ rightState C = some q) ∧
      (∀ C ∈ Ω, ∀ p₁ ∈ C,
        (∃ q, leftState C = some q ∧ ∀ w : List T, A.Steps (A.start, p₁.1 ++ w ++ p₁.2) (q, w)) ∨
        (∃ p, rightState C = some p ∧
          ∀ w : List T, A.Steps (A.start, p₁.1 ++ w ++ p₁.2) (p, w))) ∧
      (∀ C ∈ Ω, ∀ q p, leftState C = some q → rightState C = some p →
        ∀ p₁ ∈ C,
          (∃ p₂ ∈ C,
            (∀ w : List T, A.Steps (A.start, p₁.1 ++ w ++ p₁.2) (q, w)) →
            (∀ w : List T, A.Steps (A.start, p₂.1 ++ w ++ p₂.2) (p, w))) ∧
          (∃ p₂ ∈ C,
            (∀ w : List T, A.Steps (A.start, p₁.1 ++ w ++ p₁.2) (p, w)) →
            (∀ w : List T, A.Steps (A.start, p₂.1 ++ w ++ p₂.2) (q, w)))) := by
  classical
  obtain ⟨Ω₀, hBC₀, hcomp₀, hnc₀, hfin₀⟩ := (thm_1 L).mp h2det
  let A₀ := automatonOfBC L Ω₀ hBC₀ hcomp₀ hnc₀
  have hcompA₀ : A₀.IsCompleteOneHead := isCompleteOneHead_automatonOfBC L Ω₀ hBC₀ hcomp₀ hnc₀
  have hlangA₀ : A₀.language = L := language_automatonOfBC L Ω₀ hBC₀ hcomp₀ hnc₀
  let A₁ := A₀.reachableRestriction
  have : Finite Ω₀ := hfin₀.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin
    { C : Ω₀ // ∃ w : List T, A₀.Steps (A₀.start, w) (C, []) }
  let A := A₁.reindex e
  have hcompA : A.IsCompleteOneHead :=
    LinearAutomaton.isCompleteOneHead_reindex A₁ e hcompA₀.reachableRestriction
  have hdetA : A.IsStepDeterministic := hcompA.isStepDeterministic
  have hlangA : A.language = L := by
    rw [LinearAutomaton.language_reindex, LinearAutomaton.language_reachableRestriction, hlangA₀]
  have hreachA : A.AllStatesReachable :=
    A₀.allStatesReachable_reachableRestriction.reindex e
  have hAcceptInj : ∀ q₁ q₂ : Fin n, A.acceptsFrom q₁ = A.acceptsFrom q₂ → q₁ = q₂ := by
    intro q₁ q₂ heq
    have hacc : ∀ q : Fin n, A.acceptsFrom q = A₀.acceptsFrom (e.symm q).1 := fun q ↦ by
      rw [LinearAutomaton.acceptsFrom_reindex, LinearAutomaton.acceptsFrom_reachableRestriction]
    rw [hacc q₁, hacc q₂] at heq
    have hBC₀' := (isBC_iff (L := L) (Ω := Ω₀)).mp hBC₀
    let C₁ := (e.symm q₁).1
    let C₂ := (e.symm q₂).1
    have hp₁ := (hBC₀'.1 C₁.1 C₁.2).some_mem
    have hp₂ := (hBC₀'.1 C₂.1 C₂.2).some_mem
    rw [acceptsFrom_automatonOfBC L Ω₀ hBC₀ hcomp₀ hnc₀ C₁ hp₁,
      acceptsFrom_automatonOfBC L Ω₀ hBC₀ hcomp₀ hnc₀ C₂ hp₂] at heq
    have hpeq : PresuEquiv L (hBC₀'.1 C₁.1 C₁.2).some (hBC₀'.1 C₂.1 C₂.2).some :=
      presuEquiv_iff_twoSidedQuotient_eq.mpr heq
    have hCeq : C₁.1 = C₂.1 := by
      by_contra hne
      exact hBC₀'.2.2 C₁.1 C₁.2 C₂.1 C₂.2 hne _ hp₁ _ hp₂ hpeq
    have hsubeq : e.symm q₁ = e.symm q₂ := Subtype.ext (Subtype.ext hCeq)
    exact e.symm.injective hsubeq
  obtain ⟨hpBC, hcompBC, _, hfinBC⟩ := claim1_algo1 hcompA
  have hncBC := claim2_algo1_no_crossing hcompA
  have hBC_A : IsBC L (algo1PseudoBC A) := by
    rw [← hlangA]
    have hpBC' := (isPseudoBC_iff (L := A.language) (Ω := algo1PseudoBC A)).mp hpBC
    rw [isBC_iff]
    refine ⟨hpBC'.1, hpBC'.2.2, ?_⟩
    rintro C₁ ⟨q₁, rfl, _⟩ C₂ ⟨q₂, rfl, _⟩ hne p₁ hp₁ p₂ hp₂ heq
    have ht₁ := (mem_algo1Class_iff A q₁ p₁).mp hp₁
    have ht₂ := (mem_algo1Class_iff A q₂ p₂).mp hp₂
    have hqeq : q₁ = q₂ := by
      apply hAcceptInj
      rw [← hdetA.twoSidedQuotient_eq_acceptsFrom ht₁,
        ← hdetA.twoSidedQuotient_eq_acceptsFrom ht₂]
      exact presuEquiv_iff_twoSidedQuotient_eq.mp heq
    subst hqeq
    exact hne rfl
  have hclass_inj : ∀ q₁ q₂ : Fin n, algo1Class A q₁ = algo1Class A q₂ → q₁ = q₂ := by
    intro q₁ q₂ heq
    obtain ⟨w, hw⟩ := (LinearAutomaton.allStatesReachable_iff _).mp hreachA q₁
    obtain ⟨u, v, ht⟩ := A.exists_traceSteps_of_steps hw
    have hp₁ : (u, v) ∈ algo1Class A q₁ :=
      (mem_algo1Class_iff A q₁ (u, v)).mpr (by simpa [ht.word_eq_of_nil] using ht)
    have hp₂ : (u, v) ∈ algo1Class A q₂ := heq ▸ hp₁
    have ht₂ := (mem_algo1Class_iff A q₂ (u, v)).mp hp₂
    exact hdetA.final_state_unique ht.toSteps (by simpa [ht.word_eq_of_nil] using ht₂.toSteps)
  let isLeftQ : Fin n → Prop := fun q ↦ ∀ a : T, A.stepRight q a = ∅
  let leftState : Set (Presu T) → Option (Fin n) := fun C ↦
    if hq : ∃ q : Fin n, C = algo1Class A q ∧ isLeftQ q then some hq.choose else none
  let rightState : Set (Presu T) → Option (Fin n) := fun C ↦
    if hq : ∃ q : Fin n, C = algo1Class A q ∧ ¬ isLeftQ q then some hq.choose else none
  refine ⟨Fin n, inferInstance, A, algo1PseudoBC A, leftState, rightState,
    hcompA, hreachA, hlangA, hBC_A, hcompBC, hncBC,
    (hfinBC (Finite.of_fintype (Fin n))).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro C _ q hq
    dsimp only [leftState] at hq
    split_ifs at hq with hex
    have hEq : hex.choose = q := Option.some.inj hq
    subst hEq
    exact hex.choose_spec.2
  · intro C _ p hp
    dsimp only [rightState] at hp
    split_ifs at hp with hex
    have hEq : hex.choose = p := Option.some.inj hp
    subst hEq
    rcases ((LinearAutomaton.isCompleteOneHead_iff A).mp hcompA) hex.choose with
      ⟨hL, _⟩ | ⟨hR, _⟩
    · exact hL
    · exact False.elim (hex.choose_spec.2 hR)
  · intro q
    obtain ⟨w, hw⟩ := (LinearAutomaton.allStatesReachable_iff _).mp hreachA q
    obtain ⟨u, v, ht⟩ := A.exists_traceSteps_of_steps hw
    have hne : (algo1Class A q).Nonempty :=
      ⟨(u, v), (mem_algo1Class_iff A q (u, v)).mpr (by simpa [ht.word_eq_of_nil] using ht)⟩
    refine ⟨algo1Class A q, ⟨q, rfl, hne⟩, ?_⟩
    by_cases hL : isLeftQ q
    · left
      have hex : ∃ q' : Fin n, algo1Class A q = algo1Class A q' ∧ isLeftQ q' := ⟨q, rfl, hL⟩
      dsimp only [leftState]
      split_ifs
      exact congrArg some (hclass_inj _ _ hex.choose_spec.1.symm)
    · right
      have hex : ∃ q' : Fin n, algo1Class A q = algo1Class A q' ∧ ¬ isLeftQ q' := ⟨q, rfl, hL⟩
      dsimp only [rightState]
      split_ifs
      exact congrArg some (hclass_inj _ _ hex.choose_spec.1.symm)
  · rintro C ⟨q, rfl, _⟩ p₁ hp₁
    have ht₁ := (mem_algo1Class_iff A q p₁).mp hp₁
    have hrun : ∀ w : List T, A.Steps (A.start, p₁.1 ++ w ++ p₁.2) (q, w) :=
      fun w ↦ (ht₁.insert_middle w).toSteps
    by_cases hL : isLeftQ q
    · left
      have hex : ∃ q' : Fin n, algo1Class A q = algo1Class A q' ∧ isLeftQ q' := ⟨q, rfl, hL⟩
      refine ⟨q, ?_, hrun⟩
      dsimp only [leftState]
      split_ifs
      exact congrArg some (hclass_inj _ _ hex.choose_spec.1.symm)
    · right
      have hex : ∃ q' : Fin n, algo1Class A q = algo1Class A q' ∧ ¬ isLeftQ q' := ⟨q, rfl, hL⟩
      refine ⟨q, ?_, hrun⟩
      dsimp only [rightState]
      split_ifs
      exact congrArg some (hclass_inj _ _ hex.choose_spec.1.symm)
  · rintro C ⟨q₀, rfl, _⟩ q p hq hp
    exfalso
    dsimp only [leftState] at hq
    dsimp only [rightState] at hp
    split_ifs at hq with hexL
    split_ifs at hp with hexR
    have h1 : hexL.choose = q₀ := hclass_inj _ _ hexL.choose_spec.1.symm
    have h2 : hexR.choose = q₀ := hclass_inj _ _ hexR.choose_spec.1.symm
    have h12 : hexL.choose = hexR.choose := h1.trans h2.symm
    have hL2 : isLeftQ hexR.choose := h12 ▸ hexL.choose_spec.2
    exact hexR.choose_spec.2 hL2

/-- Head-consistency condition on a complete crossing-free BC `Ω`: equivalent presus with
the same stepping direction always transition under any letter `a : T` to presus with the
same stepping direction. Under this condition, the 2-state-per-class transition table of
`main.tex:496-515` is well-defined and reproduces `Ω` verbatim. -/
def IsHeadConsistentBC {T : Type u} (Ω : Set (Set (Presu T))) : Prop :=
  (∀ C ∈ Ω, ∀ p₁ ∈ C, ∀ p₂ ∈ C,
    IsLeftStepping Ω p₁ → IsLeftStepping Ω p₂ → ∀ a : T,
    (IsLeftStepping Ω (p₁.1 ++ [a], p₁.2) ↔ IsLeftStepping Ω (p₂.1 ++ [a], p₂.2))) ∧
  (∀ C ∈ Ω, ∀ p₁ ∈ C, ∀ p₂ ∈ C,
    IsRightStepping Ω p₁ → IsRightStepping Ω p₂ → ∀ a : T,
    (IsLeftStepping Ω (p₁.1, a :: p₁.2) ↔ IsLeftStepping Ω (p₂.1, a :: p₂.2)))

/-- Characterization of `IsHeadConsistentBC`. -/
theorem isHeadConsistentBC_iff {T : Type u} (Ω : Set (Set (Presu T))) :
    IsHeadConsistentBC Ω ↔
      (∀ C ∈ Ω, ∀ p₁ ∈ C, ∀ p₂ ∈ C,
        IsLeftStepping Ω p₁ → IsLeftStepping Ω p₂ → ∀ a : T,
        (IsLeftStepping Ω (p₁.1 ++ [a], p₁.2) ↔ IsLeftStepping Ω (p₂.1 ++ [a], p₂.2))) ∧
      (∀ C ∈ Ω, ∀ p₁ ∈ C, ∀ p₂ ∈ C,
        IsRightStepping Ω p₁ → IsRightStepping Ω p₂ → ∀ a : T,
        (IsLeftStepping Ω (p₁.1, a :: p₁.2) ↔ IsLeftStepping Ω (p₂.1, a :: p₂.2))) := by
  rfl

/-- Sharp 2-state-per-class realization (`main.tex:496-527,677-690`): given a finite complete
crossing-free BC `Ω` for `L` that satisfies `IsHeadConsistentBC Ω`, the exact 2-state-per-class
construction (`q_C` for left-stepping presus, `p_C` for right-stepping presus) defines a
complete deterministic linear automaton accepting `L` whose induced presus match `Ω` verbatim. -/
theorem thm_MN2_of_headConsistent_bc {T : Type u} [Nonempty T] {L : Language T}
    {Ω : Set (Set (Presu T))} (hBC : IsBC L Ω) (hcomp : IsCompleteBC Ω)
    (hnc : ¬ HasCrossingPair Ω) (hcons : IsHeadConsistentBC Ω) :
    ∃ A : LinearAutomaton (Ω × Head) T,
      A.IsCompleteOneHead ∧
      A.language = L ∧
      (∀ C : Ω, ∀ a : T, A.stepRight (C, Head.left) a = ∅) ∧
      (∀ C : Ω, ∀ a : T, A.stepLeft (C, Head.right) a = ∅) ∧
      (∀ (C : Ω) (p : Presu T), p ∈ C.1 →
        (IsLeftStepping Ω p →
          ∀ w : List T, A.Steps (A.start, p.1 ++ w ++ p.2) ((C, Head.left), w)) ∧
        (IsRightStepping Ω p →
          ∀ w : List T, A.Steps (A.start, p.1 ++ w ++ p.2) ((C, Head.right), w))) := by
  classical
  have hBC' := (isBC_iff (L := L) (Ω := Ω)).mp hBC
  have hStepDir : ∀ p ∈ bcPresus Ω, IsLeftStepping Ω p ∨ IsRightStepping Ω p :=
    fun p hp ↦ claim4_uniform_head hcomp hnc hp
  have hNotBothDir : ∀ p, ¬ (IsLeftStepping Ω p ∧ IsRightStepping Ω p) := by
    rintro ⟨u, v⟩ ⟨hL, hR⟩
    obtain ⟨a⟩ := ‹Nonempty T›
    exact not_both_step_presu hcomp u v a (hL a) (hR a)
  let classOf : ∀ p : Presu T, p ∈ bcPresus Ω → Ω := fun p hp ↦
    ⟨((mem_bcPresus_iff).mp hp).choose, ((mem_bcPresus_iff).mp hp).choose_spec.1⟩
  have classOf_mem : ∀ (p : Presu T) (hp : p ∈ bcPresus Ω), p ∈ (classOf p hp).1 :=
    fun p hp ↦ ((mem_bcPresus_iff).mp hp).choose_spec.2
  have classOf_eq : ∀ {C : Ω} {p : Presu T} (hp : p ∈ bcPresus Ω), p ∈ C.1 → classOf p hp = C := by
    intro C p hp hpC
    apply Subtype.ext
    by_contra hne
    exact hBC'.2.2 (classOf p hp).1 (classOf p hp).2 C.1 C.2 hne
      p (classOf_mem p hp) p hpC (presuEquiv_refl L p)
  let dirOf : Presu T → Head := fun p ↦ if IsLeftStepping Ω p then Head.left else Head.right
  let startP : Presu T := ([], [])
  have hstartP : startP ∈ bcPresus Ω := nil_mem_bcPresus_of_complete hcomp
  let startQ : Ω × Head := (classOf startP hstartP, dirOf startP)
  let nextFn : (Ω × Head) → T → (Ω × Head) := fun s a ↦
    match s with
    | (C, Head.left) =>
      if h : ∃ p ∈ C.1, IsLeftStepping Ω p then
        let p := h.choose
        let hpL : IsLeftStepping Ω p := h.choose_spec.2
        (classOf (p.1 ++ [a], p.2) (hpL a), dirOf (p.1 ++ [a], p.2))
      else (C, Head.left)
    | (C, Head.right) =>
      if h : ∃ p ∈ C.1, IsRightStepping Ω p then
        let p := h.choose
        let hpR : IsRightStepping Ω p := h.choose_spec.2
        (classOf (p.1, a :: p.2) (hpR a), dirOf (p.1, a :: p.2))
      else (C, Head.right)
  let acceptSet : Set (Ω × Head) := { s | ∃ p ∈ s.1.1, p.1 ++ p.2 ∈ L }
  let A : LinearAutomaton (Ω × Head) T :=
    LinearAutomaton.ofHeadStep Prod.snd nextFn startQ acceptSet
  have hcompA : A.IsCompleteOneHead := LinearAutomaton.isCompleteOneHead_ofHeadStep _ _ _ _
  have htrace : ∀ (k : ℕ) (u v : List T) (C : Ω),
      u.length + v.length = k → (u, v) ∈ C.1 →
      A.TraceSteps A.start (u ++ v) (C, dirOf (u, v)) [] u v := by
    intro k
    induction k with
    | zero =>
      intro u v C hlen hpC
      have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu hv
      have hCeq : classOf startP hstartP = C := classOf_eq hstartP hpC
      have hstart : A.start = (C, dirOf ([], [])) := by
        simp [A, startQ, startP, hCeq]
      rw [hstart]
      exact LinearAutomaton.TraceSteps.refl _ _
    | succ k ih =>
      intro u v C hlen hpC
      have hp_mem : (u, v) ∈ bcPresus Ω := (mem_bcPresus_iff).mpr ⟨C.1, C.2, hpC⟩
      have hpred : (∃ u' a, u = u' ++ [a] ∧ (u', v) ∈ bcPresus Ω ∧
          IsLeftStepping Ω (u', v)) ∨
        (∃ v' a, v = a :: v' ∧ (u, v') ∈ bcPresus Ω ∧
          IsRightStepping Ω (u, v')) := by
        have hstep_build : ∀ m ≤ u.length + v.length,
            ∃ u₀ v₀ : List T, (u₀, v₀) ∈ bcPresus Ω ∧
              u₀.length + v₀.length = m ∧ u₀ <+: u ∧ v₀ <:+ v := by
          intro m hm
          induction m with
          | zero => exact ⟨[], [], hstartP, rfl, List.nil_prefix, List.nil_suffix⟩
          | succ m ihm =>
            obtain ⟨u₀, v₀, hp₀, hlen₀, hu₀, hv₀⟩ := ihm (Nat.le_of_succ_le hm)
            rcases hStepDir (u₀, v₀) hp₀ with hL₀ | hR₀
            · obtain ⟨x, hxu⟩ := hu₀
              cases x with
              | nil =>
                exfalso
                have hu0eq : u₀ = u := by simpa using hxu
                obtain ⟨y, hyv⟩ := hv₀
                cases y with
                | nil =>
                  have hv0eq : v₀ = v := hyv
                  rw [hu0eq, hv0eq] at hlen₀
                  omega
                | cons b y' =>
                  have hbad : (u ++ [b], v₀) ∈ bcPresus Ω := hu0eq ▸ hL₀ b
                  apply hnc
                  rw [hasCrossingPair_iff]
                  refine ⟨(u, v), hp_mem, (u ++ [b], v₀), hbad,
                    isProperPrefix_append_singleton u b, ?_⟩
                  exact isProperSuffix_iff.mpr ⟨b :: y', List.cons_ne_nil _ _, hyv⟩
              | cons a x' =>
                refine ⟨u₀ ++ [a], v₀, hL₀ a, by simp [← hlen₀]; omega, ?_, hv₀⟩
                exact ⟨x', by simpa [List.append_assoc] using hxu⟩
            · obtain ⟨y, hyv⟩ := hv₀
              cases y with
              | nil =>
                exfalso
                have hv0eq : v₀ = v := hyv
                obtain ⟨x, hxu⟩ := hu₀
                cases x with
                | nil =>
                  have hu0eq : u₀ = u := by simpa using hxu
                  rw [hu0eq, hv0eq] at hlen₀
                  omega
                | cons a x' =>
                  have hbad : (u₀, a :: v) ∈ bcPresus Ω := hv0eq ▸ hR₀ a
                  apply hnc
                  rw [hasCrossingPair_iff]
                  refine ⟨(u₀, a :: v), hbad, (u, v), hp_mem, ?_,
                    isProperSuffix_cons a v⟩
                  exact isProperPrefix_iff.mpr ⟨a :: x', List.cons_ne_nil _ _, hxu⟩
              | cons b y' =>
                have hne : b :: y' ≠ [] := List.cons_ne_nil _ _
                have hy_eq : (b :: y').dropLast ++ [(b :: y').getLast hne] = b :: y' :=
                  List.dropLast_append_getLast hne
                set a := (b :: y').getLast hne
                set y₁ := (b :: y').dropLast
                refine ⟨u₀, a :: v₀, hR₀ a, by simp only [List.length_cons]; omega, hu₀, ?_⟩
                refine ⟨y₁, ?_⟩
                calc y₁ ++ (a :: v₀) = (y₁ ++ [a]) ++ v₀ := by simp [List.append_assoc]
                  _ = (b :: y') ++ v₀ := by rw [hy_eq]
                  _ = v := hyv
        obtain ⟨u₀, v₀, hp₀, hlen₀, hu₀, hv₀⟩ := hstep_build k (by omega)
        obtain ⟨x, hxu⟩ := hu₀
        obtain ⟨y, hyv⟩ := hv₀
        have hxy : x.length + y.length = 1 := by
          have h1 := congrArg List.length hxu
          have h2 := congrArg List.length hyv
          simp only [List.length_append] at h1 h2
          omega
        rcases hStepDir (u₀, v₀) hp₀ with hL₀ | hR₀
        · cases x with
          | nil =>
            exfalso
            have hu0eq : u₀ = u := by simpa using hxu
            cases y with
            | nil => simp at hxy
            | cons a y' =>
              have hy' : y' = [] := List.eq_nil_of_length_eq_zero (by
                simp only [List.length_nil, List.length_cons] at hxy; omega)
              subst hy'
              have hveq : a :: v₀ = v := hyv
              have hmem' : (u₀, a :: v₀) ∈ bcPresus Ω := by rwa [hu0eq, hveq]
              exact not_both_step_presu hcomp u₀ v₀ a (hL₀ a) hmem'
          | cons a x' =>
            have hx' : x' = [] := List.eq_nil_of_length_eq_zero (by
              simp only [List.length_cons] at hxy; omega)
            have hy : y = [] := List.eq_nil_of_length_eq_zero (by
              simp only [List.length_cons] at hxy; omega)
            subst hx' hy
            have hv0eq : v₀ = v := hyv
            subst hv0eq
            exact Or.inl ⟨u₀, a, hxu.symm, hp₀, hL₀⟩
        · cases y with
          | nil =>
            exfalso
            have hv0eq : v₀ = v := hyv
            cases x with
            | nil => simp at hxy
            | cons a x' =>
              have hx' : x' = [] := List.eq_nil_of_length_eq_zero (by
                simp only [List.length_nil, List.length_cons] at hxy; omega)
              subst hx'
              have hueq : u₀ ++ [a] = u := hxu
              have hmem' : (u₀ ++ [a], v₀) ∈ bcPresus Ω := by rwa [hueq, hv0eq]
              exact not_both_step_presu hcomp u₀ v₀ a hmem' (hR₀ a)
          | cons a y' =>
            have hx : x = [] := List.eq_nil_of_length_eq_zero (by
              simp only [List.length_cons] at hxy; omega)
            have hy' : y' = [] := List.eq_nil_of_length_eq_zero (by
              simp only [List.length_cons] at hxy; omega)
            subst hx hy'
            have hu0eq : u₀ = u := by simpa using hxu
            subst hu0eq
            exact Or.inr ⟨v₀, a, hyv.symm, hp₀, hR₀⟩
      rcases hpred with ⟨u', a, rfl, hp', hL'⟩ | ⟨v', a, rfl, hp', hR'⟩
      · let C' := classOf (u', v) hp'
        have hp'C' : (u', v) ∈ C'.1 := classOf_mem (u', v) hp'
        have hlen' : u'.length + v.length = k := by
          simp only [List.length_append, List.length_singleton] at hlen
          omega
        have ht' := ih u' v C' hlen' hp'C'
        have hdir' : dirOf (u', v) = Head.left := by
          dsimp only [dirOf]
          split_ifs
          rfl
        rw [hdir'] at ht'
        have hnext : nextFn (C', Head.left) a = (C, dirOf (u' ++ [a], v)) := by
          have hex : ∃ q ∈ C'.1, IsLeftStepping Ω q := ⟨(u', v), hp'C', hL'⟩
          dsimp only [nextFn]
          split_ifs
          let q := hex.choose
          have hqC' : q ∈ C'.1 := hex.choose_spec.1
          have hqL : IsLeftStepping Ω q := hex.choose_spec.2
          have hpeq : PresuEquiv L (q.1 ++ [a], q.2) (u' ++ [a], v) :=
            presuEquiv_append_left (hBC'.2.1 C'.1 C'.2 q hqC' (u', v) hp'C') a
          have hCeq : classOf (q.1 ++ [a], q.2) (hqL a) = C := by
            apply Subtype.ext
            by_contra hne
            exact hBC'.2.2 _ (classOf (q.1 ++ [a], q.2) (hqL a)).2 C.1 C.2 hne
              _ (classOf_mem _ (hqL a)) _ hpC hpeq
          have hdireq : dirOf (q.1 ++ [a], q.2) = dirOf (u' ++ [a], v) := by
            have hiff := hcons.1 C'.1 C'.2 q hqC' (u', v) hp'C' hqL hL' a
            dsimp only [dirOf]
            by_cases h1 : IsLeftStepping Ω (q.1 ++ [a], q.2)
            · have h2 := hiff.mp h1
              split_ifs
              rfl
            · have h2 : ¬ IsLeftStepping Ω (u' ++ [a], v) := fun hh ↦ h1 (hiff.mpr hh)
              split_ifs
              rfl
          exact Prod.ext hCeq hdireq
        have hstep : (C, dirOf (u' ++ [a], v)) ∈ A.stepLeft (C', Head.left) a := by
          simp [A, hnext]
        have ht1 := ht'.insert_middle [a]
        have ht2 := LinearAutomaton.TraceSteps.leftStep hstep
          (LinearAutomaton.TraceSteps.refl (C, dirOf (u' ++ [a], v)) [])
        simpa [List.append_assoc] using ht1.trans ht2
      · let C' := classOf (u, v') hp'
        have hp'C' : (u, v') ∈ C'.1 := classOf_mem (u, v') hp'
        have hlen' : u.length + v'.length = k := by
          simp only [List.length_cons] at hlen
          omega
        have ht' := ih u v' C' hlen' hp'C'
        have hnotL' : ¬ IsLeftStepping Ω (u, v') := fun hL' ↦ hNotBothDir (u, v') ⟨hL', hR'⟩
        have hdir' : dirOf (u, v') = Head.right := by
          dsimp only [dirOf]
          split_ifs
          rfl
        rw [hdir'] at ht'
        have hnext : nextFn (C', Head.right) a = (C, dirOf (u, a :: v')) := by
          have hex : ∃ q ∈ C'.1, IsRightStepping Ω q := ⟨(u, v'), hp'C', hR'⟩
          dsimp only [nextFn]
          split_ifs
          let q := hex.choose
          have hqC' : q ∈ C'.1 := hex.choose_spec.1
          have hqR : IsRightStepping Ω q := hex.choose_spec.2
          have hpeq : PresuEquiv L (q.1, a :: q.2) (u, a :: v') :=
            presuEquiv_cons_right (hBC'.2.1 C'.1 C'.2 q hqC' (u, v') hp'C') a
          have hCeq : classOf (q.1, a :: q.2) (hqR a) = C := by
            apply Subtype.ext
            by_contra hne
            exact hBC'.2.2 _ (classOf (q.1, a :: q.2) (hqR a)).2 C.1 C.2 hne
              _ (classOf_mem _ (hqR a)) _ hpC hpeq
          have hdireq : dirOf (q.1, a :: q.2) = dirOf (u, a :: v') := by
            have hiff := hcons.2 C'.1 C'.2 q hqC' (u, v') hp'C' hqR hR' a
            dsimp only [dirOf]
            by_cases h1 : IsLeftStepping Ω (q.1, a :: q.2)
            · have h2 := hiff.mp h1
              split_ifs
              rfl
            · have h2 : ¬ IsLeftStepping Ω (u, a :: v') := fun hh ↦ h1 (hiff.mpr hh)
              split_ifs
              rfl
          exact Prod.ext hCeq hdireq
        have hstep : (C, dirOf (u, a :: v')) ∈ A.stepRight (C', Head.right) a := by
          simp [A, hnext]
        have ht1 := ht'.insert_middle [a]
        have ht2 := LinearAutomaton.TraceSteps.rightStep hstep
          (LinearAutomaton.TraceSteps.refl (C, dirOf (u, a :: v')) [])
        simpa [List.append_assoc] using ht1.trans ht2
  have hlang : A.language = L := by
    have hdetA := hcompA.isStepDeterministic
    ext w
    obtain ⟨⟨u, v⟩, ⟨hp, hpw⟩, _⟩ := ((isCompleteBC_iff (Ω := Ω)).mp hcomp) w
    dsimp only at hpw
    let C := classOf (u, v) hp
    have hpC : (u, v) ∈ C.1 := classOf_mem (u, v) hp
    have htr := htrace (u.length + v.length) u v C rfl hpC
    have hsteps : A.Steps (A.start, w) ((C, dirOf (u, v)), []) := by
      simpa [hpw] using htr.toSteps
    rw [LinearAutomaton.mem_language_iff]
    constructor
    · rintro ⟨s, hsacc, hssteps⟩
      have hseq : s = (C, dirOf (u, v)) := hdetA.final_state_unique hssteps hsteps
      subst hseq
      rcases hsacc with ⟨q, hqC, hqL⟩
      have heq := (presuEquiv_iff.mp (hBC'.2.1 C.1 C.2 q hqC (u, v) hpC)) []
      rw [← hpw]
      simpa using heq.mp (by simpa using hqL)
    · intro hwL
      refine ⟨(C, dirOf (u, v)), ?_, hsteps⟩
      exact ⟨(u, v), hpC, hpw.symm ▸ hwL⟩
  refine ⟨A, hcompA, hlang, ?_, ?_, ?_⟩
  · intro C a
    simp [A]
  · intro C a
    simp [A]
  · rintro C ⟨u, v⟩ hpC
    have htr := htrace (u.length + v.length) u v C rfl hpC
    refine ⟨fun hL w ↦ ?_, fun hR w ↦ ?_⟩
    · have hdir : dirOf (u, v) = Head.left := by dsimp only [dirOf]; split_ifs; rfl
      rw [hdir] at htr
      exact (htr.insert_middle w).toSteps
    · have hnotL : ¬ IsLeftStepping Ω (u, v) := fun hL ↦ hNotBothDir (u, v) ⟨hL, hR⟩
      have hdir : dirOf (u, v) = Head.right := by dsimp only [dirOf]; split_ifs; rfl
      rw [hdir] at htr
      exact (htr.insert_middle w).toSteps

/-- Counterexample showing that an *arbitrary* complete crossing-free finite BC `Ω` for `L`
need not be matched by a 2-state-per-class deterministic linear automaton (documenting the
non-uniqueness of head directions in `main.tex:496-518` and the existential reading of
Theorem `thm:MN2`). On `L = Set.univ` over `Bool`, the 1-class BC `Ω = {D}` generated by a
4-state automaton cannot be matched by any 2-state (one left, one right) automaton. -/
theorem thm_MN2_arbitrary_BC_counterexample :
    ∃ (L : Language Bool) (Ω : Set (Set (Presu Bool))),
      IsBC L Ω ∧ IsCompleteBC Ω ∧ ¬ HasCrossingPair Ω ∧ Ω.Finite ∧ bcIndex Ω = 1 ∧
      ∀ (Q : Type) (A : LinearAutomaton Q Bool) (qL qR : Q),
        A.IsCompleteOneHead →
        (∀ a : Bool, A.stepRight qL a = ∅) →
        (∀ a : Bool, A.stepLeft qR a = ∅) →
        ¬ (∀ p ∈ bcPresus Ω,
          (∀ w : List Bool, A.Steps (A.start, p.1 ++ w ++ p.2) (qL, w)) ∨
          (∀ w : List Bool, A.Steps (A.start, p.1 ++ w ++ p.2) (qR, w))) := by
  let M : LinearAutomaton (Fin 4) Bool :=
    LinearAutomaton.ofHeadStep
      (head := fun s ↦ if s = 3 then Head.right else Head.left)
      (next := fun s a ↦ match s with
        | 0 => if a then 1 else 2
        | 1 => if a then 2 else 3
        | 2 => 2
        | 3 => 3)
      (start := 0)
      (accept := Set.univ)
  have hMcomp : M.IsCompleteOneHead := LinearAutomaton.isCompleteOneHead_ofHeadStep _ _ _ _
  obtain ⟨_, hcompP, _, _⟩ := claim1_algo1 hMcomp
  have hncP := claim2_algo1_no_crossing hMcomp
  let L : Language Bool := ⊤
  have hPresuTop : ∀ p₁ p₂ : Presu Bool, PresuEquiv L p₁ p₂ := fun p₁ p₂ ↦ by
    rw [presuEquiv_iff]
    intro w
    change p₁.1 ++ w ++ p₁.2 ∈ (⊤ : Set (List Bool)) ↔ p₂.1 ++ w ++ p₂.2 ∈ (⊤ : Set (List Bool))
    simp
  let Ω := mergePseudoBC L (algo1PseudoBC M)
  have hΩBC : IsBC L Ω := isBC_mergePseudoBC _ _
  have hΩcomp : IsCompleteBC Ω := (isCompleteBC_mergePseudoBC_iff _ _).mpr hcompP
  have hΩnc : ¬ HasCrossingPair Ω := fun hc ↦ hncP ((hasCrossingPair_mergePseudoBC_iff _ _).mp hc)
  have hΩeq : Ω = {bcPresus (algo1PseudoBC M)} := by
    ext E
    constructor
    · rintro ⟨p, _, rfl⟩
      simp only [Set.mem_singleton_iff]
      ext r
      simp [hPresuTop]
    · rintro rfl
      have hnil : (([], []) : Presu Bool) ∈ bcPresus (algo1PseudoBC M) :=
        nil_mem_bcPresus_of_complete hcompP
      refine ⟨([], []), hnil, ?_⟩
      ext r
      simp [hPresuTop]
  have hΩfin : Ω.Finite := by
    rw [hΩeq]
    exact Set.finite_singleton _
  have hΩidx : bcIndex Ω = 1 := by
    rw [bcIndex_eq_ncard, hΩeq, Set.ncard_singleton]
  have hpresu : ∀ p : Presu Bool, p ∈ bcPresus Ω ↔
      ∃ q : Fin 4, M.TraceSteps 0 (p.1 ++ p.2) q [] p.1 p.2 := by
    intro p
    dsimp only [Ω]
    rw [bcPresus_mergePseudoBC, mem_bcPresus_algo1PseudoBC_iff]
    rfl
  have hM0f : (2 : Fin 4) ∈ M.stepLeft 0 false := by simp [M]
  have hM0t : (1 : Fin 4) ∈ M.stepLeft 0 true := by simp [M]
  have hM1f : (3 : Fin 4) ∈ M.stepLeft 1 false := by simp [M]
  have hM2f : (2 : Fin 4) ∈ M.stepLeft 2 false := by simp [M]
  have hM3f : (3 : Fin 4) ∈ M.stepRight 3 false := by simp [M]
  have h_nil : (([], []) : Presu Bool) ∈ bcPresus Ω :=
    (hpresu _).mpr ⟨0, LinearAutomaton.TraceSteps.refl 0 []⟩
  have h_a : (([false], []) : Presu Bool) ∈ bcPresus Ω :=
    (hpresu _).mpr ⟨2, LinearAutomaton.TraceSteps.leftStep hM0f
      (LinearAutomaton.TraceSteps.refl 2 [])⟩
  have h_b : (([true], []) : Presu Bool) ∈ bcPresus Ω :=
    (hpresu _).mpr ⟨1, LinearAutomaton.TraceSteps.leftStep hM0t
      (LinearAutomaton.TraceSteps.refl 1 [])⟩
  have h_aa : (([false, false], []) : Presu Bool) ∈ bcPresus Ω :=
    (hpresu _).mpr ⟨2, LinearAutomaton.TraceSteps.leftStep hM0f
      (LinearAutomaton.TraceSteps.leftStep hM2f (LinearAutomaton.TraceSteps.refl 2 []))⟩
  have h_ba : (([true, false], []) : Presu Bool) ∈ bcPresus Ω :=
    (hpresu _).mpr ⟨3, LinearAutomaton.TraceSteps.leftStep hM0t
      (LinearAutomaton.TraceSteps.leftStep hM1f (LinearAutomaton.TraceSteps.refl 3 []))⟩
  have h_ba_a : (([true, false], [false]) : Presu Bool) ∈ bcPresus Ω :=
    (hpresu _).mpr ⟨3, LinearAutomaton.TraceSteps.leftStep hM0t
      (LinearAutomaton.TraceSteps.leftStep hM1f
        (LinearAutomaton.TraceSteps.rightStep (w₁ := []) hM3f
          (LinearAutomaton.TraceSteps.refl 3 [])))⟩
  refine ⟨L, Ω, hΩBC, hΩcomp, hΩnc, hΩfin, hΩidx, ?_⟩
  intro Q A qL qR hAcomp hqL hqR hmatch
  have hAdet := hAcomp.isStepDeterministic
  -- Helper: from `qR`, no computation on `[false, true]` can end at remaining word `[true]`.
  have hnot_qR_ft : ∀ r : Q, ¬ A.Steps (qR, [false, true]) (r, [true]) := by
    intro r hst
    rcases A.steps_cases_head hst with heq | ⟨⟨q₁, w₁⟩, hstep, hrest⟩
    · simp at heq
    · rw [LinearAutomaton.step_iff] at hstep
      rcases hstep with ⟨c, _, hmem⟩ | ⟨c, hw, _⟩
      · simp [hqR c] at hmem
      · have hw' : w₁ ++ [c] = [false] ++ [true] := hw.symm
        have hlen : w₁.length = ([false] : List Bool).length := by
          simpa using congrArg List.length hw'
        rcases List.append_inj hw' hlen with ⟨rfl, _⟩
        have hEq := hAdet.steps_eq_of_length_eq hrest (A.steps_refl _) rfl
        simp at hEq
  have hstart_eq : A.start = qL := by
    rcases hmatch ([], []) h_nil with h0 | h0
    · exact ((A.steps_nil_iff).mp (h0 [])).1
    · exfalso
      have hsr : A.start = qR := ((A.steps_nil_iff).mp (h0 [])).1
      rcases hmatch ([false], []) h_a with h1 | h1
      · exact hnot_qR_ft qL (hsr ▸ h1 [true])
      · exact hnot_qR_ft qR (hsr ▸ h1 [true])
  have hstepL : ∀ a : Bool, qL ∈ A.stepLeft qL a := by
    intro a
    obtain ⟨q₁, hq₁, _⟩ := (((LinearAutomaton.isCompleteOneHead_iff A).mp hAcomp) qL).elim
      (fun ⟨_, hR⟩ ↦ by
        obtain ⟨x, hx, _⟩ := hR a
        simp [hqL a] at hx)
      (fun ⟨_, hL⟩ ↦ hL a)
    have hmem_a : ([a], []) ∈ bcPresus Ω := by cases a <;> assumption
    have hmem_af : ([a, false], []) ∈ bcPresus Ω := by cases a <;> assumption
    have hstep1 : A.Step (qL, [a, false, true]) (q₁, [false, true]) := A.step_left hq₁
    have hq₁_or : q₁ = qL ∨ q₁ = qR := by
      have h1 : A.Steps (A.start, [a]) (q₁, []) :=
        hstart_eq ▸ A.steps_single (A.step_left (w := []) hq₁)
      rcases hmatch ([a], []) hmem_a with hm | hm
      · exact Or.inl (hAdet.final_state_unique h1 (by simpa using hm []))
      · exact Or.inr (hAdet.final_state_unique h1 (by simpa using hm []))
    rcases hq₁_or with hq1L | hq1R
    · exact hq1L ▸ hq₁
    · exfalso
      subst q₁
      have hreach : ∃ r, A.Steps (qL, [a, false, true]) (r, [true]) := by
        rcases hmatch ([a, false], []) hmem_af with hm | hm
        · exact ⟨qL, by simpa [hstart_eq] using hm [true]⟩
        · exact ⟨qR, by simpa [hstart_eq] using hm [true]⟩
      obtain ⟨r, hr⟩ := hreach
      exact hnot_qR_ft r (hAdet.steps_prefix_unique (A.steps_single hstep1) hr (by simp))
  have hleft3 : A.Steps (A.start, [true, false, true, false]) (qL, [false]) := by
    rw [hstart_eq]
    exact A.steps_head (A.step_left (hstepL true))
      (A.steps_head (A.step_left (hstepL false))
        (A.steps_single (A.step_left (hstepL true))))
  rcases hmatch ([true, false], [false]) h_ba_a with hm | hm
  · have hm' : A.Steps (A.start, [true, false, true, false]) (qL, [true]) := by
      simpa using hm [true]
    have hEq := hAdet.steps_eq_of_length_eq hm' hleft3 rfl
    simp at hEq
  · have hm' : A.Steps (A.start, [true, false, true, false]) (qR, [true]) := by
      simpa using hm [true]
    have hEq := hAdet.steps_eq_of_length_eq hm' hleft3 rfl
    simp at hEq

/-! ### Proposition 3 (`prop:complem`, `main.tex:755-762`) -/

/-- Presu equivalence is identical for `L` and its complement `Lᶜ` (`main.tex:755-762`). -/
theorem presuEquiv_compl_iff {T : Type u} {L : Language T} {p₁ p₂ : Presu T} :
    PresuEquiv Lᶜ p₁ p₂ ↔ PresuEquiv L p₁ p₂ := by
  rw [presuEquiv_iff, presuEquiv_iff]
  constructor <;> intro h w
  · have hw := h w
    change (p₁.1 ++ w ++ p₁.2 ∉ L ↔ p₂.1 ++ w ++ p₂.2 ∉ L) at hw
    tauto
  · change p₁.1 ++ w ++ p₁.2 ∉ L ↔ p₂.1 ++ w ++ p₂.2 ∉ L
    exact not_congr (h w)

/-- Pseudo border classifications are identical for `L` and `Lᶜ`. -/
theorem isPseudoBC_compl_iff {T : Type u} {L : Language T} {Ω : Set (Set (Presu T))} :
    IsPseudoBC Lᶜ Ω ↔ IsPseudoBC L Ω := by
  simp only [isPseudoBC_iff, presuEquiv_compl_iff]

/-- Border classifications are identical for `L` and `Lᶜ`. -/
theorem isBC_compl_iff {T : Type u} {L : Language T} {Ω : Set (Set (Presu T))} :
    IsBC Lᶜ Ω ↔ IsBC L Ω := by
  simp only [isBC_iff, presuEquiv_compl_iff]

/-- Algorithm 1 produces the exact same pseudo BC for `A` and its complement `A.compl`. -/
theorem algo1PseudoBC_compl {Q : Type v} {T : Type u} (A : LinearAutomaton Q T) :
    algo1PseudoBC A.compl = algo1PseudoBC A := by
  have hclass : ∀ q : Q, algo1Class A.compl q = algo1Class A q := by
    intro q
    ext p
    rw [mem_algo1Class_iff, mem_algo1Class_iff, LinearAutomaton.compl_start,
      A.traceSteps_compl_iff]
  simp only [algo1PseudoBC, hclass]

/-- **Proposition 3 (`prop:complem`, `main.tex:755-762`)**: for any `2detLIN` language `L`,
its complement `Lᶜ` is in `2detLIN` and has the exact same complete crossing-free (pseudo)
border classifications as `L`. -/
theorem prop_complem {T : Type u} {L : Language T} (h : Is2detLIN L) :
    Is2detLIN Lᶜ ∧
    ∀ Ω : Set (Set (Presu T)),
      (IsBC L Ω ↔ IsBC Lᶜ Ω) ∧ (IsPseudoBC L Ω ↔ IsPseudoBC Lᶜ Ω) :=
  ⟨LinearAutomaton.is2detLIN_compl h,
    fun Ω ↦ ⟨(isBC_compl_iff (L := L) (Ω := Ω)).symm,
      (isPseudoBC_compl_iff (L := L) (Ω := Ω)).symm⟩⟩

end Papers.arxiv_2507_15316

end
