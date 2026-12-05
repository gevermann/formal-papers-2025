module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexader V. Gheorghiu, Tao Gu, "On the
   Logical Content of Knowledge Bases", arXiv:2503.05355, https://arxiv.org/abs/2503.05355.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05355.InquisitiveLogic
public import Papers.arxiv_2503_05355.ExtrinsicLogic
public import Papers.arxiv_2503_05355.IntrinsicLP
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

/-!
# Stafford's Logic, Hybrid Counterexamples, and Non-Vacuity Witnesses

This module completes the formalization of Section 4 (`main.tex:446-450`) of
*On the Logical Content of Knowledge Bases* (`arXiv:2503.05355`) by:

1. Defining **Stafford's Logic** as the hybrid $(\multimap, \land, \lor, 0)$ base-extension
   semantics over $\mathfrak{B}_1$, proving `IPL ⊊ StaffordsLogic ⊊ CPL`, atomic double negation
   elimination, the Piecha–Stafford principle `((p → q) → r) → (p ∨ r)`, and strict incomparability
   with General Inquisitive Logic (`InqL`).
2. Proving a counterexample to the literal $\{\multimap, \land, \lor, \bot\}$ formulation in
   `main.tex:446` (Formalization Note 1): with intrinsic $\bot$, `¬¬P` is valid over
   $\mathfrak{B}_1$, $\mathfrak{B}_2$, and $\mathfrak{B}_\omega$, whereas `¬¬P` is not classically
   valid (hence belongs to neither `StaffordsLogic` nor `InqL`).
3. Proving a counterexample showing that over unrestricted $\mathfrak{B}_2$ (which admits infinite
   atomic systems exhausting all fresh atoms; `main.tex:197-199,248`), the generalized
   Kreisel–Putnam axiom schema fails for the hybrid $(\multimap, \land, \lor, 0)$ semantics
   whenever there are at least three distinct atoms (Formalization Note 2), matching the sharp
   repair over $\mathfrak{B}_\omega$ proved in `InquisitiveLogic`.
4. Providing concrete intended-domain non-vacuity witnesses on `Atom := ℕ`.
-/

namespace Papers.arxiv_2503_05355

open Cslib Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction Cslib.Logic.InferenceSystem

public section

universe u

/-! ### Boolean Soundness of `ND` for `CPL` and `InqL` -/

/-- General Boolean soundness of `Cslib.Logic.PL.NaturalDeduction`: if every axiom in `T` evaluates
to `true` under a Boolean valuation `v`, then `Γ ⊢ φ` preserves truth under `v`. -/
theorem soundness_nd_evalProp {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} (v : Atom → Bool)
    (hT : ∀ A ∈ T, evalProp v A = true)
    {Γ : Ctx Atom} {φ : Proposition Atom}
    (h : DerivableIn (ND T) (Γ ⊢ φ)) :
    (∀ ψ ∈ Γ, evalProp v ψ = true) → evalProp v φ = true := by
  rcases h with ⟨d⟩
  change Derivation T Γ φ at d
  induction d with
  | @ax _ A hA =>
    intro _
    exact hT A hA
  | @ass _ A hA =>
    intro hΓ
    exact hΓ A hA
  | @efq _ A _ ih =>
    intro hΓ
    have h0 := ih hΓ
    change evalProp v .falsum = true at h0
    simp only [evalProp_falsum] at h0
    cases h0
  | @andI _ A B _ _ ih1 ih2 =>
    intro hΓ
    change evalProp v (.and A B) = true
    rw [evalProp_and, Bool.and_eq_true]
    exact ⟨ih1 hΓ, ih2 hΓ⟩
  | @andE₁ _ A B _ ih =>
    intro hΓ
    have h1 := ih hΓ
    change evalProp v (.and A B) = true at h1
    rw [evalProp_and, Bool.and_eq_true] at h1
    exact h1.1
  | @andE₂ _ A B _ ih =>
    intro hΓ
    have h1 := ih hΓ
    change evalProp v (.and A B) = true at h1
    rw [evalProp_and, Bool.and_eq_true] at h1
    exact h1.2
  | @orI₁ _ A B _ ih =>
    intro hΓ
    change evalProp v (.or A B) = true
    rw [evalProp_or, Bool.or_eq_true]
    exact Or.inl (ih hΓ)
  | @orI₂ _ A B _ ih =>
    intro hΓ
    change evalProp v (.or A B) = true
    rw [evalProp_or, Bool.or_eq_true]
    exact Or.inr (ih hΓ)
  | @orE _ A B E _ _ _ ihd ih1 ih2 =>
    intro hΓ
    have hd := ihd hΓ
    change evalProp v (.or A B) = true at hd
    rw [evalProp_or, Bool.or_eq_true] at hd
    rcases hd with hA | hB
    · refine ih1 fun ψ hψ ↦ ?_
      rcases Finset.mem_insert.mp hψ with rfl | hψΓ
      · exact hA
      · exact hΓ ψ hψΓ
    · refine ih2 fun ψ hψ ↦ ?_
      rcases Finset.mem_insert.mp hψ with rfl | hψΓ
      · exact hB
      · exact hΓ ψ hψΓ
  | @impI A B _ _ ih =>
    intro hΓ
    change evalProp v (.imp A B) = true
    rw [evalProp_imp]
    cases hA : evalProp v A with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_or]
      refine ih fun ψ hψ ↦ ?_
      rcases Finset.mem_insert.mp hψ with rfl | hψΓ
      · exact hA
      · exact hΓ ψ hψΓ
  | @impE _ A B _ _ ih1 ih2 =>
    intro hΓ
    have h1 := ih1 hΓ
    have h2 := ih2 hΓ
    change evalProp v (.imp A B) = true at h1
    rw [evalProp_imp, h2] at h1
    simpa using h1

/-- Classical propositional logic (`CPL`) is sound for Boolean truth tables. -/
theorem soundness_cpl_evalProp {Atom : Type u} [DecidableEq Atom]
    (v : Atom → Bool) {φ : Proposition Atom}
    (h : DerivableIn (ND₁ (CPL Atom)) φ) : evalProp v φ = true := by
  refine soundness_nd_evalProp v ?_ ((derivableIn_nd₁_iff_derivableIn_nd_empty).mp h)
    (fun _ hmem ↦ False.elim (Finset.notMem_empty _ hmem))
  rintro _ ⟨A, rfl⟩
  change evalProp v (.imp (.imp (.imp A .falsum) .falsum) A) = true
  cases hA : evalProp v A <;> simp [hA]

/-- General Inquisitive Logic (`InqL`) is sound for Boolean truth tables. -/
theorem soundness_inql_evalProp {Atom : Type u} [DecidableEq Atom]
    (v : Atom → Bool) {φ : Proposition Atom}
    (h : DerivableIn (ND₁ (InqL Atom)) φ) : evalProp v φ = true := by
  refine soundness_nd_evalProp v ?_ ((derivableIn_nd₁_iff_derivableIn_nd_empty).mp h)
    (fun _ hmem ↦ False.elim (Finset.notMem_empty _ hmem))
  intro A hA
  rcases mem_generalizedKP_iff.mp hA with ⟨χ, φ', ψ', _, rfl⟩
  cases hχ : evalProp v χ <;> cases hφ : evalProp v φ' <;> cases hψ : evalProp v ψ' <;>
    simp [hχ, hφ, hψ]

/-! ### Part 1: Stafford's Logic over $\mathfrak{B}_1$ (`main.tex:446`) -/

/-- Stafford's Logic (Stafford 2021, Piecha et al. 2024; `main.tex:446`): the set of propositional
formulae valid in the hybrid $(\multimap, \land, \lor, 0)$ base-extension semantics over
$\mathfrak{B}_1$. -/
def StaffordsLogic (Atom : Type u) : Set (Proposition Atom) :=
  {φ | Valid (basis1 Atom) (ofPropHybridZero φ)}

/-- Membership characterization for `StaffordsLogic`. -/
theorem mem_staffordsLogic_iff {Atom : Type u} {φ : Proposition Atom} :
    φ ∈ StaffordsLogic Atom ↔ Valid (basis1 Atom) (ofPropHybridZero φ) := Iff.rfl

/-- Every theorem of intuitionistic propositional logic (`IPL`) belongs to `StaffordsLogic`. -/
theorem ipl_subset_staffordsLogic {Atom : Type u} [DecidableEq Atom] {φ : Proposition Atom}
    (h : DerivableIn (ND₁ (IPL Atom)) φ) : φ ∈ StaffordsLogic Atom := by
  rw [mem_staffordsLogic_iff, valid_iff_validConsequence_empty]
  have h0 := soundness_nd_hybridZero (basis1 Atom) (fun _ hA ↦ False.elim hA)
    ((derivableIn_nd₁_iff_derivableIn_nd_empty).mp h)
  simpa using h0

/-- Truth lemma for hybrid $(\multimap, \land, \lor, 0)$ formulae over consistent
$\mathfrak{B}_1$-extensions of `valuationBase v`. -/
theorem supports_valuationBase_hybridZero_iff {Atom : Type u} {v : Atom → Bool}
    {C : AtomicSystem Atom} (hC : BaseExtends (basis1 Atom) (valuationBase v) C)
    (hcons : ¬ Supports (basis1 Atom) C .botE) (φ : Proposition Atom) :
    Supports (basis1 Atom) C (ofPropHybridZero φ) ↔ evalProp v φ = true := by
  induction φ generalizing C with
  | atom p =>
    rw [ofPropHybridZero_atom, supports_atom_iff, evalProp_atom]
    exact derives_of_extends_valuationBase hC hcons p
  | falsum =>
    simp [ofPropHybridZero_falsum, hcons]
  | and φ ψ ih1 ih2 =>
    rw [ofPropHybridZero_and, supports_andI_iff, ih1 hC hcons, ih2 hC hcons, evalProp_and,
      Bool.and_eq_true]
  | or φ ψ ih1 ih2 =>
    rw [ofPropHybridZero_or, supports_orI_iff, ih1 hC hcons, ih2 hC hcons, evalProp_or,
      Bool.or_eq_true]
  | imp φ ψ ih1 ih2 =>
    rw [ofPropHybridZero_imp, supports_impE_iff, consequence_singleton_iff, evalProp_imp]
    constructor
    · intro h
      cases h1 : evalProp v φ with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_or]
        exact (ih2 hC hcons).mp (h C (BaseExtends.refl hC.right_mem) ((ih1 hC hcons).mpr h1))
    · intro h D hCD hDφ
      by_cases hDbot : Supports (basis1 Atom) D .botE
      · exact supports_hybridZero_of_botE hDbot ψ
      · have h1 : evalProp v φ = true := (ih1 (hC.trans hCD) hDbot).mp hDφ
        rw [h1] at h
        simp only [Bool.not_true, Bool.false_or] at h
        exact (ih2 (hC.trans hCD) hDbot).mpr h

/-- Every theorem of `StaffordsLogic` is classically derivable in `CPL` (assuming infinitely many
atoms). -/
theorem staffordsLogic_subset_cpl {Atom : Type u} [DecidableEq Atom] [Infinite Atom]
    {φ : Proposition Atom} (h : φ ∈ StaffordsLogic Atom) :
    DerivableIn (ND₁ (CPL Atom)) φ := by
  rw [derivableIn_nd₁_iff_derivableIn_nd_empty]
  refine derivableIn_cpl_of_evalProp fun v _ ↦ ?_
  have hinf : (Set.univ \ (propAtoms φ : Set Atom)).Infinite :=
    (Set.infinite_univ (α := Atom)).sdiff (propAtoms φ).finite_toSet
  rcases hinf.nonempty with ⟨f, _, hf⟩
  have hfnot : f ∉ propAtoms φ := hf
  let w : Atom → Bool := Function.update v f false
  have hcons : ¬ Supports (basis1 Atom) (valuationBase w) .botE := by
    intro hbot
    have hfw : w f = true :=
      (derives_valuationBase_iff w f).mp ((supports_atom_iff f).mp ((supports_botE_iff.mp hbot) f))
    simp [w] at hfw
  have hsupp : Supports (basis1 Atom) (valuationBase w) (ofPropHybridZero φ) :=
    (valid_iff _).mp h (valuationBase w) (valuationBase_mem_basis1 w)
  have hw : evalProp w φ = true :=
    (supports_valuationBase_hybridZero_iff (BaseExtends.refl (valuationBase_mem_basis1 w))
      hcons φ).mp hsupp
  rw [← evalProp_eq_of_eqOn (v := w) (w := v)]
  · exact hw
  · intro a ha
    have haf : a ≠ f := fun hEq ↦ hfnot (hEq ▸ ha)
    simp [w, haf]

/-- Atomic double negation elimination belongs to `StaffordsLogic`. -/
theorem atomic_dne_mem_staffordsLogic {Atom : Type u} (p : Atom) :
    Proposition.imp (Proposition.neg (Proposition.neg (.atom p))) (.atom p) ∈
      StaffordsLogic Atom := by
  rw [mem_staffordsLogic_iff, valid_iff]
  intro B _
  change Supports (basis1 Atom) B
    (ofPropHybridZero (.imp (.imp (.imp (.atom p) .falsum) .falsum) (.atom p)))
  simp only [ofPropHybridZero_imp, ofPropHybridZero_atom, ofPropHybridZero_falsum]
  exact atomic_dne_basis1 B p

/-- The Piecha–Stafford principle `((p → q) → r) → (p ∨ r)` belongs to `StaffordsLogic`. -/
theorem piecha_principle_mem_staffordsLogic {Atom : Type u} (p q r : Atom) :
    Proposition.imp (Proposition.imp (Proposition.imp (.atom p) (.atom q)) (.atom r))
      (Proposition.or (.atom p) (.atom r)) ∈ StaffordsLogic Atom := by
  rw [mem_staffordsLogic_iff, valid_iff]
  intro B _
  simp only [ofPropHybridZero_imp, ofPropHybridZero_or, ofPropHybridZero_atom]
  rw [supports_impE_iff, consequence_singleton_iff]
  intro C hBC hC
  rw [supports_orI_iff, supports_atom_iff, supports_atom_iff]
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hnotp, hnotr⟩
  let D : AtomicSystem Atom := C ∪ {AtomicRule.first [p] q}
  have hD1 : D ∈ basis1 Atom := mem_basis1_iff.mpr fun s hs ↦ by
    rcases hs with hsC | rfl
    · exact mem_basis1_iff.mp hBC.right_mem s hsC
    · exact AtomicRule.hasLevel_first [p] q
  have hCD : BaseExtends (basis1 Atom) C D := ⟨hBC.right_mem, hD1, Set.subset_union_left⟩
  have hDpq : Supports (basis1 Atom) D (.impE (.atom p) (.atom q)) := by
    rw [supports_impE_iff, consequence_singleton_iff]
    intro E hDE hEp
    rw [supports_atom_iff] at hEp ⊢
    have hstep : Derives E ∅ (AtomicRule.first [p] q).conclusion := by
      refine Derives.step (AtomicRule.first [p] q)
        (Or.inl (hDE.subset (Or.inr rfl))) fun u hu ↦ ?_
      simp only [AtomicRule.premises_first, List.map_cons, List.map_nil, List.mem_singleton] at hu
      subst hu
      simpa using hEp
    rwa [AtomicRule.conclusion_first] at hstep
  rw [supports_impE_iff, consequence_singleton_iff] at hC
  have hDr : Derives D ∅ r := (supports_atom_iff r).mp (hC D hCD hDpq)
  have hCr : Derives C ∅ r := by
    refine Derives.mem_of_closed_basis1 (mem_basis1_iff.mp hD1) (S := {a | Derives C ∅ a}) ?_ hDr
    intro s hs hprems
    rcases hs with hsC | rfl
    · refine Derives.step s (Or.inl hsC) fun u hu ↦ ?_
      have hu1 : u.1 = [] :=
        (AtomicRule.hasLevel_one_iff s).mp (mem_basis1_iff.mp hBC.right_mem s hsC) u hu
      simpa [hu1] using hprems u hu
    · exact absurd (hprems ([], p) (by simp)) hnotp
  exact hnotr hCr

/-- For distinct atoms `p ≠ q` and `p ≠ r`, the Piecha–Stafford principle
`((p → q) → r) → (p ∨ r)` is not valid over $\mathfrak{B}_\omega$, hence is not derivable in
`InqL` (or `IPL`). This separates `StaffordsLogic` strictly from both `IPL` and `InqL`. -/
theorem piecha_principle_not_derivable_inql {Atom : Type u} [DecidableEq Atom]
    {p q r : Atom} (hpq : p ≠ q) (hpr : p ≠ r) :
    ¬ DerivableIn (ND₁ (InqL Atom))
        (Proposition.imp (Proposition.imp (Proposition.imp (.atom p) (.atom q)) (.atom r))
          (Proposition.or (.atom p) (.atom r))) := by
  intro hder
  have hval := soundness_inql_basisOmega_empty hder
  let rule : AtomicRule Atom := AtomicRule.mk [([AtomicRule.zeroth p], q)] r
  let B : AtomicSystem Atom := {rule}
  have hB : Supports (basisOmega Atom) B (ofPropHybridZero
      (Proposition.imp (Proposition.imp (Proposition.imp (.atom p) (.atom q)) (.atom r))
        (Proposition.or (.atom p) (.atom r)))) :=
    (valid_iff _).mp hval B (mem_basisOmega B)
  simp only [ofPropHybridZero_imp, ofPropHybridZero_or, ofPropHybridZero_atom] at hB
  rw [supports_impE_iff, consequence_singleton_iff] at hB
  have hBprem : Supports (basisOmega Atom) B
      (.impE (.impE (.atom p) (.atom q)) (.atom r)) := by
    rw [supports_impE_iff, consequence_singleton_iff]
    intro C hBC hCpq
    rw [supports_atom_iff]
    have hstep : Derives C ∅ rule.conclusion := by
      refine Derives.step rule (Or.inl (hBC.subset rfl)) fun u hu ↦ ?_
      simp only [rule, AtomicRule.premises_mk, List.mem_singleton] at hu
      subst hu
      rw [Set.empty_union, Derives.derives_iff_union]
      rw [supports_impE_iff, consequence_singleton_iff] at hCpq
      have hExt : BaseExtends (basisOmega Atom) C (C ∪ {s | s ∈ [AtomicRule.zeroth p]}) :=
        ⟨mem_basisOmega _, mem_basisOmega _, Set.subset_union_left⟩
      have hp : Supports (basisOmega Atom) (C ∪ {s | s ∈ [AtomicRule.zeroth p]}) (.atom p) := by
        rw [supports_atom_iff]
        exact Derives.of_zeroth (Or.inr (List.mem_singleton_self _))
      exact (supports_atom_iff q).mp (hCpq _ hExt hp)
    rwa [AtomicRule.conclusion_mk] at hstep
  have hBor := hB B (BaseExtends.refl (mem_basisOmega B)) hBprem
  rw [supports_orI_iff, supports_atom_iff, supports_atom_iff] at hBor
  have hinv : ∀ {Γ : Set (AtomicRule Atom)} {a : Atom},
      Derives B Γ a → Γ ⊆ {AtomicRule.zeroth p} → a = p ∧ AtomicRule.zeroth p ∈ Γ := by
    intro Γ a hda
    induction hda with
    | @step Δ s hs hprems ih =>
      intro hsub
      rcases hs with hsB | hsΔ
      · simp only [B, Set.mem_singleton_iff] at hsB
        subst hsB
        have hq := ih ([AtomicRule.zeroth p], q) (by simp [rule]) (by
          intro t ht
          rcases ht with htΔ | ht1
          · exact hsub htΔ
          · simpa using ht1)
        exact absurd hq.1.symm hpq
      · have hs' : s = AtomicRule.zeroth p := hsub hsΔ
        subst hs'
        exact ⟨AtomicRule.conclusion_zeroth p, hsΔ⟩
  rcases hBor with hp | hr
  · exact (hinv hp (Set.empty_subset _)).2
  · exact hpr (hinv hr (Set.empty_subset _)).1.symm

/-- The law of excluded middle `p ∨ ¬p` does not belong to `StaffordsLogic` when there is at least
one atom distinct from `p`. Thus `StaffordsLogic ⊊ CPL`. -/
theorem lem_not_mem_staffordsLogic {Atom : Type u} {p q : Atom} (hpq : p ≠ q) :
    Proposition.or (.atom p) (Proposition.neg (.atom p)) ∉ StaffordsLogic Atom := by
  intro hval
  have h0 : Supports (basis1 Atom) ∅ (ofPropHybridZero
      (.or (.atom p) (.imp (.atom p) .falsum))) :=
    (valid_iff _).mp hval ∅ (mem_basis1_iff.mpr fun _ hr ↦ False.elim hr)
  simp only [ofPropHybridZero_or, ofPropHybridZero_imp, ofPropHybridZero_atom,
    ofPropHybridZero_falsum] at h0
  rw [supports_orI_iff] at h0
  rcases h0 with hp | hneg
  · cases (supports_atom_iff p).mp hp with
    | step _ hr _ => rcases hr with hr | hr <;> cases hr
  · rw [supports_impE_iff, consequence_singleton_iff] at hneg
    let D : AtomicSystem Atom := {AtomicRule.zeroth p}
    have hD1 : D ∈ basis1 Atom := mem_basis1_iff.mpr fun s hs ↦ by
      rw [Set.mem_singleton_iff] at hs
      subst hs
      exact AtomicRule.hasLevel_zeroth 1 p
    have hDbot := hneg D ⟨mem_basis1_iff.mpr fun _ h ↦ False.elim h, hD1, Set.empty_subset D⟩
      ((supports_atom_iff p).mpr (Derives.of_zeroth rfl))
    have hDq : Derives D ∅ q := (supports_atom_iff q).mp ((supports_botE_iff.mp hDbot) q)
    have hqp : q = p := by
      refine Derives.mem_of_closed_basis1 (mem_basis1_iff.mp hD1) (S := {a | a = p}) ?_ hDq
      intro s hs _
      rw [Set.mem_singleton_iff] at hs
      subst hs
      exact AtomicRule.conclusion_zeroth p
    exact hpq hqp.symm

/-- The generalized Kreisel–Putnam axiom schema fails in `StaffordsLogic` over $\mathfrak{B}_1$
whenever there are atoms `p ≠ q` and `p ≠ r`. Thus `InqL ⊄ StaffordsLogic`. -/
theorem generalizedKP_not_subset_staffordsLogic {Atom : Type u} {p q r : Atom}
    (hpq : p ≠ q) (hpr : p ≠ r) :
    let χ : Proposition Atom := .imp (.imp (.atom p) (.atom q)) (.atom r)
    IsOrFree χ ∧
      Proposition.imp (Proposition.imp χ (Proposition.or (.atom p) (.atom r)))
        (Proposition.or (Proposition.imp χ (.atom p)) (Proposition.imp χ (.atom r))) ∉
        StaffordsLogic Atom := by
  intro χ
  refine ⟨.imp (.imp (.atom p) (.atom q)) (.atom r), ?_⟩
  intro hval
  have hempty : (∅ : AtomicSystem Atom) ∈ basis1 Atom :=
    mem_basis1_iff.mpr fun _ hr ↦ False.elim hr
  have h0 := (valid_iff _).mp hval ∅ hempty
  simp only [ofPropHybridZero_imp, ofPropHybridZero_or] at h0
  rw [supports_impE_iff, consequence_singleton_iff] at h0
  have hprem : Supports (basis1 Atom) ∅ (ofPropHybridZero (.imp χ (.or (.atom p) (.atom r)))) :=
    (valid_iff _).mp (piecha_principle_mem_staffordsLogic p q r) ∅ hempty
  rw [ofPropHybridZero_imp, ofPropHybridZero_or] at hprem
  have hor := h0 ∅ (BaseExtends.refl hempty) hprem
  rw [supports_orI_iff] at hor
  rcases hor with hleft | hright
  · rw [supports_impE_iff, consequence_singleton_iff] at hleft
    let D₁ : AtomicSystem Atom := {AtomicRule.zeroth r}
    have hD₁ : D₁ ∈ basis1 Atom := mem_basis1_iff.mpr fun s hs ↦ by
      rw [Set.mem_singleton_iff] at hs; subst hs
      exact AtomicRule.hasLevel_zeroth 1 r
    have hD₁χ : Supports (basis1 Atom) D₁ (ofPropHybridZero χ) := by
      simp only [χ, ofPropHybridZero_imp, ofPropHybridZero_atom]
      rw [supports_impE_iff, consequence_singleton_iff]
      intro E hDE _
      rw [supports_atom_iff]
      exact Derives.of_zeroth (hDE.subset rfl)
    have hD₁p : Derives D₁ ∅ p :=
      (supports_atom_iff p).mp (by
        have h := hleft D₁ ⟨hempty, hD₁, Set.empty_subset D₁⟩ hD₁χ
        rwa [ofPropHybridZero_atom] at h)
    have hpr' : p = r := by
      refine Derives.mem_of_closed_basis1 (mem_basis1_iff.mp hD₁) (S := {a | a = r}) ?_ hD₁p
      intro s hs _
      rw [Set.mem_singleton_iff] at hs; subst hs
      exact AtomicRule.conclusion_zeroth r
    exact hpr hpr'
  · rw [supports_impE_iff, consequence_singleton_iff] at hright
    let D₂ : AtomicSystem Atom := {AtomicRule.zeroth p, AtomicRule.first [q] r}
    have hD₂ : D₂ ∈ basis1 Atom := mem_basis1_iff.mpr fun s hs ↦ by
      rcases hs with rfl | hs'
      · exact AtomicRule.hasLevel_zeroth 1 p
      · rw [Set.mem_singleton_iff] at hs'; subst hs'
        exact AtomicRule.hasLevel_first [q] r
    have hD₂χ : Supports (basis1 Atom) D₂ (ofPropHybridZero χ) := by
      simp only [χ, ofPropHybridZero_imp, ofPropHybridZero_atom]
      rw [supports_impE_iff, consequence_singleton_iff]
      intro E hDE hEpq
      rw [supports_impE_iff, consequence_singleton_iff] at hEpq
      have hEq : Derives E ∅ q :=
        (supports_atom_iff q).mp (hEpq E (BaseExtends.refl hDE.right_mem)
          ((supports_atom_iff p).mpr (Derives.of_zeroth (hDE.subset (Or.inl rfl)))))
      rw [supports_atom_iff]
      have hstep : Derives E ∅ (AtomicRule.first [q] r).conclusion := by
        refine Derives.step (AtomicRule.first [q] r)
          (Or.inl (hDE.subset (Or.inr rfl))) fun u hu ↦ ?_
        simp only [AtomicRule.premises_first, List.map_cons, List.map_nil, List.mem_singleton] at hu
        subst hu
        simpa using hEq
      rwa [AtomicRule.conclusion_first] at hstep
    have hD₂r : Derives D₂ ∅ r :=
      (supports_atom_iff r).mp (by
        have h := hright D₂ ⟨hempty, hD₂, Set.empty_subset D₂⟩ hD₂χ
        rwa [ofPropHybridZero_atom] at h)
    have hrp : r = p := by
      refine Derives.mem_of_closed_basis1 (mem_basis1_iff.mp hD₂) (S := {a | a = p}) ?_ hD₂r
      intro s hs hprems
      rcases hs with rfl | hs'
      · exact AtomicRule.conclusion_zeroth p
      · rw [Set.mem_singleton_iff] at hs'; subst hs'
        exact absurd (hprems ([], q) (by simp)) hpq.symm
    exact hpr hrp.symm

/-! ### Part 2: Formalization Note 1 — Intrinsic $\bot$ in Hybrid Systems (`main.tex:446`) -/

/-- Formalization Note 1 (`main.tex:446`): under Figure 1's clause `Supports 𝔖 B .botI := False`,
the double negation `¬¬p` of every atom `p` is valid over every basis `𝔖` closed under adding
`AtomicRule.zeroth p` (in particular $\mathfrak{B}_1$, $\mathfrak{B}_2$, and
$\mathfrak{B}_\omega$). -/
theorem hybridBot_valid_double_neg_atom {Atom : Type u} {𝔖 : Basis Atom} {p : Atom}
    (hclosed : ∀ B ∈ 𝔖, insert (AtomicRule.zeroth p) B ∈ 𝔖) :
    Valid 𝔖 (ofPropHybridBot (Proposition.neg (Proposition.neg (.atom p)))) := by
  rw [valid_iff]
  intro B _
  change Supports 𝔖 B (ofPropHybridBot (.imp (.imp (.atom p) .falsum) .falsum))
  simp only [ofPropHybridBot_imp, ofPropHybridBot_atom, ofPropHybridBot_falsum]
  rw [supports_impE_iff, consequence_singleton_iff]
  intro C hBC hCneg
  rw [supports_impE_iff, consequence_singleton_iff] at hCneg
  have hExt : BaseExtends 𝔖 C (insert (AtomicRule.zeroth p) C) :=
    ⟨hBC.right_mem, hclosed C hBC.right_mem, Set.subset_insert _ _⟩
  have hCp : Supports 𝔖 (insert (AtomicRule.zeroth p) C) (.atom p) := by
    rw [supports_atom_iff]
    exact Derives.of_zeroth (Set.mem_insert _ _)
  exact False.elim (not_supports_botI (hCneg _ hExt hCp))

/-- `¬¬p` is not derivable in `CPL` (hence neither in `InqL` nor in `IPL`). -/
theorem not_derivable_cpl_double_neg_atom {Atom : Type u} [DecidableEq Atom] (p : Atom) :
    ¬ DerivableIn (ND₁ (CPL Atom)) (Proposition.neg (Proposition.neg (.atom p))) := by
  intro hder
  have hev := soundness_cpl_evalProp (fun _ ↦ false) hder
  change evalProp (fun _ ↦ false) (.imp (.imp (.atom p) .falsum) .falsum) = true at hev
  simp at hev

/-- `¬¬p` is not derivable in `InqL`. -/
theorem not_derivable_inql_double_neg_atom {Atom : Type u} [DecidableEq Atom] (p : Atom) :
    ¬ DerivableIn (ND₁ (InqL Atom)) (Proposition.neg (Proposition.neg (.atom p))) := by
  intro hder
  have hev := soundness_inql_evalProp (fun _ ↦ false) hder
  change evalProp (fun _ ↦ false) (.imp (.imp (.atom p) .falsum) .falsum) = true at hev
  simp at hev

/-- Disproof of the literal $\{\multimap, \land, \lor, \bot\}$ identification in `main.tex:446`
over $\mathfrak{B}_1$, $\mathfrak{B}_2$, and $\mathfrak{B}_\omega$: `¬¬p` is valid in
`ofPropHybridBot` over all three bases yet is neither classically valid nor derivable in `InqL`. -/
theorem hybridBot_separates_from_cpl_and_inql {Atom : Type u} [DecidableEq Atom] (p : Atom) :
    Valid (basis1 Atom) (ofPropHybridBot (Proposition.neg (Proposition.neg (.atom p)))) ∧
      Valid (basis2 Atom) (ofPropHybridBot (Proposition.neg (Proposition.neg (.atom p)))) ∧
      Valid (basisOmega Atom) (ofPropHybridBot (Proposition.neg (Proposition.neg (.atom p)))) ∧
      ¬ DerivableIn (ND₁ (CPL Atom)) (Proposition.neg (Proposition.neg (.atom p))) ∧
      ¬ DerivableIn (ND₁ (InqL Atom)) (Proposition.neg (Proposition.neg (.atom p))) := by
  refine ⟨?_, ?_, ?_, not_derivable_cpl_double_neg_atom p, not_derivable_inql_double_neg_atom p⟩
  · refine hybridBot_valid_double_neg_atom fun B hB ↦ mem_basis1_iff.mpr fun r hr ↦ ?_
    rcases Set.mem_insert_iff.mp hr with rfl | hrB
    · exact AtomicRule.hasLevel_zeroth 1 p
    · exact mem_basis1_iff.mp hB r hrB
  · refine hybridBot_valid_double_neg_atom fun B hB ↦ mem_basis2_iff.mpr fun r hr ↦ ?_
    rcases Set.mem_insert_iff.mp hr with rfl | hrB
    · exact AtomicRule.hasLevel_zeroth 2 p
    · exact mem_basis2_iff.mp hB r hrB
  · exact hybridBot_valid_double_neg_atom fun _ _ ↦ mem_basisOmega _

/-! ### Part 3: Formalization Note 2 — Failure of Generalized KP over Unrestricted $\mathfrak{B}_2$
-/

/-- The second-level admissible closure of a base `B` in $\mathfrak{B}_2$. -/
def admissibleClosure2 {Atom : Type u} (B : AtomicSystem Atom) : AtomicSystem Atom :=
  {r | r.HasLevel 2 ∧ RuleValid (basis2 Atom) B r}

/-- Membership characterization for `admissibleClosure2`. -/
theorem mem_admissibleClosure2_iff {Atom : Type u} {B : AtomicSystem Atom}
    {r : AtomicRule Atom} :
    r ∈ admissibleClosure2 B ↔ r.HasLevel 2 ∧ RuleValid (basis2 Atom) B r := Iff.rfl

/-- `admissibleClosure2 B` always belongs to `basis2 Atom`. -/
theorem admissibleClosure2_mem_basis2 {Atom : Type u} (B : AtomicSystem Atom) :
    admissibleClosure2 B ∈ basis2 Atom :=
  mem_basis2_iff.mpr fun _ hr ↦ hr.1

/-- Every base `B ∈ basis2 Atom` is contained in its second-level admissible closure. -/
theorem subset_admissibleClosure2 {Atom : Type u} {B : AtomicSystem Atom}
    (hB : B ∈ basis2 Atom) : B ⊆ admissibleClosure2 B :=
  fun r hr ↦ ⟨mem_basis2_iff.mp hB r hr, ruleValid_of_mem hr⟩

/-- Adding rules from `admissibleClosure2 B` does not change derivability from zeroth-level
hypotheses in any `E ∈ basis2 Atom` extending `B`. -/
theorem derives_union_admissibleClosure2_iff {Atom : Type u} {B E : AtomicSystem Atom}
    (hE : E ∈ basis2 Atom) (hBE : B ⊆ E) {Γ : Set (AtomicRule Atom)}
    (hΓ : ∀ s ∈ Γ, s.HasLevel 0) {c : Atom} :
    Derives (E ∪ admissibleClosure2 B) Γ c ↔ Derives E Γ c := by
  constructor
  · intro h
    induction h with
    | @step Δ r hr hprems ih =>
      rcases hr with (hrE | hrCl) | hrΔ
      · refine Derives.step r (Or.inl hrE) fun q hq ↦ ih q hq fun s hs ↦ ?_
        rcases hs with hsΔ | hsq
        · exact hΓ s hsΔ
        · exact (AtomicRule.hasLevel_add_two_iff 0 r).mp (mem_basis2_iff.mp hE r hrE) q hq s hsq
      · have hEΔ : E ∪ Δ ∈ basis2 Atom := mem_basis2_iff.mpr fun s hs ↦ by
          rcases hs with hsE | hsΔ
          · exact mem_basis2_iff.mp hE s hsE
          · exact AtomicRule.hasLevel_mono (by omega) (hΓ s hsΔ)
        have hExt : BaseExtends (basis2 Atom) B (E ∪ Δ) :=
          ⟨mem_basis2_iff.mpr fun s hs ↦ mem_basis2_iff.mp hE s (hBE hs), hEΔ,
            hBE.trans Set.subset_union_left⟩
        rw [Derives.derives_iff_union]
        refine (ruleValid_iff.mp hrCl.2) (E ∪ Δ) hExt fun q hq ↦ ?_
        have hqsub : ∀ s ∈ Δ ∪ {t | t ∈ q.1}, s.HasLevel 0 := fun s hs ↦ by
          rcases hs with hsΔ | hsq
          · exact hΓ s hsΔ
          · exact (AtomicRule.hasLevel_add_two_iff 0 r).mp hrCl.1 q hq s hsq
        rw [Derives.derives_iff_union, Set.union_assoc]
        exact (Derives.derives_iff_union).mp (ih q hq hqsub)
      · refine Derives.step r (Or.inr hrΔ) fun q hq ↦ ?_
        have hnil : r.premises = [] := (AtomicRule.hasLevel_zero_iff r).mp (hΓ r hrΔ)
        simp only [hnil, List.not_mem_nil] at hq
  · exact Derives.mono_system Set.subset_union_left

/-- Extensional equivalence in $\mathfrak{B}_2$: for `E ∈ basis2 Atom` with `B ⊆ E` and any
`NoImpI` formula `φ`, `E ∪ admissibleClosure2 B` and `E` support the exact same formulae. -/
theorem supports_union_admissibleClosure2_iff {Atom : Type u} {B E : AtomicSystem Atom}
    (hE : E ∈ basis2 Atom) (hBE : B ⊆ E) {φ : Formula Atom} (hφ : NoImpI φ) :
    Supports (basis2 Atom) (E ∪ admissibleClosure2 B) φ ↔ Supports (basis2 Atom) E φ := by
  have hEcl : ∀ {F : AtomicSystem Atom}, F ∈ basis2 Atom →
      F ∪ admissibleClosure2 B ∈ basis2 Atom := fun hF ↦
    mem_basis2_iff.mpr fun s hs ↦ hs.elim (mem_basis2_iff.mp hF s) (fun h ↦ h.1)
  induction hφ generalizing E with
  | atom p =>
    rw [supports_atom_iff, supports_atom_iff,
      derives_union_admissibleClosure2_iff hE hBE (fun _ h ↦ False.elim h)]
  | botI => simp
  | botE =>
    rw [supports_botE_iff, supports_botE_iff]
    refine forall_congr' fun p ↦ ?_
    rw [supports_atom_iff, supports_atom_iff,
      derives_union_admissibleClosure2_iff hE hBE (fun _ h ↦ False.elim h)]
  | andI _ _ ih1 ih2 =>
    rw [supports_andI_iff, supports_andI_iff]
    exact and_congr (ih1 hE hBE) (ih2 hE hBE)
  | orI _ _ ih1 ih2 =>
    rw [supports_orI_iff, supports_orI_iff]
    exact or_congr (ih1 hE hBE) (ih2 hE hBE)
  | impE _ _ ih1 ih2 =>
    rw [supports_impE_iff, supports_impE_iff, consequence_singleton_iff, consequence_singleton_iff]
    constructor
    · intro h F hEF hF1
      have hBF : B ⊆ F := hBE.trans hEF.subset
      have hExt : BaseExtends (basis2 Atom) (E ∪ admissibleClosure2 B) (F ∪ admissibleClosure2 B) :=
        ⟨hEcl hE, hEcl hEF.right_mem, Set.union_subset_union_left _ hEF.subset⟩
      exact (ih2 hEF.right_mem hBF).mp (h _ hExt ((ih1 hEF.right_mem hBF).mpr hF1))
    · intro h F hEF hF1
      exact h F ⟨hE, hEF.right_mem, Set.subset_union_left.trans hEF.subset⟩ hF1
  | andE _ _ _ _ =>
    rw [supports_andE_iff, supports_andE_iff]
    constructor
    · intro h F hEF p hFp
      have hBF : B ⊆ F := hBE.trans hEF.subset
      have hExt : BaseExtends (basis2 Atom) (E ∪ admissibleClosure2 B) (F ∪ admissibleClosure2 B) :=
        ⟨hEcl hE, hEcl hEF.right_mem, Set.union_subset_union_left _ hEF.subset⟩
      have hres := h _ hExt p (by
        rw [consequence_iff]
        intro G hFG hG
        exact (consequence_iff _ _).mp hFp G
          ⟨hEF.right_mem, hFG.right_mem, Set.subset_union_left.trans hFG.subset⟩ hG)
      rwa [supports_atom_iff,
        derives_union_admissibleClosure2_iff hEF.right_mem hBF (fun _ h ↦ False.elim h),
        ← supports_atom_iff] at hres
    · intro h F hEF p hFp
      exact h F ⟨hE, hEF.right_mem, Set.subset_union_left.trans hEF.subset⟩ p hFp
  | orE _ _ _ _ =>
    rw [supports_orE_iff, supports_orE_iff]
    constructor
    · intro h F hEF p h1 h2
      have hBF : B ⊆ F := hBE.trans hEF.subset
      have hExt : BaseExtends (basis2 Atom) (E ∪ admissibleClosure2 B) (F ∪ admissibleClosure2 B) :=
        ⟨hEcl hE, hEcl hEF.right_mem, Set.union_subset_union_left _ hEF.subset⟩
      have hres := h _ hExt p
        (by
          rw [consequence_iff]
          intro G hFG hG
          exact (consequence_iff _ _).mp h1 G
            ⟨hEF.right_mem, hFG.right_mem, Set.subset_union_left.trans hFG.subset⟩ hG)
        (by
          rw [consequence_iff]
          intro G hFG hG
          exact (consequence_iff _ _).mp h2 G
            ⟨hEF.right_mem, hFG.right_mem, Set.subset_union_left.trans hFG.subset⟩ hG)
      rwa [supports_atom_iff,
        derives_union_admissibleClosure2_iff hEF.right_mem hBF (fun _ h ↦ False.elim h),
        ← supports_atom_iff] at hres
    · intro h F hEF p h1 h2
      exact h F ⟨hE, hEF.right_mem, Set.subset_union_left.trans hEF.subset⟩ p h1 h2

/-- Extensional equivalence at `E = B` in $\mathfrak{B}_2$. -/
theorem supports_admissibleClosure2_iff {Atom : Type u} {B : AtomicSystem Atom}
    (hB : B ∈ basis2 Atom) {φ : Formula Atom} (hφ : NoImpI φ) :
    Supports (basis2 Atom) (admissibleClosure2 B) φ ↔ Supports (basis2 Atom) B φ := by
  have heq : B ∪ admissibleClosure2 B = admissibleClosure2 B :=
    Set.union_eq_right.mpr (subset_admissibleClosure2 hB)
  rw [← heq]
  exact supports_union_admissibleClosure2_iff hB Set.Subset.rfl hφ

private theorem supports_conjList_iff {Atom : Type u} {𝔖 : Basis Atom} {B : AtomicSystem Atom}
    (L : List (Proposition Atom)) :
    Supports 𝔖 B (ofPropHybridZero (conjList L)) ↔
      ∀ α ∈ L, Supports 𝔖 B (ofPropHybridZero α) := by
  induction L with
  | nil =>
    rw [conjList_nil]
    simp only [List.not_mem_nil, false_implies, implies_true, iff_true]
    change Supports 𝔖 B (ofPropHybridZero (.imp .falsum .falsum))
    rw [ofPropHybridZero_imp, supports_impE_iff, consequence_singleton_iff]
    intro _ _ h; exact h
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest' =>
      rw [conjList_cons_cons, ofPropHybridZero_and, supports_andI_iff, ih]
      simp

private theorem supports_disjList_iff {Atom : Type u} {𝔖 : Basis Atom} {B : AtomicSystem Atom}
    (L : List (Proposition Atom)) :
    Supports 𝔖 B (ofPropHybridZero (disjList L)) ↔
      (L = [] ∧ Supports 𝔖 B .botE) ∨ ∃ α ∈ L, Supports 𝔖 B (ofPropHybridZero α) := by
  induction L with
  | nil =>
    simp
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp
    | cons b rest' =>
      rw [disjList_cons_cons, ofPropHybridZero_or, supports_orI_iff, ih]
      simp

private def prem2Formula {Atom : Type u} (q : List (AtomicRule Atom) × Atom) : Proposition Atom :=
  Proposition.imp (conjList (q.1.map fun s ↦ .atom s.conclusion)) (.atom q.2)

private def rule2Formula {Atom : Type u} (r : AtomicRule Atom) : Proposition Atom :=
  Proposition.imp (conjList (r.premises.map prem2Formula)) (.atom r.conclusion)

private theorem supports_prem2Formula_iff {Atom : Type u} {G : AtomicSystem Atom}
    (hG : G ∈ basis2 Atom) {q : List (AtomicRule Atom) × Atom}
    (hq : ∀ s ∈ q.1, s.HasLevel 0) :
    Supports (basis2 Atom) G (ofPropHybridZero (prem2Formula q)) ↔
      Derives G {s | s ∈ q.1} q.2 := by
  rw [prem2Formula, ofPropHybridZero_imp, ofPropHybridZero_atom, supports_impE_iff,
    consequence_singleton_iff]
  constructor
  · intro h
    let H : AtomicSystem Atom := G ∪ {s | s ∈ q.1}
    have hH2 : H ∈ basis2 Atom := mem_basis2_iff.mpr fun s hs ↦ by
      rcases hs with hsG | hsq
      · exact mem_basis2_iff.mp hG s hsG
      · exact AtomicRule.hasLevel_mono (by omega) (hq s hsq)
    have hGH : BaseExtends (basis2 Atom) G H := ⟨hG, hH2, Set.subset_union_left⟩
    have hHconj : Supports (basis2 Atom) H
        (ofPropHybridZero (conjList (q.1.map fun s ↦ .atom s.conclusion))) := by
      rw [supports_conjList_iff]
      intro α hα
      rcases List.mem_map.mp hα with ⟨s, hs, rfl⟩
      rw [ofPropHybridZero_atom, supports_atom_iff]
      have hnil : s.premises = [] := (AtomicRule.hasLevel_zero_iff s).mp (hq s hs)
      refine Derives.step s (Or.inl (Or.inr hs)) fun u hu ↦ ?_
      simp only [hnil, List.not_mem_nil] at hu
    rw [Derives.derives_iff_union]
    exact (supports_atom_iff q.2).mp (h H hGH hHconj)
  · intro hder H hGH hHconj
    rw [supports_conjList_iff] at hHconj
    rw [supports_atom_iff]
    have hHder : Derives (H ∪ admissibleClosure2 H) ∅ q.2 := by
      refine Derives.mono_system ?_ ((Derives.derives_iff_union).mp hder)
      intro s hs
      rcases hs with hsG | hsq
      · exact Or.inl (hGH.subset hsG)
      · refine Or.inr ⟨AtomicRule.hasLevel_mono (by omega) (hq s hsq), ruleValid_iff.mpr ?_⟩
        intro K hHK _
        have hHs := hHconj (.atom s.conclusion) (List.mem_map.mpr ⟨s, hsq, rfl⟩)
        rw [ofPropHybridZero_atom, supports_atom_iff] at hHs
        exact Derives.mono_system hHK.subset hHs
    exact (derives_union_admissibleClosure2_iff hGH.right_mem Set.Subset.rfl
      (fun _ h ↦ False.elim h)).mp hHder

private theorem supports_rule2Formula_iff {Atom : Type u} {F : AtomicSystem Atom}
    {r : AtomicRule Atom} (hr : r.HasLevel 2) :
    Supports (basis2 Atom) F (ofPropHybridZero (rule2Formula r)) ↔
      RuleValid (basis2 Atom) F r := by
  rw [rule2Formula, ofPropHybridZero_imp, ofPropHybridZero_atom, supports_impE_iff,
    consequence_singleton_iff, ruleValid_iff]
  constructor
  · intro h G hFG hprems
    refine (supports_atom_iff r.conclusion).mp (h G hFG ?_)
    rw [supports_conjList_iff]
    intro α hα
    rcases List.mem_map.mp hα with ⟨q, hq, rfl⟩
    exact (supports_prem2Formula_iff hFG.right_mem
      ((AtomicRule.hasLevel_add_two_iff 0 r).mp hr q hq)).mpr (hprems q hq)
  · intro h G hFG hGconj
    rw [supports_conjList_iff] at hGconj
    rw [supports_atom_iff]
    refine h G hFG fun q hq ↦ ?_
    exact (supports_prem2Formula_iff hFG.right_mem
      ((AtomicRule.hasLevel_add_two_iff 0 r).mp hr q hq)).mp
      (hGconj (prem2Formula q) (List.mem_map.mpr ⟨q, hq, rfl⟩))

private theorem exists_finite_canon_basis2 {Atom : Type u} (four : Finset Atom) :
    let B₀ : AtomicSystem Atom := {AtomicRule.zeroth a | (a : Atom) (_ : a ∉ four)}
    ∃ R : Finset (AtomicRule Atom),
      (∀ r ∈ R, r.HasLevel 2) ∧
      ∀ r : AtomicRule Atom, r.HasLevel 2 → r.conclusion ∈ four →
        ∃ r' ∈ R, ∀ F : AtomicSystem Atom, F ∈ basis2 Atom → B₀ ⊆ F →
          (RuleValid (basis2 Atom) F r ↔ RuleValid (basis2 Atom) F r') := by
  classical
  intro B₀
  let canonPrem (ds : Finset Atom) (a : Atom) : List (AtomicRule Atom) × Atom :=
    (ds.toList.map AtomicRule.zeroth, a)
  let CPrem : Finset (List (AtomicRule Atom) × Atom) :=
    (four.powerset ×ˢ four).image fun p ↦ canonPrem p.1 p.2
  have hCPrem_lvl : ∀ q ∈ CPrem, ∀ s ∈ q.1, s.HasLevel 0 := by
    intro q hq s hs
    rcases Finset.mem_image.mp hq with ⟨⟨ds, a⟩, _, rfl⟩
    rcases List.mem_map.mp hs with ⟨b, _, rfl⟩
    exact AtomicRule.hasLevel_zeroth 0 b
  have hcanonPrem : ∀ q : List (AtomicRule Atom) × Atom, (∀ s ∈ q.1, s.HasLevel 0) → q.2 ∈ four →
      ∃ q' ∈ CPrem, ∀ G : AtomicSystem Atom, G ∈ basis2 Atom → B₀ ⊆ G →
        (Derives G {s | s ∈ q.1} q.2 ↔ Derives G {s | s ∈ q'.1} q'.2) := by
    intro q hq ha
    let ds : Finset Atom := (q.1.map AtomicRule.conclusion).toFinset ∩ four
    have hds : ds ⊆ four := Finset.inter_subset_right
    refine ⟨canonPrem ds q.2,
      Finset.mem_image.mpr ⟨(ds, q.2),
        Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hds, ha⟩, rfl⟩, ?_⟩
    intro G hG hB₀G
    have hq'lvl : ∀ s ∈ (canonPrem ds q.2).1, s.HasLevel 0 := fun s hs ↦ by
      rcases List.mem_map.mp hs with ⟨b, _, rfl⟩
      exact AtomicRule.hasLevel_zeroth 0 b
    rw [← supports_prem2Formula_iff hG hq, ← supports_prem2Formula_iff hG hq'lvl]
    simp only [prem2Formula, ofPropHybridZero_imp, ofPropHybridZero_atom, supports_impE_iff,
      consequence_singleton_iff, supports_conjList_iff]
    constructor
    · intro h H hGH hH'
      refine h H hGH fun α hα ↦ ?_
      rcases List.mem_map.mp hα with ⟨s, hs, rfl⟩
      rw [ofPropHybridZero_atom, supports_atom_iff]
      by_cases hsc : s.conclusion ∈ four
      · have hsds : s.conclusion ∈ ds :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩), hsc⟩
        have hmem : AtomicRule.zeroth s.conclusion ∈ (canonPrem ds q.2).1 :=
          List.mem_map.mpr ⟨s.conclusion, Finset.mem_toList.mpr hsds, rfl⟩
        have hHs := hH' (.atom (AtomicRule.zeroth s.conclusion).conclusion)
          (List.mem_map.mpr ⟨AtomicRule.zeroth s.conclusion, hmem, rfl⟩)
        rw [AtomicRule.conclusion_zeroth, ofPropHybridZero_atom, supports_atom_iff] at hHs
        exact hHs
      · exact Derives.of_zeroth (hGH.subset (hB₀G ⟨s.conclusion, hsc, rfl⟩))
    · intro h H hGH hH
      refine h H hGH fun α hα ↦ ?_
      rcases List.mem_map.mp hα with ⟨t, ht, rfl⟩
      rcases List.mem_map.mp ht with ⟨a, ha_ds, rfl⟩
      have ha_map : a ∈ (q.1.map AtomicRule.conclusion).toFinset :=
        (Finset.mem_inter.mp (Finset.mem_toList.mp ha_ds)).1
      rcases List.mem_map.mp (List.mem_toFinset.mp ha_map) with ⟨s, hs, rfl⟩
      rw [AtomicRule.conclusion_zeroth]
      exact hH (.atom s.conclusion) (List.mem_map.mpr ⟨s, hs, rfl⟩)
  let canon2 (ps : Finset (List (AtomicRule Atom) × Atom)) (c : Atom) : AtomicRule Atom :=
    AtomicRule.mk ps.toList c
  let R : Finset (AtomicRule Atom) :=
    (CPrem.powerset ×ˢ four).image fun p ↦ canon2 p.1 p.2
  refine ⟨R, ?_, ?_⟩
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨⟨ps, c⟩, hmem, rfl⟩
    have hps : ps ⊆ CPrem := Finset.mem_powerset.mp (Finset.mem_product.mp hmem).1
    rw [AtomicRule.hasLevel_add_two_iff 0]
    intro q hq s hs
    rw [AtomicRule.premises_mk] at hq
    exact hCPrem_lvl q (hps (Finset.mem_toList.mp hq)) s hs
  · intro r hr hc
    let ps' : Finset (List (AtomicRule Atom) × Atom) :=
      CPrem.filter fun q' ↦ ∃ q ∈ r.premises, q.2 ∈ four ∧
        ∀ G : AtomicSystem Atom, G ∈ basis2 Atom → B₀ ⊆ G →
          (Derives G {s | s ∈ q.1} q.2 ↔ Derives G {s | s ∈ q'.1} q'.2)
    have hps' : ps' ⊆ CPrem := Finset.filter_subset _ _
    refine ⟨canon2 ps' r.conclusion,
      Finset.mem_image.mpr ⟨(ps', r.conclusion),
        Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hps', hc⟩, rfl⟩, ?_⟩
    intro F _ hB₀F
    rw [ruleValid_iff, ruleValid_iff]
    have hconc : (canon2 ps' r.conclusion).conclusion = r.conclusion :=
      AtomicRule.conclusion_mk ps'.toList r.conclusion
    constructor
    · intro h G hFG hprems
      rw [hconc]
      refine h G hFG fun q hq ↦ ?_
      by_cases hq4 : q.2 ∈ four
      · rcases hcanonPrem q ((AtomicRule.hasLevel_add_two_iff 0 r).mp hr q hq) hq4 with
          ⟨q', hq'CP, hiff⟩
        have hq'ps : q' ∈ ps' := Finset.mem_filter.mpr ⟨hq'CP, q, hq, hq4, hiff⟩
        have hmem : q' ∈ (canon2 ps' r.conclusion).premises := by
          rw [AtomicRule.premises_mk]
          exact Finset.mem_toList.mpr hq'ps
        exact (hiff G hFG.right_mem (hB₀F.trans hFG.subset)).mpr (hprems q' hmem)
      · exact Derives.of_zeroth (hFG.subset (hB₀F ⟨q.2, hq4, rfl⟩))
    · intro h G hFG hprems
      rw [← hconc]
      refine h G hFG fun q' hq' ↦ ?_
      rw [AtomicRule.premises_mk] at hq'
      have hq'filt := Finset.mem_filter.mp (Finset.mem_toList.mp hq')
      rcases hq'filt.2 with ⟨q, hq, _, hiff⟩
      exact (hiff G hFG.right_mem (hB₀F.trans hFG.subset)).mp (hprems q hq)

/-- Formalization Note 2 (`main.tex:197-199,248,446-450`): over the unrestricted second-level basis
$\mathfrak{B}_2$, whenever `x ≠ y`, `y ≠ z`, `y ≠ p`, and `z ≠ p` (in particular whenever `Atom`
has at least three distinct elements, taking `x = z`), the generalized Kreisel–Putnam axiom schema
fails for the hybrid $(\multimap, \land, \lor, 0)$ semantics. Specifically, for the `∨`-free
proposition `χ := (((x → y) → p) ∧ (z → p)) → p`, there exist propositions `φ, ψ` and an atomic
system `B ∈ basis2 Atom` such that `B` supports `χ → (φ ∨ ψ)` yet refutes
`(χ → φ) ∨ (χ → ψ)`. -/
theorem hybridZero_basis2_refutes_generalizedKP {Atom : Type u}
    {x y z p : Atom} (hxy : x ≠ y) (hyz : y ≠ z) (hyp : y ≠ p) (hzp : z ≠ p) :
    ∃ (χ φ ψ : Proposition Atom) (B : AtomicSystem Atom),
      IsOrFree χ ∧ B ∈ basis2 Atom ∧
      Supports (basis2 Atom) B (ofPropHybridZero (.imp χ (.or φ ψ))) ∧
      ¬ Supports (basis2 Atom) B (ofPropHybridZero (.or (.imp χ φ) (.imp χ ψ))) := by
  classical
  let four : Finset Atom := {x, y, z, p}
  let B₀ : AtomicSystem Atom := {AtomicRule.zeroth a | (a : Atom) (_ : a ∉ four)}
  have hB₀_mem : B₀ ∈ basis2 Atom := mem_basis2_iff.mpr fun s hs ↦ by
    rcases hs with ⟨a, _, rfl⟩
    exact AtomicRule.hasLevel_zeroth 2 a
  let C₁ : AtomicSystem Atom := B₀ ∪ {AtomicRule.first [x] y}
  have hC₁_mem : C₁ ∈ basis2 Atom := mem_basis2_iff.mpr fun s hs ↦ by
    rcases hs with hs0 | rfl
    · exact mem_basis2_iff.mp hB₀_mem s hs0
    · exact AtomicRule.hasLevel_mono (by omega) (AtomicRule.hasLevel_first [x] y)
  let C₂ : AtomicSystem Atom := B₀ ∪ {AtomicRule.zeroth z}
  have hC₂_mem : C₂ ∈ basis2 Atom := mem_basis2_iff.mpr fun s hs ↦ by
    rcases hs with hs0 | rfl
    · exact mem_basis2_iff.mp hB₀_mem s hs0
    · exact AtomicRule.hasLevel_zeroth 2 z
  let B : AtomicSystem Atom := admissibleClosure2 C₁ ∩ admissibleClosure2 C₂
  have hB_mem : B ∈ basis2 Atom := mem_basis2_iff.mpr fun s hs ↦ hs.1.1
  have hB₀B : B₀ ⊆ B := fun s hs ↦
    ⟨subset_admissibleClosure2 hC₁_mem (Or.inl hs),
      subset_admissibleClosure2 hC₂_mem (Or.inl hs)⟩
  let χ : Proposition Atom :=
    .imp (.and (.imp (.imp (.atom x) (.atom y)) (.atom p)) (.imp (.atom z) (.atom p))) (.atom p)
  have hχ_orFree : IsOrFree χ :=
    .imp (.and (.imp (.imp (.atom x) (.atom y)) (.atom p)) (.imp (.atom z) (.atom p))) (.atom p)
  -- Step A: C₁ supports χ.
  have hC₁χ : Supports (basis2 Atom) C₁ (ofPropHybridZero χ) := by
    simp only [χ, ofPropHybridZero_imp, ofPropHybridZero_and, ofPropHybridZero_atom]
    rw [supports_impE_iff, consequence_singleton_iff]
    intro E hC₁E hEand
    rw [supports_andI_iff] at hEand
    have hExy : Supports (basis2 Atom) E (.impE (.atom x) (.atom y)) := by
      rw [supports_impE_iff, consequence_singleton_iff]
      intro F hEF hFx
      rw [supports_atom_iff] at hFx ⊢
      have hstep : Derives F ∅ (AtomicRule.first [x] y).conclusion := by
        refine Derives.step (AtomicRule.first [x] y)
          (Or.inl (hEF.subset (hC₁E.subset (Or.inr rfl)))) fun u hu ↦ ?_
        simp only [AtomicRule.premises_first, List.map_cons, List.map_nil, List.mem_singleton] at hu
        subst hu
        simpa using hFx
      rwa [AtomicRule.conclusion_first] at hstep
    exact (consequence_singleton_iff _ _).mp ((supports_impE_iff _ _).mp hEand.1)
      E (BaseExtends.refl hC₁E.right_mem) hExy
  -- Step B: C₂ supports χ.
  have hC₂χ : Supports (basis2 Atom) C₂ (ofPropHybridZero χ) := by
    simp only [χ, ofPropHybridZero_imp, ofPropHybridZero_and, ofPropHybridZero_atom]
    rw [supports_impE_iff, consequence_singleton_iff]
    intro E hC₂E hEand
    rw [supports_andI_iff] at hEand
    exact (consequence_singleton_iff _ _).mp ((supports_impE_iff _ _).mp hEand.2)
      E (BaseExtends.refl hC₂E.right_mem)
      ((supports_atom_iff z).mpr (Derives.of_zeroth (hC₂E.subset (Or.inr rfl))))
  -- Step C & D: B refutes χ, witnessed by D = B ∪ {d₁, d₂}.
  let d₁ : AtomicRule Atom := AtomicRule.mk [([AtomicRule.zeroth x], y)] p
  have hd₁_lvl : d₁.HasLevel 2 := by
    rw [AtomicRule.hasLevel_add_two_iff 0]
    intro q hq s hs
    simp only [d₁, AtomicRule.premises_mk, List.mem_singleton] at hq; subst hq
    simp only [List.mem_singleton] at hs; subst hs
    exact AtomicRule.hasLevel_zeroth 0 x
  let d₂ : AtomicRule Atom := AtomicRule.first [z] p
  have hd₂_lvl : d₂.HasLevel 2 :=
    AtomicRule.hasLevel_mono (by omega) (AtomicRule.hasLevel_first [z] p)
  let D : AtomicSystem Atom := B ∪ {d₁, d₂}
  have hD_mem : D ∈ basis2 Atom := mem_basis2_iff.mpr fun s hs ↦ by
    rcases hs with hsB | rfl | hs'
    · exact mem_basis2_iff.mp hB_mem s hsB
    · exact hd₁_lvl
    · rw [Set.mem_singleton_iff] at hs'; subst hs'
      exact hd₂_lvl
  let G₁ (Δ : Set (AtomicRule Atom)) : AtomicSystem Atom :=
    B₀ ∪ {AtomicRule.first [x] y, AtomicRule.first [y] p, AtomicRule.first [z] p} ∪ Δ
  let G₂ (Δ : Set (AtomicRule Atom)) : AtomicSystem Atom :=
    B₀ ∪ {AtomicRule.zeroth z, d₁, AtomicRule.first [z] p} ∪ Δ
  have hG₁_mem : ∀ {Δ : Set (AtomicRule Atom)}, (∀ s ∈ Δ, s.HasLevel 0) →
      G₁ Δ ∈ basis2 Atom := by
    intro Δ hΔ
    refine mem_basis2_iff.mpr fun s hs ↦ ?_
    rcases hs with (hs0 | rfl | rfl | hs') | hsΔ
    · exact mem_basis2_iff.mp hB₀_mem s hs0
    · exact AtomicRule.hasLevel_mono (by omega) (AtomicRule.hasLevel_first [x] y)
    · exact AtomicRule.hasLevel_mono (by omega) (AtomicRule.hasLevel_first [y] p)
    · rw [Set.mem_singleton_iff] at hs'; subst hs'
      exact AtomicRule.hasLevel_mono (by omega) (AtomicRule.hasLevel_first [z] p)
    · exact AtomicRule.hasLevel_mono (by omega) (hΔ s hsΔ)
  have hG₂_mem : ∀ {Δ : Set (AtomicRule Atom)}, (∀ s ∈ Δ, s.HasLevel 0) →
      G₂ Δ ∈ basis2 Atom := by
    intro Δ hΔ
    refine mem_basis2_iff.mpr fun s hs ↦ ?_
    rcases hs with (hs0 | rfl | rfl | hs') | hsΔ
    · exact mem_basis2_iff.mp hB₀_mem s hs0
    · exact AtomicRule.hasLevel_zeroth 2 z
    · exact hd₁_lvl
    · rw [Set.mem_singleton_iff] at hs'; subst hs'
      exact AtomicRule.hasLevel_mono (by omega) (AtomicRule.hasLevel_first [z] p)
    · exact AtomicRule.hasLevel_mono (by omega) (hΔ s hsΔ)
  -- Sublemma D1: G₁ ∅ does not derive p.
  have hnotG₁p : ¬ Derives (G₁ ∅) ∅ p := by
    intro hp
    have hG₁_1 : ∀ r ∈ G₁ ∅, r.HasLevel 1 := by
      intro s hs
      rcases hs with (⟨a, _, rfl⟩ | rfl | rfl | hs') | hsE
      · exact AtomicRule.hasLevel_zeroth 1 a
      · exact AtomicRule.hasLevel_first [x] y
      · exact AtomicRule.hasLevel_first [y] p
      · rw [Set.mem_singleton_iff] at hs'; subst hs'
        exact AtomicRule.hasLevel_first [z] p
      · exact False.elim hsE
    have hp4 : p ∉ four := by
      refine Derives.mem_of_closed_basis1 hG₁_1 (S := {a | a ∉ four}) ?_ hp
      intro s hs hprems
      rcases hs with (⟨a, ha4, rfl⟩ | rfl | rfl | hs') | hsE
      · simpa [AtomicRule.conclusion_zeroth] using ha4
      · exact False.elim ((hprems ([], x) (by simp)) (by simp [four]))
      · exact False.elim ((hprems ([], y) (by simp)) (by simp [four]))
      · rw [Set.mem_singleton_iff] at hs'; subst hs'
        exact False.elim ((hprems ([], z) (by simp)) (by simp [four]))
      · exact False.elim hsE
    exact hp4 (by simp [four])
  -- Sublemma D2: if G₂ (Δ ∪ {zeroth x}) derives y, then G₁ Δ derives p.
  have hD2 : ∀ {Δ : Set (AtomicRule Atom)}, (∀ s ∈ Δ, s.HasLevel 0) →
      Derives (G₂ (Δ ∪ {AtomicRule.zeroth x})) ∅ y → Derives (G₁ Δ) ∅ p := by
    intro Δ hΔ hG₂y
    have hG₁y : Derives (G₁ Δ) ∅ y := by
      have hex : ∃ s ∈ G₂ (Δ ∪ {AtomicRule.zeroth x}), s.conclusion = y := by
        cases hG₂y with
        | step s hs _ => exact ⟨s, hs.elim id False.elim, rfl⟩
      rcases hex with ⟨s, hs, hconc⟩
      rcases hs with (hs0 | rfl | rfl | hsZP) | (hsΔ | hsX)
      · rcases hs0 with ⟨a, ha4, rfl⟩
        rw [AtomicRule.conclusion_zeroth] at hconc
        exact False.elim (ha4 (by simp [four, hconc]))
      · rw [AtomicRule.conclusion_zeroth] at hconc
        exact False.elim (hyz hconc.symm)
      · rw [AtomicRule.conclusion_mk] at hconc
        exact False.elim (hyp hconc.symm)
      · rw [Set.mem_singleton_iff] at hsZP; subst hsZP
        rw [AtomicRule.conclusion_first] at hconc
        exact False.elim (hyp hconc.symm)
      · have hnil : s.premises = [] := (AtomicRule.hasLevel_zero_iff s).mp (hΔ s hsΔ)
        rw [← hconc]
        refine Derives.step s (Or.inl (Or.inr hsΔ)) fun u hu ↦ ?_
        simp only [hnil, List.not_mem_nil] at hu
      · rw [Set.mem_singleton_iff] at hsX; subst hsX
        rw [AtomicRule.conclusion_zeroth] at hconc
        exact False.elim (hxy hconc)
    have hstep : Derives (G₁ Δ) ∅ (AtomicRule.first [y] p).conclusion := by
      refine Derives.step (AtomicRule.first [y] p)
        (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))) fun u hu ↦ ?_
      simp only [AtomicRule.premises_first, List.map_cons, List.map_nil, List.mem_singleton] at hu
      subst hu
      simpa using hG₁y
    rwa [AtomicRule.conclusion_first] at hstep
  -- Sublemma D3: inductive invariant on D = B ∪ {d₁, d₂}.
  have hD3 : ∀ {Δ : Set (AtomicRule Atom)} {a : Atom},
      Derives D Δ a → (∀ s ∈ Δ, s.HasLevel 0) →
      Derives (G₁ Δ) ∅ a ∧ Derives (G₂ Δ) ∅ a := by
    intro Δ a hda
    induction hda with
    | @step E' s hs hprems ih =>
      intro hE'
      rcases hs with (hsB | rfl | hs') | hsE'
      · have hC₁sub : C₁ ⊆ G₁ E' := fun t ht ↦ by
          rcases ht with ht0 | rfl
          · exact Or.inl (Or.inl ht0)
          · exact Or.inl (Or.inr (Or.inl rfl))
        have hC₂sub : C₂ ⊆ G₂ E' := fun t ht ↦ by
          rcases ht with ht0 | rfl
          · exact Or.inl (Or.inl ht0)
          · exact Or.inl (Or.inr (Or.inl rfl))
        have hprem_both : ∀ q ∈ s.premises,
            Derives (G₁ E') {t | t ∈ q.1} q.2 ∧ Derives (G₂ E') {t | t ∈ q.1} q.2 := by
          intro q hq
          have hsub : ∀ t ∈ E' ∪ {u | u ∈ q.1}, t.HasLevel 0 := fun t ht ↦ by
            rcases ht with htE' | htq
            · exact hE' t htE'
            · exact (AtomicRule.hasLevel_add_two_iff 0 s).mp hsB.1.1 q hq t htq
          have hih := ih q hq hsub
          refine ⟨(Derives.derives_iff_union).mpr ?_, (Derives.derives_iff_union).mpr ?_⟩
          · simpa only [G₁, Set.union_assoc] using hih.1
          · simpa only [G₂, Set.union_assoc] using hih.2
        exact ⟨(ruleValid_iff.mp hsB.1.2) (G₁ E') ⟨hC₁_mem, hG₁_mem hE', hC₁sub⟩
            (fun q hq ↦ (hprem_both q hq).1),
          (ruleValid_iff.mp hsB.2.2) (G₂ E') ⟨hC₂_mem, hG₂_mem hE', hC₂sub⟩
            (fun q hq ↦ (hprem_both q hq).2)⟩
      · have hsub : ∀ t ∈ E' ∪ {u | u ∈ ([AtomicRule.zeroth x] : List _)}, t.HasLevel 0 := by
          intro t ht
          rcases ht with htE' | ht1
          · exact hE' t htE'
          · simp only [Set.mem_ofPred_eq, List.mem_singleton] at ht1; subst ht1
            exact AtomicRule.hasLevel_zeroth 0 x
        have hG₂y : Derives (G₂ (E' ∪ {AtomicRule.zeroth x})) ∅ y := by
          have hih := (ih ([AtomicRule.zeroth x], y) (by simp [d₁]) hsub).2
          have hset : ({u | u ∈ [AtomicRule.zeroth x]} : Set (AtomicRule Atom)) =
              {AtomicRule.zeroth x} := by ext t; simp
          rwa [hset] at hih
        refine ⟨?_, ?_⟩
        · rw [AtomicRule.conclusion_mk]
          exact hD2 hE' hG₂y
        · rw [AtomicRule.conclusion_mk]
          have hstep : Derives (G₂ E') ∅ (AtomicRule.first [z] p).conclusion := by
            refine Derives.step (AtomicRule.first [z] p)
              (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl))))) fun u hu ↦ ?_
            simp only [AtomicRule.premises_first, List.map_cons, List.map_nil,
              List.mem_singleton] at hu
            subst hu
            simpa using Derives.of_zeroth (A := G₂ E') (Or.inl (Or.inr (Or.inl rfl)))
          rwa [AtomicRule.conclusion_first] at hstep
      · rw [Set.mem_singleton_iff] at hs'; subst hs'
        have hih := ih ([], z) (by simp [d₂]) (by
          intro t ht
          rcases ht with htE' | ht1
          · exact hE' t htE'
          · simp only [Set.mem_ofPred_eq, List.not_mem_nil] at ht1)
        refine ⟨?_, ?_⟩
        · have hstep : Derives (G₁ E') ∅ (AtomicRule.first [z] p).conclusion := by
            refine Derives.step (AtomicRule.first [z] p)
              (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl))))) fun u hu ↦ ?_
            simp only [AtomicRule.premises_first, List.map_cons, List.map_nil,
              List.mem_singleton] at hu
            subst hu
            simpa using hih.1
          simpa only [d₂] using hstep
        · have hstep : Derives (G₂ E') ∅ (AtomicRule.first [z] p).conclusion := by
            refine Derives.step (AtomicRule.first [z] p)
              (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl))))) fun u hu ↦ ?_
            simp only [AtomicRule.premises_first, List.map_cons, List.map_nil,
              List.mem_singleton] at hu
            subst hu
            simpa using hih.2
          simpa only [d₂] using hstep
      · have hnil : s.premises = [] := (AtomicRule.hasLevel_zero_iff s).mp (hE' s hsE')
        refine ⟨Derives.step s (Or.inl (Or.inr hsE')) fun q hq ↦ ?_,
          Derives.step s (Or.inl (Or.inr hsE')) fun q hq ↦ ?_⟩
        · simp only [hnil, List.not_mem_nil] at hq
        · simp only [hnil, List.not_mem_nil] at hq
  have hnotBχ : ¬ Supports (basis2 Atom) B (ofPropHybridZero χ) := by
    intro hBχ
    simp only [χ, ofPropHybridZero_imp, ofPropHybridZero_and, ofPropHybridZero_atom] at hBχ
    rw [supports_impE_iff, consequence_singleton_iff] at hBχ
    have hDprem : Supports (basis2 Atom) D
        (.andI (.impE (.impE (.atom x) (.atom y)) (.atom p)) (.impE (.atom z) (.atom p))) := by
      rw [supports_andI_iff]
      refine ⟨?_, ?_⟩
      · rw [supports_impE_iff, consequence_singleton_iff]
        intro E hDE hExy
        rw [supports_atom_iff]
        have hstep : Derives E ∅ d₁.conclusion := by
          refine Derives.step d₁ (Or.inl (hDE.subset (Or.inr (Or.inl rfl)))) fun q hq ↦ ?_
          simp only [d₁, AtomicRule.premises_mk, List.mem_singleton] at hq; subst hq
          rw [Set.empty_union, Derives.derives_iff_union]
          have hEzx : E ∪ {s | s ∈ [AtomicRule.zeroth x]} ∈ basis2 Atom :=
            mem_basis2_iff.mpr fun s hs ↦ by
              rcases hs with hsE | hs1
              · exact mem_basis2_iff.mp hDE.right_mem s hsE
              · simp only [Set.mem_ofPred_eq, List.mem_singleton] at hs1; subst hs1
                exact AtomicRule.hasLevel_zeroth 2 x
          rw [supports_impE_iff, consequence_singleton_iff] at hExy
          exact (supports_atom_iff y).mp (hExy _ ⟨hDE.right_mem, hEzx, Set.subset_union_left⟩
            ((supports_atom_iff x).mpr (Derives.of_zeroth (Or.inr (List.mem_singleton_self _)))))
        rwa [AtomicRule.conclusion_mk] at hstep
      · rw [supports_impE_iff, consequence_singleton_iff]
        intro E hDE hEz
        rw [supports_atom_iff] at hEz ⊢
        have hstep : Derives E ∅ d₂.conclusion := by
          refine Derives.step d₂ (Or.inl (hDE.subset (Or.inr (Or.inr rfl)))) fun u hu ↦ ?_
          simp only [d₂, AtomicRule.premises_first, List.map_cons, List.map_nil,
            List.mem_singleton] at hu
          subst hu
          simpa using hEz
        rwa [AtomicRule.conclusion_first] at hstep
    have hDp : Derives D ∅ p :=
      (supports_atom_iff p).mp (hBχ D ⟨hB_mem, hD_mem, Set.subset_union_left⟩ hDprem)
    exact hnotG₁p (hD3 hDp (fun _ h ↦ False.elim h)).1
  -- Step E: Build φ and ψ from the finite canonical 2nd-level rule set R.
  rcases exists_finite_canon_basis2 four with ⟨R, hRlvl, hRcanon⟩
  let L₁ : List (Proposition Atom) :=
    (R.toList.filter fun r ↦ decide (¬ RuleValid (basis2 Atom) C₁ r)).map rule2Formula
  let L₂ : List (Proposition Atom) :=
    (R.toList.filter fun r ↦ decide (¬ RuleValid (basis2 Atom) C₂ r)).map rule2Formula
  let φ : Proposition Atom := disjList L₁
  let ψ : Proposition Atom := disjList L₂
  refine ⟨χ, φ, ψ, B, hχ_orFree, hB_mem, ?_, ?_⟩
  · -- B supports χ → (φ ∨ ψ).
    simp only [ofPropHybridZero_imp, ofPropHybridZero_or]
    rw [supports_impE_iff, consequence_singleton_iff]
    intro E hBE hEχ
    rw [supports_orI_iff]
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨hnotφ, hnotψ⟩
    have hEsubB : E ⊆ B := by
      intro r hrE
      have hrlvl : r.HasLevel 2 := mem_basis2_iff.mp hBE.right_mem r hrE
      have hrEvalid : RuleValid (basis2 Atom) E r := ruleValid_of_mem hrE
      by_cases hrc : r.conclusion ∈ four
      · rcases hRcanon r hrlvl hrc with ⟨r', hr'R, hiff⟩
        have hr'lvl : r'.HasLevel 2 := hRlvl r' hr'R
        have hr'E : Supports (basis2 Atom) E (ofPropHybridZero (rule2Formula r')) :=
          (supports_rule2Formula_iff hr'lvl).mpr
            ((hiff E hBE.right_mem (hB₀B.trans hBE.subset)).mp hrEvalid)
        have hC₁r' : RuleValid (basis2 Atom) C₁ r' := by
          by_contra hnot
          apply hnotφ
          rw [supports_disjList_iff]
          refine Or.inr ⟨rule2Formula r', List.mem_map.mpr ⟨r', ?_, rfl⟩, hr'E⟩
          exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr hr'R, by simp [hnot]⟩
        have hC₂r' : RuleValid (basis2 Atom) C₂ r' := by
          by_contra hnot
          apply hnotψ
          rw [supports_disjList_iff]
          refine Or.inr ⟨rule2Formula r', List.mem_map.mpr ⟨r', ?_, rfl⟩, hr'E⟩
          exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr hr'R, by simp [hnot]⟩
        exact ⟨⟨hrlvl, (hiff C₁ hC₁_mem Set.subset_union_left).mpr hC₁r'⟩,
          ⟨hrlvl, (hiff C₂ hC₂_mem Set.subset_union_left).mpr hC₂r'⟩⟩
      · exact ⟨⟨hrlvl, ruleValid_iff.mpr fun F hCF _ ↦
          Derives.of_zeroth (hCF.subset (Or.inl ⟨r.conclusion, hrc, rfl⟩))⟩,
          ⟨hrlvl, ruleValid_iff.mpr fun F hCF _ ↦
          Derives.of_zeroth (hCF.subset (Or.inl ⟨r.conclusion, hrc, rfl⟩))⟩⟩
    have hEB : E = B := Set.Subset.antisymm hEsubB hBE.subset
    rw [hEB] at hEχ
    exact hnotBχ hEχ
  · -- B refutes (χ → φ) ∨ (χ → ψ).
    simp only [ofPropHybridZero_or, ofPropHybridZero_imp]
    rw [supports_orI_iff]
    rintro (hleft | hright)
    · rw [supports_impE_iff, consequence_singleton_iff] at hleft
      have hExt : BaseExtends (basis2 Atom) B (admissibleClosure2 C₁) :=
        ⟨hB_mem, admissibleClosure2_mem_basis2 C₁, Set.inter_subset_left⟩
      have hClχ : Supports (basis2 Atom) (admissibleClosure2 C₁) (ofPropHybridZero χ) :=
        (supports_admissibleClosure2_iff hC₁_mem (isHybridZero_ofPropHybridZero χ).noImpI).mpr hC₁χ
      have hC₁φ : Supports (basis2 Atom) C₁ (ofPropHybridZero φ) :=
        (supports_admissibleClosure2_iff hC₁_mem (isHybridZero_ofPropHybridZero φ).noImpI).mp
          (hleft _ hExt hClχ)
      rw [supports_disjList_iff] at hC₁φ
      rcases hC₁φ with ⟨_, hbot⟩ | ⟨α, hα, hsuppα⟩
      · have hC₁p : Derives C₁ ∅ p := (supports_atom_iff p).mp ((supports_botE_iff.mp hbot) p)
        exact hnotG₁p (Derives.mono_system (fun s hs ↦ by
          rcases hs with hs0 | rfl
          · exact Or.inl (Or.inl hs0)
          · exact Or.inl (Or.inr (Or.inl rfl))) hC₁p)
      · rcases List.mem_map.mp hα with ⟨r, hr, rfl⟩
        rcases List.mem_filter.mp hr with ⟨hrR, hrnot⟩
        have hnot : ¬ RuleValid (basis2 Atom) C₁ r := by simpa using hrnot
        exact hnot ((supports_rule2Formula_iff (hRlvl r (Finset.mem_toList.mp hrR))).mp hsuppα)
    · rw [supports_impE_iff, consequence_singleton_iff] at hright
      have hExt : BaseExtends (basis2 Atom) B (admissibleClosure2 C₂) :=
        ⟨hB_mem, admissibleClosure2_mem_basis2 C₂, Set.inter_subset_right⟩
      have hClχ : Supports (basis2 Atom) (admissibleClosure2 C₂) (ofPropHybridZero χ) :=
        (supports_admissibleClosure2_iff hC₂_mem (isHybridZero_ofPropHybridZero χ).noImpI).mpr hC₂χ
      have hC₂ψ : Supports (basis2 Atom) C₂ (ofPropHybridZero ψ) :=
        (supports_admissibleClosure2_iff hC₂_mem (isHybridZero_ofPropHybridZero ψ).noImpI).mp
          (hright _ hExt hClχ)
      rw [supports_disjList_iff] at hC₂ψ
      rcases hC₂ψ with ⟨_, hbot⟩ | ⟨α, hα, hsuppα⟩
      · have hC₂p : Derives C₂ ∅ p := (supports_atom_iff p).mp ((supports_botE_iff.mp hbot) p)
        have hC₂1 : C₂ ∈ basis1 Atom := mem_basis1_iff.mpr fun s hs ↦ by
          rcases hs with ⟨a, _, rfl⟩ | rfl
          · exact AtomicRule.hasLevel_zeroth 1 a
          · exact AtomicRule.hasLevel_zeroth 1 z
        have hp_in : p ∉ four ∨ p = z := by
          refine Derives.mem_of_closed_basis1 (mem_basis1_iff.mp hC₂1)
            (S := {a | a ∉ four ∨ a = z}) ?_ hC₂p
          intro s hs _
          rcases hs with ⟨a, ha4, rfl⟩ | rfl
          · exact Or.inl (by simpa [AtomicRule.conclusion_zeroth] using ha4)
          · exact Or.inr (AtomicRule.conclusion_zeroth z)
        rcases hp_in with hp4 | hpz
        · exact hp4 (by simp [four])
        · exact hzp hpz.symm
      · rcases List.mem_map.mp hα with ⟨r, hr, rfl⟩
        rcases List.mem_filter.mp hr with ⟨hrR, hrnot⟩
        have hnot : ¬ RuleValid (basis2 Atom) C₂ r := by simpa using hrnot
        exact hnot ((supports_rule2Formula_iff (hRlvl r (Finset.mem_toList.mp hrR))).mp hsuppα)

/-- Direct corollary: whenever `Atom` contains three pairwise distinct elements `y, z, p` (setting
`x = z`), the generalized Kreisel–Putnam axiom schema is not valid over unrestricted
$\mathfrak{B}_2$. -/
theorem not_valid_basis2_generalizedKP {Atom : Type u}
    {y z p : Atom} (hyz : y ≠ z) (hyp : y ≠ p) (hzp : z ≠ p) :
    ∃ χ φ ψ : Proposition Atom,
      IsOrFree χ ∧
      ¬ Valid (basis2 Atom) (ofPropHybridZero
        (.imp (.imp χ (.or φ ψ)) (.or (.imp χ φ) (.imp χ ψ)))) := by
  rcases hybridZero_basis2_refutes_generalizedKP hyz.symm hyz hyp hzp with
    ⟨χ, φ, ψ, B, hχ, hB, hprem, hnot⟩
  refine ⟨χ, φ, ψ, hχ, fun hval ↦ hnot ?_⟩
  have hBval := (valid_iff _).mp hval B hB
  rw [ofPropHybridZero_imp, supports_impE_iff, consequence_singleton_iff] at hBval
  exact hBval B (BaseExtends.refl hB) hprem

/-! ### Part 4: Concrete Intended-Domain Non-Vacuity Witnesses on `Atom := ℕ` -/

/-- Non-vacuity witness: `basis1 ℕ`, `basis2 ℕ`, and `basisOmega ℕ` all contain nontrivial bases
with genuine atomic rules and derivations, and `basis2 ℕ` vs. `basisOmega ℕ` witness both the
disproof and the sharp repair of the generalized Kreisel–Putnam axiom. -/
theorem nonvacuity_witness_nat :
    let r0 : AtomicRule ℕ := AtomicRule.zeroth 0
    let r1 : AtomicRule ℕ := AtomicRule.first [0] 1
    let r2 : AtomicRule ℕ := AtomicRule.mk [([AtomicRule.zeroth 2], 3)] 4
    ({r0, r1} : AtomicSystem ℕ) ∈ basis1 ℕ ∧
      ({r0, r1, r2} : AtomicSystem ℕ) ∈ basis2 ℕ ∧
      Derives ({r0, r1} : AtomicSystem ℕ) ∅ 1 ∧
      IsOrFree (Proposition.imp (Proposition.atom 0) (Proposition.atom 1)) ∧
      (∃ χ φ ψ : Proposition ℕ, IsOrFree χ ∧
        ¬ Valid (basis2 ℕ) (ofPropHybridZero
          (.imp (.imp χ (.or φ ψ)) (.or (.imp χ φ) (.imp χ ψ))))) ∧
      Valid (basisOmega ℕ) (ofPropHybridZero
        (.imp (.imp (.atom 0) (.or (.atom 1) (.atom 2)))
          (.or (.imp (.atom 0) (.atom 1)) (.imp (.atom 0) (.atom 2))))) := by
  intro r0 r1 r2
  refine ⟨?_, ?_, ?_, .imp (.atom 0) (.atom 1), ?_, ?_⟩
  · refine mem_basis1_iff.mpr fun s hs ↦ ?_
    rcases hs with rfl | hs'
    · exact AtomicRule.hasLevel_zeroth 1 0
    · rw [Set.mem_singleton_iff] at hs'; subst hs'
      exact AtomicRule.hasLevel_first [0] 1
  · refine mem_basis2_iff.mpr fun s hs ↦ ?_
    rcases hs with rfl | rfl | hs'
    · exact AtomicRule.hasLevel_zeroth 2 0
    · exact AtomicRule.hasLevel_mono (by omega) (AtomicRule.hasLevel_first [0] 1)
    · rw [Set.mem_singleton_iff] at hs'; subst hs'
      rw [AtomicRule.hasLevel_add_two_iff 0]
      intro q hq t ht
      simp only [r2, AtomicRule.premises_mk, List.mem_singleton] at hq; subst hq
      simp only [List.mem_singleton] at ht; subst ht
      exact AtomicRule.hasLevel_zeroth 0 2
  · have hstep : Derives ({r0, r1} : AtomicSystem ℕ) ∅ r1.conclusion := by
      refine Derives.step r1 (Or.inl (Or.inr rfl)) fun u hu ↦ ?_
      simp only [r1, AtomicRule.premises_first, List.map_cons, List.map_nil,
        List.mem_singleton] at hu
      subst hu
      simpa using Derives.of_zeroth (A := ({r0, r1} : AtomicSystem ℕ)) (Or.inl rfl)
    rwa [AtomicRule.conclusion_first] at hstep
  · exact not_valid_basis2_generalizedKP (y := (0 : ℕ)) (z := 1) (p := 2)
      (by decide) (by decide) (by decide)
  · exact valid_generalizedKP_basisOmega (.atom 0) (.atom 1) (.atom 2)

/-- Non-vacuity witness for the intrinsic logic-programming correspondence (`IntrinsicLP`) on
`Atom := ℕ`: a nonempty level-2 goal formula is simultaneously supported by `Supports` and
derivable by `GoalDerives`. -/
theorem nonvacuity_intrinsic_lp_nat :
    let g : GoalFormula ℕ :=
      .imp (AtomicRule.zeroth 0) [AtomicRule.first [0] 1] (.and (.atom 0) (.atom 1))
    GoalFormula.AllRulesHaveLevel 2 g ∧
      Supports (basis2 ℕ) ∅ g.toFormula ∧
      GoalDerives ∅ g := by
  intro g
  have hlvl : GoalFormula.AllRulesHaveLevel 2 g := by
    rw [GoalFormula.allRulesHaveLevel_imp, GoalFormula.allRulesHaveLevel_and]
    refine ⟨?_, GoalFormula.allRulesHaveLevel_atom 2 0, GoalFormula.allRulesHaveLevel_atom 2 1⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact AtomicRule.hasLevel_zeroth 2 0
    · simp only [List.mem_singleton] at hr'; subst hr'
      exact AtomicRule.hasLevel_mono (by omega) (AtomicRule.hasLevel_first [0] 1)
  have hgd : GoalDerives (∅ : AtomicSystem ℕ) g := by
    refine GoalDerives.imp ?_
    refine GoalDerives.and ?_ ?_
    · rw [goalDerives_atom_iff_derives]
      exact Derives.of_zeroth (Or.inr (List.mem_cons_self ..))
    · rw [goalDerives_atom_iff_derives]
      have hstep : Derives ((∅ : AtomicSystem ℕ) ∪ {r | r ∈ [AtomicRule.zeroth 0,
          AtomicRule.first [0] 1]}) ∅ (AtomicRule.first [0] 1).conclusion := by
        refine Derives.step (AtomicRule.first [0] 1)
          (Or.inl (Or.inr (List.mem_cons_of_mem _ (List.mem_singleton_self _)))) fun u hu ↦ ?_
        simp only [AtomicRule.premises_first, List.map_cons, List.map_nil,
          List.mem_singleton] at hu
        subst hu
        simpa using Derives.of_zeroth
          (A := (∅ : AtomicSystem ℕ) ∪ {r | r ∈ [AtomicRule.zeroth 0, AtomicRule.first [0] 1]})
          (Or.inr (List.mem_cons_self ..))
      rwa [AtomicRule.conclusion_first] at hstep
  have hsupp : Supports (basis2 ℕ) ∅ g.toFormula :=
    (intrinsic_supports_basis2_iff_goalDerives (mem_basis2_iff.mpr fun _ h ↦ False.elim h) hlvl).mpr
      hgd
  exact ⟨hlvl, hsupp, hgd⟩

end

end Papers.arxiv_2503_05355
