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

public import Cslib.Logics.Propositional.NaturalDeduction.Basic
public import Papers.arxiv_2503_05355.ExtrinsicLogic
import Mathlib.Data.Finset.Insert

/-!
# Hybrid Semantics and General Inquisitive Logic over $\mathfrak{B}_\omega$

This module formalizes General Inquisitive Logic (`InqL` = `IPL` + the generalized
Kreisel–Putnam axiom schema, `main.tex`, lines 446–450)
and proves full soundness and completeness of the repaired hybrid base-extension semantics
($\multimap, \land, \lor, 0$) over $\mathfrak{B}_\omega$. (See `HybridCounterexamples.lean`
and `README.md` `## Formalization Notes` for compiling counterexamples showing that replacing
extrinsic $0$ with intrinsic $\bot$ or restricting arbitrary bases to $\mathfrak{B}_2$ falsifies
the characterization.)

## Main definitions

- `IsOrFree`: predicate for $\lor$-free `Cslib.Logic.PL.Proposition`s.
- `GeneralizedKP` and `InqL`: the generalized Kreisel–Putnam axiom schema
  $(\chi \to (\phi \lor \psi)) \to ((\chi \to \phi) \lor (\chi \to \psi))$ ($\chi$ $\lor$-free,
  `main.tex:448`) and General Inquisitive Logic.
- `RuleValid` and `admissibleClosure`: rule admissibility closure $\overline{\mathscr{B}}$ of a
  base relative to a basis.
- `dualizeRule`: exact rule-premise dualization for arbitrary-level atomic rules in
  $\mathfrak{B}_\omega$.

## Main results

- `supports_admissibleClosure_hybridZero_iff`: extensional equivalence between $\mathscr{B}$ and
  $\overline{\mathscr{B}}$ for all hybrid formulae.
- `ruleValid_basisOmega_iff_derives_dualize` and `derives_of_union_admissibleClosure_inter`:
  exact dualization and distributivity of admissible closures in $\mathfrak{B}_\omega$.
- `supports_admissibleClosure_inter_of_isOrFree` and `valid_generalizedKP_basisOmega`:
  preservation of $\lor$-free formulae under admissible meets and validity of the generalized
  Kreisel–Putnam axiom over $\mathfrak{B}_\omega$.
- `soundness_inql_basisOmega`, `exists_resolution_normal_form`, and
  `hybridZero_basisOmega_valid_iff_inql`: resolution normal form and full soundness and
  completeness of `InqL` for the hybrid $(\multimap, \land, \lor, 0)$ semantics over
  $\mathfrak{B}_\omega$.
-/

public section

universe u

namespace Papers.arxiv_2503_05355

open Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction Cslib.Logic.InferenceSystem

/-! ### General Inquisitive Logic (`InqL`) and Generalized Kreisel–Putnam (`main.tex:446-450`) -/

/-- Predicate asserting that a `Cslib.Logic.PL.Proposition` contains no disjunction `∨`
(`main.tex:450`). -/
inductive IsOrFree {Atom : Type u} : Proposition Atom → Prop where
  | atom (p : Atom) : IsOrFree (.atom p)
  | falsum : IsOrFree .falsum
  | and {φ ψ} : IsOrFree φ → IsOrFree ψ → IsOrFree (.and φ ψ)
  | imp {φ ψ} : IsOrFree φ → IsOrFree ψ → IsOrFree (.imp φ ψ)

/-- The generalized Kreisel–Putnam axiom schema (`main.tex:448-450`):
`(χ → (φ ∨ ψ)) → ((χ → φ) ∨ (χ → ψ))` as `χ` ranges over `∨`-free propositions. -/
def GeneralizedKP (Atom : Type u) : Set (Proposition Atom) :=
  {Proposition.imp (Proposition.imp χ (Proposition.or φ ψ))
      (Proposition.or (Proposition.imp χ φ) (Proposition.imp χ ψ)) |
    (χ : Proposition Atom) (φ : Proposition Atom) (ψ : Proposition Atom) (_ : IsOrFree χ)}

/-- General Inquisitive Logic (`InqL`, Punčochář 2016; `main.tex:446-450`), defined as
intuitionistic natural deduction extended with the generalized Kreisel–Putnam axiom schema. -/
abbrev InqL (Atom : Type u) : Set (Proposition Atom) := GeneralizedKP Atom

/-- Membership characterization for `GeneralizedKP`. -/
theorem mem_generalizedKP {Atom : Type u} {χ : Proposition Atom} (hχ : IsOrFree χ)
    (φ ψ : Proposition Atom) :
    Proposition.imp (Proposition.imp χ (Proposition.or φ ψ))
      (Proposition.or (Proposition.imp χ φ) (Proposition.imp χ ψ)) ∈ GeneralizedKP Atom :=
  ⟨χ, φ, ψ, hχ, rfl⟩

/-- Exact iff characterization of membership in `GeneralizedKP`. -/
theorem mem_generalizedKP_iff {Atom : Type u} {A : Proposition Atom} :
    A ∈ GeneralizedKP Atom ↔
      ∃ χ φ ψ : Proposition Atom, IsOrFree χ ∧
        A = Proposition.imp (Proposition.imp χ (Proposition.or φ ψ))
          (Proposition.or (Proposition.imp χ φ) (Proposition.imp χ ψ)) := by
  constructor
  · rintro ⟨χ, φ, ψ, hχ, rfl⟩
    exact ⟨χ, φ, ψ, hχ, rfl⟩
  · rintro ⟨χ, φ, ψ, hχ, rfl⟩
    exact ⟨χ, φ, ψ, hχ, rfl⟩

/-! ### Hybrid Soundness of `IPL` and Agreement with Extrinsic Support on `∨`-Free Formulae -/

/-- `efq` holds for the hybrid $(\multimap, \land, \lor, 0)$ semantics over every basis `𝔖`. -/
theorem supports_hybridZero_of_botE {Atom : Type u} {𝔖 : Basis Atom} {B : AtomicSystem Atom}
    (hbot : Supports 𝔖 B .botE) (φ : Proposition Atom) :
    Supports 𝔖 B (ofPropHybridZero φ) := by
  induction φ generalizing B with
  | atom p =>
    rw [ofPropHybridZero_atom]
    exact (supports_botE_iff.mp hbot) p
  | falsum =>
    rw [ofPropHybridZero_falsum]
    exact hbot
  | and _ _ ih1 ih2 =>
    rw [ofPropHybridZero_and, supports_andI_iff]
    exact ⟨ih1 hbot, ih2 hbot⟩
  | or _ _ ih1 _ =>
    rw [ofPropHybridZero_or, supports_orI_iff]
    exact Or.inl (ih1 hbot)
  | imp _ _ _ ih2 =>
    rw [ofPropHybridZero_imp, supports_impE_iff, consequence_singleton_iff]
    intro C hBC _
    exact ih2 (supports_mono_of_noImpI NoImpI.botE hBC hbot)

/-- General soundness helper for hybrid $(\multimap, \land, \lor, 0)$ natural deduction derivations
when every axiom in `T` is valid over `𝔖`. -/
theorem soundness_nd_hybridZero {Atom : Type u} [DecidableEq Atom] (𝔖 : Basis Atom)
    {T : Set (Proposition Atom)}
    (hT : ∀ A ∈ T, Valid 𝔖 (ofPropHybridZero A))
    {Γ : Ctx Atom} {φ : Proposition Atom}
    (h : DerivableIn (ND T) (Γ ⊢ φ)) :
    ValidConsequence 𝔖 (ofPropHybridZero '' (Γ : Set (Proposition Atom)))
      (ofPropHybridZero φ) := by
  rcases h with ⟨d⟩
  change Derivation T Γ φ at d
  rw [validConsequence_iff]
  induction d with
  | @ax Γ' A hA =>
    intro B _
    rw [consequence_iff]
    intro C hBC _
    exact (valid_iff (ofPropHybridZero A)).mp (hT A hA) C hBC.right_mem
  | @ass Γ' A hA =>
    intro B _
    rw [consequence_iff]
    intro C _ hΓ
    exact hΓ (ofPropHybridZero A) ⟨A, hA, rfl⟩
  | @efq Γ' A _ ih =>
    intro B hB
    rw [consequence_iff]
    intro C hBC hΓ
    have hbot : Supports 𝔖 C .botE := by
      have h0 := (consequence_iff _ _).mp (ih B hB) C hBC hΓ
      change Supports 𝔖 C (ofPropHybridZero .falsum) at h0
      rwa [ofPropHybridZero_falsum] at h0
    exact supports_hybridZero_of_botE hbot A
  | @andI Γ' A B' _ _ ih1 ih2 =>
    intro base hbase
    rw [consequence_iff]
    intro C hBC hΓ
    change Supports 𝔖 C (ofPropHybridZero (.and A B'))
    rw [ofPropHybridZero_and, supports_andI_iff]
    exact ⟨(consequence_iff _ _).mp (ih1 base hbase) C hBC hΓ,
      (consequence_iff _ _).mp (ih2 base hbase) C hBC hΓ⟩
  | @andE₁ Γ' A B' _ ih =>
    intro base hbase
    rw [consequence_iff]
    intro C hBC hΓ
    have hand := (consequence_iff _ _).mp (ih base hbase) C hBC hΓ
    change Supports 𝔖 C (ofPropHybridZero (.and A B')) at hand
    rw [ofPropHybridZero_and, supports_andI_iff] at hand
    exact hand.1
  | @andE₂ Γ' A B' _ ih =>
    intro base hbase
    rw [consequence_iff]
    intro C hBC hΓ
    have hand := (consequence_iff _ _).mp (ih base hbase) C hBC hΓ
    change Supports 𝔖 C (ofPropHybridZero (.and A B')) at hand
    rw [ofPropHybridZero_and, supports_andI_iff] at hand
    exact hand.2
  | @orI₁ Γ' A B' _ ih =>
    intro base hbase
    rw [consequence_iff]
    intro C hBC hΓ
    change Supports 𝔖 C (ofPropHybridZero (.or A B'))
    rw [ofPropHybridZero_or, supports_orI_iff]
    exact Or.inl ((consequence_iff _ _).mp (ih base hbase) C hBC hΓ)
  | @orI₂ Γ' A B' _ ih =>
    intro base hbase
    rw [consequence_iff]
    intro C hBC hΓ
    change Supports 𝔖 C (ofPropHybridZero (.or A B'))
    rw [ofPropHybridZero_or, supports_orI_iff]
    exact Or.inr ((consequence_iff _ _).mp (ih base hbase) C hBC hΓ)
  | @orE Γ' A B' E _ _ _ ihd ih1 ih2 =>
    intro base hbase
    rw [consequence_iff]
    intro C hBC hΓ
    have hor := (consequence_iff _ _).mp (ihd base hbase) C hBC hΓ
    change Supports 𝔖 C (ofPropHybridZero (.or A B')) at hor
    rw [ofPropHybridZero_or, supports_orI_iff] at hor
    rcases hor with hA | hB'
    · refine (consequence_iff _ _).mp (ih1 base hbase) C hBC ?_
      rintro _ ⟨ψ, hψ, rfl⟩
      rcases Finset.mem_insert.mp hψ with rfl | hψΓ
      · exact hA
      · exact hΓ _ ⟨ψ, hψΓ, rfl⟩
    · refine (consequence_iff _ _).mp (ih2 base hbase) C hBC ?_
      rintro _ ⟨ψ, hψ, rfl⟩
      rcases Finset.mem_insert.mp hψ with rfl | hψΓ
      · exact hB'
      · exact hΓ _ ⟨ψ, hψΓ, rfl⟩
  | @impI A B' Γ' _ ih =>
    intro base hbase
    rw [consequence_iff]
    intro C hBC hΓ
    change Supports 𝔖 C (ofPropHybridZero (.imp A B'))
    rw [ofPropHybridZero_imp, supports_impE_iff, consequence_singleton_iff]
    intro D hCD hDA
    refine (consequence_iff _ _).mp (ih base hbase) D (hBC.trans hCD) ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    rcases Finset.mem_insert.mp hψ with rfl | hψΓ
    · exact hDA
    · exact supports_mono_of_noImpI (isHybridZero_ofPropHybridZero ψ).noImpI hCD
        (hΓ _ ⟨ψ, hψΓ, rfl⟩)
  | @impE Γ' A B' _ _ ih1 ih2 =>
    intro base hbase
    rw [consequence_iff]
    intro C hBC hΓ
    have himp := (consequence_iff _ _).mp (ih1 base hbase) C hBC hΓ
    change Supports 𝔖 C (ofPropHybridZero (.imp A B')) at himp
    rw [ofPropHybridZero_imp, supports_impE_iff, consequence_singleton_iff] at himp
    exact himp C (BaseExtends.refl hBC.right_mem)
      ((consequence_iff _ _).mp (ih2 base hbase) C hBC hΓ)

/-- On `∨`-free propositions, hybrid $(\multimap, \land, \lor, 0)$ support agrees with extrinsic
$(\multimap, \otimes, \oplus, 0)$ support across every basis `𝔖`. -/
theorem supports_ofPropHybridZero_iff_ofPropExtrinsic {Atom : Type u} {𝔖 : Basis Atom}
    {B : AtomicSystem Atom} (hB : B ∈ 𝔖) {φ : Proposition Atom} (hφ : IsOrFree φ) :
    Supports 𝔖 B (ofPropHybridZero φ) ↔ Supports 𝔖 B (ofPropExtrinsic φ) := by
  induction hφ generalizing B with
  | atom p => rw [ofPropHybridZero_atom, ofPropExtrinsic_atom]
  | falsum => rw [ofPropHybridZero_falsum, ofPropExtrinsic_falsum]
  | and _ _ ih1 ih2 =>
    rw [ofPropHybridZero_and, ofPropExtrinsic_and, supports_andI_iff,
      supports_andE_iff_andI hB (isExtrinsic_ofPropExtrinsic _) (isExtrinsic_ofPropExtrinsic _),
      ih1 hB, ih2 hB]
  | imp _ _ ih1 ih2 =>
    rw [ofPropHybridZero_imp, ofPropExtrinsic_imp, supports_impE_iff, supports_impE_iff,
      consequence_singleton_iff, consequence_singleton_iff]
    exact ⟨fun h C hBC h1 ↦ (ih2 hBC.right_mem).mp (h C hBC ((ih1 hBC.right_mem).mpr h1)),
      fun h C hBC h1 ↦ (ih2 hBC.right_mem).mpr (h C hBC ((ih1 hBC.right_mem).mp h1))⟩

/-! ### Admissible Closures, Rule Dualization, and Distributivity in $\mathfrak{B}_\omega$ -/

/-- A rule `r` is admissible (valid) in a base `B` relative to a basis `𝔖` iff every
`𝔖`-extension `E ⊇ B` deriving all premises of `r` also derives its conclusion. -/
def RuleValid {Atom : Type u} (𝔖 : Basis Atom) (B : AtomicSystem Atom) (r : AtomicRule Atom) :
    Prop :=
  ∀ E, BaseExtends 𝔖 B E →
    (∀ p ∈ r.premises, Derives E {s | s ∈ p.1} p.2) → Derives E ∅ r.conclusion

/-- Characterization of `RuleValid`. -/
theorem ruleValid_iff {Atom : Type u} {𝔖 : Basis Atom} {B : AtomicSystem Atom}
    {r : AtomicRule Atom} :
    RuleValid 𝔖 B r ↔
      ∀ E, BaseExtends 𝔖 B E →
        (∀ p ∈ r.premises, Derives E {s | s ∈ p.1} p.2) → Derives E ∅ r.conclusion := Iff.rfl

/-- Every rule belonging to `B` is valid in `B`. -/
theorem ruleValid_of_mem {Atom : Type u} {𝔖 : Basis Atom} {B : AtomicSystem Atom}
    {r : AtomicRule Atom} (hr : r ∈ B) : RuleValid 𝔖 B r := by
  intro E hBE hprems
  refine Derives.step r (Or.inl (hBE.subset hr)) fun p hp ↦ ?_
  simpa [Set.empty_union] using hprems p hp

/-- The admissible closure $\overline{\mathscr{B}}$ of a base `B` in $\mathfrak{B}_\omega$. -/
def admissibleClosureOmega {Atom : Type u} (B : AtomicSystem Atom) : AtomicSystem Atom :=
  {r | RuleValid (basisOmega Atom) B r}

/-- Membership characterization for `admissibleClosureOmega`. -/
theorem mem_admissibleClosureOmega_iff {Atom : Type u} {B : AtomicSystem Atom}
    {r : AtomicRule Atom} :
    r ∈ admissibleClosureOmega B ↔ RuleValid (basisOmega Atom) B r := Iff.rfl

/-- `B ⊆ admissibleClosureOmega B`. -/
theorem subset_admissibleClosureOmega {Atom : Type u} (B : AtomicSystem Atom) :
    B ⊆ admissibleClosureOmega B :=
  fun _ hr ↦ ruleValid_of_mem hr

/-- Adding rules valid in `B` does not change derivability in any extension `E ⊇ B` of
$\mathfrak{B}_\omega$. -/
theorem derives_union_admissibleClosureOmega_iff {Atom : Type u} {B E : AtomicSystem Atom}
    (hBE : B ⊆ E) {Γ : Set (AtomicRule Atom)} {c : Atom} :
    Derives (E ∪ admissibleClosureOmega B) Γ c ↔ Derives E Γ c := by
  constructor
  · intro h
    refine Derives.of_admissible (B := admissibleClosureOmega B) ?_ h
    intro r hr Δ hprems
    have hEΔ : BaseExtends (basisOmega Atom) B (E ∪ Δ) :=
      ⟨mem_basisOmega B, mem_basisOmega _, hBE.trans Set.subset_union_left⟩
    rw [Derives.derives_iff_union]
    refine (mem_admissibleClosureOmega_iff.mp hr) (E ∪ Δ) hEΔ fun p hp ↦ ?_
    rw [Derives.derives_iff_union, Set.union_assoc]
    exact (Derives.derives_iff_union).mp (hprems p hp)
  · exact Derives.mono_system Set.subset_union_left

/-- Extensional equivalence: for any `B ⊆ E` and any `impI`-free formula `φ`, `E` and
`E ∪ admissibleClosureOmega B` support the exact same formulae in $\mathfrak{B}_\omega$. -/
theorem supports_union_admissibleClosureOmega_iff {Atom : Type u} {B E : AtomicSystem Atom}
    (hBE : B ⊆ E) {φ : Formula Atom} (hφ : NoImpI φ) :
    Supports (basisOmega Atom) (E ∪ admissibleClosureOmega B) φ ↔
      Supports (basisOmega Atom) E φ := by
  induction hφ generalizing E with
  | atom p =>
    rw [supports_atom_iff, supports_atom_iff, derives_union_admissibleClosureOmega_iff hBE]
  | botI => simp
  | botE =>
    rw [supports_botE_iff, supports_botE_iff]
    simp only [supports_atom_iff, derives_union_admissibleClosureOmega_iff hBE]
  | andI _ _ ih1 ih2 =>
    rw [supports_andI_iff, supports_andI_iff, ih1 hBE, ih2 hBE]
  | orI _ _ ih1 ih2 =>
    rw [supports_orI_iff, supports_orI_iff, ih1 hBE, ih2 hBE]
  | impE h1 h2 ih1 ih2 =>
    rw [supports_impE_iff, supports_impE_iff, consequence_singleton_iff, consequence_singleton_iff]
    constructor
    · intro h F hEF hF1
      have hBF : B ⊆ F := hBE.trans hEF.subset
      have hF1' : Supports (basisOmega Atom) (F ∪ admissibleClosureOmega B) _ :=
        (ih1 hBF).mpr hF1
      have hExt : BaseExtends (basisOmega Atom) (E ∪ admissibleClosureOmega B)
          (F ∪ admissibleClosureOmega B) :=
        ⟨mem_basisOmega _, mem_basisOmega _, Set.union_subset_union_left _ hEF.subset⟩
      exact (ih2 hBF).mp (h _ hExt hF1')
    · intro h F hEF hF1
      exact h F ⟨mem_basisOmega _, mem_basisOmega _, Set.subset_union_left.trans hEF.subset⟩ hF1
  | andE _ _ _ _ =>
    rw [supports_andE_iff, supports_andE_iff]
    constructor
    · intro h F hEF p hFp
      have hBF : B ⊆ F := hBE.trans hEF.subset
      have hExt : BaseExtends (basisOmega Atom) (E ∪ admissibleClosureOmega B)
          (F ∪ admissibleClosureOmega B) :=
        ⟨mem_basisOmega _, mem_basisOmega _, Set.union_subset_union_left _ hEF.subset⟩
      have hres := h _ hExt p (by
        rw [consequence_iff]
        intro G hFG hG
        exact (consequence_iff _ _).mp hFp G
          ⟨mem_basisOmega _, mem_basisOmega _, Set.subset_union_left.trans hFG.subset⟩ hG)
      rwa [supports_atom_iff, derives_union_admissibleClosureOmega_iff hBF, ← supports_atom_iff]
        at hres
    · intro h F hEF p hFp
      exact h F ⟨mem_basisOmega _, mem_basisOmega _, Set.subset_union_left.trans hEF.subset⟩ p hFp
  | orE _ _ _ _ =>
    rw [supports_orE_iff, supports_orE_iff]
    constructor
    · intro h F hEF p h1 h2
      have hBF : B ⊆ F := hBE.trans hEF.subset
      have hExt : BaseExtends (basisOmega Atom) (E ∪ admissibleClosureOmega B)
          (F ∪ admissibleClosureOmega B) :=
        ⟨mem_basisOmega _, mem_basisOmega _, Set.union_subset_union_left _ hEF.subset⟩
      have hres := h _ hExt p
        (by
          rw [consequence_iff]
          intro G hFG hG
          exact (consequence_iff _ _).mp h1 G
            ⟨mem_basisOmega _, mem_basisOmega _, Set.subset_union_left.trans hFG.subset⟩ hG)
        (by
          rw [consequence_iff]
          intro G hFG hG
          exact (consequence_iff _ _).mp h2 G
            ⟨mem_basisOmega _, mem_basisOmega _, Set.subset_union_left.trans hFG.subset⟩ hG)
      rwa [supports_atom_iff, derives_union_admissibleClosureOmega_iff hBF, ← supports_atom_iff]
        at hres
    · intro h F hEF p h1 h2
      exact h F ⟨mem_basisOmega _, mem_basisOmega _, Set.subset_union_left.trans hEF.subset⟩ p h1 h2

/-- Extensional equivalence at `E = B`: `admissibleClosureOmega B` and `B` support the exact same
`impI`-free formulae in $\mathfrak{B}_\omega$. -/
theorem supports_admissibleClosureOmega_iff {Atom : Type u} (B : AtomicSystem Atom)
    {φ : Formula Atom} (hφ : NoImpI φ) :
    Supports (basisOmega Atom) (admissibleClosureOmega B) φ ↔ Supports (basisOmega Atom) B φ := by
  have heq : B ∪ admissibleClosureOmega B = admissibleClosureOmega B :=
    Set.union_eq_right.mpr (subset_admissibleClosureOmega B)
  rw [← heq]
  exact supports_union_admissibleClosureOmega_iff Set.Subset.rfl hφ

private def dualizeRuleAux {Atom : Type u} (r : AtomicRule Atom) :
    List (AtomicRule Atom) × Atom :=
  match hr : r with
  | .mk ps c =>
    let dualPrem (q : {q // q ∈ ps}) : AtomicRule Atom :=
      let subPrems : List (List (AtomicRule Atom) × Atom) :=
        q.1.1.attach.map fun (t : {t // t ∈ q.1.1}) ↦
          have : t.1.level < (AtomicRule.mk ps c).level := by
            have hlt := AtomicRule.level_lt_of_mem_premise (r := AtomicRule.mk ps c)
              (p := q.1) (by simp only [AtomicRule.premises_mk]; exact q.2) t.2
            omega
          dualizeRuleAux t.1
      AtomicRule.mk subPrems q.1.2
    (ps.attach.map dualPrem, c)
termination_by r.level

/-- Exact premise dualization of an atomic rule `r`: `dualizeRule r = (Δ_r, c)` satisfies
`RuleValid (basisOmega Atom) E r ↔ Derives E {s | s ∈ Δ_r} c` for every atomic system `E`. -/
def dualizeRule {Atom : Type u} (r : AtomicRule Atom) : List (AtomicRule Atom) × Atom :=
  dualizeRuleAux r

/-- The dualized rule associated with a single premise `(ds, p)`. -/
def dualizePremise {Atom : Type u} (q : List (AtomicRule Atom) × Atom) : AtomicRule Atom :=
  AtomicRule.mk (q.1.map dualizeRule) q.2

theorem dualizeRule_mk {Atom : Type u} (ps : List (List (AtomicRule Atom) × Atom)) (c : Atom) :
    dualizeRule (.mk ps c) = (ps.map dualizePremise, c) := by
  unfold dualizeRule
  rw [dualizeRuleAux.eq_def]
  dsimp only
  congr 1
  calc
    _ = ps.attach.map (fun q ↦ dualizePremise q.1) := by
      apply List.map_congr_left
      intro q _
      simp only [dualizePremise]
      congr 1
      rw [List.map_attach_eq_pmap, List.pmap_eq_map]
      rfl
    _ = ps.map dualizePremise := by
      rw [List.map_attach_eq_pmap, List.pmap_eq_map]

/-- Exact dualization characterization in $\mathfrak{B}_\omega$: a rule `r` is admissible in `E`
iff `E` derives `(dualizeRule r).2` from the finite hypothesis list `(dualizeRule r).1`. -/
theorem ruleValid_basisOmega_iff_derives_dualize {Atom : Type u} (r : AtomicRule Atom) :
    ∀ E : AtomicSystem Atom,
      RuleValid (basisOmega Atom) E r ↔
        Derives E {s | s ∈ (dualizeRule r).1} (dualizeRule r).2 := by
  induction r using AtomicRule.recOnSubrule with
  | step ps c ih =>
    intro E
    rw [dualizeRule_mk]
    dsimp only
    have hprem_iff : ∀ q ∈ ps, ∀ F : AtomicSystem Atom,
        RuleValid (basisOmega Atom) F (dualizePremise q) ↔ Derives F {s | s ∈ q.1} q.2 := by
      intro q hq F
      constructor
      · intro hval
        rw [Derives.derives_iff_union]
        have hres := hval (F ∪ {s | s ∈ q.1})
          ⟨mem_basisOmega _, mem_basisOmega _, Set.subset_union_left⟩ fun pr hpr ↦ by
            simp only [dualizePremise, AtomicRule.premises_mk, List.mem_map] at hpr
            rcases hpr with ⟨t, ht, rfl⟩
            exact (ih q hq t ht (F ∪ {s | s ∈ q.1})).mp (ruleValid_of_mem (Or.inr ht))
        simpa only [dualizePremise, AtomicRule.conclusion_mk] using hres
      · intro hder G hFG hprems
        have hvalid_ds : ∀ t ∈ q.1, RuleValid (basisOmega Atom) G t := by
          intro t ht
          refine (ih q hq t ht G).mpr (hprems (dualizeRule t) ?_)
          simp only [dualizePremise, AtomicRule.premises_mk, List.mem_map]
          exact ⟨t, ht, rfl⟩
        simp only [dualizePremise, AtomicRule.conclusion_mk]
        have hGder : Derives (G ∪ {s | s ∈ q.1}) ∅ q.2 :=
          Derives.mono_system (Set.union_subset_union_left _ hFG.subset)
            ((Derives.derives_iff_union).mp hder)
        refine Derives.of_admissible (B := {s | s ∈ q.1}) ?_ hGder
        intro t ht Δ hΔprems
        rw [Derives.derives_iff_union]
        refine (hvalid_ds t ht) (G ∪ Δ)
          ⟨mem_basisOmega _, mem_basisOmega _, Set.subset_union_left⟩ fun u hu ↦ ?_
        rw [Derives.derives_iff_union, Set.union_assoc]
        exact (Derives.derives_iff_union).mp (hΔprems u hu)
    constructor
    · intro hval
      rw [Derives.derives_iff_union]
      have hres := hval (E ∪ {s | s ∈ ps.map dualizePremise})
        ⟨mem_basisOmega _, mem_basisOmega _, Set.subset_union_left⟩ fun q hq ↦ by
          rw [AtomicRule.premises_mk] at hq
          exact (hprem_iff q hq _).mp
            (ruleValid_of_mem (Or.inr (List.mem_map.mpr ⟨q, hq, rfl⟩)))
      simpa only [AtomicRule.conclusion_mk] using hres
    · intro hder F hEF hprems
      rw [AtomicRule.conclusion_mk]
      have hFder : Derives (F ∪ {s | s ∈ ps.map dualizePremise}) ∅ c :=
        Derives.mono_system (Set.union_subset_union_left _ hEF.subset)
          ((Derives.derives_iff_union).mp hder)
      refine Derives.of_admissible (B := {s | s ∈ ps.map dualizePremise}) ?_ hFder
      intro s hs Δ hΔprems
      simp only [Set.mem_ofPred_eq, List.mem_map] at hs
      rcases hs with ⟨q, hq, rfl⟩
      have hqvalid : RuleValid (basisOmega Atom) F (dualizePremise q) :=
        (hprem_iff q hq F).mpr (hprems q (by simp [hq]))
      rw [Derives.derives_iff_union]
      refine hqvalid (F ∪ Δ) ⟨mem_basisOmega _, mem_basisOmega _, Set.subset_union_left⟩
        fun u hu ↦ ?_
      rw [Derives.derives_iff_union, Set.union_assoc]
      exact (Derives.derives_iff_union).mp (hΔprems u hu)

/-- Distributivity of admissible closures in $\mathfrak{B}_\omega$: if
`admissibleClosureOmega C₁ ∩ admissibleClosureOmega C₂ ⊆ D` and both `D ∪ C₁` and `D ∪ C₂`
derive an atom `p`, then `D` already derives `p`. -/
theorem derives_of_union_admissibleClosureOmega_inter {Atom : Type u}
    {C₁ C₂ D : AtomicSystem Atom}
    (hinter : admissibleClosureOmega C₁ ∩ admissibleClosureOmega C₂ ⊆ D)
    {p : Atom} (h1 : Derives (D ∪ C₁) ∅ p) (h2 : Derives (D ∪ C₂) ∅ p) :
    Derives D ∅ p := by
  classical
  rcases Derives.exists_finite h1 with ⟨F₁, hF₁fin, hF₁sub, hF₁der⟩
  rcases Derives.exists_finite h2 with ⟨F₂, hF₂fin, hF₂sub, hF₂der⟩
  let D₀ : Set (AtomicRule Atom) := (F₁ ∪ F₂) ∩ D
  have hD₀fin : D₀.Finite := (hF₁fin.union hF₂fin).inter_of_left D
  let dl : List (AtomicRule Atom) := hD₀fin.toFinset.toList
  have hdl_mem : ∀ d, d ∈ dl ↔ d ∈ D₀ := fun d ↦ by
    simp [dl]
  have hD₀sub : ∀ d ∈ dl, d ∈ D := fun d hd ↦ ((hdl_mem d).mp hd).2
  have hC₁D₀ : Derives (C₁ ∪ {d | d ∈ dl}) ∅ p := by
    refine Derives.mono_system ?_ hF₁der
    intro r hr
    rcases hF₁sub hr with hrD | hrC₁
    · exact Or.inr ((hdl_mem r).mpr ⟨Or.inl hr, hrD⟩)
    · exact Or.inl hrC₁
  have hC₂D₀ : Derives (C₂ ∪ {d | d ∈ dl}) ∅ p := by
    refine Derives.mono_system ?_ hF₂der
    intro r hr
    rcases hF₂sub hr with hrD | hrC₂
    · exact Or.inr ((hdl_mem r).mpr ⟨Or.inr hr, hrD⟩)
    · exact Or.inl hrC₂
  let rstar : AtomicRule Atom := AtomicRule.mk (dl.map dualizeRule) p
  have hrstar_in : ∀ (C : AtomicSystem Atom),
      Derives (C ∪ {d | d ∈ dl}) ∅ p → rstar ∈ admissibleClosureOmega C := by
    intro C hCD E hCE hprems
    rw [AtomicRule.conclusion_mk]
    have hEder : Derives (E ∪ {d | d ∈ dl}) ∅ p :=
      Derives.mono_system (Set.union_subset_union_left _ hCE.subset) hCD
    refine Derives.of_admissible (B := {d | d ∈ dl}) ?_ hEder
    intro d hd Δ hΔprems
    have hdvalid : RuleValid (basisOmega Atom) E d :=
      (ruleValid_basisOmega_iff_derives_dualize d E).mpr (hprems (dualizeRule d)
        (by simp only [rstar, AtomicRule.premises_mk, List.mem_map]; exact ⟨d, hd, rfl⟩))
    rw [Derives.derives_iff_union]
    refine hdvalid (E ∪ Δ) ⟨mem_basisOmega _, mem_basisOmega _, Set.subset_union_left⟩ fun u hu ↦ ?_
    rw [Derives.derives_iff_union, Set.union_assoc]
    exact (Derives.derives_iff_union).mp (hΔprems u hu)
  have hrstarD : rstar ∈ D := hinter ⟨hrstar_in C₁ hC₁D₀, hrstar_in C₂ hC₂D₀⟩
  have hstep : Derives D ∅ rstar.conclusion := by
    refine Derives.step rstar (Or.inl hrstarD) fun pr hpr ↦ ?_
    simp only [rstar, AtomicRule.premises_mk, List.mem_map] at hpr
    rcases hpr with ⟨d, hd, rfl⟩
    simpa [Set.empty_union] using
      (ruleValid_basisOmega_iff_derives_dualize d D).mp (ruleValid_of_mem (hD₀sub d hd))
  rwa [AtomicRule.conclusion_mk] at hstep

/-- Rule-level distributivity: if `admissibleClosureOmega C₁ ∩ admissibleClosureOmega C₂ ⊆ D`,
then `admissibleClosureOmega (D ∪ C₁) ∩ admissibleClosureOmega (D ∪ C₂) ⊆ admissibleClosureOmega D`.
-/
theorem admissibleClosureOmega_union_inter_subset {Atom : Type u}
    {C₁ C₂ D : AtomicSystem Atom}
    (hinter : admissibleClosureOmega C₁ ∩ admissibleClosureOmega C₂ ⊆ D) :
    admissibleClosureOmega (D ∪ C₁) ∩ admissibleClosureOmega (D ∪ C₂) ⊆
      admissibleClosureOmega D := by
  rintro r ⟨hr1, hr2⟩ E hDE hprems
  have hE1 : Derives (E ∪ C₁) ∅ r.conclusion := by
    refine hr1 (E ∪ C₁)
      ⟨mem_basisOmega _, mem_basisOmega _, Set.union_subset_union_left _ hDE.subset⟩ fun p hp ↦ ?_
    exact Derives.mono_system Set.subset_union_left (hprems p hp)
  have hE2 : Derives (E ∪ C₂) ∅ r.conclusion := by
    refine hr2 (E ∪ C₂)
      ⟨mem_basisOmega _, mem_basisOmega _, Set.union_subset_union_left _ hDE.subset⟩ fun p hp ↦ ?_
    exact Derives.mono_system Set.subset_union_left (hprems p hp)
  exact derives_of_union_admissibleClosureOmega_inter (hinter.trans hDE.subset) hE1 hE2

/-- Preservation of all `∨`-free propositions under meets of admissible closures in
$\mathfrak{B}_\omega$. -/
theorem supports_admissibleClosureOmega_inter_of_isOrFree {Atom : Type u}
    {χ : Proposition Atom} (hχ : IsOrFree χ) :
    ∀ {C₁ C₂ : AtomicSystem Atom},
      Supports (basisOmega Atom) C₁ (ofPropHybridZero χ) →
      Supports (basisOmega Atom) C₂ (ofPropHybridZero χ) →
      Supports (basisOmega Atom) (admissibleClosureOmega C₁ ∩ admissibleClosureOmega C₂)
        (ofPropHybridZero χ) := by
  induction hχ with
  | atom p =>
    intro C₁ C₂ h1 h2
    rw [ofPropHybridZero_atom, supports_atom_iff] at h1 h2 ⊢
    refine Derives.of_zeroth ⟨?_, ?_⟩
    · intro E hC₁E _
      rw [AtomicRule.conclusion_zeroth]
      exact Derives.mono_system hC₁E.subset h1
    · intro E hC₂E _
      rw [AtomicRule.conclusion_zeroth]
      exact Derives.mono_system hC₂E.subset h2
  | falsum =>
    intro C₁ C₂ h1 h2
    rw [ofPropHybridZero_falsum, supports_botE_iff] at h1 h2 ⊢
    intro p
    rw [supports_atom_iff]
    refine Derives.of_zeroth ⟨?_, ?_⟩
    · intro E hC₁E _
      rw [AtomicRule.conclusion_zeroth]
      exact Derives.mono_system hC₁E.subset ((supports_atom_iff p).mp (h1 p))
    · intro E hC₂E _
      rw [AtomicRule.conclusion_zeroth]
      exact Derives.mono_system hC₂E.subset ((supports_atom_iff p).mp (h2 p))
  | and _ _ ih1 ih2 =>
    intro C₁ C₂ h1 h2
    rw [ofPropHybridZero_and, supports_andI_iff] at h1 h2 ⊢
    exact ⟨ih1 h1.1 h2.1, ih2 h1.2 h2.2⟩
  | imp hχ₁ hχ₂ _ ih2 =>
    intro C₁ C₂ h1 h2
    rw [ofPropHybridZero_imp, supports_impE_iff, consequence_singleton_iff] at h1 h2 ⊢
    intro D hD hD1
    have hD1_C₁ : Supports (basisOmega Atom) (D ∪ C₁) (ofPropHybridZero _) :=
      supports_mono_of_noImpI (isHybridZero_ofPropHybridZero _).noImpI
        ⟨mem_basisOmega _, mem_basisOmega _, Set.subset_union_left⟩ hD1
    have hD1_C₂ : Supports (basisOmega Atom) (D ∪ C₂) (ofPropHybridZero _) :=
      supports_mono_of_noImpI (isHybridZero_ofPropHybridZero _).noImpI
        ⟨mem_basisOmega _, mem_basisOmega _, Set.subset_union_left⟩ hD1
    have hDC₁ : Supports (basisOmega Atom) (D ∪ C₁) (ofPropHybridZero _) :=
      h1 (D ∪ C₁) ⟨mem_basisOmega _, mem_basisOmega _, Set.subset_union_right⟩ hD1_C₁
    have hDC₂ : Supports (basisOmega Atom) (D ∪ C₂) (ofPropHybridZero _) :=
      h2 (D ∪ C₂) ⟨mem_basisOmega _, mem_basisOmega _, Set.subset_union_right⟩ hD1_C₂
    have hmeet := ih2 hDC₁ hDC₂
    have hsub := admissibleClosureOmega_union_inter_subset hD.subset
    have hDbar : Supports (basisOmega Atom) (admissibleClosureOmega D) (ofPropHybridZero _) :=
      supports_mono_of_noImpI (isHybridZero_ofPropHybridZero _).noImpI
        ⟨mem_basisOmega _, mem_basisOmega _, hsub⟩ hmeet
    exact (supports_admissibleClosureOmega_iff D (isHybridZero_ofPropHybridZero _).noImpI).mp hDbar

/-- Soundness of the generalized Kreisel–Putnam axiom schema over $\mathfrak{B}_\omega$ for the
hybrid $(\multimap, \land, \lor, 0)$ semantics (`main.tex:448-450`). -/
theorem valid_generalizedKP_basisOmega {Atom : Type u} {χ : Proposition Atom} (hχ : IsOrFree χ)
    (φ ψ : Proposition Atom) :
    Valid (basisOmega Atom)
      (ofPropHybridZero (Proposition.imp (Proposition.imp χ (Proposition.or φ ψ))
        (Proposition.or (Proposition.imp χ φ) (Proposition.imp χ ψ)))) := by
  rw [valid_iff]
  intro B _
  simp only [ofPropHybridZero_imp, ofPropHybridZero_or]
  rw [supports_impE_iff, consequence_singleton_iff]
  intro C _ hC
  rw [supports_orI_iff]
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hnotφ, hnotψ⟩
  rw [supports_impE_iff, consequence_singleton_iff] at hnotφ hnotψ
  push Not at hnotφ hnotψ
  rcases hnotφ with ⟨C₁, hCC₁, hC₁χ, hC₁notφ⟩
  rcases hnotψ with ⟨C₂, hCC₂, hC₂χ, hC₂notψ⟩
  let Cstar : AtomicSystem Atom := admissibleClosureOmega C₁ ∩ admissibleClosureOmega C₂
  have hCCstar : BaseExtends (basisOmega Atom) C Cstar :=
    ⟨mem_basisOmega _, mem_basisOmega _, fun r hr ↦
      ⟨subset_admissibleClosureOmega C₁ (hCC₁.subset hr),
        subset_admissibleClosureOmega C₂ (hCC₂.subset hr)⟩⟩
  have hCstarχ : Supports (basisOmega Atom) Cstar (ofPropHybridZero χ) :=
    supports_admissibleClosureOmega_inter_of_isOrFree hχ hC₁χ hC₂χ
  rw [supports_impE_iff, consequence_singleton_iff] at hC
  have hCstarOr := hC Cstar hCCstar hCstarχ
  rw [supports_orI_iff] at hCstarOr
  rcases hCstarOr with hφstar | hψstar
  · have hbar : Supports (basisOmega Atom) (admissibleClosureOmega C₁) (ofPropHybridZero φ) :=
      supports_mono_of_noImpI (isHybridZero_ofPropHybridZero φ).noImpI
        ⟨mem_basisOmega _, mem_basisOmega _, Set.inter_subset_left⟩ hφstar
    exact hC₁notφ ((supports_admissibleClosureOmega_iff C₁
      (isHybridZero_ofPropHybridZero φ).noImpI).mp hbar)
  · have hbar : Supports (basisOmega Atom) (admissibleClosureOmega C₂) (ofPropHybridZero ψ) :=
      supports_mono_of_noImpI (isHybridZero_ofPropHybridZero ψ).noImpI
        ⟨mem_basisOmega _, mem_basisOmega _, Set.inter_subset_right⟩ hψstar
    exact hC₂notψ ((supports_admissibleClosureOmega_iff C₂
      (isHybridZero_ofPropHybridZero ψ).noImpI).mp hbar)

/-- Soundness of General Inquisitive Logic (`InqL`) for the hybrid $(\multimap, \land, \lor, 0)$
semantics over $\mathfrak{B}_\omega$. -/
theorem soundness_inql_basisOmega {Atom : Type u} [DecidableEq Atom]
    {Γ : Ctx Atom} {φ : Proposition Atom}
    (h : DerivableIn (ND (InqL Atom)) (Γ ⊢ φ)) :
    ValidConsequence (basisOmega Atom)
      (ofPropHybridZero '' (Γ : Set (Proposition Atom))) (ofPropHybridZero φ) := by
  refine soundness_nd_hybridZero (basisOmega Atom) ?_ h
  rintro _ ⟨χ, φ', ψ', hχ, rfl⟩
  exact valid_generalizedKP_basisOmega hχ φ' ψ'

/-- Empty-context soundness of `InqL` over $\mathfrak{B}_\omega$. -/
theorem soundness_inql_basisOmega_empty {Atom : Type u} [DecidableEq Atom]
    {φ : Proposition Atom} (h : DerivableIn (ND₁ (InqL Atom)) φ) :
    Valid (basisOmega Atom) (ofPropHybridZero φ) := by
  rw [valid_iff_validConsequence_empty]
  simpa using soundness_inql_basisOmega ((derivableIn_nd₁_iff_derivableIn_nd_empty).mp h)

/-! ### Resolution Normal Form and Completeness of `InqL` over $\mathfrak{B}_\omega$ -/

/-- Finite disjunction of a list of propositions (empty list maps to `⊥`). -/
def disjList {Atom : Type u} : List (Proposition Atom) → Proposition Atom
  | [] => .falsum
  | [a] => a
  | a :: b :: rest => .or a (disjList (b :: rest))

@[simp]
theorem disjList_nil {Atom : Type u} : disjList ([] : List (Proposition Atom)) = .falsum := by
  simp [disjList]

@[simp]
theorem disjList_singleton {Atom : Type u} (a : Proposition Atom) : disjList [a] = a := by
  simp [disjList]

@[simp]
theorem disjList_cons_cons {Atom : Type u} (a b : Proposition Atom)
    (rest : List (Proposition Atom)) :
    disjList (a :: b :: rest) = .or a (disjList (b :: rest)) := by
  simp [disjList]

/-- Finite conjunction of a list of propositions (empty list maps to `⊤ = ⊥ → ⊥`). -/
def conjList {Atom : Type u} : List (Proposition Atom) → Proposition Atom
  | [] => Proposition.verum
  | [a] => a
  | a :: b :: rest => .and a (conjList (b :: rest))

@[simp]
theorem conjList_nil {Atom : Type u} :
    conjList ([] : List (Proposition Atom)) = Proposition.verum := by
  simp [conjList]

@[simp]
theorem conjList_singleton {Atom : Type u} (a : Proposition Atom) : conjList [a] = a := by
  simp [conjList]

@[simp]
theorem conjList_cons_cons {Atom : Type u} (a b : Proposition Atom)
    (rest : List (Proposition Atom)) :
    conjList (a :: b :: rest) = .and a (conjList (b :: rest)) := by
  simp [conjList]

private theorem equiv_or_congr {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {A A' B B' : Proposition Atom}
    (hA : Equiv T A A') (hB : Equiv T B B') :
    Equiv T (Proposition.or A B) (Proposition.or A' B') := by
  rcases hA with ⟨⟨dA1, dA2⟩⟩
  rcases hB with ⟨⟨dB1, dB2⟩⟩
  refine ⟨⟨?_, ?_⟩⟩
  · refine Derivation.orE (Derivation.ass (Finset.mem_singleton_self ..)) ?_ ?_
    · exact Derivation.orI₁ (dA1.weakenCtx (Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_self ..)))
    · exact Derivation.orI₂ (dB1.weakenCtx (Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_self ..)))
  · refine Derivation.orE (Derivation.ass (Finset.mem_singleton_self ..)) ?_ ?_
    · exact Derivation.orI₁ (dA2.weakenCtx (Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_self ..)))
    · exact Derivation.orI₂ (dB2.weakenCtx (Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_self ..)))

private theorem equiv_and_congr {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {A A' B B' : Proposition Atom}
    (hA : Equiv T A A') (hB : Equiv T B B') :
    Equiv T (Proposition.and A B) (Proposition.and A' B') := by
  rcases hA with ⟨⟨dA1, dA2⟩⟩
  rcases hB with ⟨⟨dB1, dB2⟩⟩
  refine ⟨⟨?_, ?_⟩⟩
  · have h1 : Derivation T {Proposition.and A B} A :=
      Derivation.andE₁ (Derivation.ass (Finset.mem_singleton_self ..))
    have h2 : Derivation T {Proposition.and A B} B :=
      Derivation.andE₂ (Derivation.ass (Finset.mem_singleton_self ..))
    have h1' : Derivation T {Proposition.and A B} A' :=
      (Derivation.cut (Δ := ∅) h1 dA1).weakenCtx (by simp)
    have h2' : Derivation T {Proposition.and A B} B' :=
      (Derivation.cut (Δ := ∅) h2 dB1).weakenCtx (by simp)
    exact Derivation.andI h1' h2'
  · have h1 : Derivation T {Proposition.and A' B'} A' :=
      Derivation.andE₁ (Derivation.ass (Finset.mem_singleton_self ..))
    have h2 : Derivation T {Proposition.and A' B'} B' :=
      Derivation.andE₂ (Derivation.ass (Finset.mem_singleton_self ..))
    have h1' : Derivation T {Proposition.and A' B'} A :=
      (Derivation.cut (Δ := ∅) h1 dA2).weakenCtx (by simp)
    have h2' : Derivation T {Proposition.and A' B'} B :=
      (Derivation.cut (Δ := ∅) h2 dB2).weakenCtx (by simp)
    exact Derivation.andI h1' h2'

private theorem equiv_imp_congr {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}
    {A A' B B' : Proposition Atom}
    (hA : Equiv T A A') (hB : Equiv T B B') :
    Equiv T (Proposition.imp A B) (Proposition.imp A' B') := by
  rcases hA with ⟨⟨dA1, dA2⟩⟩
  rcases hB with ⟨⟨dB1, dB2⟩⟩
  refine ⟨⟨?_, ?_⟩⟩
  · refine Derivation.impI _ ?_
    have hA' : Derivation T (insert A' {Proposition.imp A B}) A :=
      dA2.weakenCtx (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..))
    have hB0 : Derivation T (insert A' {Proposition.imp A B}) B :=
      Derivation.impE (Derivation.ass (Finset.mem_insert_of_mem (Finset.mem_singleton_self ..))) hA'
    exact (Derivation.cut (Δ := ∅) hB0 dB1).weakenCtx (by simp)
  · refine Derivation.impI _ ?_
    have hA0 : Derivation T (insert A {Proposition.imp A' B'}) A' :=
      dA1.weakenCtx (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..))
    have hB0 : Derivation T (insert A {Proposition.imp A' B'}) B' :=
      Derivation.impE (Derivation.ass (Finset.mem_insert_of_mem (Finset.mem_singleton_self ..))) hA0
    exact (Derivation.cut (Δ := ∅) hB0 dB2).weakenCtx (by simp)

private theorem equiv_disjList_append {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} (L₁ L₂ : List (Proposition Atom)) :
    Equiv T (Proposition.or (disjList L₁) (disjList L₂)) (disjList (L₁ ++ L₂)) := by
  induction L₁ with
  | nil =>
    simp only [disjList, List.nil_append]
    refine ⟨⟨?_, ?_⟩⟩
    · refine Derivation.orE (Derivation.ass (Finset.mem_singleton_self ..)) ?_ ?_
      · exact Derivation.efq _ (Derivation.ass (Finset.mem_insert_self ..))
      · exact Derivation.ass (Finset.mem_insert_self ..)
    · exact Derivation.orI₂ (Derivation.ass (Finset.mem_singleton_self ..))
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases L₂ with
      | nil =>
        simp only [disjList, List.cons_append, List.nil_append]
        refine ⟨⟨?_, ?_⟩⟩
        · refine Derivation.orE (Derivation.ass (Finset.mem_singleton_self ..)) ?_ ?_
          · exact Derivation.ass (Finset.mem_insert_self ..)
          · exact Derivation.efq _ (Derivation.ass (Finset.mem_insert_self ..))
        · exact Derivation.orI₁ (Derivation.ass (Finset.mem_singleton_self ..))
      | cons b rest₂ =>
        simp only [disjList, List.cons_append, List.nil_append]
        exact NaturalDeduction.Equiv.refl _
    | cons b rest' =>
      have hstep : disjList ((a :: b :: rest') ++ L₂) =
          Proposition.or a (disjList ((b :: rest') ++ L₂)) := by
        simp
      rw [hstep]
      have hassoc : Equiv T
          (Proposition.or (Proposition.or a (disjList (b :: rest'))) (disjList L₂))
          (Proposition.or a (Proposition.or (disjList (b :: rest')) (disjList L₂))) := by
        refine ⟨⟨?_, ?_⟩⟩
        · refine Derivation.orE (Derivation.ass (Finset.mem_singleton_self ..)) ?_ ?_
          · refine Derivation.orE (Derivation.ass (Finset.mem_insert_self ..)) ?_ ?_
            · exact Derivation.orI₁ (Derivation.ass (Finset.mem_insert_self ..))
            · exact Derivation.orI₂ (Derivation.orI₁ (Derivation.ass (Finset.mem_insert_self ..)))
          · exact Derivation.orI₂ (Derivation.orI₂ (Derivation.ass (Finset.mem_insert_self ..)))
        · refine Derivation.orE (Derivation.ass (Finset.mem_singleton_self ..)) ?_ ?_
          · exact Derivation.orI₁ (Derivation.orI₁ (Derivation.ass (Finset.mem_insert_self ..)))
          · refine Derivation.orE (Derivation.ass (Finset.mem_insert_self ..)) ?_ ?_
            · exact Derivation.orI₁ (Derivation.orI₂ (Derivation.ass (Finset.mem_insert_self ..)))
            · exact Derivation.orI₂ (Derivation.ass (Finset.mem_insert_self ..))
      exact NaturalDeduction.Equiv.trans hassoc
        (equiv_or_congr (NaturalDeduction.Equiv.refl a) ih)

private theorem equiv_and_disjList_left {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} (a : Proposition Atom) (L : List (Proposition Atom)) :
    Equiv T (Proposition.and a (disjList L)) (disjList (L.map (Proposition.and a))) := by
  induction L with
  | nil =>
    simp only [disjList, List.map_nil]
    refine ⟨⟨?_, ?_⟩⟩
    · exact Derivation.andE₂ (Derivation.ass (Finset.mem_singleton_self ..))
    · exact Derivation.efq _ (Derivation.ass (Finset.mem_singleton_self ..))
  | cons b rest ih =>
    cases rest with
    | nil =>
      simp only [disjList, List.map_cons, List.map_nil]
      exact NaturalDeduction.Equiv.refl _
    | cons c rest' =>
      have hstep : disjList ((b :: c :: rest').map (Proposition.and a)) =
          Proposition.or (Proposition.and a b) (disjList ((c :: rest').map (Proposition.and a))) :=
        by simp
      rw [hstep]
      have hdist : Equiv T (Proposition.and a (Proposition.or b (disjList (c :: rest'))))
          (Proposition.or (Proposition.and a b) (Proposition.and a (disjList (c :: rest')))) := by
        refine ⟨⟨?_, ?_⟩⟩
        · refine Derivation.orE
            (Derivation.andE₂ (Derivation.ass (Finset.mem_singleton_self ..))) ?_ ?_
          · exact Derivation.orI₁ (Derivation.andI
              (Derivation.andE₁ (Derivation.ass (Finset.mem_insert_of_mem
                (Finset.mem_singleton_self ..))))
              (Derivation.ass (Finset.mem_insert_self ..)))
          · exact Derivation.orI₂ (Derivation.andI
              (Derivation.andE₁ (Derivation.ass (Finset.mem_insert_of_mem
                (Finset.mem_singleton_self ..))))
              (Derivation.ass (Finset.mem_insert_self ..)))
        · refine Derivation.orE (Derivation.ass (Finset.mem_singleton_self ..)) ?_ ?_
          · exact Derivation.andI
              (Derivation.andE₁ (Derivation.ass (Finset.mem_insert_self ..)))
              (Derivation.orI₁ (Derivation.andE₂ (Derivation.ass (Finset.mem_insert_self ..))))
          · exact Derivation.andI
              (Derivation.andE₁ (Derivation.ass (Finset.mem_insert_self ..)))
              (Derivation.orI₂ (Derivation.andE₂ (Derivation.ass (Finset.mem_insert_self ..))))
      exact NaturalDeduction.Equiv.trans hdist (equiv_or_congr (NaturalDeduction.Equiv.refl _) ih)

private theorem equiv_and_disjList {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} (L₁ L₂ : List (Proposition Atom)) :
    Equiv T (Proposition.and (disjList L₁) (disjList L₂))
      (disjList (L₁.flatMap fun a ↦ L₂.map (Proposition.and a))) := by
  induction L₁ with
  | nil =>
    simp only [disjList, List.flatMap_nil]
    refine ⟨⟨?_, ?_⟩⟩
    · exact Derivation.andE₁ (Derivation.ass (Finset.mem_singleton_self ..))
    · exact Derivation.efq _ (Derivation.ass (Finset.mem_singleton_self ..))
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [disjList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact equiv_and_disjList_left a L₂
    | cons b rest' =>
      have hdist : Equiv T
          (Proposition.and (Proposition.or a (disjList (b :: rest'))) (disjList L₂))
          (Proposition.or (Proposition.and a (disjList L₂))
            (Proposition.and (disjList (b :: rest')) (disjList L₂))) := by
        refine ⟨⟨?_, ?_⟩⟩
        · refine Derivation.orE
            (Derivation.andE₁ (Derivation.ass (Finset.mem_singleton_self ..))) ?_ ?_
          · exact Derivation.orI₁ (Derivation.andI
              (Derivation.ass (Finset.mem_insert_self ..))
              (Derivation.andE₂ (Derivation.ass (Finset.mem_insert_of_mem
                (Finset.mem_singleton_self ..)))))
          · exact Derivation.orI₂ (Derivation.andI
              (Derivation.ass (Finset.mem_insert_self ..))
              (Derivation.andE₂ (Derivation.ass (Finset.mem_insert_of_mem
                (Finset.mem_singleton_self ..)))))
        · refine Derivation.orE (Derivation.ass (Finset.mem_singleton_self ..)) ?_ ?_
          · exact Derivation.andI
              (Derivation.orI₁ (Derivation.andE₁ (Derivation.ass (Finset.mem_insert_self ..))))
              (Derivation.andE₂ (Derivation.ass (Finset.mem_insert_self ..)))
          · exact Derivation.andI
              (Derivation.orI₂ (Derivation.andE₁ (Derivation.ass (Finset.mem_insert_self ..))))
              (Derivation.andE₂ (Derivation.ass (Finset.mem_insert_self ..)))
      have hstep := NaturalDeduction.Equiv.trans hdist
        (equiv_or_congr (equiv_and_disjList_left a L₂) ih)
      exact NaturalDeduction.Equiv.trans hstep (equiv_disjList_append _ _)

private theorem equiv_imp_disjList_left {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} (L : List (Proposition Atom)) (ψ : Proposition Atom) :
    Equiv T (Proposition.imp (disjList L) ψ) (conjList (L.map (Proposition.imp · ψ))) := by
  induction L with
  | nil =>
    simp only [disjList, conjList, List.map_nil]
    refine ⟨⟨?_, ?_⟩⟩
    · exact Derivation.impI _ (Derivation.ass (Finset.mem_insert_self ..))
    · exact Derivation.impI _ (Derivation.efq _ (Derivation.ass (Finset.mem_insert_self ..)))
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [disjList, conjList, List.map_cons, List.map_nil]
      exact NaturalDeduction.Equiv.refl _
    | cons b rest' =>
      have hstep : conjList ((a :: b :: rest').map (Proposition.imp · ψ)) =
          Proposition.and (Proposition.imp a ψ)
            (conjList ((b :: rest').map (Proposition.imp · ψ))) := by
        simp
      rw [hstep]
      have hsplit : Equiv T (Proposition.imp (Proposition.or a (disjList (b :: rest'))) ψ)
          (Proposition.and (Proposition.imp a ψ) (Proposition.imp (disjList (b :: rest')) ψ)) := by
        refine ⟨⟨?_, ?_⟩⟩
        · refine Derivation.andI ?_ ?_
          · exact Derivation.impI _ (Derivation.impE
              (Derivation.ass (Finset.mem_insert_of_mem (Finset.mem_singleton_self ..)))
              (Derivation.orI₁ (Derivation.ass (Finset.mem_insert_self ..))))
          · exact Derivation.impI _ (Derivation.impE
              (Derivation.ass (Finset.mem_insert_of_mem (Finset.mem_singleton_self ..)))
              (Derivation.orI₂ (Derivation.ass (Finset.mem_insert_self ..))))
        · refine Derivation.impI _ ?_
          refine Derivation.orE (Derivation.ass (Finset.mem_insert_self ..)) ?_ ?_
          · exact Derivation.impE
              (Derivation.andE₁ (Derivation.ass (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self ..)))))
              (Derivation.ass (Finset.mem_insert_self ..))
          · exact Derivation.impE
              (Derivation.andE₂ (Derivation.ass (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self ..)))))
              (Derivation.ass (Finset.mem_insert_self ..))
      exact NaturalDeduction.Equiv.trans hsplit
        (equiv_and_congr (NaturalDeduction.Equiv.refl _) ih)

private theorem equiv_imp_disjList_right_inql {Atom : Type u} [DecidableEq Atom]
    {χ : Proposition Atom} (hχ : IsOrFree χ) (L : List (Proposition Atom)) :
    Equiv (InqL Atom) (Proposition.imp χ (disjList L))
      (disjList (if L.isEmpty then [Proposition.imp χ .falsum]
        else L.map (Proposition.imp χ))) := by
  induction L with
  | nil =>
    simp only [disjList, List.isEmpty_nil, ↓reduceIte]
    exact NaturalDeduction.Equiv.refl _
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [disjList, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.map_nil]
      exact NaturalDeduction.Equiv.refl _
    | cons b rest' =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      have hstep : disjList ((a :: b :: rest').map (Proposition.imp χ)) =
          Proposition.or (Proposition.imp χ a)
            (disjList ((b :: rest').map (Proposition.imp χ))) := by
        simp
      rw [hstep]
      have hkp : Equiv (InqL Atom)
          (Proposition.imp χ (Proposition.or a (disjList (b :: rest'))))
          (Proposition.or (Proposition.imp χ a) (Proposition.imp χ (disjList (b :: rest')))) := by
        refine ⟨⟨?_, ?_⟩⟩
        · exact Derivation.impE
            (Derivation.ax (mem_generalizedKP hχ a (disjList (b :: rest'))))
            (Derivation.ass (Finset.mem_singleton_self ..))
        · refine Derivation.impI _ ?_
          refine Derivation.orE
            (Derivation.ass (Finset.mem_insert_of_mem (Finset.mem_singleton_self ..))) ?_ ?_
          · exact Derivation.orI₁ (Derivation.impE
              (Derivation.ass (Finset.mem_insert_self ..))
              (Derivation.ass (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))))
          · exact Derivation.orI₂ (Derivation.impE
              (Derivation.ass (Finset.mem_insert_self ..))
              (Derivation.ass (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))))
      exact NaturalDeduction.Equiv.trans hkp (equiv_or_congr (NaturalDeduction.Equiv.refl _) ih)

private theorem exists_conjList_disjList_normal_form {Atom : Type u} [DecidableEq Atom]
    (Ms : List (List (Proposition Atom)))
    (hMs : ∀ M ∈ Ms, ∀ α ∈ M, IsOrFree α) :
    ∃ L : List (Proposition Atom),
      (∀ α ∈ L, IsOrFree α) ∧
      Equiv (InqL Atom) (conjList (Ms.map disjList)) (disjList L) := by
  induction Ms with
  | nil =>
    refine ⟨[Proposition.verum], ?_, ?_⟩
    · intro α hα
      simp only [List.mem_singleton] at hα; subst hα
      exact IsOrFree.imp IsOrFree.falsum IsOrFree.falsum
    · simp only [List.map_nil, conjList, disjList]
      exact NaturalDeduction.Equiv.refl _
  | cons M rest ih =>
    cases rest with
    | nil =>
      refine ⟨M, hMs M (List.mem_cons_self ..), ?_⟩
      simp only [List.map_cons, List.map_nil, conjList]
      exact NaturalDeduction.Equiv.refl _
    | cons M' rest' =>
      rcases ih (fun N hN ↦ hMs N (List.mem_cons_of_mem _ hN)) with ⟨Lrest, hLrest, heq⟩
      refine ⟨M.flatMap fun a ↦ Lrest.map (Proposition.and a), ?_, ?_⟩
      · intro α hα
        rcases List.mem_flatMap.mp hα with ⟨a, haM, hα'⟩
        rcases List.mem_map.mp hα' with ⟨b, hbL, rfl⟩
        exact IsOrFree.and (hMs M (List.mem_cons_self ..) a haM) (hLrest b hbL)
      · have hstep : conjList ((M :: M' :: rest').map disjList) =
            Proposition.and (disjList M) (conjList ((M' :: rest').map disjList)) := by
          simp
        rw [hstep]
        exact NaturalDeduction.Equiv.trans
          (equiv_and_congr (NaturalDeduction.Equiv.refl _) heq) (equiv_and_disjList M Lrest)

/-- Resolution Normal Form Theorem in General Inquisitive Logic (`InqL`): every proposition `φ` is
`InqL`-equivalent to a finite disjunction `disjList L` of `∨`-free propositions. -/
theorem exists_resolution_normal_form {Atom : Type u} [DecidableEq Atom] (φ : Proposition Atom) :
    ∃ L : List (Proposition Atom),
      (∀ α ∈ L, IsOrFree α) ∧ Equiv (InqL Atom) φ (disjList L) := by
  induction φ with
  | atom p =>
    exact ⟨[.atom p], fun α hα ↦ by
      simp only [List.mem_singleton] at hα; subst hα; exact .atom p,
      NaturalDeduction.Equiv.refl _⟩
  | falsum =>
    exact ⟨[.falsum], fun α hα ↦ by
      simp only [List.mem_singleton] at hα; subst hα; exact .falsum,
      NaturalDeduction.Equiv.refl _⟩
  | or φ ψ ih1 ih2 =>
    rcases ih1 with ⟨L1, hL1, heq1⟩
    rcases ih2 with ⟨L2, hL2, heq2⟩
    refine ⟨L1 ++ L2, fun α hα ↦ (List.mem_append.mp hα).elim (hL1 α) (hL2 α), ?_⟩
    exact NaturalDeduction.Equiv.trans (equiv_or_congr heq1 heq2) (equiv_disjList_append L1 L2)
  | and φ ψ ih1 ih2 =>
    rcases ih1 with ⟨L1, hL1, heq1⟩
    rcases ih2 with ⟨L2, hL2, heq2⟩
    refine ⟨L1.flatMap fun a ↦ L2.map (Proposition.and a), ?_, ?_⟩
    · intro α hα
      rcases List.mem_flatMap.mp hα with ⟨a, ha, hα'⟩
      rcases List.mem_map.mp hα' with ⟨b, hb, rfl⟩
      exact .and (hL1 a ha) (hL2 b hb)
    · exact NaturalDeduction.Equiv.trans (equiv_and_congr heq1 heq2) (equiv_and_disjList L1 L2)
  | imp φ ψ ih1 ih2 =>
    rcases ih1 with ⟨L1, hL1, heq1⟩
    rcases ih2 with ⟨L2, hL2, heq2⟩
    let mkRow (a : Proposition Atom) : List (Proposition Atom) :=
      if L2.isEmpty then [Proposition.imp a .falsum] else L2.map (Proposition.imp a)
    have hrows : ∀ M ∈ L1.map mkRow, ∀ α ∈ M, IsOrFree α := by
      intro M hM α hα
      rcases List.mem_map.mp hM with ⟨a, ha1, rfl⟩
      simp only [mkRow] at hα
      split_ifs at hα with hemp
      · simp only [List.mem_singleton] at hα; subst hα
        exact .imp (hL1 a ha1) .falsum
      · rcases List.mem_map.mp hα with ⟨b, hb2, rfl⟩
        exact .imp (hL1 a ha1) (hL2 b hb2)
    rcases exists_conjList_disjList_normal_form (L1.map mkRow) hrows with ⟨L, hL, hnorm⟩
    have hconj_eq : ∀ (xs : List (Proposition Atom)),
        (∀ a ∈ xs, IsOrFree a) →
        Equiv (InqL Atom) (conjList (xs.map (Proposition.imp · (disjList L2))))
          (conjList ((xs.map mkRow).map disjList)) := by
      intro xs hxs
      induction xs with
      | nil => exact NaturalDeduction.Equiv.refl _
      | cons a rest ihx =>
        cases rest with
        | nil =>
          simp only [List.map_cons, List.map_nil, conjList]
          exact equiv_imp_disjList_right_inql (hxs a (List.mem_cons_self ..)) L2
        | cons b rest' =>
          have hlhs : conjList ((a :: b :: rest').map (Proposition.imp · (disjList L2))) =
              Proposition.and (Proposition.imp a (disjList L2))
                (conjList ((b :: rest').map (Proposition.imp · (disjList L2)))) := by
            simp
          have hrhs : conjList (((a :: b :: rest').map mkRow).map disjList) =
              Proposition.and (disjList (mkRow a))
                (conjList (((b :: rest').map mkRow).map disjList)) := by
            simp
          rw [hlhs, hrhs]
          exact equiv_and_congr
            (equiv_imp_disjList_right_inql (hxs a (List.mem_cons_self ..)) L2)
            (ihx fun c hc ↦ hxs c (List.mem_cons_of_mem _ hc))
    refine ⟨L, hL, ?_⟩
    exact NaturalDeduction.Equiv.trans (equiv_imp_congr heq1 heq2)
      (NaturalDeduction.Equiv.trans (equiv_imp_disjList_left L1 (disjList L2))
        (NaturalDeduction.Equiv.trans (hconj_eq L1 hL1) hnorm))

private theorem derivable_disjList_of_mem {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {L : List (Proposition Atom)} {α : Proposition Atom}
    (hmem : α ∈ L) (h : DerivableIn (ND₁ T) α) :
    DerivableIn (ND₁ T) (disjList L) := by
  induction L with
  | nil => cases hmem
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hmem
      subst hmem
      exact h
    | cons b rest' =>
      rcases List.mem_cons.mp hmem with rfl | hrest
      · rcases h with ⟨d⟩
        exact ⟨Derivation.orI₁ d⟩
      · rcases ih hrest with ⟨d⟩
        exact ⟨Derivation.orI₂ d⟩

private theorem exists_supports_of_supports_disjList {Atom : Type u} {𝔖 : Basis Atom}
    {B : AtomicSystem Atom} {L : List (Proposition Atom)}
    (h : Supports 𝔖 B (ofPropHybridZero (disjList L))) :
    (L = [] ∧ Supports 𝔖 B .botE) ∨ ∃ α ∈ L, Supports 𝔖 B (ofPropHybridZero α) := by
  induction L with
  | nil =>
    exact Or.inl ⟨rfl, by simpa [disjList] using h⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      exact Or.inr ⟨a, List.mem_cons_self .., h⟩
    | cons b rest' =>
      simp only [disjList, ofPropHybridZero_or, supports_orI_iff] at h
      rcases h with ha | hrest
      · exact Or.inr ⟨a, List.mem_cons_self .., ha⟩
      · rcases ih hrest with ⟨hnil, _⟩ | ⟨α, hα, hsupp⟩
        · cases hnil
        · exact Or.inr ⟨α, List.mem_cons_of_mem _ hα, hsupp⟩

/-- Full soundness and completeness of General Inquisitive Logic (`InqL` = `IPL` + generalized
Kreisel–Putnam) for the hybrid $(\multimap, \land, \lor, 0)$ base-extension semantics over
$\mathfrak{B}_\omega$ (repaired characterization of `main.tex:446-450`). -/
theorem hybridZero_basisOmega_valid_iff_inql {Atom : Type u} [DecidableEq Atom] [Infinite Atom]
    (φ : Proposition Atom) :
    Valid (basisOmega Atom) (ofPropHybridZero φ) ↔ DerivableIn (ND₁ (InqL Atom)) φ := by
  constructor
  · intro hval
    rcases exists_resolution_normal_form φ with ⟨L, hL, heq⟩
    have hvalDisj : Valid (basisOmega Atom) (ofPropHybridZero (disjList L)) := by
      rw [valid_iff]
      intro B hB
      have hmp := soundness_inql_basisOmega heq.mp
      exact (consequence_iff _ _).mp ((validConsequence_iff _ _).mp hmp B hB) B
        (BaseExtends.refl hB) (by
          rintro _ ⟨ψ, hψ, rfl⟩
          rw [Finset.mem_coe, Finset.mem_singleton] at hψ
          subst hψ
          exact (valid_iff _).mp hval B hB)
    have hempty : Supports (basisOmega Atom) ∅ (ofPropHybridZero (disjList L)) :=
      (valid_iff _).mp hvalDisj ∅ (mem_basisOmega ∅)
    have hderDisj : DerivableIn (ND₁ (InqL Atom)) (disjList L) := by
      rcases exists_supports_of_supports_disjList hempty with ⟨_, hbot⟩ | ⟨α, hαL, hsuppα⟩
      · exfalso
        obtain ⟨p⟩ : Nonempty Atom := inferInstance
        have hderp : Derives (∅ : AtomicSystem Atom) ∅ p :=
          (supports_atom_iff p).mp ((supports_botE_iff.mp hbot) p)
        cases hderp with
        | step _ hr _ => rcases hr with hr | hr <;> cases hr
      · have hvalα : Valid (basisOmega Atom) (ofPropExtrinsic α) := by
          rw [valid_iff]
          intro B _
          rw [← supports_ofPropHybridZero_iff_ofPropExtrinsic (mem_basisOmega B) (hL α hαL)]
          exact supports_mono_of_noImpI (isHybridZero_ofPropHybridZero α).noImpI
            ⟨mem_basisOmega ∅, mem_basisOmega B, Set.empty_subset B⟩ hsuppα
        have hipl : DerivableIn (ND₁ (IPL Atom)) α :=
          (extrinsic_basisOmega_valid_iff_ipl α).mp hvalα
        have hinql : DerivableIn (ND₁ (InqL Atom)) α := by
          rw [derivableIn_nd₁_iff_derivableIn_nd_empty] at hipl ⊢
          exact derivableIn_weaken_ax hipl (Set.empty_subset _)
        exact derivable_disjList_of_mem hαL hinql
    rw [derivableIn_nd₁_iff_derivableIn_nd_empty] at hderDisj ⊢
    have hmpr : DerivableIn (ND (InqL Atom)) (insert (disjList L) ∅ ⊢ φ) := by
      simpa using heq.mpr
    have hcut := derivableIn_cut hderDisj hmpr
    simpa [Finset.union_empty] using hcut
  · exact soundness_inql_basisOmega_empty

private theorem supports_conjList_hybridZero_iff {Atom : Type u} {𝔖 : Basis Atom}
    {B : AtomicSystem Atom} (L : List (Proposition Atom)) :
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

private theorem derivable_conjList_of_mem {Atom : Type u} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {Γ : Ctx Atom} (L : List (Proposition Atom))
    (hL : ∀ α ∈ L, α ∈ Γ) :
    DerivableIn (ND T) (Γ ⊢ conjList L) := by
  induction L with
  | nil =>
    rw [conjList_nil]
    exact derivableIn_weaken_ctx (derivableIn_nd₁_iff_derivableIn_nd_empty.mp derivableIn_top)
      (Finset.empty_subset _)
  | cons a rest ih =>
    cases rest with
    | nil =>
      rw [conjList_singleton]
      exact ⟨Derivation.ass (hL a (List.mem_cons_self ..))⟩
    | cons b rest' =>
      rw [conjList_cons_cons]
      rcases (⟨Derivation.ass (hL a (List.mem_cons_self ..))⟩ : DerivableIn (ND T) (Γ ⊢ a))
        with ⟨da⟩
      rcases ih (fun α hα ↦ hL α (List.mem_cons_of_mem _ hα)) with ⟨drest⟩
      exact ⟨Derivation.andI da drest⟩

/-- Full sequent soundness and completeness of General Inquisitive Logic (`InqL` = `IPL` +
generalized Kreisel–Putnam) for the hybrid $(\multimap, \land, \lor, 0)$ base-extension semantics
over $\mathfrak{B}_\omega$ (repaired characterization of `main.tex:446-450`). -/
theorem hybridZero_basisOmega_iff_inql {Atom : Type u} [DecidableEq Atom] [Infinite Atom]
    {Γ : Ctx Atom} {φ : Proposition Atom} :
    ValidConsequence (basisOmega Atom)
        (ofPropHybridZero '' (Γ : Set (Proposition Atom))) (ofPropHybridZero φ) ↔
      DerivableIn (ND (InqL Atom)) (Γ ⊢ φ) := by
  constructor
  · intro hval
    let γ : Proposition Atom := conjList Γ.toList
    have hvalImp : Valid (basisOmega Atom) (ofPropHybridZero (Proposition.imp γ φ)) := by
      rw [valid_iff]
      intro B hB
      rw [ofPropHybridZero_imp, supports_impE_iff, consequence_singleton_iff]
      intro C hBC hCγ
      have hCΓ : ∀ χ ∈ ofPropHybridZero '' (Γ : Set (Proposition Atom)),
          Supports (basisOmega Atom) C χ := by
        rintro _ ⟨ψ, hψ, rfl⟩
        exact (supports_conjList_hybridZero_iff Γ.toList).mp hCγ ψ (Finset.mem_toList.mpr hψ)
      exact (consequence_iff _ _).mp ((validConsequence_iff _ _).mp hval B hB) C hBC hCΓ
    have hderImp : DerivableIn (ND₁ (InqL Atom)) (Proposition.imp γ φ) :=
      (hybridZero_basisOmega_valid_iff_inql (Proposition.imp γ φ)).mp hvalImp
    have hderImpΓ : DerivableIn (ND (InqL Atom)) (Γ ⊢ Proposition.imp γ φ) :=
      derivableIn_weaken_ctx (derivableIn_nd₁_iff_derivableIn_nd_empty.mp hderImp)
        (Finset.empty_subset _)
    have hderγ : DerivableIn (ND (InqL Atom)) (Γ ⊢ γ) :=
      derivable_conjList_of_mem Γ.toList fun α hα ↦ Finset.mem_toList.mp hα
    rcases hderImpΓ with ⟨dImp⟩
    rcases hderγ with ⟨dγ⟩
    exact ⟨Derivation.impE dImp dγ⟩
  · exact soundness_inql_basisOmega

end Papers.arxiv_2503_05355
