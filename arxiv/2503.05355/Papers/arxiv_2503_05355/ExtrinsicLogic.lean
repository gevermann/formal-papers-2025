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
public import Papers.arxiv_2503_05355.Semantics
import Cslib.Logics.Propositional.NaturalDeduction.Lemmas
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union

/-!
# Extrinsic Base-Extension Semantics: Classical and Intuitionistic Logic

This module formalizes the extrinsic fragment characterization of Section 4 of
*On the Logical Content of Knowledge Bases* (`arXiv:2503.05355`,
`main.tex`, lines 440–444), connecting the extrinsic base-extension
semantics ($\multimap, \otimes, \oplus, 0$) directly to `Cslib.Logic.PL.NaturalDeduction`
(`IPL` and `CPL`).

## Main definitions

- `evalProp` and `propAtoms`: Boolean truth-table semantics and atom set of a
  `Cslib.Logic.PL.Proposition`.
- `valuationBase`: maximal consistent first-level base in $\mathfrak{B}_1$ realizing a classical
  Boolean valuation.
- `subformulas` and `sandqvistBase`: Sandqvist's canonical second-level base in $\mathfrak{B}_2$
  simulating intuitionistic natural deduction on a finite subformula closure.

## Main results

- `soundness_ipl_extrinsic` and `soundness_ipl_extrinsic_empty`: intuitionistic propositional logic
  (`Cslib.Logic.PL.IPL`) is sound for extrinsic base-extension semantics over every basis.
- `atomic_dne_basis1`, `dne_extrinsic_basis1`, and `soundness_cpl_basis1`: double negation
  elimination and full soundness of classical propositional logic (`Cslib.Logic.PL.CPL`) over
  $\mathfrak{B}_1$.
- `derivableIn_cpl_of_evalProp`: Boolean completeness of `Cslib.Logic.PL.NaturalDeduction` for
  `CPL`.
- `extrinsic_basis1_iff_cpl` and `extrinsic_basis1_valid_iff_cpl`: full soundness and completeness
  of $\mathfrak{B}_1$ extrinsic base-extension semantics for classical logic (`main.tex:440`,
  Sandqvist 2009).
- `extrinsic_basis2_iff_ipl`, `extrinsic_basis2_valid_iff_ipl`, `extrinsic_basisOmega_iff_ipl`,
  and `extrinsic_basisOmega_valid_iff_ipl`: full soundness and completeness of $\mathfrak{B}_2$
  and $\mathfrak{B}_\omega$ extrinsic base-extension semantics for intuitionistic logic
  (`main.tex:440`, Sandqvist 2015).
-/

public section

universe u

namespace Papers.arxiv_2503_05355

open Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction Cslib.Logic.InferenceSystem

/-! ### Part 1: Soundness of `IPL` over Every Basis -/

/-- General soundness helper for extrinsic natural deduction derivations when every axiom in `T` is
valid over the basis `𝔖`. -/
theorem soundness_nd_extrinsic {Atom : Type u} [DecidableEq Atom] (𝔖 : Basis Atom)
    {T : Set (Proposition Atom)}
    (hT : ∀ A ∈ T, Valid 𝔖 (ofPropExtrinsic A))
    {Γ : Ctx Atom} {φ : Proposition Atom}
    (h : DerivableIn (ND T) (Γ ⊢ φ)) :
    ValidConsequence 𝔖 (ofPropExtrinsic '' (Γ : Set (Proposition Atom))) (ofPropExtrinsic φ) := by
  rcases h with ⟨d⟩
  change Derivation T Γ φ at d
  rw [validConsequence_iff]
  induction d with
  | @ax Γ' A hA =>
    intro B _
    rw [consequence_iff]
    intro C hBC _
    exact (valid_iff (ofPropExtrinsic A)).mp (hT A hA) C hBC.right_mem
  | @ass Γ' A hA =>
    intro B _
    rw [consequence_iff]
    intro C _ hΓ
    exact hΓ (ofPropExtrinsic A) ⟨A, hA, rfl⟩
  | @efq Γ' A _ ih =>
    intro B hB
    rw [consequence_iff]
    intro C hBC hΓ
    have hbot : Supports 𝔖 C .botE := by
      have h0 := (consequence_iff _ _).mp (ih B hB) C hBC hΓ
      change Supports 𝔖 C (ofPropExtrinsic .falsum) at h0
      rwa [ofPropExtrinsic_falsum] at h0
    refine supports_of_atomic_closure hBC.right_mem (isExtrinsic_ofPropExtrinsic A)
      fun D hCD p _ ↦ ?_
    rw [supports_atom_iff]
    exact Derives.mono_system hCD.subset ((supports_atom_iff p).mp ((supports_botE_iff.mp hbot) p))
  | @andI Γ' A B' _ _ ih1 ih2 =>
    intro base hbase
    rw [consequence_iff]
    intro C hBC hΓ
    change Supports 𝔖 C (ofPropExtrinsic (.and A B'))
    rw [ofPropExtrinsic_and, supports_andE_iff_andI hBC.right_mem
      (isExtrinsic_ofPropExtrinsic A) (isExtrinsic_ofPropExtrinsic B')]
    exact ⟨(consequence_iff _ _).mp (ih1 base hbase) C hBC hΓ,
      (consequence_iff _ _).mp (ih2 base hbase) C hBC hΓ⟩
  | @andE₁ Γ' A B' _ ih =>
    intro base hbase
    rw [consequence_iff]
    intro C hBC hΓ
    have hand := (consequence_iff _ _).mp (ih base hbase) C hBC hΓ
    change Supports 𝔖 C (ofPropExtrinsic (.and A B')) at hand
    rw [ofPropExtrinsic_and, supports_andE_iff_andI hBC.right_mem
      (isExtrinsic_ofPropExtrinsic A) (isExtrinsic_ofPropExtrinsic B')] at hand
    exact hand.1
  | @andE₂ Γ' A B' _ ih =>
    intro base hbase
    rw [consequence_iff]
    intro C hBC hΓ
    have hand := (consequence_iff _ _).mp (ih base hbase) C hBC hΓ
    change Supports 𝔖 C (ofPropExtrinsic (.and A B')) at hand
    rw [ofPropExtrinsic_and, supports_andE_iff_andI hBC.right_mem
      (isExtrinsic_ofPropExtrinsic A) (isExtrinsic_ofPropExtrinsic B')] at hand
    exact hand.2
  | @orI₁ Γ' A B' _ ih =>
    intro base hbase
    rw [consequence_iff]
    intro C hBC hΓ
    have hA : Supports 𝔖 C (ofPropExtrinsic A) := (consequence_iff _ _).mp (ih base hbase) C hBC hΓ
    change Supports 𝔖 C (ofPropExtrinsic (.or A B'))
    rw [ofPropExtrinsic_or]
    exact supports_orE_of_orI (isExtrinsic_ofPropExtrinsic A).noImpI
      (isExtrinsic_ofPropExtrinsic B').noImpI ((supports_orI_iff _ _).mpr (Or.inl hA))
  | @orI₂ Γ' A B' _ ih =>
    intro base hbase
    rw [consequence_iff]
    intro C hBC hΓ
    have hB' : Supports 𝔖 C (ofPropExtrinsic B') :=
      (consequence_iff _ _).mp (ih base hbase) C hBC hΓ
    change Supports 𝔖 C (ofPropExtrinsic (.or A B'))
    rw [ofPropExtrinsic_or]
    exact supports_orE_of_orI (isExtrinsic_ofPropExtrinsic A).noImpI
      (isExtrinsic_ofPropExtrinsic B').noImpI ((supports_orI_iff _ _).mpr (Or.inr hB'))
  | @orE Γ' A B' E _ _ _ ihd ih1 ih2 =>
    intro base hbase
    rw [consequence_iff]
    intro C hBC hΓ
    have hor : Supports 𝔖 C (.orE (ofPropExtrinsic A) (ofPropExtrinsic B')) := by
      have h0 := (consequence_iff _ _).mp (ihd base hbase) C hBC hΓ
      change Supports 𝔖 C (ofPropExtrinsic (.or A B')) at h0
      rwa [ofPropExtrinsic_or] at h0
    rw [supports_orE_iff] at hor
    refine supports_of_atomic_closure hBC.right_mem (isExtrinsic_ofPropExtrinsic E)
      fun D hCD p hEp ↦ ?_
    refine hor D hCD p
      ((consequence_singleton_iff _ _).mpr fun F hDF hFA ↦ ?_)
      ((consequence_singleton_iff _ _).mpr fun F hDF hFB ↦ ?_)
    · have hFE : Supports 𝔖 F (ofPropExtrinsic E) := by
        refine (consequence_iff _ _).mp (ih1 base hbase) F (hBC.trans (hCD.trans hDF)) ?_
        rintro _ ⟨ψ, hψ, rfl⟩
        rcases Finset.mem_insert.mp hψ with rfl | hψΓ
        · exact hFA
        · exact supports_mono_of_noImpI (isExtrinsic_ofPropExtrinsic ψ).noImpI
            (hCD.trans hDF) (hΓ _ ⟨ψ, hψΓ, rfl⟩)
      exact (consequence_singleton_iff _ _).mp hEp F hDF hFE
    · have hFE : Supports 𝔖 F (ofPropExtrinsic E) := by
        refine (consequence_iff _ _).mp (ih2 base hbase) F (hBC.trans (hCD.trans hDF)) ?_
        rintro _ ⟨ψ, hψ, rfl⟩
        rcases Finset.mem_insert.mp hψ with rfl | hψΓ
        · exact hFB
        · exact supports_mono_of_noImpI (isExtrinsic_ofPropExtrinsic ψ).noImpI
            (hCD.trans hDF) (hΓ _ ⟨ψ, hψΓ, rfl⟩)
      exact (consequence_singleton_iff _ _).mp hEp F hDF hFE
  | @impI A B' Γ' _ ih =>
    intro base hbase
    rw [consequence_iff]
    intro C hBC hΓ
    change Supports 𝔖 C (ofPropExtrinsic (.imp A B'))
    rw [ofPropExtrinsic_imp, supports_impE_iff, consequence_singleton_iff]
    intro D hCD hDA
    refine (consequence_iff _ _).mp (ih base hbase) D (hBC.trans hCD) ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    rcases Finset.mem_insert.mp hψ with rfl | hψΓ
    · exact hDA
    · exact supports_mono_of_noImpI (isExtrinsic_ofPropExtrinsic ψ).noImpI hCD
        (hΓ _ ⟨ψ, hψΓ, rfl⟩)
  | @impE Γ' A B' _ _ ih1 ih2 =>
    intro base hbase
    rw [consequence_iff]
    intro C hBC hΓ
    have himp : Supports 𝔖 C (.impE (ofPropExtrinsic A) (ofPropExtrinsic B')) := by
      have h0 := (consequence_iff _ _).mp (ih1 base hbase) C hBC hΓ
      change Supports 𝔖 C (ofPropExtrinsic (.imp A B')) at h0
      rwa [ofPropExtrinsic_imp] at h0
    rw [supports_impE_iff, consequence_singleton_iff] at himp
    exact himp C (BaseExtends.refl hBC.right_mem)
      ((consequence_iff _ _).mp (ih2 base hbase) C hBC hΓ)

/-- Soundness of intuitionistic propositional logic (`IPL`) for extrinsic base-extension semantics
over an arbitrary basis `𝔖`. -/
theorem soundness_ipl_extrinsic {Atom : Type u} [DecidableEq Atom] (𝔖 : Basis Atom)
    {Γ : Ctx Atom} {φ : Proposition Atom}
    (h : DerivableIn (ND (IPL Atom)) (Γ ⊢ φ)) :
    ValidConsequence 𝔖 (ofPropExtrinsic '' (Γ : Set (Proposition Atom))) (ofPropExtrinsic φ) :=
  soundness_nd_extrinsic 𝔖 (fun _ hA ↦ False.elim hA) h

/-- Empty-context soundness of `IPL` for extrinsic base-extension semantics over any basis `𝔖`. -/
theorem soundness_ipl_extrinsic_empty {Atom : Type u} [DecidableEq Atom] (𝔖 : Basis Atom)
    {φ : Proposition Atom} (h : DerivableIn (ND₁ (IPL Atom)) φ) :
    Valid 𝔖 (ofPropExtrinsic φ) := by
  rw [valid_iff_validConsequence_empty]
  simpa using soundness_ipl_extrinsic 𝔖 ((derivableIn_nd₁_iff_derivableIn_nd_empty).mp h)

/-! ### Part 2: Classical Logic (`CPL`) over $\mathfrak{B}_1$ (`main.tex:440`, Sandqvist 2009) -/

/-- Atomic double negation elimination holds in $\mathfrak{B}_1$:
$\Vdash_{\mathscr{B}} ((P \multimap 0) \multimap 0) \multimap P$ for every atomic system
$\mathscr{B}$. -/
theorem atomic_dne_basis1 {Atom : Type u} (B : AtomicSystem Atom) (p : Atom) :
    Supports (basis1 Atom) B (.impE (.impE (.impE (.atom p) .botE) .botE) (.atom p)) := by
  rw [supports_impE_iff, consequence_singleton_iff]
  intro C hBC hCnn
  rw [supports_atom_iff]
  by_contra hnotp
  let D : AtomicSystem Atom := C ∪ Set.range fun q : Atom ↦ AtomicRule.first [p] q
  have hD1 : D ∈ basis1 Atom := mem_basis1_iff.mpr fun r hr ↦ by
    rcases hr with hrC | ⟨q, rfl⟩
    · exact mem_basis1_iff.mp hBC.right_mem r hrC
    · exact AtomicRule.hasLevel_first [p] q
  have hCD : BaseExtends (basis1 Atom) C D := ⟨hBC.right_mem, hD1, Set.subset_union_left⟩
  have hDneg : Supports (basis1 Atom) D (.impE (.atom p) .botE) := by
    rw [supports_impE_iff, consequence_singleton_iff]
    intro E hDE hEp
    rw [supports_botE_iff]
    intro q
    rw [supports_atom_iff]
    have hstep : Derives E ∅ (AtomicRule.first [p] q).conclusion := by
      refine Derives.step (AtomicRule.first [p] q)
        (Or.inl (hDE.subset (Or.inr ⟨q, rfl⟩))) ?_
      intro u hu
      simp only [AtomicRule.premises_first, List.map_cons, List.map_nil, List.mem_singleton] at hu
      subst hu
      simpa using (supports_atom_iff p).mp hEp
    rwa [AtomicRule.conclusion_first] at hstep
  rw [supports_impE_iff, consequence_singleton_iff] at hCnn
  have hDbot : Supports (basis1 Atom) D .botE := hCnn D hCD hDneg
  have hDp : Derives D ∅ p := (supports_atom_iff p).mp ((supports_botE_iff.mp hDbot) p)
  have hCp : Derives C ∅ p := by
    refine Derives.mem_of_closed_basis1 (mem_basis1_iff.mp hD1) (S := {q | Derives C ∅ q}) ?_ hDp
    intro r hr hprems
    rcases hr with hrC | ⟨q, rfl⟩
    · refine Derives.step r (Or.inl hrC) fun u hu ↦ ?_
      have hu1 : u.1 = [] :=
        (AtomicRule.hasLevel_one_iff r).mp (mem_basis1_iff.mp hBC.right_mem r hrC) u hu
      simpa [hu1] using hprems u hu
    · exact absurd (hprems ([], p) (by simp)) hnotp
  exact hnotp hCp

/-- General double negation elimination for all extrinsic formulae over $\mathfrak{B}_1$. -/
theorem dne_extrinsic_basis1 {Atom : Type u} (φ : Proposition Atom) :
    Valid (basis1 Atom)
      (ofPropExtrinsic (Proposition.imp (Proposition.neg (Proposition.neg φ)) φ)) := by
  rw [valid_iff]
  intro B _
  change Supports (basis1 Atom) B
    (ofPropExtrinsic (.imp (.imp (.imp φ .falsum) .falsum) φ))
  simp only [ofPropExtrinsic_imp, ofPropExtrinsic_falsum]
  rw [supports_impE_iff, consequence_singleton_iff]
  intro C hBC hCnn
  refine supports_of_atomic_closure hBC.right_mem (isExtrinsic_ofPropExtrinsic φ)
    fun D hCD p hDp ↦ ?_
  have hatom := atomic_dne_basis1 D p
  rw [supports_impE_iff, consequence_singleton_iff] at hatom
  refine hatom D (BaseExtends.refl hCD.right_mem) ?_
  rw [supports_impE_iff, consequence_singleton_iff]
  intro E hDE hEneg
  rw [supports_impE_iff, consequence_singleton_iff] at hCnn
  refine hCnn E (hCD.trans hDE) ?_
  rw [supports_impE_iff, consequence_singleton_iff]
  intro F hEF hFφ
  have hFp : Supports (basis1 Atom) F (.atom p) :=
    (consequence_singleton_iff _ _).mp hDp F (hDE.trans hEF) hFφ
  rw [supports_impE_iff, consequence_singleton_iff] at hEneg
  exact hEneg F hEF hFp

/-- Soundness of classical propositional logic (`CPL`) over $\mathfrak{B}_1$ (`main.tex:440`). -/
theorem soundness_cpl_basis1 {Atom : Type u} [DecidableEq Atom]
    {Γ : Ctx Atom} {φ : Proposition Atom}
    (h : DerivableIn (ND (CPL Atom)) (Γ ⊢ φ)) :
    ValidConsequence (basis1 Atom) (ofPropExtrinsic '' (Γ : Set (Proposition Atom)))
      (ofPropExtrinsic φ) := by
  refine soundness_nd_extrinsic (basis1 Atom) ?_ h
  rintro _ ⟨A, rfl⟩
  exact dne_extrinsic_basis1 A

/-- Boolean truth-table evaluation of a `Cslib.Logic.PL.Proposition`. -/
def evalProp {Atom : Type u} (v : Atom → Bool) : Proposition Atom → Bool
  | .atom p => v p
  | .falsum => false
  | .and φ ψ => evalProp v φ && evalProp v ψ
  | .or φ ψ => evalProp v φ || evalProp v ψ
  | .imp φ ψ => !evalProp v φ || evalProp v ψ

@[simp]
theorem evalProp_atom {Atom : Type u} (v : Atom → Bool) (p : Atom) :
    evalProp v (.atom p) = v p := by simp [evalProp]

@[simp]
theorem evalProp_falsum {Atom : Type u} (v : Atom → Bool) :
    evalProp v .falsum = false := by simp [evalProp]

@[simp]
theorem evalProp_and {Atom : Type u} (v : Atom → Bool) (φ ψ : Proposition Atom) :
    evalProp v (.and φ ψ) = (evalProp v φ && evalProp v ψ) := by simp [evalProp]

@[simp]
theorem evalProp_or {Atom : Type u} (v : Atom → Bool) (φ ψ : Proposition Atom) :
    evalProp v (.or φ ψ) = (evalProp v φ || evalProp v ψ) := by simp [evalProp]

@[simp]
theorem evalProp_imp {Atom : Type u} (v : Atom → Bool) (φ ψ : Proposition Atom) :
    evalProp v (.imp φ ψ) = (!evalProp v φ || evalProp v ψ) := by simp [evalProp]

/-- Finite set of atoms occurring in a `Cslib.Logic.PL.Proposition`. -/
def propAtoms {Atom : Type u} [DecidableEq Atom] : Proposition Atom → Finset Atom
  | .atom p => {p}
  | .falsum => ∅
  | .and φ ψ => propAtoms φ ∪ propAtoms ψ
  | .or φ ψ => propAtoms φ ∪ propAtoms ψ
  | .imp φ ψ => propAtoms φ ∪ propAtoms ψ

/-- `evalProp` depends only on atoms occurring in `φ`. -/
theorem evalProp_eq_of_eqOn {Atom : Type u} [DecidableEq Atom]
    {v w : Atom → Bool} {φ : Proposition Atom}
    (h : ∀ p ∈ propAtoms φ, v p = w p) : evalProp v φ = evalProp w φ := by
  induction φ with
  | atom p => exact h p (by simp [propAtoms])
  | falsum => rfl
  | and φ ψ ih1 ih2 =>
    simp only [evalProp_and]
    rw [ih1 fun p hp ↦ h p (Finset.mem_union_left _ hp),
      ih2 fun p hp ↦ h p (Finset.mem_union_right _ hp)]
  | or φ ψ ih1 ih2 =>
    simp only [evalProp_or]
    rw [ih1 fun p hp ↦ h p (Finset.mem_union_left _ hp),
      ih2 fun p hp ↦ h p (Finset.mem_union_right _ hp)]
  | imp φ ψ ih1 ih2 =>
    simp only [evalProp_imp]
    rw [ih1 fun p hp ↦ h p (Finset.mem_union_left _ hp),
      ih2 fun p hp ↦ h p (Finset.mem_union_right _ hp)]

/-- The maximal consistent first-level base `valuationBase v ∈ basis1 Atom` associated with a
Boolean valuation `v : Atom → Bool`. -/
def valuationBase {Atom : Type u} (v : Atom → Bool) : AtomicSystem Atom :=
  {AtomicRule.zeroth p | (p : Atom) (_ : v p = true)} ∪
    {AtomicRule.first [p] q | (p : Atom) (q : Atom) (_ : v p = false)}

/-- `valuationBase v` belongs to `basis1 Atom`. -/
theorem valuationBase_mem_basis1 {Atom : Type u} (v : Atom → Bool) :
    valuationBase v ∈ basis1 Atom := mem_basis1_iff.mpr fun r hr ↦ by
  rcases hr with ⟨p, _, rfl⟩ | ⟨p, q, _, rfl⟩
  · exact AtomicRule.hasLevel_zeroth 1 p
  · exact AtomicRule.hasLevel_first [p] q

/-- An atom `p` is derivable in `valuationBase v` iff `v p = true`. -/
theorem derives_valuationBase_iff {Atom : Type u} (v : Atom → Bool) (p : Atom) :
    Derives (valuationBase v) ∅ p ↔ v p = true := by
  constructor
  · intro h
    refine Derives.mem_of_closed_basis1 (mem_basis1_iff.mp (valuationBase_mem_basis1 v))
      (S := {q | v q = true}) ?_ h
    intro r hr hprems
    rcases hr with ⟨q, hq, rfl⟩ | ⟨a, q, ha, rfl⟩
    · simpa [AtomicRule.conclusion_zeroth] using hq
    · have ha' : v a = true := hprems ([], a) (by simp)
      rw [ha] at ha'
      cases ha'
  · intro hv
    exact Derives.of_zeroth (Or.inl ⟨p, hv, rfl⟩)

/-- Every consistent $\mathfrak{B}_1$-extension `C` of `valuationBase v` derives the exact same
atoms as `valuationBase v`. -/
theorem derives_of_extends_valuationBase {Atom : Type u} {v : Atom → Bool}
    {C : AtomicSystem Atom} (hC : BaseExtends (basis1 Atom) (valuationBase v) C)
    (hcons : ¬ Supports (basis1 Atom) C .botE) (p : Atom) :
    Derives C ∅ p ↔ v p = true := by
  constructor
  · intro hCp
    cases hv : v p with
    | true => rfl
    | false =>
      exfalso
      apply hcons
      rw [supports_botE_iff]
      intro q
      rw [supports_atom_iff]
      have hstep : Derives C ∅ (AtomicRule.first [p] q).conclusion := by
        refine Derives.step (AtomicRule.first [p] q)
          (Or.inl (hC.subset (Or.inr ⟨p, q, hv, rfl⟩))) ?_
        intro u hu
        simp only [AtomicRule.premises_first, List.map_cons, List.map_nil,
          List.mem_singleton] at hu
        subst hu
        simpa using hCp
      rwa [AtomicRule.conclusion_first] at hstep
  · intro hv
    exact Derives.mono_system hC.subset ((derives_valuationBase_iff v p).mpr hv)

/-- Truth lemma for extrinsic formulae over consistent $\mathfrak{B}_1$-extensions of
`valuationBase v` (assuming `v` falsifies at least one atom `f`). -/
theorem supports_valuationBase_extrinsic_iff {Atom : Type u} {v : Atom → Bool}
    (hf : ∃ f : Atom, v f = false) {C : AtomicSystem Atom}
    (hC : BaseExtends (basis1 Atom) (valuationBase v) C)
    (hcons : ¬ Supports (basis1 Atom) C .botE) (φ : Proposition Atom) :
    Supports (basis1 Atom) C (ofPropExtrinsic φ) ↔ evalProp v φ = true := by
  induction φ generalizing C with
  | atom p =>
    rw [ofPropExtrinsic_atom, supports_atom_iff, evalProp_atom]
    exact derives_of_extends_valuationBase hC hcons p
  | falsum =>
    simp [ofPropExtrinsic_falsum, hcons]
  | and φ ψ ih1 ih2 =>
    rw [ofPropExtrinsic_and, supports_andE_iff_andI hC.right_mem
      (isExtrinsic_ofPropExtrinsic φ) (isExtrinsic_ofPropExtrinsic ψ),
      ih1 hC hcons, ih2 hC hcons, evalProp_and, Bool.and_eq_true]
  | imp φ ψ ih1 ih2 =>
    rw [ofPropExtrinsic_imp, supports_impE_iff, consequence_singleton_iff, evalProp_imp]
    constructor
    · intro h
      cases h1 : evalProp v φ with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_or]
        have hCφ : Supports (basis1 Atom) C (ofPropExtrinsic φ) := (ih1 hC hcons).mpr h1
        exact (ih2 hC hcons).mp (h C (BaseExtends.refl hC.right_mem) hCφ)
    · intro h D hCD hDφ
      by_cases hDcons : Supports (basis1 Atom) D .botE
      · refine supports_of_atomic_closure hCD.right_mem (isExtrinsic_ofPropExtrinsic ψ)
          fun E hDE q _ ↦ ?_
        rw [supports_atom_iff]
        exact Derives.mono_system hDE.subset
          ((supports_atom_iff q).mp ((supports_botE_iff.mp hDcons) q))
      · have h1 : evalProp v φ = true := (ih1 (hC.trans hCD) hDcons).mp hDφ
        rw [h1] at h
        simp only [Bool.not_true, Bool.false_or] at h
        exact (ih2 (hC.trans hCD) hDcons).mpr h
  | or φ ψ ih1 ih2 =>
    rw [ofPropExtrinsic_or, evalProp_or, Bool.or_eq_true]
    constructor
    · intro hor
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨h1, h2⟩
      have h1f : evalProp v φ = false := Bool.eq_false_iff.mpr h1
      have h2f : evalProp v ψ = false := Bool.eq_false_iff.mpr h2
      rcases hf with ⟨f, hvf⟩
      rw [supports_orE_iff] at hor
      have hCf : Supports (basis1 Atom) C (.atom f) := by
        refine hor C (BaseExtends.refl hC.right_mem) f
          ((consequence_singleton_iff _ _).mpr fun D hCD hDφ ↦ ?_)
          ((consequence_singleton_iff _ _).mpr fun D hCD hDψ ↦ ?_)
        · by_cases hDbot : Supports (basis1 Atom) D .botE
          · exact (supports_botE_iff.mp hDbot) f
          · have ht := (ih1 (hC.trans hCD) hDbot).mp hDφ
            rw [h1f] at ht; cases ht
        · by_cases hDbot : Supports (basis1 Atom) D .botE
          · exact (supports_botE_iff.mp hDbot) f
          · have ht := (ih2 (hC.trans hCD) hDbot).mp hDψ
            rw [h2f] at ht; cases ht
      have hvf' : v f = true :=
        (derives_of_extends_valuationBase hC hcons f).mp ((supports_atom_iff f).mp hCf)
      rw [hvf] at hvf'; cases hvf'
    · rintro (h1 | h2)
      · exact supports_orE_of_orI (isExtrinsic_ofPropExtrinsic φ).noImpI
          (isExtrinsic_ofPropExtrinsic ψ).noImpI
          ((supports_orI_iff _ _).mpr (Or.inl ((ih1 hC hcons).mpr h1)))
      · exact supports_orE_of_orI (isExtrinsic_ofPropExtrinsic φ).noImpI
          (isExtrinsic_ofPropExtrinsic ψ).noImpI
          ((supports_orI_iff _ _).mpr (Or.inr ((ih2 hC hcons).mpr h2)))

private def ctxOfValuation {Atom : Type u} [DecidableEq Atom]
    (s : Finset Atom) (v : Atom → Bool) : Ctx Atom :=
  s.image fun a ↦ if v a then .atom a else Proposition.neg (.atom a)

private theorem derivable_ipl_evalProp {Atom : Type u} [DecidableEq Atom]
    (s : Finset Atom) (v : Atom → Bool) (φ : Proposition Atom)
    (hsub : propAtoms φ ⊆ s) :
    if evalProp v φ then
      DerivableIn (ND (IPL Atom)) (ctxOfValuation s v ⊢ φ)
    else
      DerivableIn (ND (IPL Atom)) (ctxOfValuation s v ⊢ Proposition.neg φ) := by
  induction φ with
  | atom p =>
    have hp : p ∈ s := hsub (by simp [propAtoms])
    cases hv : v p with
    | true =>
      simp only [evalProp_atom, hv, ↓reduceIte]
      refine ⟨Derivation.ass ?_⟩
      exact Finset.mem_image.mpr ⟨p, hp, by simp [hv]⟩
    | false =>
      simp only [evalProp_atom, hv, Bool.false_eq_true, ↓reduceIte]
      refine ⟨Derivation.ass ?_⟩
      exact Finset.mem_image.mpr ⟨p, hp, by simp [hv]⟩
  | falsum =>
    simp only [evalProp_falsum, Bool.false_eq_true, ↓reduceIte]
    exact ⟨Derivation.impI _ (Derivation.ass (Finset.mem_insert_self ..))⟩
  | and φ ψ ih1 ih2 =>
    have h1 := ih1 (Finset.union_subset_left hsub)
    have h2 := ih2 (Finset.union_subset_right hsub)
    cases hv1 : evalProp v φ <;> cases hv2 : evalProp v ψ <;>
      simp only [evalProp_and, hv1, hv2, Bool.and_self, Bool.true_and, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    · rcases h1 with ⟨d1⟩
      exact ⟨Derivation.impI _ (Derivation.impE (d1.weakenCtx (Finset.subset_insert _ _))
        (Derivation.andE₁ (Derivation.ass (Finset.mem_insert_self ..))))⟩
    · rcases h1 with ⟨d1⟩
      exact ⟨Derivation.impI _ (Derivation.impE (d1.weakenCtx (Finset.subset_insert _ _))
        (Derivation.andE₁ (Derivation.ass (Finset.mem_insert_self ..))))⟩
    · rcases h2 with ⟨d2⟩
      exact ⟨Derivation.impI _ (Derivation.impE (d2.weakenCtx (Finset.subset_insert _ _))
        (Derivation.andE₂ (Derivation.ass (Finset.mem_insert_self ..))))⟩
    · rcases h1 with ⟨d1⟩; rcases h2 with ⟨d2⟩
      exact ⟨Derivation.andI d1 d2⟩
  | or φ ψ ih1 ih2 =>
    have h1 := ih1 (Finset.union_subset_left hsub)
    have h2 := ih2 (Finset.union_subset_right hsub)
    cases hv1 : evalProp v φ <;> cases hv2 : evalProp v ψ <;>
      simp only [evalProp_or, hv1, hv2, Bool.or_self, Bool.true_or, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    · rcases h1 with ⟨d1⟩; rcases h2 with ⟨d2⟩
      refine ⟨Derivation.impI _ (Derivation.orE (Derivation.ass (Finset.mem_insert_self ..)) ?_ ?_)⟩
      · exact Derivation.impE
          (d1.weakenCtx ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
          (Derivation.ass (Finset.mem_insert_self ..))
      · exact Derivation.impE
          (d2.weakenCtx ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
          (Derivation.ass (Finset.mem_insert_self ..))
    · rcases h2 with ⟨d2⟩
      exact ⟨Derivation.orI₂ d2⟩
    · rcases h1 with ⟨d1⟩
      exact ⟨Derivation.orI₁ d1⟩
    · rcases h1 with ⟨d1⟩
      exact ⟨Derivation.orI₁ d1⟩
  | imp φ ψ ih1 ih2 =>
    have h1 := ih1 (Finset.union_subset_left hsub)
    have h2 := ih2 (Finset.union_subset_right hsub)
    cases hv1 : evalProp v φ <;> cases hv2 : evalProp v ψ <;>
      simp only [evalProp_imp, hv1, hv2, Bool.not_false, Bool.not_true, Bool.true_or,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    · rcases h1 with ⟨d1⟩
      exact ⟨Derivation.impI _ (Derivation.efq _ (Derivation.impE
        (d1.weakenCtx (Finset.subset_insert _ _)) (Derivation.ass (Finset.mem_insert_self ..))))⟩
    · rcases h2 with ⟨d2⟩
      exact ⟨Derivation.impI _ (d2.weakenCtx (Finset.subset_insert _ _))⟩
    · rcases h1 with ⟨d1⟩; rcases h2 with ⟨d2⟩
      exact ⟨Derivation.impI _ (Derivation.impE (d2.weakenCtx (Finset.subset_insert _ _))
        (Derivation.impE (Derivation.ass (Finset.mem_insert_self ..))
          (d1.weakenCtx (Finset.subset_insert _ _))))⟩
    · rcases h2 with ⟨d2⟩
      exact ⟨Derivation.impI _ (d2.weakenCtx (Finset.subset_insert _ _))⟩

private theorem derivable_cpl_elim_atoms {Atom : Type u} [DecidableEq Atom]
    (s : Finset Atom) (Γ : Ctx Atom) (φ : Proposition Atom)
    (h : ∀ v : Atom → Bool, DerivableIn (ND (CPL Atom)) ((Γ ∪ ctxOfValuation s v) ⊢ φ)) :
    DerivableIn (ND (CPL Atom)) (Γ ⊢ φ) := by
  induction s using Finset.induction generalizing Γ with
  | empty =>
    simpa [ctxOfValuation] using h (fun _ ↦ false)
  | @insert a s ha ih =>
    have hlem : Derivation (CPL Atom) Γ (Proposition.or (.atom a) (Proposition.neg (.atom a))) :=
      (lem (T := CPL Atom) (.atom a)).weakenCtx (Finset.empty_subset _)
    have hpos : DerivableIn (ND (CPL Atom)) (insert (.atom a) Γ ⊢ φ) := by
      refine ih (insert (.atom a) Γ) fun v ↦ ?_
      let v' : Atom → Bool := Function.update v a true
      have hctx :
          insert (.atom a) Γ ∪ ctxOfValuation s v = Γ ∪ ctxOfValuation (insert a s) v' := by
        ext χ
        simp only [ctxOfValuation, Finset.mem_union, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro ((rfl | hΓ) | ⟨b, hbs, rfl⟩)
          · exact Or.inr ⟨a, Or.inl rfl, by simp [v']⟩
          · exact Or.inl hΓ
          · have hba : b ≠ a := fun hEq ↦ ha (hEq ▸ hbs)
            exact Or.inr ⟨b, Or.inr hbs, by simp [v', hba]⟩
        · rintro (hΓ | ⟨b, (rfl | hbs), rfl⟩)
          · exact Or.inl (Or.inr hΓ)
          · exact Or.inl (Or.inl (by simp [v']))
          · have hba : b ≠ a := fun hEq ↦ ha (hEq ▸ hbs)
            exact Or.inr ⟨b, hbs, by simp [v', hba]⟩
      rw [hctx]
      exact h v'
    have hneg : DerivableIn (ND (CPL Atom)) (insert (Proposition.neg (.atom a)) Γ ⊢ φ) := by
      refine ih (insert (Proposition.neg (.atom a)) Γ) fun v ↦ ?_
      let v' : Atom → Bool := Function.update v a false
      have hctx :
          insert (Proposition.neg (.atom a)) Γ ∪ ctxOfValuation s v =
            Γ ∪ ctxOfValuation (insert a s) v' := by
        ext χ
        simp only [ctxOfValuation, Finset.mem_union, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro ((rfl | hΓ) | ⟨b, hbs, rfl⟩)
          · exact Or.inr ⟨a, Or.inl rfl, by simp [v']⟩
          · exact Or.inl hΓ
          · have hba : b ≠ a := fun hEq ↦ ha (hEq ▸ hbs)
            exact Or.inr ⟨b, Or.inr hbs, by simp [v', hba]⟩
        · rintro (hΓ | ⟨b, (rfl | hbs), rfl⟩)
          · exact Or.inl (Or.inr hΓ)
          · exact Or.inl (Or.inl (by simp [v']))
          · have hba : b ≠ a := fun hEq ↦ ha (hEq ▸ hbs)
            exact Or.inr ⟨b, hbs, by simp [v', hba]⟩
      rw [hctx]
      exact h v'
    rcases hpos with ⟨dp⟩
    rcases hneg with ⟨dn⟩
    exact ⟨Derivation.orE hlem dp dn⟩

/-- Boolean completeness of `Cslib.Logic.PL.NaturalDeduction` for classical propositional logic
(`CPL`): any sequent `Γ ⊢ φ` valid under all Boolean valuations is derivable in `ND (CPL Atom)`. -/
theorem derivableIn_cpl_of_evalProp {Atom : Type u} [DecidableEq Atom]
    {Γ : Ctx Atom} {φ : Proposition Atom}
    (h : ∀ v : Atom → Bool, (∀ ψ ∈ Γ, evalProp v ψ = true) → evalProp v φ = true) :
    DerivableIn (ND (CPL Atom)) (Γ ⊢ φ) := by
  let s : Finset Atom := propAtoms φ ∪ Γ.biUnion propAtoms
  refine derivable_cpl_elim_atoms s Γ φ fun v ↦ ?_
  by_cases hΓ : ∀ ψ ∈ Γ, evalProp v ψ = true
  · have hφ : evalProp v φ = true := h v hΓ
    have hd := derivable_ipl_evalProp s v φ Finset.subset_union_left
    simp only [hφ, ↓reduceIte] at hd
    exact derivableIn_weaken hd (Set.empty_subset _) Finset.subset_union_right
  · push Not at hΓ
    rcases hΓ with ⟨ψ, hψΓ, hψfalse⟩
    have hψf : evalProp v ψ = false := Bool.eq_false_iff.mpr hψfalse
    have hd := derivable_ipl_evalProp s v ψ
      ((Finset.subset_biUnion_of_mem propAtoms hψΓ).trans Finset.subset_union_right)
    simp only [hψf, Bool.false_eq_true, ↓reduceIte] at hd
    rcases hd with ⟨dneg⟩
    refine ⟨Derivation.efq φ (Derivation.impE
      (dneg.weaken (Set.empty_subset _) Finset.subset_union_right)
      (Derivation.ass (Finset.mem_union_left _ hψΓ)))⟩

private theorem exists_fresh_atom {Atom : Type u} [Infinite Atom] (s : Finset Atom) :
    ∃ a : Atom, a ∉ s := by
  have hinf : (Set.univ \ (s : Set Atom)).Infinite :=
    (Set.infinite_univ (α := Atom)).sdiff s.finite_toSet
  rcases hinf.nonempty with ⟨a, _, ha⟩
  exact ⟨a, ha⟩

/-- Full soundness and completeness of $\mathfrak{B}_1$ extrinsic base-extension semantics for
classical propositional logic (`CPL`) over a countably infinite (or any infinite) set of atoms
(`main.tex:440`, Sandqvist 2009). -/
theorem extrinsic_basis1_iff_cpl {Atom : Type u} [DecidableEq Atom] [Infinite Atom]
    {Γ : Ctx Atom} {φ : Proposition Atom} :
    ValidConsequence (basis1 Atom) (ofPropExtrinsic '' (Γ : Set (Proposition Atom)))
      (ofPropExtrinsic φ) ↔ DerivableIn (ND (CPL Atom)) (Γ ⊢ φ) := by
  constructor
  · intro hval
    refine derivableIn_cpl_of_evalProp fun v hΓ ↦ ?_
    let s : Finset Atom := propAtoms φ ∪ Γ.biUnion propAtoms
    rcases exists_fresh_atom s with ⟨f, hf⟩
    let v' : Atom → Bool := Function.update v f false
    have hv'f : v' f = false := by simp [v']
    have heq_on : ∀ a ∈ s, v' a = v a := by
      intro a ha
      have hne : a ≠ f := fun hEq ↦ hf (hEq ▸ ha)
      simp [v', hne]
    have hcons : ¬ Supports (basis1 Atom) (valuationBase v') .botE := by
      intro hbot
      have hfder : Derives (valuationBase v') ∅ f :=
        (supports_atom_iff f).mp ((supports_botE_iff.mp hbot) f)
      have ht : v' f = true := (derives_valuationBase_iff v' f).mp hfder
      rw [hv'f] at ht; cases ht
    have hB1 : valuationBase v' ∈ basis1 Atom := valuationBase_mem_basis1 v'
    have hsuppφ : Supports (basis1 Atom) (valuationBase v') (ofPropExtrinsic φ) := by
      refine (consequence_iff _ _).mp ((validConsequence_iff _ _).mp hval (valuationBase v') hB1)
        (valuationBase v') (BaseExtends.refl hB1) ?_
      rintro _ ⟨ψ, hψΓ, rfl⟩
      rw [supports_valuationBase_extrinsic_iff ⟨f, hv'f⟩ (BaseExtends.refl hB1) hcons ψ]
      rw [evalProp_eq_of_eqOn fun a ha ↦
        heq_on a (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨ψ, hψΓ, ha⟩))]
      exact hΓ ψ hψΓ
    have hv'φ : evalProp v' φ = true :=
      (supports_valuationBase_extrinsic_iff ⟨f, hv'f⟩ (BaseExtends.refl hB1) hcons φ).mp hsuppφ
    rw [evalProp_eq_of_eqOn fun a ha ↦ heq_on a (Finset.mem_union_left _ ha)] at hv'φ
    exact hv'φ
  · exact soundness_cpl_basis1

/-- Empty-context soundness and completeness of $\mathfrak{B}_1$ extrinsic base-extension semantics
for classical propositional logic (`CPL`) (`main.tex:440`, Sandqvist 2009). -/
theorem extrinsic_basis1_valid_iff_cpl {Atom : Type u} [DecidableEq Atom] [Infinite Atom]
    (φ : Proposition Atom) :
    Valid (basis1 Atom) (ofPropExtrinsic φ) ↔ DerivableIn (ND₁ (CPL Atom)) φ := by
  rw [derivableIn_nd₁_iff_derivableIn_nd_empty, ← extrinsic_basis1_iff_cpl,
    valid_iff_validConsequence_empty]
  simp only [Finset.coe_empty, Set.image_empty]

/-! ### Part 3: Intuitionistic Logic (`IPL`) over $\mathfrak{B}_2$ and $\mathfrak{B}_\omega$
(`main.tex:440`, Sandqvist 2015) -/

/-- The finite set of all subformulae of a `Cslib.Logic.PL.Proposition`. -/
def subformulas {Atom : Type u} [DecidableEq Atom] :
    Proposition Atom → Finset (Proposition Atom)
  | .atom p => {.atom p}
  | .falsum => {.falsum}
  | .and φ ψ => insert (.and φ ψ) (subformulas φ ∪ subformulas ψ)
  | .or φ ψ => insert (.or φ ψ) (subformulas φ ∪ subformulas ψ)
  | .imp φ ψ => insert (.imp φ ψ) (subformulas φ ∪ subformulas ψ)

/-- Every proposition belongs to its own subformula set. -/
theorem self_mem_subformulas {Atom : Type u} [DecidableEq Atom] (φ : Proposition Atom) :
    φ ∈ subformulas φ := by
  cases φ <;> simp [subformulas]

/-- Subformula closure property: every subformula of a member of `subformulas φ` belongs to
`subformulas φ`. -/
theorem subformulas_subset_of_mem {Atom : Type u} [DecidableEq Atom]
    {φ ψ : Proposition Atom} (h : ψ ∈ subformulas φ) :
    subformulas ψ ⊆ subformulas φ := by
  induction φ with
  | atom p =>
    simp only [subformulas, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.rfl
  | falsum =>
    simp only [subformulas, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.rfl
  | and a b iha ihb =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | ha | hb
    · exact Finset.Subset.rfl
    · exact (iha ha).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihb hb).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | or a b iha ihb =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | ha | hb
    · exact Finset.Subset.rfl
    · exact (iha ha).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihb hb).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | imp a b iha ihb =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | ha | hb
    · exact Finset.Subset.rfl
    · exact (iha ha).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihb hb).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

/-- Predicate asserting that a finite set of propositions is subformula-closed. -/
def SubformulaClosed {Atom : Type u} (U : Finset (Proposition Atom)) : Prop :=
  ∀ {α}, α ∈ U →
    match α with
    | .and β γ => β ∈ U ∧ γ ∈ U
    | .or β γ => β ∈ U ∧ γ ∈ U
    | .imp β γ => β ∈ U ∧ γ ∈ U
    | _ => True

private theorem subformulaClosed_biUnion_subformulas {Atom : Type u} [DecidableEq Atom]
    (S : Finset (Proposition Atom)) :
    SubformulaClosed (S.biUnion subformulas) := by
  intro α hα
  rcases Finset.mem_biUnion.mp hα with ⟨χ, hχS, hαχ⟩
  have hsub : subformulas α ⊆ subformulas χ := subformulas_subset_of_mem hαχ
  cases α with
  | atom _ => trivial
  | falsum => trivial
  | and β γ =>
    refine ⟨Finset.mem_biUnion.mpr ⟨χ, hχS, hsub ?_⟩, Finset.mem_biUnion.mpr ⟨χ, hχS, hsub ?_⟩⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (self_mem_subformulas β))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (self_mem_subformulas γ))
  | or β γ =>
    refine ⟨Finset.mem_biUnion.mpr ⟨χ, hχS, hsub ?_⟩, Finset.mem_biUnion.mpr ⟨χ, hχS, hsub ?_⟩⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (self_mem_subformulas β))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (self_mem_subformulas γ))
  | imp β γ =>
    refine ⟨Finset.mem_biUnion.mpr ⟨χ, hχS, hsub ?_⟩, Finset.mem_biUnion.mpr ⟨χ, hχS, hsub ?_⟩⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (self_mem_subformulas β))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (self_mem_subformulas γ))

/-- Construct a fresh-atom flattening `flat : Proposition Atom → Atom` on any finite set `U` of
propositions when `Atom` is infinite: `flat (.atom p) = p`, `flat` is injective on `U`, and every
non-atomic formula in `U` maps outside the atoms appearing in `U`. -/
private theorem exists_flat_map {Atom : Type u} [Infinite Atom]
    (U : Finset (Proposition Atom)) :
    ∃ flat : Proposition Atom → Atom,
      (∀ p : Atom, flat (.atom p) = p) ∧
      Set.InjOn flat (U : Set (Proposition Atom)) := by
  classical
  let atomsU : Finset Atom := U.biUnion propAtoms
  let isComp : Proposition Atom → Bool := fun α ↦
    match α with
    | .atom _ => false
    | _ => true
  let compU : Finset (Proposition Atom) := U.filter fun α ↦ isComp α
  have hcomp : ∀ (S : Finset (Proposition Atom)),
      (∀ α ∈ S, isComp α = true) →
      ∃ f : Proposition Atom → Atom,
        (∀ p : Atom, f (.atom p) = p) ∧
        (∀ α ∈ S, f α ∉ atomsU) ∧
        Set.InjOn f (S : Set (Proposition Atom)) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      rcases exists_fresh_atom (∅ : Finset Atom) with ⟨d, _⟩
      exact ⟨fun α ↦ match α with | .atom p => p | _ => d, fun _ ↦ rfl, by simp, by simp⟩
    | @insert α S hαS ih =>
      intro hS
      rcases ih (fun β hβ ↦ hS β (Finset.mem_insert_of_mem hβ)) with ⟨f, hfatom, hfavoid, hfinj⟩
      rcases exists_fresh_atom (atomsU ∪ S.image f) with ⟨a, ha⟩
      have ha_atoms : a ∉ atomsU := fun h ↦ ha (Finset.mem_union_left _ h)
      have ha_img : ∀ β ∈ S, f β ≠ a := fun β hβ hEq ↦
        ha (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨β, hβ, hEq⟩))
      let f' : Proposition Atom → Atom := fun β ↦ if β = α then a else f β
      refine ⟨f', ?_, ?_, ?_⟩
      · intro p
        have hne : Proposition.atom p ≠ α := by
          intro hEq
          have hc := hS α (Finset.mem_insert_self ..)
          rw [← hEq] at hc
          cases hc
        simp [f', hne, hfatom]
      · intro β hβ
        rcases Finset.mem_insert.mp hβ with rfl | hβS
        · simp [f', ha_atoms]
        · have hne : β ≠ α := fun hEq ↦ hαS (hEq ▸ hβS)
          simp [f', hne, hfavoid β hβS]
      · intro β₁ hβ₁ β₂ hβ₂ hEq
        have hβ₁' : β₁ ∈ insert α S := hβ₁
        have hβ₂' : β₂ ∈ insert α S := hβ₂
        rcases Finset.mem_insert.mp hβ₁' with rfl | h1 <;>
          rcases Finset.mem_insert.mp hβ₂' with rfl | h2
        · rfl
        · have hne : β₂ ≠ β₁ := fun h ↦ hαS (h ▸ h2)
          simp only [f', ↓reduceIte, hne] at hEq
          exact absurd hEq.symm (ha_img β₂ h2)
        · have hne : β₁ ≠ β₂ := fun h ↦ hαS (h ▸ h1)
          simp only [f', ↓reduceIte, hne] at hEq
          exact absurd hEq (ha_img β₁ h1)
        · have hne1 : β₁ ≠ α := fun h ↦ hαS (h ▸ h1)
          have hne2 : β₂ ≠ α := fun h ↦ hαS (h ▸ h2)
          simp only [f', hne1, hne2, ↓reduceIte] at hEq
          exact hfinj h1 h2 hEq
  rcases hcomp compU (fun α hα ↦ (Finset.mem_filter.mp hα).2) with ⟨f, hfatom, hfavoid, hfinj⟩
  refine ⟨f, hfatom, ?_⟩
  intro α hα β hβ hEq
  have hα' : α ∈ U := hα
  have hβ' : β ∈ U := hβ
  cases α with
  | atom p =>
    cases β with
    | atom q =>
      simp only [hfatom] at hEq
      rw [hEq]
    | _ =>
      have hβc : _ ∈ compU := Finset.mem_filter.mpr ⟨hβ', rfl⟩
      have hp : p ∈ atomsU := Finset.mem_biUnion.mpr ⟨.atom p, hα', by simp [propAtoms]⟩
      rw [hfatom] at hEq
      exact absurd (hEq ▸ hp) (hfavoid _ hβc)
  | _ =>
    cases β with
    | atom q =>
      have hαc : _ ∈ compU := Finset.mem_filter.mpr ⟨hα', rfl⟩
      have hq : q ∈ atomsU := Finset.mem_biUnion.mpr ⟨.atom q, hβ', by simp [propAtoms]⟩
      rw [hfatom] at hEq
      exact absurd (hEq ▸ hq) (hfavoid _ hαc)
    | _ =>
      exact hfinj (Finset.mem_filter.mpr ⟨hα', rfl⟩) (Finset.mem_filter.mpr ⟨hβ', rfl⟩) hEq

/-- Sandqvist's canonical second-level atomic system (`main.tex:440`, Sandqvist 2015) encoding
intuitionistic natural deduction rules on the flattened atoms of `U` together with initial
hypotheses `Γ`. -/
def sandqvistBase {Atom : Type u}
    (U : Finset (Proposition Atom)) (Γ : Ctx Atom) (flat : Proposition Atom → Atom) :
    AtomicSystem Atom :=
  {AtomicRule.zeroth (flat γ) | γ ∈ Γ} ∪
  {AtomicRule.first [flat .falsum] r | (r : Atom) (_ : Proposition.falsum ∈ U)} ∪
  {AtomicRule.first [flat β, flat γ] (flat (.and β γ)) |
    (β : Proposition Atom) (γ : Proposition Atom) (_ : Proposition.and β γ ∈ U)} ∪
  {AtomicRule.first [flat (.and β γ)] (flat β) |
    (β : Proposition Atom) (γ : Proposition Atom) (_ : Proposition.and β γ ∈ U)} ∪
  {AtomicRule.first [flat (.and β γ)] (flat γ) |
    (β : Proposition Atom) (γ : Proposition Atom) (_ : Proposition.and β γ ∈ U)} ∪
  {AtomicRule.mk [([AtomicRule.zeroth (flat β)], flat γ)] (flat (.imp β γ)) |
    (β : Proposition Atom) (γ : Proposition Atom) (_ : Proposition.imp β γ ∈ U)} ∪
  {AtomicRule.first [flat (.imp β γ), flat β] (flat γ) |
    (β : Proposition Atom) (γ : Proposition Atom) (_ : Proposition.imp β γ ∈ U)} ∪
  {AtomicRule.first [flat β] (flat (.or β γ)) |
    (β : Proposition Atom) (γ : Proposition Atom) (_ : Proposition.or β γ ∈ U)} ∪
  {AtomicRule.first [flat γ] (flat (.or β γ)) |
    (β : Proposition Atom) (γ : Proposition Atom) (_ : Proposition.or β γ ∈ U)} ∪
  {AtomicRule.mk [([], flat (.or β γ)), ([AtomicRule.zeroth (flat β)], r),
    ([AtomicRule.zeroth (flat γ)], r)] r |
    (β : Proposition Atom) (γ : Proposition Atom) (r : Atom) (_ : Proposition.or β γ ∈ U)}

/-- Sandqvist's canonical base belongs to the second-level basis $\mathfrak{B}_2$. -/
theorem sandqvistBase_mem_basis2 {Atom : Type u}
    (U : Finset (Proposition Atom)) (Γ : Ctx Atom) (flat : Proposition Atom → Atom) :
    sandqvistBase U Γ flat ∈ basis2 Atom := mem_basis2_iff.mpr fun r hr ↦ by
  rcases hr with (((((((((⟨γ, _, rfl⟩ | ⟨a, _, rfl⟩) | ⟨β, γ, _, rfl⟩) | ⟨β, γ, _, rfl⟩) |
    ⟨β, γ, _, rfl⟩) | ⟨β, γ, _, rfl⟩) | ⟨β, γ, _, rfl⟩) | ⟨β, γ, _, rfl⟩) | ⟨β, γ, _, rfl⟩) |
    ⟨β, γ, a, _, rfl⟩)
  · exact AtomicRule.hasLevel_zeroth 2 _
  · exact AtomicRule.hasLevel_mono (by omega) (AtomicRule.hasLevel_first _ _)
  · exact AtomicRule.hasLevel_mono (by omega) (AtomicRule.hasLevel_first _ _)
  · exact AtomicRule.hasLevel_mono (by omega) (AtomicRule.hasLevel_first _ _)
  · exact AtomicRule.hasLevel_mono (by omega) (AtomicRule.hasLevel_first _ _)
  · rw [AtomicRule.hasLevel_add_two_iff 0]
    intro p hp s hs
    simp only [AtomicRule.premises_mk, List.mem_singleton] at hp
    subst hp
    simp only [List.mem_singleton] at hs
    subst hs
    exact AtomicRule.hasLevel_zeroth 0 _
  · exact AtomicRule.hasLevel_mono (by omega) (AtomicRule.hasLevel_first _ _)
  · exact AtomicRule.hasLevel_mono (by omega) (AtomicRule.hasLevel_first _ _)
  · exact AtomicRule.hasLevel_mono (by omega) (AtomicRule.hasLevel_first _ _)
  · rw [AtomicRule.hasLevel_add_two_iff 0]
    intro p hp s hs
    simp only [AtomicRule.premises_mk, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · cases hs
    · simp only [List.mem_singleton] at hs; subst hs; exact AtomicRule.hasLevel_zeroth 0 _
    · simp only [List.mem_singleton] at hs; subst hs; exact AtomicRule.hasLevel_zeroth 0 _

/-- Sandqvist's Truth Lemma: over any basis `𝔖` closed under adding zeroth-level rules (in
particular $\mathfrak{B}_2$ and $\mathfrak{B}_\omega$), every extension `C` of
`sandqvistBase U Γ flat` supports `ofPropExtrinsic α` iff `C` derives `flat α`. -/
theorem supports_sandqvistBase_iff {Atom : Type u}
    {𝔖 : Basis Atom}
    (hins : ∀ {X : AtomicSystem Atom} (p : Atom), X ∈ 𝔖 → insert (AtomicRule.zeroth p) X ∈ 𝔖)
    {U : Finset (Proposition Atom)} (hU : SubformulaClosed U)
    {Γ : Ctx Atom} {flat : Proposition Atom → Atom}
    (hflatAtom : ∀ p : Atom, flat (.atom p) = p)
    {C : AtomicSystem Atom} (hC : BaseExtends 𝔖 (sandqvistBase U Γ flat) C)
    {α : Proposition Atom} (hα : α ∈ U) :
    Supports 𝔖 C (ofPropExtrinsic α) ↔ Derives C ∅ (flat α) := by
  induction α generalizing C with
  | atom p =>
    rw [ofPropExtrinsic_atom, supports_atom_iff, hflatAtom]
  | falsum =>
    rw [ofPropExtrinsic_falsum, supports_botE_iff]
    constructor
    · intro h
      exact (supports_atom_iff (flat .falsum)).mp (h (flat .falsum))
    · intro hbot r
      rw [supports_atom_iff]
      have hstep : Derives C ∅ (AtomicRule.first [flat .falsum] r).conclusion := by
        refine Derives.step (AtomicRule.first [flat .falsum] r)
          (Or.inl (hC.subset (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inr ⟨r, hα, rfl⟩))))))))))) ?_
        intro q hq
        simp only [AtomicRule.premises_first, List.map_cons, List.map_nil,
          List.mem_singleton] at hq
        subst hq
        simpa using hbot
      rwa [AtomicRule.conclusion_first] at hstep
  | and β γ ihβ ihγ =>
    rcases hU hα with ⟨hβ, hγ⟩
    rw [ofPropExtrinsic_and, supports_andE_iff_andI hC.right_mem
      (isExtrinsic_ofPropExtrinsic β) (isExtrinsic_ofPropExtrinsic γ),
      ihβ hC hβ, ihγ hC hγ]
    constructor
    · rintro ⟨hdβ, hdγ⟩
      have hstep : Derives C ∅ (AtomicRule.first [flat β, flat γ] (flat (.and β γ))).conclusion :=
        by
        refine Derives.step (AtomicRule.first [flat β, flat γ] (flat (.and β γ)))
          (Or.inl (hC.subset (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inr ⟨β, γ, hα, rfl⟩)))))))))) ?_
        intro q hq
        simp only [AtomicRule.premises_first, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · simpa using hdβ
        · simpa using hdγ
      rwa [AtomicRule.conclusion_first] at hstep
    · intro hand
      constructor
      · have hstep : Derives C ∅ (AtomicRule.first [flat (.and β γ)] (flat β)).conclusion := by
          refine Derives.step (AtomicRule.first [flat (.and β γ)] (flat β))
            (Or.inl (hC.subset (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
              (Or.inr ⟨β, γ, hα, rfl⟩))))))))) ?_
          intro q hq
          simp only [AtomicRule.premises_first, List.map_cons, List.map_nil,
            List.mem_singleton] at hq
          subst hq
          simpa using hand
        rwa [AtomicRule.conclusion_first] at hstep
      · have hstep : Derives C ∅ (AtomicRule.first [flat (.and β γ)] (flat γ)).conclusion := by
          refine Derives.step (AtomicRule.first [flat (.and β γ)] (flat γ))
            (Or.inl (hC.subset (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
              (Or.inr ⟨β, γ, hα, rfl⟩)))))))) ?_
          intro q hq
          simp only [AtomicRule.premises_first, List.map_cons, List.map_nil,
            List.mem_singleton] at hq
          subst hq
          simpa using hand
        rwa [AtomicRule.conclusion_first] at hstep
  | imp β γ ihβ ihγ =>
    rcases hU hα with ⟨hβ, hγ⟩
    rw [ofPropExtrinsic_imp, supports_impE_iff, consequence_singleton_iff]
    constructor
    · intro himp
      let C' : AtomicSystem Atom := insert (AtomicRule.zeroth (flat β)) C
      have hC' : BaseExtends 𝔖 C C' :=
        ⟨hC.right_mem, hins (flat β) hC.right_mem, Set.subset_insert _ _⟩
      have hβC' : Supports 𝔖 C' (ofPropExtrinsic β) :=
        (ihβ (hC.trans hC') hβ).mpr (Derives.of_zeroth (Set.mem_insert _ _))
      have hγC' : Derives C' ∅ (flat γ) :=
        (ihγ (hC.trans hC') hγ).mp (himp C' hC' hβC')
      let rI : AtomicRule Atom :=
        AtomicRule.mk [([AtomicRule.zeroth (flat β)], flat γ)] (flat (.imp β γ))
      have hstep : Derives C ∅ rI.conclusion := by
        refine Derives.step rI
          (Or.inl (hC.subset (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨β, γ, hα, rfl⟩))))))) ?_
        intro q hq
        simp only [rI, AtomicRule.premises_mk, List.mem_singleton] at hq
        subst hq
        rw [Derives.derives_iff_union]
        refine Derives.mono_system ?_ hγC'
        intro s hs
        rcases hs with rfl | hsC
        · exact Or.inr (by simp)
        · exact Or.inl hsC
      rwa [AtomicRule.conclusion_mk] at hstep
    · intro himp D hCD hDβ
      have hdβ : Derives D ∅ (flat β) := (ihβ (hC.trans hCD) hβ).mp hDβ
      have hdImp : Derives D ∅ (flat (.imp β γ)) := Derives.mono_system hCD.subset himp
      have hstep : Derives D ∅ (AtomicRule.first [flat (.imp β γ), flat β] (flat γ)).conclusion :=
        by
        refine Derives.step (AtomicRule.first [flat (.imp β γ), flat β] (flat γ))
          (Or.inl ((hC.trans hCD).subset (Or.inl (Or.inl (Or.inl (Or.inr ⟨β, γ, hα, rfl⟩)))))) ?_
        intro q hq
        simp only [AtomicRule.premises_first, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · simpa using hdImp
        · simpa using hdβ
      rw [AtomicRule.conclusion_first] at hstep
      exact (ihγ (hC.trans hCD) hγ).mpr hstep
  | or β γ ihβ ihγ =>
    rcases hU hα with ⟨hβ, hγ⟩
    rw [ofPropExtrinsic_or, supports_orE_iff]
    constructor
    · intro hor
      have hstep := hor C (BaseExtends.refl hC.right_mem) (flat (.or β γ))
        ((consequence_singleton_iff _ _).mpr fun D hCD hDβ ↦ by
          rw [supports_atom_iff]
          have hdβ : Derives D ∅ (flat β) := (ihβ (hC.trans hCD) hβ).mp hDβ
          have h1 : Derives D ∅ (AtomicRule.first [flat β] (flat (.or β γ))).conclusion := by
            refine Derives.step (AtomicRule.first [flat β] (flat (.or β γ)))
              (Or.inl ((hC.trans hCD).subset (Or.inl (Or.inl (Or.inr ⟨β, γ, hα, rfl⟩))))) ?_
            intro q hq
            simp only [AtomicRule.premises_first, List.map_cons, List.map_nil,
              List.mem_singleton] at hq
            subst hq
            simpa using hdβ
          rwa [AtomicRule.conclusion_first] at h1)
        ((consequence_singleton_iff _ _).mpr fun D hCD hDγ ↦ by
          rw [supports_atom_iff]
          have hdγ : Derives D ∅ (flat γ) := (ihγ (hC.trans hCD) hγ).mp hDγ
          have h2 : Derives D ∅ (AtomicRule.first [flat γ] (flat (.or β γ))).conclusion := by
            refine Derives.step (AtomicRule.first [flat γ] (flat (.or β γ)))
              (Or.inl ((hC.trans hCD).subset (Or.inl (Or.inr ⟨β, γ, hα, rfl⟩)))) ?_
            intro q hq
            simp only [AtomicRule.premises_first, List.map_cons, List.map_nil,
              List.mem_singleton] at hq
            subst hq
            simpa using hdγ
          rwa [AtomicRule.conclusion_first] at h2)
      exact (supports_atom_iff (flat (.or β γ))).mp hstep
    · intro hor D hCD r hβr hγr
      rw [supports_atom_iff]
      let rE : AtomicRule Atom :=
        AtomicRule.mk [([], flat (.or β γ)), ([AtomicRule.zeroth (flat β)], r),
          ([AtomicRule.zeroth (flat γ)], r)] r
      have hstep : Derives D ∅ rE.conclusion := by
        refine Derives.step rE
          (Or.inl ((hC.trans hCD).subset (Or.inr ⟨β, γ, r, hα, rfl⟩))) ?_
        intro q hq
        simp only [rE, AtomicRule.premises_mk, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · simpa using Derives.mono_system hCD.subset hor
        · let D1 : AtomicSystem Atom := insert (AtomicRule.zeroth (flat β)) D
          have hD1 : BaseExtends 𝔖 D D1 :=
            ⟨hCD.right_mem, hins (flat β) hCD.right_mem, Set.subset_insert _ _⟩
          have hβD1 : Supports 𝔖 D1 (ofPropExtrinsic β) :=
            (ihβ ((hC.trans hCD).trans hD1) hβ).mpr (Derives.of_zeroth (Set.mem_insert _ _))
          have hrD1 : Derives D1 ∅ r :=
            (supports_atom_iff r).mp ((consequence_singleton_iff _ _).mp hβr D1 hD1 hβD1)
          rw [Derives.derives_iff_union]
          refine Derives.mono_system ?_ hrD1
          intro s hs
          rcases hs with rfl | hsD
          · exact Or.inr (by simp)
          · exact Or.inl hsD
        · let D2 : AtomicSystem Atom := insert (AtomicRule.zeroth (flat γ)) D
          have hD2 : BaseExtends 𝔖 D D2 :=
            ⟨hCD.right_mem, hins (flat γ) hCD.right_mem, Set.subset_insert _ _⟩
          have hγD2 : Supports 𝔖 D2 (ofPropExtrinsic γ) :=
            (ihγ ((hC.trans hCD).trans hD2) hγ).mpr (Derives.of_zeroth (Set.mem_insert _ _))
          have hrD2 : Derives D2 ∅ r :=
            (supports_atom_iff r).mp ((consequence_singleton_iff _ _).mp hγr D2 hD2 hγD2)
          rw [Derives.derives_iff_union]
          refine Derives.mono_system ?_ hrD2
          intro s hs
          rcases hs with rfl | hsD
          · exact Or.inr (by simp)
          · exact Or.inl hsD
      rwa [AtomicRule.conclusion_mk] at hstep

/-- Translating any atomic derivation in `sandqvistBase U Γ flat` back to an intuitionistic natural
deduction derivation in `Cslib.Logic.PL.NaturalDeduction.Derivation (IPL Atom)`. -/
theorem derivable_ipl_of_derives_sandqvistBase {Atom : Type u} [DecidableEq Atom]
    {U : Finset (Proposition Atom)} (hU : SubformulaClosed U) {Γ : Ctx Atom}
    {flat : Proposition Atom → Atom} {sharp : Atom → Proposition Atom}
    (hsharp : ∀ α ∈ U, sharp (flat α) = α)
    (hΓU : ∀ γ ∈ Γ, γ ∈ U)
    {Δ : Set (AtomicRule Atom)}
    (hΔ : ∀ r ∈ Δ, ∃ a : Atom, r = AtomicRule.zeroth a)
    {c : Atom} (h : Derives (sandqvistBase U Γ flat) Δ c) :
    ∃ Δf : Finset Atom, (∀ a ∈ Δf, AtomicRule.zeroth a ∈ Δ) ∧
      DerivableIn (ND (IPL Atom)) ((Γ ∪ Δf.image sharp) ⊢ sharp c) := by
  induction h with
  | @step Δ' r hr _ ih =>
    rcases hr with hrBase | hrΔ
    · rcases hrBase with (((((((((⟨γ, hγΓ, rfl⟩ | ⟨a, hbotU, rfl⟩) | ⟨β, γ, handU, rfl⟩) |
        ⟨β, γ, handU, rfl⟩) | ⟨β, γ, handU, rfl⟩) | ⟨β, γ, himpU, rfl⟩) | ⟨β, γ, himpU, rfl⟩) |
        ⟨β, γ, horU, rfl⟩) | ⟨β, γ, horU, rfl⟩) | ⟨β, γ, a, horU, rfl⟩)
      · rw [AtomicRule.conclusion_zeroth, hsharp γ (hΓU γ hγΓ)]
        exact ⟨∅, by simp, ⟨Derivation.ass (Finset.mem_union_left _ hγΓ)⟩⟩
      · rw [AtomicRule.conclusion_first]
        rcases ih ([], flat .falsum) (by simp) (by simpa using hΔ) with ⟨Δf, hΔf, ⟨d⟩⟩
        rw [hsharp .falsum hbotU] at d
        exact ⟨Δf, fun x hx ↦ by simpa using hΔf x hx, ⟨Derivation.efq (sharp a) d⟩⟩
      · rcases hU handU with ⟨hβU, hγU⟩
        rw [AtomicRule.conclusion_first, hsharp (.and β γ) handU]
        rcases ih ([], flat β) (by simp) (by simpa using hΔ) with ⟨Δ1, hΔ1, ⟨d1⟩⟩
        rcases ih ([], flat γ) (by simp) (by simpa using hΔ) with ⟨Δ2, hΔ2, ⟨d2⟩⟩
        rw [hsharp β hβU] at d1
        rw [hsharp γ hγU] at d2
        refine ⟨Δ1 ∪ Δ2, fun x hx ↦ ?_, ⟨Derivation.andI
          (d1.weakenCtx (Finset.union_subset_union_right
            (Finset.image_subset_image Finset.subset_union_left)))
          (d2.weakenCtx (Finset.union_subset_union_right
            (Finset.image_subset_image Finset.subset_union_right)))⟩⟩
        rcases Finset.mem_union.mp hx with h1 | h2
        · simpa using hΔ1 x h1
        · simpa using hΔ2 x h2
      · rcases hU handU with ⟨hβU, _⟩
        rw [AtomicRule.conclusion_first, hsharp β hβU]
        rcases ih ([], flat (.and β γ)) (by simp) (by simpa using hΔ) with ⟨Δf, hΔf, ⟨d⟩⟩
        rw [hsharp (.and β γ) handU] at d
        exact ⟨Δf, fun x hx ↦ by simpa using hΔf x hx, ⟨Derivation.andE₁ d⟩⟩
      · rcases hU handU with ⟨_, hγU⟩
        rw [AtomicRule.conclusion_first, hsharp γ hγU]
        rcases ih ([], flat (.and β γ)) (by simp) (by simpa using hΔ) with ⟨Δf, hΔf, ⟨d⟩⟩
        rw [hsharp (.and β γ) handU] at d
        exact ⟨Δf, fun x hx ↦ by simpa using hΔf x hx, ⟨Derivation.andE₂ d⟩⟩
      · rcases hU himpU with ⟨hβU, hγU⟩
        rw [AtomicRule.conclusion_mk, hsharp (.imp β γ) himpU]
        have hΔext : ∀ s ∈ Δ' ∪ {s | s ∈ [AtomicRule.zeroth (flat β)]},
            ∃ x : Atom, s = AtomicRule.zeroth x := by
          intro s hs
          rcases hs with hs' | hsβ
          · exact hΔ s hs'
          · simp only [Set.mem_ofPred_eq, List.mem_singleton] at hsβ
            exact ⟨flat β, hsβ⟩
        rcases ih ([AtomicRule.zeroth (flat β)], flat γ) (by simp) hΔext with ⟨Δ1, hΔ1, ⟨d1⟩⟩
        rw [hsharp γ hγU] at d1
        let Δf : Finset Atom := Δ1.erase (flat β)
        refine ⟨Δf, fun x hx ↦ ?_, ⟨Derivation.impI _ (d1.weakenCtx ?_)⟩⟩
        · have hxne : x ≠ flat β := (Finset.mem_erase.mp hx).1
          have hx1 := hΔ1 x (Finset.mem_of_mem_erase hx)
          simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_singleton] at hx1
          rcases hx1 with hxΔ | hxβ
          · exact hxΔ
          · exact absurd (AtomicRule.zeroth_injective hxβ) hxne
        · intro χ hχ
          rcases Finset.mem_union.mp hχ with hχΓ | hχimg
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hχΓ)
          · rcases Finset.mem_image.mp hχimg with ⟨x, hx1, rfl⟩
            by_cases hxeq : x = flat β
            · subst hxeq
              rw [hsharp β hβU]
              exact Finset.mem_insert_self ..
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxeq, hx1⟩, rfl⟩))
      · rcases hU himpU with ⟨hβU, hγU⟩
        rw [AtomicRule.conclusion_first, hsharp γ hγU]
        rcases ih ([], flat (.imp β γ)) (by simp) (by simpa using hΔ) with ⟨Δ1, hΔ1, ⟨d1⟩⟩
        rcases ih ([], flat β) (by simp) (by simpa using hΔ) with ⟨Δ2, hΔ2, ⟨d2⟩⟩
        rw [hsharp (.imp β γ) himpU] at d1
        rw [hsharp β hβU] at d2
        refine ⟨Δ1 ∪ Δ2, fun x hx ↦ ?_, ⟨Derivation.impE
          (d1.weakenCtx (Finset.union_subset_union_right
            (Finset.image_subset_image Finset.subset_union_left)))
          (d2.weakenCtx (Finset.union_subset_union_right
            (Finset.image_subset_image Finset.subset_union_right)))⟩⟩
        rcases Finset.mem_union.mp hx with h1 | h2
        · simpa using hΔ1 x h1
        · simpa using hΔ2 x h2
      · rcases hU horU with ⟨hβU, _⟩
        rw [AtomicRule.conclusion_first, hsharp (.or β γ) horU]
        rcases ih ([], flat β) (by simp) (by simpa using hΔ) with ⟨Δf, hΔf, ⟨d⟩⟩
        rw [hsharp β hβU] at d
        exact ⟨Δf, fun x hx ↦ by simpa using hΔf x hx, ⟨Derivation.orI₁ d⟩⟩
      · rcases hU horU with ⟨_, hγU⟩
        rw [AtomicRule.conclusion_first, hsharp (.or β γ) horU]
        rcases ih ([], flat γ) (by simp) (by simpa using hΔ) with ⟨Δf, hΔf, ⟨d⟩⟩
        rw [hsharp γ hγU] at d
        exact ⟨Δf, fun x hx ↦ by simpa using hΔf x hx, ⟨Derivation.orI₂ d⟩⟩
      · rcases hU horU with ⟨hβU, hγU⟩
        rw [AtomicRule.conclusion_mk]
        rcases ih ([], flat (.or β γ)) (by simp) (by simpa using hΔ) with ⟨Δ0, hΔ0, ⟨d0⟩⟩
        rw [hsharp (.or β γ) horU] at d0
        have hΔext1 : ∀ s ∈ Δ' ∪ {s | s ∈ [AtomicRule.zeroth (flat β)]},
            ∃ x : Atom, s = AtomicRule.zeroth x := by
          intro s hs
          rcases hs with hs' | hsβ
          · exact hΔ s hs'
          · simp only [Set.mem_ofPred_eq, List.mem_singleton] at hsβ
            exact ⟨flat β, hsβ⟩
        have hΔext2 : ∀ s ∈ Δ' ∪ {s | s ∈ [AtomicRule.zeroth (flat γ)]},
            ∃ x : Atom, s = AtomicRule.zeroth x := by
          intro s hs
          rcases hs with hs' | hsγ
          · exact hΔ s hs'
          · simp only [Set.mem_ofPred_eq, List.mem_singleton] at hsγ
            exact ⟨flat γ, hsγ⟩
        rcases ih ([AtomicRule.zeroth (flat β)], a) (by simp) hΔext1 with ⟨Δ1, hΔ1, ⟨d1⟩⟩
        rcases ih ([AtomicRule.zeroth (flat γ)], a) (by simp) hΔext2 with ⟨Δ2, hΔ2, ⟨d2⟩⟩
        let Δf : Finset Atom := Δ0 ∪ (Δ1.erase (flat β) ∪ Δ2.erase (flat γ))
        refine ⟨Δf, fun x hx ↦ ?_, ⟨Derivation.orE
          (d0.weakenCtx (Finset.union_subset_union_right
            (Finset.image_subset_image Finset.subset_union_left)))
          (d1.weakenCtx ?_) (d2.weakenCtx ?_)⟩⟩
        · rcases Finset.mem_union.mp hx with h0 | h12
          · simpa using hΔ0 x h0
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · have hxne : x ≠ flat β := (Finset.mem_erase.mp h1).1
              have hx1 := hΔ1 x (Finset.mem_of_mem_erase h1)
              simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_singleton] at hx1
              exact hx1.resolve_right fun hEq ↦ hxne (AtomicRule.zeroth_injective hEq)
            · have hxne : x ≠ flat γ := (Finset.mem_erase.mp h2).1
              have hx2 := hΔ2 x (Finset.mem_of_mem_erase h2)
              simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_singleton] at hx2
              exact hx2.resolve_right fun hEq ↦ hxne (AtomicRule.zeroth_injective hEq)
        · intro χ hχ
          rcases Finset.mem_union.mp hχ with hχΓ | hχimg
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hχΓ)
          · rcases Finset.mem_image.mp hχimg with ⟨x, hx1, rfl⟩
            by_cases hxeq : x = flat β
            · subst hxeq
              rw [hsharp β hβU]
              exact Finset.mem_insert_self ..
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨x, Finset.mem_union_right _
                  (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxeq, hx1⟩)), rfl⟩))
        · intro χ hχ
          rcases Finset.mem_union.mp hχ with hχΓ | hχimg
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hχΓ)
          · rcases Finset.mem_image.mp hχimg with ⟨x, hx2, rfl⟩
            by_cases hxeq : x = flat γ
            · subst hxeq
              rw [hsharp γ hγU]
              exact Finset.mem_insert_self ..
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨x, Finset.mem_union_right _
                  (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxeq, hx2⟩)), rfl⟩))
    · rcases hΔ r hrΔ with ⟨a, rfl⟩
      rw [AtomicRule.conclusion_zeroth]
      refine ⟨{a}, fun x hx ↦ by simpa [Finset.mem_singleton.mp hx] using hrΔ, ?_⟩
      exact ⟨Derivation.ass (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, by simp, rfl⟩))⟩

/-- Uniform completeness of intuitionistic propositional logic (`IPL`) for any basis `𝔖`
containing `basis2 Atom` and closed under adding zeroth-level rules (covering both
$\mathfrak{B}_2$ and $\mathfrak{B}_\omega$). -/
theorem completeness_ipl_of_basis2_subset {Atom : Type u} [DecidableEq Atom] [Infinite Atom]
    {𝔖 : Basis Atom} (hsub : basis2 Atom ⊆ 𝔖)
    (hins : ∀ {X : AtomicSystem Atom} (p : Atom), X ∈ 𝔖 → insert (AtomicRule.zeroth p) X ∈ 𝔖)
    {Γ : Ctx Atom} {φ : Proposition Atom}
    (hval : ValidConsequence 𝔖 (ofPropExtrinsic '' (Γ : Set (Proposition Atom)))
      (ofPropExtrinsic φ)) :
    DerivableIn (ND (IPL Atom)) (Γ ⊢ φ) := by
  classical
  let U : Finset (Proposition Atom) := (insert φ Γ).biUnion subformulas
  have hU : SubformulaClosed U := subformulaClosed_biUnion_subformulas (insert φ Γ)
  have hφU : φ ∈ U := Finset.mem_biUnion.mpr ⟨φ, Finset.mem_insert_self .., self_mem_subformulas φ⟩
  have hΓU : ∀ γ ∈ Γ, γ ∈ U := fun γ hγ ↦
    Finset.mem_biUnion.mpr ⟨γ, Finset.mem_insert_of_mem hγ, self_mem_subformulas γ⟩
  rcases exists_flat_map U with ⟨flat, hflatAtom, hflatInj⟩
  let sharp : Atom → Proposition Atom := fun a ↦
    if h : ∃ α ∈ U, flat α = a then Classical.choose h else .atom a
  have hsharp : ∀ α ∈ U, sharp (flat α) = α := by
    intro α hα
    have hex : ∃ β ∈ U, flat β = flat α := ⟨α, hα, rfl⟩
    simp only [sharp, hex, ↓reduceDIte]
    exact hflatInj (Classical.choose_spec hex).1 hα (Classical.choose_spec hex).2
  let Bstar : AtomicSystem Atom := sandqvistBase U Γ flat
  have hBstar : Bstar ∈ 𝔖 := hsub (sandqvistBase_mem_basis2 U Γ flat)
  have hsuppΓ : ∀ ψ ∈ ofPropExtrinsic '' (Γ : Set (Proposition Atom)), Supports 𝔖 Bstar ψ := by
    rintro _ ⟨γ, hγΓ, rfl⟩
    rw [supports_sandqvistBase_iff hins hU hflatAtom (BaseExtends.refl hBstar) (hΓU γ hγΓ)]
    exact Derives.of_zeroth (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (Or.inl ⟨γ, hγΓ, rfl⟩)))))))))
  have hsuppφ : Supports 𝔖 Bstar (ofPropExtrinsic φ) :=
    (consequence_iff _ _).mp ((validConsequence_iff _ _).mp hval Bstar hBstar) Bstar
      (BaseExtends.refl hBstar) hsuppΓ
  have hder : Derives Bstar ∅ (flat φ) :=
    (supports_sandqvistBase_iff hins hU hflatAtom (BaseExtends.refl hBstar) hφU).mp hsuppφ
  rcases derivable_ipl_of_derives_sandqvistBase hU hsharp hΓU (by simp) hder with ⟨Δf, hΔf, hd⟩
  have hΔempty : Δf = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    exact hΔf x hx
  rw [hΔempty, Finset.image_empty, Finset.union_empty, hsharp φ hφU] at hd
  exact hd

/-- Full soundness and completeness of $\mathfrak{B}_2$ extrinsic base-extension semantics for
intuitionistic propositional logic (`IPL`) (`main.tex:440`, Sandqvist 2015). -/
theorem extrinsic_basis2_iff_ipl {Atom : Type u} [DecidableEq Atom] [Infinite Atom]
    {Γ : Ctx Atom} {φ : Proposition Atom} :
    ValidConsequence (basis2 Atom) (ofPropExtrinsic '' (Γ : Set (Proposition Atom)))
      (ofPropExtrinsic φ) ↔ DerivableIn (ND (IPL Atom)) (Γ ⊢ φ) :=
  ⟨completeness_ipl_of_basis2_subset Set.Subset.rfl
      (fun p hX ↦ insert_zeroth_mem_basis2 hX p),
    soundness_ipl_extrinsic (basis2 Atom)⟩

/-- Empty-context soundness and completeness of $\mathfrak{B}_2$ extrinsic base-extension semantics
for intuitionistic propositional logic (`IPL`) (`main.tex:440`, Sandqvist 2015). -/
theorem extrinsic_basis2_valid_iff_ipl {Atom : Type u} [DecidableEq Atom] [Infinite Atom]
    (φ : Proposition Atom) :
    Valid (basis2 Atom) (ofPropExtrinsic φ) ↔ DerivableIn (ND₁ (IPL Atom)) φ := by
  rw [derivableIn_nd₁_iff_derivableIn_nd_empty, ← extrinsic_basis2_iff_ipl,
    valid_iff_validConsequence_empty]
  simp only [Finset.coe_empty, Set.image_empty]

/-- Full soundness and completeness of $\mathfrak{B}_\omega$ extrinsic base-extension semantics for
intuitionistic propositional logic (`IPL`) (`main.tex:252,440`). -/
theorem extrinsic_basisOmega_iff_ipl {Atom : Type u} [DecidableEq Atom] [Infinite Atom]
    {Γ : Ctx Atom} {φ : Proposition Atom} :
    ValidConsequence (basisOmega Atom) (ofPropExtrinsic '' (Γ : Set (Proposition Atom)))
      (ofPropExtrinsic φ) ↔ DerivableIn (ND (IPL Atom)) (Γ ⊢ φ) :=
  ⟨completeness_ipl_of_basis2_subset basis2_subset_basisOmega (fun _ _ ↦ mem_basisOmega _),
    soundness_ipl_extrinsic (basisOmega Atom)⟩

/-- Empty-context soundness and completeness of $\mathfrak{B}_\omega$ extrinsic base-extension
semantics for intuitionistic propositional logic (`IPL`). -/
theorem extrinsic_basisOmega_valid_iff_ipl {Atom : Type u} [DecidableEq Atom] [Infinite Atom]
    (φ : Proposition Atom) :
    Valid (basisOmega Atom) (ofPropExtrinsic φ) ↔ DerivableIn (ND₁ (IPL Atom)) φ := by
  rw [derivableIn_nd₁_iff_derivableIn_nd_empty, ← extrinsic_basisOmega_iff_ipl,
    valid_iff_validConsequence_empty]
  simp only [Finset.coe_empty, Set.image_empty]

end Papers.arxiv_2503_05355
