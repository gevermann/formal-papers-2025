module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Fan, "Axiomatizing Rumsfeld Ignorance",
   arXiv:2507.17776 (v1), https://arxiv.org/abs/2507.17776v1, DOI:
   https://doi.org/10.1007/s10992-023-09725-4. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_17776/README.md.
-/

public import Papers.arxiv_2507_17776.MinimalLogic

/-!
# Serial and Reflexive Extensions of the Logic of Rumsfeld Ignorance

Section 4 of Jie Fan, *Axiomatizing Rumsfeld Ignorance* (`arXiv:2507.17776v1`), formalized in
`namespace Papers.arxiv_2507_17776` under standard Lean axioms:
- **Serial proper bi-frames (Subsection 4.1)**: Humberstone's endpoint reflexivization
  $R^{\mathbf{D}}$ (`IRIFormula.canonicalSerialRel`) upgrades the canonical bi-model of the minimal
  system $\mathbb{IRIK}$ to a serial proper bi-model while preserving pointed satisfaction of all
  $\mathbf{IRI}$ formulas, yielding soundness and strong completeness of $\mathbb{IRIK}$ over the
  class of serial proper bi-frames despite the undefinability of seriality in $\mathbf{IRI}$
  (`IRIFormula.not_exists_set_defines_serial_properBiFrames`).
- **Reflexive proper bi-frames and $\mathbb{IRIT}$ (Subsection 4.2)**: adjoining the reflexive
  first-order ignorance schema $(\text{I-T}) : (\varphi \land \mathit{I}(\varphi \lor \psi)) \to
  \mathit{I}\varphi$ (`IRIFormula.axiomITSet`) to $\mathbb{IRIK}$ yields $\mathbb{IRIT}$; axiom
  $(\text{I-T})$ is valid on all reflexive bi-frames (`IRIFormula.validOverReflBiFrames_axiomIT`),
  and taking the reflexive closure $R^{\mathbf{T}}$ (`IRIFormula.canonicalReflRel`) of Kuhn's
  canonical relation yields the Truth Lemma (`IRIFormula.satisfies_canonical_irit_iff`) and strong
  completeness of $\mathbb{IRIT}$ over the class of reflexive proper bi-frames.

## Main declarations

- `IRIFormula.canonicalSerialRel`, `IRIFormula.isSerial_canonicalSerialRel`,
  `IRIFormula.isSerial_canonicalRumsRel`, `IRIFormula.canonicalSerialRel_subset_canonicalRumsRel`,
  `IRIFormula.satisfies_canonical_serial_irik_iff`: serial proper canonical bi-model
  $\mathcal{M}^{\mathbf{D}}$ for $\mathbb{IRIK}$ and its Truth Lemma.
- `IRIFormula.IRIKProves.entailsOverSerialProperBiFrames`,
  `IRIFormula.IRIKDerivable.validOverSerialProperBiFrames`,
  `IRIFormula.irikProves_iff_entailsOverSerialProperBiFrames`,
  `IRIFormula.irikProves_iff_entailsOverSerialProperBiFrames_ulift`,
  `IRIFormula.irikDerivable_iff_validOverSerialProperBiFrames`,
  `IRIFormula.irikDerivable_iff_validOverSerialProperBiFrames_ulift`: soundness and strong
  completeness of $\mathbb{IRIK}$ over serial proper bi-frames.
- `empty_reflexivizeEndpoints`, `not_isSerial_empty`, `isSerial_id`,
  `IRIFormula.validOnBiFrame_empty_id_iff`,
  `IRIFormula.not_exists_set_defines_serial_properBiFrames`,
  `IRIFormula.not_exists_formula_defines_serial_properBiFrames`,
  `IRIFormula.not_exists_set_defines_serial_biFrames`,
  `IRIFormula.not_exists_formula_defines_serial_biFrames`: undefinability of seriality in
  $\mathbf{IRI}$ over proper bi-frames and over all bi-frames.
- `IRIFormula.axiomITSet`, `IRIFormula.IRITDerivable`, `IRIFormula.IRITProves`,
  `IRIFormula.IsIRITConsistent`, `IRIFormula.IsIRITMaximalConsistent`,
  `IRIFormula.validOnBiFrame_axiomIT_of_isRefl`, `IRIFormula.validOverReflBiFrames_axiomIT`,
  `IRIFormula.IRITDerivable.validOverReflProperBiFrames`,
  `IRIFormula.IRITProves.entailsOverReflProperBiFrames`, `IRIFormula.isIRITConsistent_empty`,
  `IRIFormula.not_iritDerivable_var`, `IRIFormula.exists_iritDerivable_not_irikDerivable`:
  the Hilbert system $\mathbb{IRIT}$, validity of $(\text{I-T})$ over reflexive bi-frames,
  soundness over reflexive proper bi-frames, consistency, and strict-extension witnesses.
- `IRIFormula.canonicalReflRel`, `IRIFormula.instIsReflCanonicalReflRel`,
  `IRIFormula.canonicalReflRel_subset_canonicalRumsRel`, `IRIFormula.satisfies_canonical_irit_iff`,
  `IRIFormula.iritProves_iff_entailsOverReflProperBiFrames`,
  `IRIFormula.iritProves_iff_entailsOverReflProperBiFrames_ulift`,
  `IRIFormula.iritDerivable_iff_validOverReflProperBiFrames`,
  `IRIFormula.iritDerivable_iff_validOverReflProperBiFrames_ulift`: reflexive proper canonical
  bi-model $\mathcal{M}^{\mathbf{T}}$, Truth Lemma, and strong completeness of $\mathbb{IRIT}$ over
  reflexive proper bi-frames.

## Source correspondence

- `Axiomatizing_Rumsfeld_Ignorance.tex` (`\label{sec.extensions}`,
  Subsection 4.1, lines 783–793): `IRIFormula.canonicalSerialRel`,
  `IRIFormula.isSerial_canonicalSerialRel`, `IRIFormula.isSerial_canonicalRumsRel`,
  `IRIFormula.canonicalSerialRel_subset_canonicalRumsRel`,
  `IRIFormula.satisfies_canonical_serial_irik_iff`,
  `IRIFormula.IRIKProves.entailsOverSerialProperBiFrames`,
  `IRIFormula.IRIKDerivable.validOverSerialProperBiFrames`,
  `IRIFormula.EntailsOverSerialProperBiFrames.of_ulift`,
  `IRIFormula.irikProves_iff_entailsOverSerialProperBiFrames`,
  `IRIFormula.irikProves_iff_entailsOverSerialProperBiFrames_ulift`,
  `IRIFormula.irikDerivable_iff_validOverSerialProperBiFrames`,
  `IRIFormula.irikDerivable_iff_validOverSerialProperBiFrames_ulift`.
- `Axiomatizing_Rumsfeld_Ignorance.tex` (`\label{sec.extensions}`,
  Subsection 4.1 footnote, line 788): `empty_reflexivizeEndpoints`,
  `not_isSerial_empty`, `isSerial_id`, `IRIFormula.validOnBiFrame_empty_id_iff`,
  `IRIFormula.not_exists_set_defines_serial_properBiFrames`,
  `IRIFormula.not_exists_formula_defines_serial_properBiFrames`,
  `IRIFormula.not_exists_set_defines_serial_biFrames`,
  `IRIFormula.not_exists_formula_defines_serial_biFrames`.
- `Axiomatizing_Rumsfeld_Ignorance.tex` (`\label{sec.extensions}`,
  Subsection 4.2, lines 795–811): `IRIFormula.axiomITSet`, `IRIFormula.axiomIT_mem_axiomITSet`,
  `IRIFormula.IRITDerivable`, `IRIFormula.IRITProves`,
  `IRIFormula.iritProves_empty_iff_iritDerivable`,
  `IRIFormula.IsIRITConsistent`, `IRIFormula.IsIRITMaximalConsistent`,
  `IRIFormula.IRITDerivable.ignT`, `IRIFormula.IRIKDerivable.iritDerivable`,
  `IRIFormula.IRIKProves.iritProves`, `IRIFormula.validOnBiFrame_axiomIT_of_isRefl`,
  `IRIFormula.validOverReflBiFrames_axiomIT`,
  `IRIFormula.IRITDerivable.validOverReflProperBiFrames`,
  `IRIFormula.IRITProves.entailsOverReflProperBiFrames`, `IRIFormula.isIRITConsistent_empty`,
  `IRIFormula.not_iritDerivable_var`, `IRIFormula.exists_iritDerivable_not_irikDerivable`.
- `Axiomatizing_Rumsfeld_Ignorance.tex` (`\label{sec.extensions}`,
  Subsection 4.2, lines 813–837): `IRIFormula.canonicalReflRel`,
  `IRIFormula.instIsReflCanonicalReflRel`, `IRIFormula.canonicalReflRel_subset_canonicalRumsRel`,
  `IRIFormula.instNonemptyIRITCanonicalWorld`, `IRIFormula.exists_isIRITMaximalConsistent_superset`,
  `IRIFormula.satisfies_canonical_irit_iff`, `IRIFormula.EntailsOverReflProperBiFrames.of_ulift`,
  `IRIFormula.iritProves_iff_entailsOverReflProperBiFrames`,
  `IRIFormula.iritProves_iff_entailsOverReflProperBiFrames_ulift`,
  `IRIFormula.iritDerivable_iff_validOverReflProperBiFrames`,
  `IRIFormula.iritDerivable_iff_validOverReflProperBiFrames_ulift`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_17776

section SerialRelationalHelpers
/- Explicit universe variable `w` keeps world carriers `W : Type w` universe-polymorphic. -/
universe w

variable {W : Type w}

/-- Humberstone's endpoint reflexivization turns the empty relation on `W` into the diagonal
identity relation `SetRel.id`. -/
theorem empty_reflexivizeEndpoints :
    (∅ : SetRel W W).reflexivizeEndpoints = SetRel.id := by
  ext ⟨x, y⟩
  simp

/-- On any nonempty carrier `W`, the empty binary relation is not serial. -/
theorem not_isSerial_empty [Nonempty W] : ¬ (∅ : SetRel W W).IsSerial := by
  let ⟨w⟩ := ‹Nonempty W›
  rw [SetRel.isSerial_iff]
  exact fun h ↦ by obtain ⟨_, hw⟩ := h w; exact hw

/-- The diagonal identity relation `SetRel.id` on `W` is serial. -/
theorem isSerial_id : (SetRel.id : SetRel W W).IsSerial :=
  empty_reflexivizeEndpoints (W := W) ▸ SetRel.isSerial_reflexivizeEndpoints

end SerialRelationalHelpers

namespace IRIFormula

section SerialLogic
/- Explicit universe order `u w` keeps `K : Type u` first and `W : Type w` second. -/
universe u w
variable {K : Type u}

/-- Endpoint-reflexivized canonical first-order ignorance relation $R^{\mathbf{D}}$ on the
$\mathbb{IRIK}$ canonical world carrier `CanonicalWorld ∅`, adjoining self-loops at $R^c$-dead
ends. -/
@[expose] def canonicalSerialRel (K : Type u) :
    SetRel (CanonicalWorld (∅ : Set (IRIFormula K))) (CanonicalWorld (∅ : Set (IRIFormula K))) :=
  (canonicalRel ∅).reflexivizeEndpoints

lemma canonicalSerialRel_def (K : Type u) :
    canonicalSerialRel K = (canonicalRel (∅ : Set (IRIFormula K))).reflexivizeEndpoints := rfl

@[simp, grind =] theorem mem_canonicalSerialRel_iff
    {s t : CanonicalWorld (∅ : Set (IRIFormula K))} :
    (s, t) ∈ canonicalSerialRel K ↔
      (s, t) ∈ canonicalRel ∅ ∨ s = t ∧ (canonicalRel ∅).succ s = ∅ :=
  SetRel.mem_reflexivizeEndpoints_iff

/-- The endpoint-reflexivized canonical relation $R^{\mathbf{D}}$ of $\mathbb{IRIK}$ is serial. -/
theorem isSerial_canonicalSerialRel : (canonicalSerialRel K).IsSerial := by
  rw [canonicalSerialRel_def]
  exact SetRel.isSerial_reflexivizeEndpoints

/-- The canonical Rumsfeld accessibility relation $R^{\bullet c}$ is serial for every extra axiom
set $\Lambda$, by reflexivity of `canonicalRumsRel Λ`. -/
theorem isSerial_canonicalRumsRel {Λ : Set (IRIFormula K)} : (canonicalRumsRel Λ).IsSerial :=
  SetRel.isSerial_of_isRefl (canonicalRumsRel Λ)

/-- Properness of the endpoint-reflexivized canonical bi-model $\mathcal{M}^{\mathbf{D}}$ of
$\mathbb{IRIK}$: $R^{\mathbf{D}} \subseteq R^{\bullet c}$. -/
theorem canonicalSerialRel_subset_canonicalRumsRel :
    canonicalSerialRel K ⊆ canonicalRumsRel (∅ : Set (IRIFormula K)) := by
  rw [canonicalSerialRel_def]
  exact SetRel.reflexivizeEndpoints_subset_of_isRefl canonicalRel_subset_canonicalRumsRel_irik

/-- Truth Lemma for the serial proper canonical bi-model $\mathcal{M}^{\mathbf{D}}$ of
$\mathbb{IRIK}$: $\mathcal{M}^{\mathbf{D}}, s \models \varphi \iff \varphi \in s$. -/
theorem satisfies_canonical_serial_irik_iff (s : CanonicalWorld (∅ : Set (IRIFormula K)))
    (φ : IRIFormula K) :
    φ.Satisfies (canonicalSerialRel K) (canonicalRumsRel ∅) (canonicalVal ∅) s ↔ φ ∈ s.1 := by
  rw [canonicalSerialRel_def, satisfies_reflexivizeEndpoints_iff, satisfies_canonical_irik_iff]

/-- Strong soundness of $\mathbb{IRIK}$ provability over the class of all serial proper bi-frames.
-/
theorem IRIKProves.entailsOverSerialProperBiFrames {Γ : Set (IRIFormula K)} {φ : IRIFormula K}
    (h : IRIKProves Γ φ) : EntailsOverSerialProperBiFrames.{u, w} Γ φ :=
  (IRIKProves.entailsOverProperBiFrames.{u, w} h).entailsOverSerialProperBiFrames

/-- Soundness of $\mathbb{IRIK}$ derivability over the class of all serial proper bi-frames. -/
theorem IRIKDerivable.validOverSerialProperBiFrames {φ : IRIFormula K} (h : IRIKDerivable φ) :
    ValidOverSerialProperBiFrames.{u, w} φ :=
  (IRIKDerivable.validOverProperBiFrames.{u, w} h).validOverSerialProperBiFrames

/-- Downward universe transport for semantic entailment over serial proper bi-frames from
`max u w` to `u` via `Equiv.ulift`. -/
theorem EntailsOverSerialProperBiFrames.of_ulift {Γ : Set (IRIFormula K)} {φ : IRIFormula K}
    (h : EntailsOverSerialProperBiFrames.{u, max u w} Γ φ) :
    EntailsOverSerialProperBiFrames.{u, u} Γ φ := by
  rw [entailsOverSerialProperBiFrames_iff] at h ⊢
  intro W _ R Rb hsub hR hRb V s hΓ
  let e : ULift.{w, u} W ≃ W := Equiv.ulift
  have hΓ' : SatisfiesSet (relComap e R) (relComap e Rb) (comapVal e V) (ULift.up s) Γ :=
    (satisfiesSet_equiv_iff e R Rb V (ULift.up s) Γ).mpr hΓ
  exact (satisfies_equiv_iff e R Rb V (ULift.up s) φ).mp
    (h (ULift.{w, u} W) (relComap e R) (relComap e Rb) (relComap_mono e hsub)
      (isSerial_relComap_equiv e hR) (isSerial_relComap_equiv e hRb)
      (comapVal e V) (ULift.up s) hΓ')

/-- Soundness and Strong Completeness of $\mathbb{IRIK}$ over the class of all serial proper
bi-frames: $\Gamma \vdash_{\mathbb{IRIK}} \varphi \iff \Gamma \models_{\mathrm{ser}} \varphi$. -/
theorem irikProves_iff_entailsOverSerialProperBiFrames {Γ : Set (IRIFormula K)}
    {φ : IRIFormula K} :
    IRIKProves Γ φ ↔ EntailsOverSerialProperBiFrames.{u, u} Γ φ := by
  refine ⟨IRIKProves.entailsOverSerialProperBiFrames, fun hent ↦ ?_⟩
  rw [irikProves_iff]
  by_contra hnot
  rcases exists_isMaximalConsistent_superset (isConsistent_insert_neg_of_not_proves hnot) with
    ⟨M, hsub, hM⟩
  let s : CanonicalWorld (∅ : Set (IRIFormula K)) := ⟨M, hM⟩
  have hΓ : SatisfiesSet (canonicalSerialRel K) (canonicalRumsRel ∅) (canonicalVal ∅) s Γ :=
    satisfiesSet_iff.mpr fun ψ hψ ↦
      (satisfies_canonical_serial_irik_iff s ψ).mpr (hsub (Set.mem_insert_of_mem _ hψ))
  have hφ := entailsOverSerialProperBiFrames_iff.mp hent (CanonicalWorld ∅)
    (canonicalSerialRel K) (canonicalRumsRel ∅) canonicalSerialRel_subset_canonicalRumsRel
    isSerial_canonicalSerialRel isSerial_canonicalRumsRel (canonicalVal ∅) s hΓ
  exact hM.not_mem_of_neg_mem (hsub (Set.mem_insert _ _))
    ((satisfies_canonical_serial_irik_iff s φ).mp hφ)

/-- Universe-polymorphic Soundness and Strong Completeness of $\mathbb{IRIK}$ over serial proper
bi-frames in `Type (max u w)`. -/
theorem irikProves_iff_entailsOverSerialProperBiFrames_ulift {Γ : Set (IRIFormula K)}
    {φ : IRIFormula K} :
    IRIKProves Γ φ ↔ EntailsOverSerialProperBiFrames.{u, max u w} Γ φ :=
  ⟨IRIKProves.entailsOverSerialProperBiFrames,
    fun h ↦ irikProves_iff_entailsOverSerialProperBiFrames.mpr h.of_ulift⟩

/-- Soundness and Completeness of $\mathbb{IRIK}$ derivability over serial proper bi-frames. -/
theorem irikDerivable_iff_validOverSerialProperBiFrames {φ : IRIFormula K} :
    IRIKDerivable φ ↔ ValidOverSerialProperBiFrames.{u, u} φ := by
  rw [← irikProves_empty_iff_irikDerivable, irikProves_iff_entailsOverSerialProperBiFrames,
    entailsOverSerialProperBiFrames_empty_iff]

/-- Universe-polymorphic Soundness and Completeness of $\mathbb{IRIK}$ derivability over serial
proper bi-frames in `Type (max u w)`. -/
theorem irikDerivable_iff_validOverSerialProperBiFrames_ulift {φ : IRIFormula K} :
    IRIKDerivable φ ↔ ValidOverSerialProperBiFrames.{u, max u w} φ := by
  rw [← irikProves_empty_iff_irikDerivable, irikProves_iff_entailsOverSerialProperBiFrames_ulift,
    entailsOverSerialProperBiFrames_empty_iff]

/-- On any carrier `W`, the non-serial proper bi-frame `(∅, SetRel.id)` and the serial proper
bi-frame `(SetRel.id, SetRel.id)` validate the exact same $\mathbf{IRI}$ formulas. -/
theorem validOnBiFrame_empty_id_iff {W : Type w} (φ : IRIFormula K) :
    φ.ValidOnBiFrame (∅ : SetRel W W) SetRel.id ↔
      φ.ValidOnBiFrame (SetRel.id : SetRel W W) SetRel.id := by
  rw [← validOnBiFrame_reflexivizeEndpoints_iff (R := (∅ : SetRel W W)),
    empty_reflexivizeEndpoints]

/-- Seriality of proper bi-frames is not definable by any set $\Phi$ of $\mathbf{IRI}$ formulas
in any world universe `w`. -/
theorem not_exists_set_defines_serial_properBiFrames :
    ¬ ∃ Φ : Set (IRIFormula K), ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W),
      R ⊆ Rb → ((∀ φ ∈ Φ, φ.ValidOnBiFrame R Rb) ↔ R.IsSerial ∧ Rb.IsSerial) := by
  rintro ⟨Φ, hΦ⟩
  let W := ULift.{w} PUnit
  have hvalid_id : ∀ φ ∈ Φ, φ.ValidOnBiFrame (SetRel.id : SetRel W W) SetRel.id :=
    (hΦ W SetRel.id SetRel.id Set.Subset.rfl).mpr ⟨isSerial_id, isSerial_id⟩
  have hvalid_empty : ∀ φ ∈ Φ, φ.ValidOnBiFrame (∅ : SetRel W W) SetRel.id :=
    fun φ hφ ↦ (validOnBiFrame_empty_id_iff φ).mpr (hvalid_id φ hφ)
  exact not_isSerial_empty
    ((hΦ W ∅ SetRel.id (Set.empty_subset _)).mp hvalid_empty).1

/-- Seriality of proper bi-frames is not definable by any single $\mathbf{IRI}$ formula in any
world universe `w`. -/
theorem not_exists_formula_defines_serial_properBiFrames :
    ¬ ∃ φ : IRIFormula K, ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W),
      R ⊆ Rb → (φ.ValidOnBiFrame R Rb ↔ R.IsSerial ∧ Rb.IsSerial) := by
  rintro ⟨φ, hφ⟩
  refine not_exists_set_defines_serial_properBiFrames.{u, w} ⟨{φ}, fun W _ R Rb hsub ↦ ?_⟩
  rw [Set.forall_mem_singleton]
  exact hφ W R Rb hsub

/-- Seriality of bi-frames is not definable by any set $\Phi$ of $\mathbf{IRI}$ formulas in any
world universe `w`. -/
theorem not_exists_set_defines_serial_biFrames :
    ¬ ∃ Φ : Set (IRIFormula K), ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W),
      (∀ φ ∈ Φ, φ.ValidOnBiFrame R Rb) ↔ R.IsSerial ∧ Rb.IsSerial :=
  fun ⟨Φ, hΦ⟩ ↦ not_exists_set_defines_serial_properBiFrames.{u, w}
    ⟨Φ, fun W _ R Rb _ ↦ hΦ W R Rb⟩

/-- Seriality of bi-frames is not definable by any single $\mathbf{IRI}$ formula in any world
universe `w`. -/
theorem not_exists_formula_defines_serial_biFrames :
    ¬ ∃ φ : IRIFormula K, ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W),
      φ.ValidOnBiFrame R Rb ↔ R.IsSerial ∧ Rb.IsSerial :=
  fun ⟨φ, hφ⟩ ↦ not_exists_formula_defines_serial_properBiFrames.{u, w}
    ⟨φ, fun W _ R Rb _ ↦ hφ W R Rb⟩

end SerialLogic

section ReflexiveLogic
/- Explicit universe order `u w` keeps `K : Type u` first and `W : Type w` second. -/
universe u w
variable {K : Type u}

/-- Axiom schema set $\Lambda_{\mathbf{T}} = \{(\varphi \land \mathit{I}(\varphi \lor \psi)) \to
\mathit{I}\varphi \mid \varphi, \psi \in \mathbf{IRI}\}$ defining the reflexive logic
$\mathbb{IRIT}$ over $\mathbb{IRIK}$. -/
@[expose] def axiomITSet (K : Type u) : Set (IRIFormula K) :=
  {θ | ∃ φ ψ : IRIFormula K, θ = (φ.and (φ.or ψ).ign).imp φ.ign}

lemma axiomITSet_def (K : Type u) :
    axiomITSet K = {θ | ∃ φ ψ : IRIFormula K, θ = (φ.and (φ.or ψ).ign).imp φ.ign} := rfl

@[simp, grind =] theorem mem_axiomITSet_iff {θ : IRIFormula K} :
    θ ∈ axiomITSet K ↔ ∃ φ ψ : IRIFormula K, θ = (φ.and (φ.or ψ).ign).imp φ.ign := Iff.rfl

/-- Every instance $(\varphi \land \mathit{I}(\varphi \lor \psi)) \to \mathit{I}\varphi$ of axiom
schema `I-T` belongs to `axiomITSet K`. -/
theorem axiomIT_mem_axiomITSet (φ ψ : IRIFormula K) :
    (φ.and (φ.or ψ).ign).imp φ.ign ∈ axiomITSet K := ⟨φ, ψ, rfl⟩

/-- Theoremhood in the reflexive logic $\mathbb{IRIT} = \mathbb{IRIK} + (\text{I-T})$
(`TheoremOf (axiomITSet K)`). -/
@[expose] def IRITDerivable (φ : IRIFormula K) : Prop := TheoremOf (axiomITSet K) φ

lemma iritDerivable_def (φ : IRIFormula K) : IRITDerivable φ = TheoremOf (axiomITSet K) φ := rfl

@[simp, grind =] theorem iritDerivable_iff {φ : IRIFormula K} :
    IRITDerivable φ ↔ TheoremOf (axiomITSet K) φ := Iff.rfl

/-- Local Hilbert provability $\Gamma \vdash_{\mathbb{IRIT}} \varphi$ in $\mathbb{IRIT}$. -/
@[expose] def IRITProves (Γ : Set (IRIFormula K)) (φ : IRIFormula K) : Prop :=
  Proves (axiomITSet K) Γ φ

lemma iritProves_def (Γ : Set (IRIFormula K)) (φ : IRIFormula K) :
    IRITProves Γ φ = Proves (axiomITSet K) Γ φ := rfl

@[simp, grind =] theorem iritProves_iff {Γ : Set (IRIFormula K)} {φ : IRIFormula K} :
    IRITProves Γ φ ↔ Proves (axiomITSet K) Γ φ := Iff.rfl

/-- Empty-context provability in $\mathbb{IRIT}$ coincides with `IRITDerivable`. -/
theorem iritProves_empty_iff_iritDerivable {φ : IRIFormula K} :
    IRITProves ∅ φ ↔ IRITDerivable φ := proves_empty_iff_theoremOf

/-- Syntactic consistency of $\Gamma$ in $\mathbb{IRIT}$ (`IsConsistent (axiomITSet K) Γ`). -/
@[expose] def IsIRITConsistent (Γ : Set (IRIFormula K)) : Prop := IsConsistent (axiomITSet K) Γ

lemma isIRITConsistent_def (Γ : Set (IRIFormula K)) :
    IsIRITConsistent Γ = IsConsistent (axiomITSet K) Γ := rfl

@[simp, grind =] theorem isIRITConsistent_iff {Γ : Set (IRIFormula K)} :
    IsIRITConsistent Γ ↔ IsConsistent (axiomITSet K) Γ := Iff.rfl

/-- Maximal syntactic consistency of $M$ in $\mathbb{IRIT}$
(`IsMaximalConsistent (axiomITSet K) M`). -/
@[expose] def IsIRITMaximalConsistent (M : Set (IRIFormula K)) : Prop :=
  IsMaximalConsistent (axiomITSet K) M

lemma isIRITMaximalConsistent_def (M : Set (IRIFormula K)) :
    IsIRITMaximalConsistent M = IsMaximalConsistent (axiomITSet K) M := rfl

@[simp, grind =] theorem isIRITMaximalConsistent_iff {M : Set (IRIFormula K)} :
    IsIRITMaximalConsistent M ↔ IsMaximalConsistent (axiomITSet K) M := Iff.rfl

/-- Axiom schema `I-T` in $\mathbb{IRIT}$:
$\vdash_{\mathbb{IRIT}} (\varphi \land \mathit{I}(\varphi \lor \psi)) \to \mathit{I}\varphi$. -/
theorem IRITDerivable.ignT (φ ψ : IRIFormula K) :
    IRITDerivable ((φ.and (φ.or ψ).ign).imp φ.ign) :=
  iritDerivable_iff.mpr (.extra (axiomIT_mem_axiomITSet φ ψ))

/-- Every derivable formula of $\mathbb{IRIK}$ is a theorem of $\mathbb{IRIT}$. -/
theorem IRIKDerivable.iritDerivable {φ : IRIFormula K} (h : IRIKDerivable φ) : IRITDerivable φ :=
  iritDerivable_iff.mpr ((irikDerivable_iff.mp h).mono (Set.empty_subset _))

/-- Every local derivation in $\mathbb{IRIK}$ is a local derivation in $\mathbb{IRIT}$. -/
theorem IRIKProves.iritProves {Γ : Set (IRIFormula K)} {φ : IRIFormula K}
    (h : IRIKProves Γ φ) : IRITProves Γ φ :=
  iritProves_iff.mpr ((irikProves_iff.mp h).mono_axiomSet (Set.empty_subset _))

/-- Axiom `I-T` ($(\varphi \land \mathit{I}(\varphi \lor \psi)) \to \mathit{I}\varphi$) is valid
on any bi-frame $(W, R, R^\bullet)$ whose first accessibility relation $R$ is reflexive, without
requiring properness or reflexivity of $R^\bullet$. -/
theorem validOnBiFrame_axiomIT_of_isRefl {W : Type w} (R Rb : SetRel W W) [R.IsRefl]
    (φ ψ : IRIFormula K) :
    ((φ.and (φ.or ψ).ign).imp φ.ign).ValidOnBiFrame R Rb := by
  rw [validOnBiFrame_iff]
  intro V s
  rw [satisfies_imp, satisfies_and, satisfies_ign, satisfies_ign]
  rintro ⟨hs, _, t, hst, hnot⟩
  rw [satisfies_or] at hnot
  exact ⟨⟨s, R.refl s, hs⟩, ⟨t, hst, fun ht ↦ hnot (Or.inl ht)⟩⟩

/-- Axiom `I-T` ($(\varphi \land \mathit{I}(\varphi \lor \psi)) \to \mathit{I}\varphi$) is valid
over the class of all reflexive bi-frames. -/
theorem validOverReflBiFrames_axiomIT (φ ψ : IRIFormula K) :
    ValidOverReflBiFrames.{u, w} ((φ.and (φ.or ψ).ign).imp φ.ign) :=
  validOverReflBiFrames_iff.mpr fun _ _ R Rb _ _ ↦ validOnBiFrame_axiomIT_of_isRefl R Rb φ ψ

/-- Soundness of $\mathbb{IRIT}$ theoremhood over the class of all reflexive proper bi-frames. -/
theorem IRITDerivable.validOverReflProperBiFrames {φ : IRIFormula K} (h : IRITDerivable φ) :
    ValidOverReflProperBiFrames.{u, w} φ :=
  validOverReflProperBiFrames_iff.mpr fun _ _ R Rb _ _ hproper ↦
    (iritDerivable_iff.mp h).validOnBiFrame hproper fun _ hθ ↦ by
      rcases mem_axiomITSet_iff.mp hθ with ⟨ψ, χ, rfl⟩
      exact validOnBiFrame_axiomIT_of_isRefl R Rb ψ χ

/-- Strong soundness of $\mathbb{IRIT}$ provability over the class of all reflexive proper
bi-frames. -/
theorem IRITProves.entailsOverReflProperBiFrames {Γ : Set (IRIFormula K)} {φ : IRIFormula K}
    (h : IRITProves Γ φ) : EntailsOverReflProperBiFrames.{u, w} Γ φ :=
  entailsOverReflProperBiFrames_iff.mpr fun _ _ R Rb _ _ hproper V _ hΓ ↦
    (iritProves_iff.mp h).satisfies_of_satisfiesSet hproper
      (fun _ hθ ↦ by
        rcases mem_axiomITSet_iff.mp hθ with ⟨ψ, χ, rfl⟩
        exact validInBiModel_iff.mpr
          (validOnBiFrame_iff.mp (validOnBiFrame_axiomIT_of_isRefl R Rb ψ χ) V))
      hΓ

/-- The empty formula set is syntactically consistent in $\mathbb{IRIT}$. -/
theorem isIRITConsistent_empty : IsIRITConsistent (∅ : Set (IRIFormula K)) := by
  have : (SetRel.id : SetRel PUnit.{1} PUnit.{1}).IsRefl := ⟨fun _ ↦ rfl⟩
  refine isIRITConsistent_iff.mpr (isConsistent_empty_of_validOnPUnit fun _ hθ ↦ ?_)
  rcases mem_axiomITSet_iff.mp hθ with ⟨ψ, χ, rfl⟩
  exact validOnBiFrame_axiomIT_of_isRefl SetRel.id SetRel.id ψ χ

/-- Non-vacuity witness for $\mathbb{IRIT}$: no atomic variable $p$ is a theorem of $\mathbb{IRIT}$.
-/
theorem not_iritDerivable_var (p : K) : ¬ IRITDerivable (var p) := fun h ↦ by
  have : (SetRel.id : SetRel PUnit.{1} PUnit.{1}).IsRefl := ⟨fun _ ↦ rfl⟩
  exact validOverReflProperBiFrames_iff.mp (h.validOverReflProperBiFrames.{u, 0})
    PUnit.{1} SetRel.id SetRel.id Set.Subset.rfl (fun _ ↦ ∅) PUnit.unit

/-- Strict-extension witness showing $\mathbb{IRIT}$ properly extends $\mathbb{IRIK}$: for any
propositional variable $p$, the $(\text{I-T})$ instance
$(p \land \mathit{I}(p \lor \mathit{I}p)) \to \mathit{I}p$ is a theorem of $\mathbb{IRIT}$ but
not of $\mathbb{IRIK}$, as witnessed by a five-state irreflexive proper bi-model. -/
theorem exists_iritDerivable_not_irikDerivable (p : K) :
    ∃ φ : IRIFormula K, IRITDerivable φ ∧ ¬ IRIKDerivable φ := by
  refine ⟨((var p).and ((var p).or (var p).ign).ign).imp (var p).ign,
    IRITDerivable.ignT (var p) (var p).ign, fun h ↦ ?_⟩
  let R : SetRel (Fin 5) (Fin 5) := {(0, 1), (0, 2), (1, 3), (1, 4)}
  let V : K → Set (Fin 5) := fun _ ↦ {0, 3}
  have hval := validOverProperBiFrames_iff.mp (h.validOverProperBiFrames.{u, 0})
    (Fin 5) R R Set.Subset.rfl V 0
  rw [satisfies_imp, satisfies_and, satisfies_ign, satisfies_ign] at hval
  have hp0 : (var p).Satisfies R R V 0 := by
    simp [V]
  have hign1 : (var p).ign.Satisfies R R V 1 := by
    rw [satisfies_ign]
    refine ⟨⟨3, by simp [R], by simp [V]⟩, ⟨4, by simp [R], by simp [V]⟩⟩
  have hor1 : ((var p).or (var p).ign).Satisfies R R V 1 :=
    satisfies_or.mpr (Or.inr hign1)
  have hnotor2 : ¬ ((var p).or (var p).ign).Satisfies R R V 2 := by
    rw [satisfies_or]
    rintro (h2 | ⟨⟨t, h2t, _⟩, _⟩)
    · simp [V] at h2
    · simp [R] at h2t
  have hign0 : (var p).ign.Satisfies R R V 0 :=
    hval ⟨hp0, ⟨1, by simp [R], hor1⟩, ⟨2, by simp [R], hnotor2⟩⟩
  rcases hign0 with ⟨⟨t, h0t, hpt⟩, _⟩
  simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h0t
  rcases h0t with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h01, _⟩ | ⟨h01, _⟩
  · simp [V] at hpt
  · simp [V] at hpt
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)

/-- Reflexive-closure canonical first-order ignorance relation $R^{\mathbf{T}} = R^c \cup
\mathrm{id}_{S^c}$ on the $\mathbb{IRIT}$ canonical world carrier
`CanonicalWorld (axiomITSet K)`. -/
@[expose] def canonicalReflRel (K : Type u) :
    SetRel (CanonicalWorld (axiomITSet K)) (CanonicalWorld (axiomITSet K)) :=
  (canonicalRel (axiomITSet K)).reflClosure

lemma canonicalReflRel_def (K : Type u) :
    canonicalReflRel K = (canonicalRel (axiomITSet K)).reflClosure := rfl

@[simp, grind =] theorem mem_canonicalReflRel_iff
    {s t : CanonicalWorld (axiomITSet K)} :
    (s, t) ∈ canonicalReflRel K ↔ (s, t) ∈ canonicalRel (axiomITSet K) ∨ s = t :=
  SetRel.mem_reflClosure_iff

/-- The canonical relation $R^{\mathbf{T}}$ of $\mathbb{IRIT}$ is reflexive. -/
instance instIsReflCanonicalReflRel : (canonicalReflRel K).IsRefl := by
  rw [canonicalReflRel_def]
  infer_instance

/-- Properness of the canonical bi-model $\mathcal{M}^{\mathbf{T}}$ of $\mathbb{IRIT}$:
$R^{\mathbf{T}} \subseteq R^{\bullet c}$. -/
theorem canonicalReflRel_subset_canonicalRumsRel :
    canonicalReflRel K ⊆ canonicalRumsRel (axiomITSet K) := by
  rw [canonicalReflRel_def]
  exact SetRel.reflClosure_subset_of_isRefl (canonicalRel_subset_canonicalRumsRel (axiomITSet K))

/-- The canonical world carrier of $\mathbb{IRIT}$ is nonempty. -/
instance instNonemptyIRITCanonicalWorld : Nonempty (CanonicalWorld (axiomITSet K)) :=
  let ⟨M, _, hM⟩ :=
    exists_isMaximalConsistent_superset (isIRITConsistent_iff.mp isIRITConsistent_empty)
  ⟨⟨M, hM⟩⟩

/-- Lindenbaum's Lemma for $\mathbb{IRIT}$: every $\mathbb{IRIT}$-consistent set extends to a
maximal $\mathbb{IRIT}$-consistent set. -/
theorem exists_isIRITMaximalConsistent_superset {Γ : Set (IRIFormula K)}
    (hcons : IsIRITConsistent Γ) :
    ∃ M : Set (IRIFormula K), Γ ⊆ M ∧ IsIRITMaximalConsistent M := by
  rcases exists_isMaximalConsistent_superset (isIRITConsistent_iff.mp hcons) with ⟨M, hsub, hM⟩
  exact ⟨M, hsub, isIRITMaximalConsistent_iff.mpr hM⟩

private lemma ign_mem_of_mem_of_canonicalRel_not_mem {s u : CanonicalWorld (axiomITSet K)}
    {φ : IRIFormula K} (hφs : φ ∈ s.1) (hsu : (s, u) ∈ canonicalRel (axiomITSet K))
    (hφu : φ ∉ u.1) : φ.ign ∈ s.1 := by
  have hnot : ¬ ∀ ψ : IRIFormula K, (φ.or ψ).ign.neg ∈ s.1 :=
    fun hall ↦ hφu (mem_canonicalRel_iff.mp hsu φ hall)
  push Not at hnot
  rcases hnot with ⟨ψ, hψ⟩
  have hignOr : (φ.or ψ).ign ∈ s.1 :=
    Classical.byContradiction fun h ↦ hψ ((s.2.neg_mem_iff_not_mem _).mpr h)
  have hax : ((φ.and (φ.or ψ).ign).imp φ.ign) ∈ s.1 :=
    s.2.mem_of_theoremOf (.extra (axiomIT_mem_axiomITSet φ ψ))
  exact (s.2.imp_mem_iff _ _).mp hax ((s.2.and_mem_iff _ _).mpr ⟨hφs, hignOr⟩)

/-- Truth Lemma for the canonical bi-model $\mathcal{M}^{\mathbf{T}}$ of $\mathbb{IRIT}$:
$\mathcal{M}^{\mathbf{T}}, s \models \varphi \iff \varphi \in s$. -/
theorem satisfies_canonical_irit_iff (s : CanonicalWorld (axiomITSet K)) (φ : IRIFormula K) :
    φ.Satisfies (canonicalReflRel K) (canonicalRumsRel (axiomITSet K))
      (canonicalVal (axiomITSet K)) s ↔ φ ∈ s.1 := by
  induction φ using wellFounded_ltDepthSize.induction generalizing s with
  | h φ ih =>
    cases φ with
    | var k => exact mem_canonicalVal_iff
    | neg ψ => rw [satisfies_neg, ih ψ (ltDepthSize_neg ψ) s, s.2.neg_mem_iff_not_mem]
    | and ψ₁ ψ₂ =>
      rw [satisfies_and, ih ψ₁ (ltDepthSize_and_left ψ₁ ψ₂) s,
        ih ψ₂ (ltDepthSize_and_right ψ₁ ψ₂) s, s.2.and_mem_iff]
    | ign ψ =>
      rw [satisfies_ign]
      have hψ : ∀ w : CanonicalWorld (axiomITSet K),
          ψ.Satisfies (canonicalReflRel K) (canonicalRumsRel (axiomITSet K))
            (canonicalVal (axiomITSet K)) w ↔ ψ ∈ w.1 :=
        fun w ↦ ih ψ (ltDepthSize_ign ψ) w
      simp only [hψ]
      refine ⟨?_, fun hign ↦ ?_⟩
      · rintro ⟨⟨t, hst, hψt⟩, ⟨u, hsu, hψu⟩⟩
        rcases mem_canonicalReflRel_iff.mp hst with hst' | rfl
        · rcases mem_canonicalReflRel_iff.mp hsu with hsu' | rfl
          · exact ign_mem_of_canonicalRel_witnesses hst' hsu' hψt hψu
          · have hneg_s : ψ.neg ∈ s.1 := (s.2.neg_mem_iff_not_mem ψ).mpr hψu
            have hneg_t : ψ.neg ∉ t.1 := fun h ↦ t.2.not_mem_of_neg_mem h hψt
            have hneg_ign : ψ.neg.ign ∈ s.1 :=
              ign_mem_of_mem_of_canonicalRel_not_mem hneg_s hst' hneg_t
            exact (s.2.iff_mem_iff _ _).mp (s.2.mem_of_theoremOf (.ignEqu ψ)) |>.mpr hneg_ign
        · rcases mem_canonicalReflRel_iff.mp hsu with hsu' | rfl
          · exact ign_mem_of_mem_of_canonicalRel_not_mem hψt hsu' hψu
          · exact False.elim (hψu hψt)
      · rcases exists_canonicalRel_of_ign_mem hign with ⟨⟨t, hst, hψt⟩, ⟨u, hsu, hψu⟩⟩
        exact ⟨⟨t, mem_canonicalReflRel_iff.mpr (Or.inl hst), hψt⟩,
          ⟨u, mem_canonicalReflRel_iff.mpr (Or.inl hsu), hψu⟩⟩
    | rumsIgn ψ =>
      exact satisfies_rumsIgn_canonical_iff (fun w ↦ ih ψ.ign (ltDepthSize_ign_rumsIgn ψ) w) s

/-- Downward universe transport for semantic entailment over reflexive proper bi-frames from
`max u w` to `u` via `Equiv.ulift`. -/
theorem EntailsOverReflProperBiFrames.of_ulift {Γ : Set (IRIFormula K)} {φ : IRIFormula K}
    (h : EntailsOverReflProperBiFrames.{u, max u w} Γ φ) :
    EntailsOverReflProperBiFrames.{u, u} Γ φ := by
  rw [entailsOverReflProperBiFrames_iff] at h ⊢
  intro W _ R Rb _ _ hsub V s hΓ
  let e : ULift.{w, u} W ≃ W := Equiv.ulift
  have hΓ' : SatisfiesSet (relComap e R) (relComap e Rb) (comapVal e V) (ULift.up s) Γ :=
    (satisfiesSet_equiv_iff e R Rb V (ULift.up s) Γ).mpr hΓ
  exact (satisfies_equiv_iff e R Rb V (ULift.up s) φ).mp
    (h (ULift.{w, u} W) (relComap e R) (relComap e Rb) (relComap_mono e hsub)
      (comapVal e V) (ULift.up s) hΓ')

/-- Soundness and Strong Completeness of $\mathbb{IRIT}$ over the class of all reflexive proper
bi-frames: $\Gamma \vdash_{\mathbb{IRIT}} \varphi \iff \Gamma \models_{\mathrm{refl}} \varphi$. -/
theorem iritProves_iff_entailsOverReflProperBiFrames {Γ : Set (IRIFormula K)}
    {φ : IRIFormula K} :
    IRITProves Γ φ ↔ EntailsOverReflProperBiFrames.{u, u} Γ φ := by
  refine ⟨IRITProves.entailsOverReflProperBiFrames, fun hent ↦ ?_⟩
  rw [iritProves_iff]
  by_contra hnot
  rcases exists_isMaximalConsistent_superset (isConsistent_insert_neg_of_not_proves hnot) with
    ⟨M, hsub, hM⟩
  let s : CanonicalWorld (axiomITSet K) := ⟨M, hM⟩
  have hΓ : SatisfiesSet (canonicalReflRel K) (canonicalRumsRel (axiomITSet K))
      (canonicalVal (axiomITSet K)) s Γ :=
    satisfiesSet_iff.mpr fun ψ hψ ↦
      (satisfies_canonical_irit_iff s ψ).mpr (hsub (Set.mem_insert_of_mem _ hψ))
  have hφ := entailsOverReflProperBiFrames_iff.mp hent (CanonicalWorld (axiomITSet K))
    (canonicalReflRel K) (canonicalRumsRel (axiomITSet K))
    canonicalReflRel_subset_canonicalRumsRel (canonicalVal (axiomITSet K)) s hΓ
  exact hM.not_mem_of_neg_mem (hsub (Set.mem_insert _ _))
    ((satisfies_canonical_irit_iff s φ).mp hφ)

/-- Universe-polymorphic Soundness and Strong Completeness of $\mathbb{IRIT}$ over reflexive
proper bi-frames in `Type (max u w)`. -/
theorem iritProves_iff_entailsOverReflProperBiFrames_ulift {Γ : Set (IRIFormula K)}
    {φ : IRIFormula K} :
    IRITProves Γ φ ↔ EntailsOverReflProperBiFrames.{u, max u w} Γ φ :=
  ⟨IRITProves.entailsOverReflProperBiFrames,
    fun h ↦ iritProves_iff_entailsOverReflProperBiFrames.mpr h.of_ulift⟩

/-- Soundness and Completeness of $\mathbb{IRIT}$ theoremhood over reflexive proper bi-frames. -/
theorem iritDerivable_iff_validOverReflProperBiFrames {φ : IRIFormula K} :
    IRITDerivable φ ↔ ValidOverReflProperBiFrames.{u, u} φ := by
  rw [← iritProves_empty_iff_iritDerivable, iritProves_iff_entailsOverReflProperBiFrames,
    entailsOverReflProperBiFrames_empty_iff]

/-- Universe-polymorphic Soundness and Completeness of $\mathbb{IRIT}$ theoremhood over reflexive
proper bi-frames in `Type (max u w)`. -/
theorem iritDerivable_iff_validOverReflProperBiFrames_ulift {φ : IRIFormula K} :
    IRITDerivable φ ↔ ValidOverReflProperBiFrames.{u, max u w} φ := by
  rw [← iritProves_empty_iff_iritDerivable, iritProves_iff_entailsOverReflProperBiFrames_ulift,
    entailsOverReflProperBiFrames_empty_iff]

end ReflexiveLogic

end IRIFormula

end Papers.arxiv_2507_17776
