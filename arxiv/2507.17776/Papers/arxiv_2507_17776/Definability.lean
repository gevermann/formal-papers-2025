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

public import Papers.arxiv_2507_17776.Defs

/-!
# Definability and Undefinability of Rumsfeld Ignorance

This module formalizes the semantic interaction principles, single-relation definability, and
bi-relational undefinability results for Rumsfeld ignorance from Section 2 of Jie Fan,
*Axiomatizing Rumsfeld Ignorance* (`arXiv:2507.17776v1`):
- Under Fine's single-relation semantics ($R^\bullet = R$), both the mixed ignorance schema
  $\mathit{I}\varphi \land \mathit{I}(\mathit{I}\varphi \lor \chi) \to \mathit{I}^R\varphi$ and the
  validity-preservation rule from $\psi \to \mathit{I}\varphi$ to
  $\mathit{I}^R\varphi \to \mathit{I}\psi \lor \mathit{I}(\psi \lor \varphi)$ hold over all frames,
  and Rumsfeld ignorance $\mathit{I}^R\varphi$ is explicitly definable in the first-order ignorance
  fragment $\mathcal{L}(\mathit{I})$ as $\mathit{I}\varphi \land (\mathit{I}\mathit{I}\varphi \lor
  \mathit{I}(\varphi \to \mathit{I}\varphi))$ (`rumsIgnDef`).
- Under bi-relational semantics on $(W, R, R^\bullet)$, these two principles split asymmetrically:
  proper bi-frames ($R \subseteq R^\bullet$) validate
  $\mathit{I}\varphi \land \mathit{I}(\mathit{I}\varphi \lor \chi) \to \mathit{I}^R\varphi$ while
  refuting the validity-preservation rule (`propSixCounterRel`, `propSixCounterRumsRel`), whereas
  reverse-proper bi-frames ($R^\bullet \subseteq R$) preserve validity under the rule while
  refuting $\mathit{I}\varphi \land \mathit{I}(\mathit{I}\varphi \lor \chi) \to \mathit{I}^R\varphi$
  even when $R^\bullet$ (and hence $R$) is serial.
- Cross-frame $\Delta$-bisimilarity (`SetRel.DeltaBisimilarBetween`) witnesses that $\mathit{I}^R$
  is undefinable in $\mathcal{L}(\mathit{I})$ over proper bi-frames, reflexive proper bi-frames,
  reverse-proper bi-frames, and reflexive reverse-proper bi-frames in every world universe `w`.

## Main declarations

- `IRIFormula.validOverAllFrames_ign_and_ign_or_imp_rumsIgn`,
  `IRIFormula.validOverAllFrames_rumsIgn_imp_ign_or_of_imp_ign`: single-relation interaction
  validities between $\mathit{I}$ and $\mathit{I}^R$.
- `IRIFormula.validOverAllFrames_rumsIgn_iff_ign_and_or`, `rumsIgnDef`,
  `validOverAllFrames_rumsIgn_iff_rumsIgnDef`: explicit definability of $\mathit{I}^R$ in
  $\mathcal{L}(\mathit{I})$ over all single-relation frames.
- `propSixCounterRel`, `propSixCounterRumsRel`,
  `IRIFormula.validOverProperBiFrames_ign_and_ign_or_imp_rumsIgn`,
  `IRIFormula.not_forall_validOverProperBiFrames_rumsIgn_imp_ign_or`: validity and invalidity over
  proper bi-frames ($R \subseteq R^\bullet$).
- `IRIFormula.validOverRevProperBiFrames_rumsIgn_imp_ign_or_of_imp_ign`,
  `IRIFormula.not_forall_validOverRevProperBiFrames_ign_and_ign_or_imp_rumsIgn`,
  `IRIFormula.exists_serial_revProper_not_satisfies_ign_and_ign_or_imp_rumsIgn`,
  `IRIFormula.not_forall_serial_revProper_validOnBiFrame_ign_and_ign_or_imp_rumsIgn_of_rbSerial`:
  validity and invalidity over reverse-proper ($R^\bullet \subseteq R$) and serial reverse-proper
  bi-frames.
- `isBisimulationBetween_reflClosure`, `IRIFormula.ValidOverReflRevProperBiFrames`,
  `IRIFormula.not_validOverReflRevProperBiFrames_var`, `IRIFormula.IsRumsIgnDefinableOverProper`,
  `IRIFormula.IsRumsIgnDefinableOverReflProper`, `IRIFormula.IsRumsIgnDefinableOverRevProper`,
  `IRIFormula.IsRumsIgnDefinableOverReflRevProper`, `IRIFormula.not_isRumsIgnDefinableOverProper`,
  `IRIFormula.not_isRumsIgnDefinableOverReflProper`,
  `IRIFormula.not_isRumsIgnDefinableOverRevProper`,
  `IRIFormula.not_isRumsIgnDefinableOverReflRevProper`: $\Delta$-bisimulation undefinability of
  $\mathit{I}^R$ in $\mathcal{L}(\mathit{I})$ over bi-frame classes.

## Source correspondence

- `Axiomatizing_Rumsfeld_Ignorance.tex`
  (`\label{prop.validities-semantics}`, lines 207–214):
  `IRIFormula.validOnSingleFrame_ign_and_ign_or_imp_rumsIgn`,
  `IRIFormula.validOverAllFrames_ign_and_ign_or_imp_rumsIgn`,
  `IRIFormula.validInSingleModel_rumsIgn_imp_ign_or_of_imp_ign`,
  `IRIFormula.validOnSingleFrame_rumsIgn_imp_ign_or_of_imp_ign`,
  `IRIFormula.validOverAllFrames_rumsIgn_imp_ign_or_of_imp_ign`.
- `Axiomatizing_Rumsfeld_Ignorance.tex`
  (`\label{prop.definable-ribyi}`, lines 217–225):
  `IRIFormula.validOnSingleFrame_rumsIgn_iff_ign_and_or`,
  `IRIFormula.validOverAllFrames_rumsIgn_iff_ign_and_or`, `rumsIgnDef`,
  `satisfies_rumsIgnDef_iff_satisfiesSingle_rumsIgn`,
  `validOnSingleFrame_rumsIgn_iff_rumsIgnDef`, `validOverAllFrames_rumsIgn_iff_rumsIgnDef`.
- `Axiomatizing_Rumsfeld_Ignorance.tex`
  (`\label{prop.bimodel-validities}`, lines 289–337): `propSixCounterRel`, `propSixCounterRumsRel`,
  `propSixCounterRel_subset_propSixCounterRumsRel`, `isTrans_propSixCounterRel`,
  `isTrans_propSixCounterRumsRel`, `contingent_propSixCounterRel`,
  `contingent_reflClosure_propSixCounterRel`,
  `IRIFormula.validOnBiFrame_ign_and_ign_or_imp_rumsIgn_of_subset`,
  `IRIFormula.validOverProperBiFrames_ign_and_ign_or_imp_rumsIgn`,
  `IRIFormula.validOverProperBiFrames_ign_imp_ign`,
  `IRIFormula.not_validOnBiFrame_propSixCounter_rumsIgn_imp_ign_ign_or`,
  `IRIFormula.not_validOverProperBiFrames_rumsIgn_imp_ign_ign_or`,
  `IRIFormula.not_forall_validOverProperBiFrames_rumsIgn_imp_ign_or`,
  `IRIFormula.validInBiModel_rumsIgn_imp_ign_or_of_subset`,
  `IRIFormula.validOnBiFrame_rumsIgn_imp_ign_or_of_subset`,
  `IRIFormula.validOverRevProperBiFrames_rumsIgn_imp_ign_or_of_imp_ign`,
  `IRIFormula.not_validOverRevProperBiFrames_ign_and_ign_or_imp_rumsIgn`,
  `IRIFormula.not_forall_validOverRevProperBiFrames_ign_and_ign_or_imp_rumsIgn`.
- `Axiomatizing_Rumsfeld_Ignorance.tex` (Section 2, lines 339–346):
  `IRIFormula.exists_serial_revProper_not_satisfies_ign_and_ign_or_imp_rumsIgn`,
  `IRIFormula.not_forall_serial_revProper_validOnBiFrame_ign_and_ign_or_imp_rumsIgn`,
  `IRIFormula.not_forall_serial_revProper_validOnBiFrame_ign_and_ign_or_imp_rumsIgn_of_rbSerial`.
- `Axiomatizing_Rumsfeld_Ignorance.tex` (Section 2, lines 348–438):
  `isBisimulationBetween_reflClosure`, `IRIFormula.ValidOverReflRevProperBiFrames`,
  `IRIFormula.not_validOverReflRevProperBiFrames_var`, `IRIFormula.IsRumsIgnDefinableOverProper`,
  `IRIFormula.IsRumsIgnDefinableOverReflProper`, `IRIFormula.IsRumsIgnDefinableOverRevProper`,
  `IRIFormula.IsRumsIgnDefinableOverReflRevProper`,
  `IRIFormula.not_validOnBiFrame_rumsIgn_iff_of_deltaBisimilarBetween`,
  `IRIFormula.exists_proper_deltaBisimilarBetween_rumsIgn_sep`,
  `IRIFormula.not_exists_validOverProperBiFrames_rumsIgn_var_iff`,
  `IRIFormula.not_isRumsIgnDefinableOverProper`,
  `IRIFormula.exists_reflProper_deltaBisimilarBetween_rumsIgn_sep`,
  `IRIFormula.not_exists_validOverReflProperBiFrames_rumsIgn_var_iff`,
  `IRIFormula.not_isRumsIgnDefinableOverReflProper`,
  `IRIFormula.exists_revProper_deltaBisimilarBetween_rumsIgn_sep`,
  `IRIFormula.not_exists_validOverRevProperBiFrames_rumsIgn_var_iff`,
  `IRIFormula.not_isRumsIgnDefinableOverRevProper`,
  `IRIFormula.exists_reflRevProper_deltaBisimilarBetween_rumsIgn_sep`,
  `IRIFormula.not_exists_validOverReflRevProperBiFrames_rumsIgn_var_iff`,
  `IRIFormula.not_isRumsIgnDefinableOverReflRevProper`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_17776

section BiRelationalValiditiesAndSingleDefinability
/- Explicit universe order `u w` keeps `K : Type u` first and `W : Type w` second on
universe-polymorphic class predicates `Foo.{u, w}`. -/
universe u w

namespace IRIFormula

section FrameAndModelValidities
variable {K : Type u} {W : Type w}

/-- On any bi-frame $(W, R, R^\bullet)$ with $R \subseteq R^\bullet$, the mixed ignorance schema
$(\mathit{I}\varphi \land \mathit{I}(\mathit{I}\varphi \lor \chi)) \to \mathit{I}^R\varphi$ is
valid. -/
theorem validOnBiFrame_ign_and_ign_or_imp_rumsIgn_of_subset {R Rb : SetRel W W}
    (h : R ⊆ Rb) (φ χ : IRIFormula K) :
    ((φ.ign.and (φ.ign.or χ).ign).imp φ.rumsIgn).ValidOnBiFrame R Rb := by
  rw [validOnBiFrame_iff]; intro V s
  rw [satisfies_imp, satisfies_and, satisfies_rumsIgn]; rintro ⟨hφ, hdisj⟩
  obtain ⟨_, ⟨t, hst, hnt⟩⟩ := satisfies_ign.mp hdisj
  rw [satisfies_or, not_or] at hnt
  exact ⟨hφ, t, h hst, hnt.1⟩

/-- In any bi-model $(W, R, R^\bullet, V)$ with $R^\bullet \subseteq R$, validity of
$\psi \to \mathit{I}\varphi$ implies validity of
$\mathit{I}^R\varphi \to (\mathit{I}\psi \lor \mathit{I}(\psi \lor \varphi))$. -/
theorem validInBiModel_rumsIgn_imp_ign_or_of_subset {R Rb : SetRel W W} {V : K → Set W}
    {φ ψ : IRIFormula K} (hsub : Rb ⊆ R) (h : (ψ.imp φ.ign).ValidInBiModel R Rb V) :
    (φ.rumsIgn.imp (ψ.ign.or (ψ.or φ).ign)).ValidInBiModel R Rb V := by
  rw [validInBiModel_iff] at h ⊢; intro s
  rw [satisfies_imp, satisfies_rumsIgn, satisfies_or]; rintro ⟨hign, t, hst_b, ht_nign⟩
  obtain ⟨⟨u, hsu, huφ⟩, ⟨v, hsv, hvφ⟩⟩ := satisfies_ign.mp hign
  by_contra hnot; rw [not_or] at hnot; rcases hnot with ⟨hnψ, hnψφ⟩
  have hu_or : (ψ.or φ).Satisfies R Rb V u := satisfies_or.mpr (Or.inr huφ)
  have hv_or : (ψ.or φ).Satisfies R Rb V v := by
    by_contra hnv; exact hnψφ (satisfies_ign.mpr ⟨⟨u, hsu, hu_or⟩, ⟨v, hsv, hnv⟩⟩)
  have hvψ : ψ.Satisfies R Rb V v := (satisfies_or.mp hv_or).resolve_right hvφ
  have ht_nψ : ¬ ψ.Satisfies R Rb V t := fun htψ ↦ ht_nign (satisfies_imp.mp (h t) htψ)
  exact hnψ (satisfies_ign.mpr ⟨⟨v, hsv, hvψ⟩, ⟨t, hsub hst_b, ht_nψ⟩⟩)

/-- On any bi-frame $(W, R, R^\bullet)$ with $R^\bullet \subseteq R$, frame validity of
$\psi \to \mathit{I}\varphi$ implies frame validity of
$\mathit{I}^R\varphi \to (\mathit{I}\psi \lor \mathit{I}(\psi \lor \varphi))$. -/
theorem validOnBiFrame_rumsIgn_imp_ign_or_of_subset {R Rb : SetRel W W} {φ ψ : IRIFormula K}
    (hsub : Rb ⊆ R) (h : (ψ.imp φ.ign).ValidOnBiFrame R Rb) :
    (φ.rumsIgn.imp (ψ.ign.or (ψ.or φ).ign)).ValidOnBiFrame R Rb :=
  fun V ↦ validInBiModel_rumsIgn_imp_ign_or_of_subset hsub (h V)

/-- On every single-relation frame $(W, R)$, $(\mathit{I}\varphi \land
\mathit{I}(\mathit{I}\varphi \lor \chi)) \to \mathit{I}^R\varphi$ holds. -/
theorem validOnSingleFrame_ign_and_ign_or_imp_rumsIgn (R : SetRel W W) (φ χ : IRIFormula K) :
    ((φ.ign.and (φ.ign.or χ).ign).imp φ.rumsIgn).ValidOnSingleFrame R :=
  validOnSingleFrame_iff_validOnBiFrame.mpr
    (validOnBiFrame_ign_and_ign_or_imp_rumsIgn_of_subset (Set.Subset.refl R) φ χ)

/-- In every single-relation model $(W, R, V)$, validity of $\psi \to \mathit{I}\varphi$ implies
validity of $\mathit{I}^R\varphi \to (\mathit{I}\psi \lor \mathit{I}(\psi \lor \varphi))$. -/
theorem validInSingleModel_rumsIgn_imp_ign_or_of_imp_ign {R : SetRel W W} {V : K → Set W}
    {φ ψ : IRIFormula K} (h : (ψ.imp φ.ign).ValidInSingleModel R V) :
    (φ.rumsIgn.imp (ψ.ign.or (ψ.or φ).ign)).ValidInSingleModel R V :=
  validInSingleModel_iff_validInBiModel.mpr
    (validInBiModel_rumsIgn_imp_ign_or_of_subset (Set.Subset.refl R)
      (validInSingleModel_iff_validInBiModel.mp h))

/-- On every single-relation frame $(W, R)$, validity of $\psi \to \mathit{I}\varphi$ implies
validity of $\mathit{I}^R\varphi \to (\mathit{I}\psi \lor \mathit{I}(\psi \lor \varphi))$. -/
theorem validOnSingleFrame_rumsIgn_imp_ign_or_of_imp_ign {R : SetRel W W} {φ ψ : IRIFormula K}
    (h : (ψ.imp φ.ign).ValidOnSingleFrame R) :
    (φ.rumsIgn.imp (ψ.ign.or (ψ.or φ).ign)).ValidOnSingleFrame R :=
  fun V ↦ validInSingleModel_rumsIgn_imp_ign_or_of_imp_ign (h V)

/-- On every single-relation Kripke frame $(W, R)$, Rumsfeld ignorance $\mathit{I}^R\varphi$ is
equivalent to $\mathit{I}\varphi \land (\mathit{I}\mathit{I}\varphi \lor
\mathit{I}(\varphi \to \mathit{I}\varphi))$ for every $\mathbf{IRI}$ formula $\varphi$. -/
theorem validOnSingleFrame_rumsIgn_iff_ign_and_or (R : SetRel W W) (φ : IRIFormula K) :
    (φ.rumsIgn.iff (φ.ign.and (φ.ign.ign.or (φ.imp φ.ign).ign))).ValidOnSingleFrame R := by
  rw [validOnSingleFrame_iff]; intro V s
  rw [satisfiesSingle_iff, satisfiesSingle_rumsIgn, satisfiesSingle_and, satisfiesSingle_or]
  constructor
  · rintro ⟨hign, t, hst, ht_nign⟩
    refine ⟨hign, ?_⟩
    obtain ⟨⟨u, hsu, huφ⟩, ⟨v, hsv, hvφ⟩⟩ := satisfiesSingle_ign.mp hign
    by_contra hnot; rw [not_or] at hnot; rcases hnot with ⟨hn₁, hn₂⟩
    have hv_imp : (φ.imp φ.ign).SatisfiesSingle R V v :=
      satisfiesSingle_imp.mpr fun h ↦ absurd h hvφ
    have hu_imp : (φ.imp φ.ign).SatisfiesSingle R V u := by
      by_contra hnu; exact hn₂ (satisfiesSingle_ign.mpr ⟨⟨v, hsv, hv_imp⟩, ⟨u, hsu, hnu⟩⟩)
    have hu_ign : φ.ign.SatisfiesSingle R V u := satisfiesSingle_imp.mp hu_imp huφ
    exact hn₁ (satisfiesSingle_ign.mpr ⟨⟨u, hsu, hu_ign⟩, ⟨t, hst, ht_nign⟩⟩)
  · rintro ⟨hign, h₁ | h₂⟩
    · obtain ⟨_, ⟨t, hst, ht_nign⟩⟩ := satisfiesSingle_ign.mp h₁
      exact ⟨hign, t, hst, ht_nign⟩
    · obtain ⟨_, ⟨t, hst, hnt⟩⟩ := satisfiesSingle_ign.mp h₂
      exact ⟨hign, t, hst, fun ht_ign ↦ hnt (satisfiesSingle_imp.mpr fun _ ↦ ht_ign)⟩

end FrameAndModelValidities

section ClassValidities
variable {K : Type u}

/-- Over all proper bi-frames ($R \subseteq R^\bullet$), the mixed ignorance schema
$(\mathit{I}\varphi \land \mathit{I}(\mathit{I}\varphi \lor \chi)) \to \mathit{I}^R\varphi$ is
valid. -/
theorem validOverProperBiFrames_ign_and_ign_or_imp_rumsIgn (φ χ : IRIFormula K) :
    ValidOverProperBiFrames.{u, w} ((φ.ign.and (φ.ign.or χ).ign).imp φ.rumsIgn) :=
  validOverProperBiFrames_iff.mpr fun _ _ _ _ hsub ↦
    validOnBiFrame_ign_and_ign_or_imp_rumsIgn_of_subset hsub φ χ

/-- Over all reverse-proper bi-frames ($R^\bullet \subseteq R$), validity of
$\psi \to \mathit{I}\varphi$ implies validity of
$\mathit{I}^R\varphi \to (\mathit{I}\psi \lor \mathit{I}(\psi \lor \varphi))$. -/
theorem validOverRevProperBiFrames_rumsIgn_imp_ign_or_of_imp_ign {φ ψ : IRIFormula K}
    (h : ValidOverRevProperBiFrames.{u, w} (ψ.imp φ.ign)) :
    ValidOverRevProperBiFrames.{u, w} (φ.rumsIgn.imp (ψ.ign.or (ψ.or φ).ign)) :=
  validOverRevProperBiFrames_iff.mpr fun W _ R Rb hsub ↦
    validOnBiFrame_rumsIgn_imp_ign_or_of_subset hsub
      (validOverRevProperBiFrames_iff.mp h W R Rb hsub)

/-- Over all single-relation frames, $(\mathit{I}\varphi \land
\mathit{I}(\mathit{I}\varphi \lor \chi)) \to \mathit{I}^R\varphi$ holds. -/
theorem validOverAllFrames_ign_and_ign_or_imp_rumsIgn (φ χ : IRIFormula K) :
    ValidOverAllFrames.{u, w} ((φ.ign.and (φ.ign.or χ).ign).imp φ.rumsIgn) :=
  (validOverProperBiFrames_ign_and_ign_or_imp_rumsIgn φ χ).validOverAllFrames

/-- Over all single-relation Kripke frames, validity of $\psi \to \mathit{I}\varphi$ implies
validity of $\mathit{I}^R\varphi \to (\mathit{I}\psi \lor \mathit{I}(\psi \lor \varphi))$. -/
theorem validOverAllFrames_rumsIgn_imp_ign_or_of_imp_ign {φ ψ : IRIFormula K}
    (h : ValidOverAllFrames.{u, w} (ψ.imp φ.ign)) :
    ValidOverAllFrames.{u, w} (φ.rumsIgn.imp (ψ.ign.or (ψ.or φ).ign)) :=
  validOverAllFrames_iff.mpr fun W _ R ↦
    validOnSingleFrame_rumsIgn_imp_ign_or_of_imp_ign (validOverAllFrames_iff.mp h W R)

/-- Over all single-relation Kripke frames, Rumsfeld ignorance $\mathit{I}^R\varphi$ is equivalent
to $\mathit{I}\varphi \land (\mathit{I}\mathit{I}\varphi \lor
\mathit{I}(\varphi \to \mathit{I}\varphi))$ for every $\mathbf{IRI}$ formula $\varphi$. -/
theorem validOverAllFrames_rumsIgn_iff_ign_and_or (φ : IRIFormula K) :
    ValidOverAllFrames.{u, w} (φ.rumsIgn.iff (φ.ign.and (φ.ign.ign.or (φ.imp φ.ign).ign))) :=
  validOverAllFrames_iff.mpr fun _ _ R ↦ validOnSingleFrame_rumsIgn_iff_ign_and_or R φ

end ClassValidities
end IRIFormula

section SingleRelationDefinability
variable {K : Type u} {W : Type w}

/-- Explicit $\mathcal{L}(\mathit{I})$ definition of Rumsfeld ignorance under single-relation
semantics: $\nabla\varphi \land (\nabla\nabla\varphi \lor \nabla(\varphi \to \nabla\varphi))$. -/
@[expose] def rumsIgnDef (φ : ContingencyFormula K) : ContingencyFormula K :=
  φ.cont.and (φ.cont.cont.or (φ.imp φ.cont).cont)
lemma rumsIgnDef_def (φ : ContingencyFormula K) :
    rumsIgnDef φ = φ.cont.and (φ.cont.cont.or (φ.imp φ.cont).cont) := rfl

@[simp, grind =] theorem toIRIFormula_rumsIgnDef (φ : ContingencyFormula K) :
    toIRIFormula (rumsIgnDef φ) = (toIRIFormula φ).ign.and
      ((toIRIFormula φ).ign.ign.or ((toIRIFormula φ).imp (toIRIFormula φ).ign).ign) := by
  simp only [rumsIgnDef_def, toIRIFormula_and, toIRIFormula_cont, toIRIFormula_or, toIRIFormula_imp]

/-- Pointed single-relation satisfaction of `rumsIgnDef φ` in $\mathcal{L}(\mathit{I})$ coincides
with single-relation satisfaction of $\mathit{I}^R\varphi$ in $\mathbf{IRI}$. -/
theorem satisfies_rumsIgnDef_iff_satisfiesSingle_rumsIgn {R : SetRel W W} {V : K → Set W}
    {s : W} {φ : ContingencyFormula K} :
    (rumsIgnDef φ).Satisfies R V s ↔ (toIRIFormula φ).rumsIgn.SatisfiesSingle R V s := by
  rw [← satisfiesSingle_toIRIFormula_iff, toIRIFormula_rumsIgnDef]
  exact (IRIFormula.satisfiesSingle_iff.mp
    (IRIFormula.validOnSingleFrame_rumsIgn_iff_ign_and_or R (toIRIFormula φ) V s)).symm

/-- On every single-relation Kripke frame $(W, R)$, $\mathit{I}^R\varphi$ is frame-equivalent to
the $\mathcal{L}(\mathit{I})$ formula `rumsIgnDef φ` for all `φ : ContingencyFormula K`. -/
theorem validOnSingleFrame_rumsIgn_iff_rumsIgnDef (R : SetRel W W) (φ : ContingencyFormula K) :
    ((toIRIFormula φ).rumsIgn.iff (toIRIFormula (rumsIgnDef φ))).ValidOnSingleFrame R :=
  toIRIFormula_rumsIgnDef φ ▸
    IRIFormula.validOnSingleFrame_rumsIgn_iff_ign_and_or R (toIRIFormula φ)

/-- Over all single-relation Kripke frames in universe `w`, Rumsfeld ignorance of any
$\mathcal{L}(\mathit{I})$ formula $\varphi$ is explicitly defined by `rumsIgnDef φ`. -/
theorem validOverAllFrames_rumsIgn_iff_rumsIgnDef (φ : ContingencyFormula K) :
    IRIFormula.ValidOverAllFrames.{u, w}
      ((toIRIFormula φ).rumsIgn.iff (toIRIFormula (rumsIgnDef φ))) :=
  toIRIFormula_rumsIgnDef φ ▸
    IRIFormula.validOverAllFrames_rumsIgn_iff_ign_and_or (toIRIFormula φ)

end SingleRelationDefinability
end BiRelationalValiditiesAndSingleDefinability

section BiRelationalCountermodels

section PropSixCounterFrame

/-- First accessibility relation $R = \{(0, 2), (0, 3), (2, 2), (2, 3), (3, 3), (3, 2)\}$ on
`Fin 4` for the four-state proper bi-frame witnessing failure of the reverse-inclusion rule and,
after reflexive closure, failure of $\mathit{I}^R p \to \mathit{I}\mathit{I} p$ over $\mathbf{S4}$
proper bi-frames. -/
def propSixCounterRel : SetRel (Fin 4) (Fin 4) := {(0, 2), (0, 3), (2, 2), (2, 3), (3, 3), (3, 2)}
lemma propSixCounterRel_def :
    propSixCounterRel = {(0, 2), (0, 3), (2, 2), (2, 3), (3, 3), (3, 2)} := by
  rw [propSixCounterRel]

@[simp, grind =] theorem mem_propSixCounterRel_iff {x y : Fin 4} :
    (x, y) ∈ propSixCounterRel ↔ x ≠ 1 ∧ (y = 2 ∨ y = 3) := by
  revert x y; simp [propSixCounterRel_def, Fin.forall_fin_succ]

/-- Second accessibility relation $R^\bullet = R \cup \{(0, 1)\}$ on `Fin 4` extending
`propSixCounterRel` by an $R^\bullet$-transition from $0$ to the $R$-dead end $1$. -/
def propSixCounterRumsRel : SetRel (Fin 4) (Fin 4) := propSixCounterRel ∪ {(0, 1)}
lemma propSixCounterRumsRel_def : propSixCounterRumsRel = propSixCounterRel ∪ {(0, 1)} := by
  rw [propSixCounterRumsRel]

@[simp, grind =] theorem mem_propSixCounterRumsRel_iff {x y : Fin 4} :
    (x, y) ∈ propSixCounterRumsRel ↔ (x ≠ 1 ∧ (y = 2 ∨ y = 3)) ∨ (x = 0 ∧ y = 1) := by
  rw [propSixCounterRumsRel_def, Set.mem_union, mem_propSixCounterRel_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]

/-- Inclusion $R \subseteq R^\bullet$ making `(propSixCounterRel, propSixCounterRumsRel)` a proper
bi-frame on `Fin 4`. -/
theorem propSixCounterRel_subset_propSixCounterRumsRel :
    propSixCounterRel ⊆ propSixCounterRumsRel := Set.subset_union_left

/-- `propSixCounterRel` is transitive. -/
scoped instance isTrans_propSixCounterRel : propSixCounterRel.IsTrans :=
  ⟨fun _ _ _ hxy hyz ↦ mem_propSixCounterRel_iff.mpr
    ⟨(mem_propSixCounterRel_iff.mp hxy).1, (mem_propSixCounterRel_iff.mp hyz).2⟩⟩

/-- `propSixCounterRumsRel` is transitive. -/
scoped instance isTrans_propSixCounterRumsRel : propSixCounterRumsRel.IsTrans :=
  ⟨by
    intro x y z hxy hyz
    rcases mem_propSixCounterRumsRel_iff.mp hxy with ⟨hx1, hy23⟩ | ⟨_, rfl⟩
    · rcases mem_propSixCounterRumsRel_iff.mp hyz with ⟨_, hz23⟩ | ⟨rfl, _⟩
      · exact mem_propSixCounterRumsRel_iff.mpr (Or.inl ⟨hx1, hz23⟩)
      · rcases hy23 with h | h <;> exact absurd h (by decide)
    · rcases mem_propSixCounterRumsRel_iff.mp hyz with ⟨h1, _⟩ | ⟨h0, _⟩
      · exact absurd rfl h1
      · exact absurd h0 (by decide)⟩

/-- First-order contingency set of $\{0, 1, 2\} \subseteq \mathrm{Fin}\ 4$ under
`propSixCounterRel`: states $0$, $2$, and $3$ are contingent while state $1$ is not. -/
theorem contingent_propSixCounterRel :
    propSixCounterRel.contingent ({0, 1, 2} : Set (Fin 4)) = {0, 2, 3} := by
  ext x; rw [SetRel.mem_contingent_iff]; revert x; simp [Fin.forall_fin_succ, Fin.exists_fin_succ]

/-- First-order contingency set of $\{0, 1, 2\} \subseteq \mathrm{Fin}\ 4$ under the reflexive
closure `propSixCounterRel.reflClosure`: states $0$, $2$, and $3$ remain contingent while state $1$
remains non-contingent. -/
theorem contingent_reflClosure_propSixCounterRel :
    propSixCounterRel.reflClosure.contingent ({0, 1, 2} : Set (Fin 4)) = {0, 2, 3} := by
  ext x; rw [SetRel.mem_contingent_iff]; revert x; simp [Fin.forall_fin_succ, Fin.exists_fin_succ]

end PropSixCounterFrame

section CountermodelTheorems
universe u w
namespace IRIFormula
variable {K : Type u}

/-- For every propositional variable $p \in K$, $\mathit{I} p \to \mathit{I} p$ is valid over all
proper bi-frames. -/
theorem validOverProperBiFrames_ign_imp_ign (p : K) :
    ValidOverProperBiFrames.{u, w} ((var p).ign.imp (var p).ign) :=
  validOverProperBiFrames_iff.mpr fun _ _ _ _ _ _ _ ↦ satisfies_imp.mpr id

/-- On `(propSixCounterRel, propSixCounterRumsRel)`, the formula
$\mathit{I}^R p \to (\mathit{I}\mathit{I} p \lor \mathit{I}(\mathit{I} p \lor p))$ is invalid for
every $p \in K$. -/
theorem not_validOnBiFrame_propSixCounter_rumsIgn_imp_ign_ign_or (p : K) :
    ¬ ((var p).rumsIgn.imp ((var p).ign.ign.or ((var p).ign.or (var p)).ign)).ValidOnBiFrame
        propSixCounterRel propSixCounterRumsRel := by
  rw [validOnBiFrame_iff]; intro h
  let V : K → Set (Fin 4) := fun _ ↦ {0, 1, 2}
  have h0 := h V 0; rw [satisfies_imp, satisfies_or] at h0
  have hign_eq : ((var p).ign).truthSet propSixCounterRel propSixCounterRumsRel V =
      ({0, 2, 3} : Set (Fin 4)) := by
    rw [truthSet_ign, truthSet_var, contingent_propSixCounterRel]
  have hrums : (var p).rumsIgn.Satisfies
      propSixCounterRel propSixCounterRumsRel V 0 := by
    rw [satisfies_rumsIgn, satisfies_iff_mem_truthSet, hign_eq]
    refine ⟨by simp, 1, mem_propSixCounterRumsRel_iff.mpr (Or.inr ⟨rfl, rfl⟩), ?_⟩
    rw [satisfies_iff_mem_truthSet, hign_eq]; simp
  rcases h0 hrums with h₁ | h₂
  · obtain ⟨_, ⟨u, h0u, hu⟩⟩ := satisfies_ign.mp h₁
    rw [satisfies_iff_mem_truthSet, hign_eq] at hu
    rcases (mem_propSixCounterRel_iff.mp h0u).2 with rfl | rfl <;> simp at hu
  · obtain ⟨_, ⟨u, h0u, hu⟩⟩ := satisfies_ign.mp h₂
    rw [satisfies_or, satisfies_iff_mem_truthSet, hign_eq] at hu
    rcases (mem_propSixCounterRel_iff.mp h0u).2 with rfl | rfl <;> simp at hu

/-- For every variable $p \in K$,
$\mathit{I}^R p \to (\mathit{I}\mathit{I} p \lor \mathit{I}(\mathit{I} p \lor p))$ is not valid
over proper bi-frames in universe `w`. -/
theorem not_validOverProperBiFrames_rumsIgn_imp_ign_ign_or (p : K) :
    ¬ ValidOverProperBiFrames.{u, w}
        ((var p).rumsIgn.imp ((var p).ign.ign.or ((var p).ign.or (var p)).ign)) := by
  intro h
  have hframe := validOverProperBiFrames_iff.mp h (ULift.{w} (Fin 4))
    (relComap Equiv.ulift propSixCounterRel) (relComap Equiv.ulift propSixCounterRumsRel)
    (relComap_mono Equiv.ulift propSixCounterRel_subset_propSixCounterRumsRel)
  exact not_validOnBiFrame_propSixCounter_rumsIgn_imp_ign_ign_or p
    ((validOnBiFrame_equiv_iff _ _ _ _).mp hframe)

/-- When $K$ is nonempty, the rule from $\psi \to \mathit{I}\varphi$ to
$\mathit{I}^R\varphi \to (\mathit{I}\psi \lor \mathit{I}(\psi \lor \varphi))$ is not
validity-preserving over proper bi-frames ($R \subseteq R^\bullet$). -/
theorem not_forall_validOverProperBiFrames_rumsIgn_imp_ign_or [Nonempty K] :
    ¬ ∀ φ ψ : IRIFormula K, ValidOverProperBiFrames.{u, w} (ψ.imp φ.ign) →
        ValidOverProperBiFrames.{u, w} (φ.rumsIgn.imp (ψ.ign.or (ψ.or φ).ign)) :=
  let ⟨p⟩ := ‹Nonempty K›
  fun h ↦ not_validOverProperBiFrames_rumsIgn_imp_ign_ign_or p
    (h (var p) (var p).ign (validOverProperBiFrames_ign_imp_ign p))

/-- For every variable $p \in K$, the mixed ignorance instance
$(\mathit{I} p \land \mathit{I}(\mathit{I} p \lor p)) \to \mathit{I}^R p$ is not valid over
reverse-proper bi-frames ($R^\bullet \subseteq R$) in universe `w`. -/
theorem not_validOverRevProperBiFrames_ign_and_ign_or_imp_rumsIgn (p : K) :
    ¬ ValidOverRevProperBiFrames.{u, w}
        (((var p).ign.and ((var p).ign.or (var p)).ign).imp (var p).rumsIgn) := by
  intro h
  let R : SetRel (Fin 3) (Fin 3) := {(0, 1), (0, 2)}
  let Rb : SetRel (Fin 3) (Fin 3) := ∅
  let V : K → Set (Fin 3) := fun _ ↦ {1}
  have hframe := validOverRevProperBiFrames_iff.mp h (ULift.{w} (Fin 3))
    (relComap Equiv.ulift R) (relComap Equiv.ulift Rb)
    (relComap_mono Equiv.ulift (Set.empty_subset R))
  rw [validOnBiFrame_equiv_iff, validOnBiFrame_iff] at hframe
  have h0 := hframe V 0; rw [satisfies_imp, satisfies_and] at h0
  have hign0 : (var p).ign.Satisfies R Rb V 0 :=
    satisfies_ign.mpr ⟨⟨1, by simp [R], by simp [V]⟩, ⟨2, by simp [R], by simp [V]⟩⟩
  have hign_or0 : ((var p).ign.or (var p)).ign.Satisfies R Rb V 0 := by
    refine satisfies_ign.mpr ⟨⟨1, by simp [R], satisfies_or.mpr (Or.inr (by simp [V]))⟩,
      ⟨2, by simp [R], ?_⟩⟩
    rw [satisfies_or, not_or]; refine ⟨?_, by simp [V]⟩
    rintro ⟨⟨t, h2t, _⟩, _⟩; simp [R] at h2t
  have hrums0 := h0 ⟨hign0, hign_or0⟩
  rw [satisfies_iff_mem_truthSet, truthSet_rumsIgn] at hrums0; simp [Rb] at hrums0

/-- When $K$ is nonempty, the mixed ignorance schema
$(\mathit{I}\varphi \land \mathit{I}(\mathit{I}\varphi \lor \chi)) \to \mathit{I}^R\varphi$ is not
universally valid over reverse-proper bi-frames ($R^\bullet \subseteq R$). -/
theorem not_forall_validOverRevProperBiFrames_ign_and_ign_or_imp_rumsIgn [Nonempty K] :
    ¬ ∀ φ χ : IRIFormula K,
        ValidOverRevProperBiFrames.{u, w} ((φ.ign.and (φ.ign.or χ).ign).imp φ.rumsIgn) :=
  let ⟨p⟩ := ‹Nonempty K›
  fun h ↦ not_validOverRevProperBiFrames_ign_and_ign_or_imp_rumsIgn p (h (var p) (var p))

/-- Even when both $R$ and $R^\bullet$ are serial and $R^\bullet \subseteq R$, there exists a
pointed reverse-proper bi-model in every universe `w` satisfying
$\mathit{I} p \land \mathit{I}(\mathit{I} p \lor p)$ while refuting $\mathit{I}^R p$. -/
theorem exists_serial_revProper_not_satisfies_ign_and_ign_or_imp_rumsIgn (p : K) :
    ∃ (W : Type w) (_ : Nonempty W) (R Rb : SetRel W W) (V : K → Set W) (s : W),
      Rb ⊆ R ∧ R.IsSerial ∧ Rb.IsSerial ∧
        ((var p).ign.and ((var p).ign.or (var p)).ign).Satisfies R Rb V s ∧
        ¬ (var p).rumsIgn.Satisfies R Rb V s := by
  let R₀ : SetRel (Fin 3) (Fin 3) := {(0, 1), (0, 2), (1, 1), (1, 2), (2, 2)}
  let Rb₀ : SetRel (Fin 3) (Fin 3) := {(0, 1), (1, 1), (2, 2)}
  let V₀ : K → Set (Fin 3) := fun _ ↦ {1}
  have hsub₀ : Rb₀ ⊆ R₀ := by rintro ⟨x, y⟩ (h | h | h) <;> simp [R₀, h]
  have hser_b₀ : Rb₀.IsSerial := by
    rw [SetRel.isSerial_iff]; simp [Rb₀, Fin.forall_fin_succ, Fin.exists_fin_succ]
  have hser₀ : R₀.IsSerial :=
    SetRel.isSerial_iff.mpr fun x ↦
      let ⟨y, hxy⟩ := SetRel.isSerial_iff.mp hser_b₀ x; ⟨y, hsub₀ hxy⟩
  have hign0 : (var p).ign.Satisfies R₀ Rb₀ V₀ 0 :=
    satisfies_ign.mpr ⟨⟨1, by simp [R₀], by simp [V₀]⟩, ⟨2, by simp [R₀], by simp [V₀]⟩⟩
  have hign1 : (var p).ign.Satisfies R₀ Rb₀ V₀ 1 :=
    satisfies_ign.mpr ⟨⟨1, by simp [R₀], by simp [V₀]⟩, ⟨2, by simp [R₀], by simp [V₀]⟩⟩
  have hnign2 : ¬ (var p).ign.Satisfies R₀ Rb₀ V₀ 2 := by
    rintro ⟨⟨t, h2t, ht⟩, _⟩; have ht2 : t = 2 := by simpa [R₀] using h2t
    subst ht2; simp [V₀] at ht
  have hign_or0 : ((var p).ign.or (var p)).ign.Satisfies R₀ Rb₀ V₀ 0 := by
    refine satisfies_ign.mpr
      ⟨⟨1, by simp [R₀], satisfies_or.mpr (Or.inr (by simp [V₀]))⟩, ⟨2, by simp [R₀], ?_⟩⟩
    rw [satisfies_or, not_or]; exact ⟨hnign2, by simp [V₀]⟩
  have hnrums0 : ¬ (var p).rumsIgn.Satisfies R₀ Rb₀ V₀ 0 := by
    rw [satisfies_rumsIgn]; rintro ⟨_, t, h0t, hnt⟩
    have ht1 : t = 1 := by simpa [Rb₀] using h0t
    subst ht1; exact hnt hign1
  refine ⟨ULift.{w} (Fin 3), inferInstance, relComap Equiv.ulift R₀, relComap Equiv.ulift Rb₀,
    comapVal Equiv.ulift V₀, ULift.up 0, relComap_mono Equiv.ulift hsub₀,
    isSerial_relComap_equiv Equiv.ulift hser₀,
    isSerial_relComap_equiv Equiv.ulift hser_b₀, ?_, ?_⟩
  · rw [satisfies_equiv_iff]; exact satisfies_and.mpr ⟨hign0, hign_or0⟩
  · rw [satisfies_equiv_iff]; exact hnrums0

/-- For every variable $p \in K$, the mixed ignorance instance
$(\mathit{I} p \land \mathit{I}(\mathit{I} p \lor p)) \to \mathit{I}^R p$ fails to be valid over
serial reverse-proper bi-frames in universe `w`. -/
theorem not_forall_serial_revProper_validOnBiFrame_ign_and_ign_or_imp_rumsIgn (p : K) :
    ¬ ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W), Rb ⊆ R → R.IsSerial → Rb.IsSerial →
        (((var p).ign.and ((var p).ign.or (var p)).ign).imp (var p).rumsIgn).ValidOnBiFrame
          R Rb := by
  intro h
  obtain ⟨W, _, R, Rb, V, s, hsub, hser, hser_b, hsat, hnsat⟩ :=
    exists_serial_revProper_not_satisfies_ign_and_ign_or_imp_rumsIgn.{u, w} p
  exact hnsat (satisfies_imp.mp (h W R Rb hsub hser hser_b V s) hsat)

/-- For every variable $p \in K$, the mixed ignorance instance
$(\mathit{I} p \land \mathit{I}(\mathit{I} p \lor p)) \to \mathit{I}^R p$ fails to be valid over
reverse-proper bi-frames in universe `w` even when $R^\bullet$ is serial. -/
theorem not_forall_serial_revProper_validOnBiFrame_ign_and_ign_or_imp_rumsIgn_of_rbSerial (p : K) :
    ¬ ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W), Rb ⊆ R → Rb.IsSerial →
        (((var p).ign.and ((var p).ign.or (var p)).ign).imp (var p).rumsIgn).ValidOnBiFrame
          R Rb := by
  intro h
  obtain ⟨W, _, R, Rb, V, s, hsub, _, hser_b, hsat, hnsat⟩ :=
    exists_serial_revProper_not_satisfies_ign_and_ign_or_imp_rumsIgn.{u, w} p
  exact hnsat (satisfies_imp.mp (h W R Rb hsub hser_b V s) hsat)

end IRIFormula
end CountermodelTheorems
end BiRelationalCountermodels

section DeltaBisimulationUndefinability

section BisimulationHelpers
universe u w₁ w₂ w₁' w₂'
variable {K : Type u} {W₁ : Type w₁} {W₂ : Type w₂} {W₁' : Type w₁'} {W₂' : Type w₂'}

/-- Any cross-frame Kripke bisimulation between $(W_1, R_1, V_1)$ and $(W_2, R_2, V_2)$ remains a
cross-frame Kripke bisimulation between the reflexive closures $(W_1, R_1^{\mathrm{refl}}, V_1)$
and $(W_2, R_2^{\mathrm{refl}}, V_2)$. -/
theorem isBisimulationBetween_reflClosure {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁}
    {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂} {B : SetRel W₁ W₂}
    (hB : R₁.IsBisimulationBetween V₁ R₂ V₂ B) :
    R₁.reflClosure.IsBisimulationBetween V₁ R₂.reflClosure V₂ B := by
  rw [SetRel.isBisimulationBetween_iff]; intro w₁ w₂ hw
  refine ⟨hB.val_iff hw, fun w₁' hw₁ ↦ ?_, fun w₂' hw₂ ↦ ?_⟩
  · rcases SetRel.mem_reflClosure_iff.mp hw₁ with hw₁ | rfl
    · obtain ⟨w₂', hw₂', hm⟩ := hB.zig hw hw₁; exact ⟨w₂', SetRel.subset_reflClosure hw₂', hm⟩
    · exact ⟨w₂, SetRel.mem_reflClosure_iff.mpr (Or.inr rfl), hw⟩
  · rcases SetRel.mem_reflClosure_iff.mp hw₂ with hw₂ | rfl
    · obtain ⟨w₁', hw₁', hm⟩ := hB.zag hw hw₂; exact ⟨w₁', SetRel.subset_reflClosure hw₁', hm⟩
    · exact ⟨w₁, SetRel.mem_reflClosure_iff.mpr (Or.inr rfl), hw⟩

private lemma isBisimulationBetween_comap_equiv (e₁ : W₁' ≃ W₁) (e₂ : W₂' ≃ W₂)
    {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂}
    {B : SetRel W₁ W₂} (hB : R₁.IsBisimulationBetween V₁ R₂ V₂ B) :
    (relComap e₁ R₁).IsBisimulationBetween (comapVal e₁ V₁)
      (relComap e₂ R₂) (comapVal e₂ V₂) {q : W₁' × W₂' | (e₁ q.1, e₂ q.2) ∈ B} := by
  rw [SetRel.isBisimulationBetween_iff]; intro w₁ w₂ hw; simp only [Set.mem_ofPred_eq] at hw
  refine ⟨fun k ↦ by simp only [mem_comapVal_iff, hB.val_iff hw k],
    fun w₁' hw₁ ↦ ?_, fun w₂' hw₂ ↦ ?_⟩
  · obtain ⟨y₂, hy₂, hm⟩ := hB.zig hw (mem_relComap_iff.mp hw₁)
    exact ⟨e₂.symm y₂, by simpa using hy₂, by simpa using hm⟩
  · obtain ⟨y₁, hy₁, hm⟩ := hB.zag hw (mem_relComap_iff.mp hw₂)
    exact ⟨e₁.symm y₁, by simpa using hy₁, by simpa using hm⟩

end BisimulationHelpers

section UndefinabilityTheorems
universe u w
namespace IRIFormula

section DefinabilityPredicates
variable {K : Type u}

/-- Validity of $\varphi$ over all reflexive reverse-proper bi-frames ($R^\bullet \subseteq R$ with
both $R$ and $R^\bullet$ reflexive) on nonempty carriers in universe `w`. -/
@[expose] def ValidOverReflRevProperBiFrames (φ : IRIFormula K) : Prop :=
  ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W) [R.IsRefl] [Rb.IsRefl],
    Rb ⊆ R → φ.ValidOnBiFrame R Rb
lemma validOverReflRevProperBiFrames_def (φ : IRIFormula K) :
    ValidOverReflRevProperBiFrames.{u, w} φ =
      ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W) [R.IsRefl] [Rb.IsRefl],
        Rb ⊆ R → φ.ValidOnBiFrame R Rb := rfl
@[simp, grind =] theorem validOverReflRevProperBiFrames_iff {φ : IRIFormula K} :
    ValidOverReflRevProperBiFrames.{u, w} φ ↔
      ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W) [R.IsRefl] [Rb.IsRefl],
        Rb ⊆ R → φ.ValidOnBiFrame R Rb := Iff.rfl

/-- Non-vacuity of `ValidOverReflRevProperBiFrames`: no atomic variable $p \in K$ is valid over
all reflexive reverse-proper bi-frames in universe `w`. -/
theorem not_validOverReflRevProperBiFrames_var (p : K) :
    ¬ ValidOverReflRevProperBiFrames.{u, w} (var p) := by
  intro h
  let R : SetRel (ULift.{w} Unit) (ULift.{w} Unit) := (∅ : SetRel _ _).reflClosure
  have hs := validOverReflRevProperBiFrames_iff.mp h (ULift.{w} Unit)
    R R Set.Subset.rfl (fun _ ↦ ∅) (ULift.up ())
  exact satisfies_var.mp hs

/-- Definability of $\mathit{I}^R$ in $\mathcal{L}(\mathit{I})$ over proper bi-frames
($R \subseteq R^\bullet$) in universe `w`. -/
@[expose] def IsRumsIgnDefinableOverProper (K : Type u) : Prop :=
  ∃ D : ContingencyFormula K → ContingencyFormula K, ∀ φ : ContingencyFormula K,
    ValidOverProperBiFrames.{u, w} ((toIRIFormula φ).rumsIgn.iff (toIRIFormula (D φ)))
lemma isRumsIgnDefinableOverProper_def (K : Type u) :
    IsRumsIgnDefinableOverProper.{u, w} K =
      ∃ D : ContingencyFormula K → ContingencyFormula K, ∀ φ : ContingencyFormula K,
        ValidOverProperBiFrames.{u, w} ((toIRIFormula φ).rumsIgn.iff (toIRIFormula (D φ))) := rfl
@[simp, grind =] theorem isRumsIgnDefinableOverProper_iff :
    IsRumsIgnDefinableOverProper.{u, w} K ↔
      ∃ D : ContingencyFormula K → ContingencyFormula K, ∀ φ : ContingencyFormula K,
        ValidOverProperBiFrames.{u, w} ((toIRIFormula φ).rumsIgn.iff (toIRIFormula (D φ))) :=
  Iff.rfl

/-- Definability of $\mathit{I}^R$ in $\mathcal{L}(\mathit{I})$ over reflexive proper bi-frames
($R \subseteq R^\bullet$ with both $R$ and $R^\bullet$ reflexive) in universe `w`. -/
@[expose] def IsRumsIgnDefinableOverReflProper (K : Type u) : Prop :=
  ∃ D : ContingencyFormula K → ContingencyFormula K, ∀ φ : ContingencyFormula K,
    ValidOverReflProperBiFrames.{u, w} ((toIRIFormula φ).rumsIgn.iff (toIRIFormula (D φ)))
lemma isRumsIgnDefinableOverReflProper_def (K : Type u) :
    IsRumsIgnDefinableOverReflProper.{u, w} K =
      ∃ D : ContingencyFormula K → ContingencyFormula K, ∀ φ : ContingencyFormula K,
        ValidOverReflProperBiFrames.{u, w} ((toIRIFormula φ).rumsIgn.iff (toIRIFormula (D φ))) :=
  rfl
@[simp, grind =] theorem isRumsIgnDefinableOverReflProper_iff :
    IsRumsIgnDefinableOverReflProper.{u, w} K ↔
      ∃ D : ContingencyFormula K → ContingencyFormula K, ∀ φ : ContingencyFormula K,
        ValidOverReflProperBiFrames.{u, w} ((toIRIFormula φ).rumsIgn.iff (toIRIFormula (D φ))) :=
  Iff.rfl

/-- Definability of $\mathit{I}^R$ in $\mathcal{L}(\mathit{I})$ over reverse-proper bi-frames
($R^\bullet \subseteq R$) in universe `w`. -/
@[expose] def IsRumsIgnDefinableOverRevProper (K : Type u) : Prop :=
  ∃ D : ContingencyFormula K → ContingencyFormula K, ∀ φ : ContingencyFormula K,
    ValidOverRevProperBiFrames.{u, w} ((toIRIFormula φ).rumsIgn.iff (toIRIFormula (D φ)))
lemma isRumsIgnDefinableOverRevProper_def (K : Type u) :
    IsRumsIgnDefinableOverRevProper.{u, w} K =
      ∃ D : ContingencyFormula K → ContingencyFormula K, ∀ φ : ContingencyFormula K,
        ValidOverRevProperBiFrames.{u, w} ((toIRIFormula φ).rumsIgn.iff (toIRIFormula (D φ))) :=
  rfl
@[simp, grind =] theorem isRumsIgnDefinableOverRevProper_iff :
    IsRumsIgnDefinableOverRevProper.{u, w} K ↔
      ∃ D : ContingencyFormula K → ContingencyFormula K, ∀ φ : ContingencyFormula K,
        ValidOverRevProperBiFrames.{u, w} ((toIRIFormula φ).rumsIgn.iff (toIRIFormula (D φ))) :=
  Iff.rfl

/-- Definability of $\mathit{I}^R$ in $\mathcal{L}(\mathit{I})$ over reflexive reverse-proper
bi-frames ($R^\bullet \subseteq R$ with both $R$ and $R^\bullet$ reflexive) in universe `w`. -/
@[expose] def IsRumsIgnDefinableOverReflRevProper (K : Type u) : Prop :=
  ∃ D : ContingencyFormula K → ContingencyFormula K, ∀ φ : ContingencyFormula K,
    ValidOverReflRevProperBiFrames.{u, w} ((toIRIFormula φ).rumsIgn.iff (toIRIFormula (D φ)))
lemma isRumsIgnDefinableOverReflRevProper_def (K : Type u) :
    IsRumsIgnDefinableOverReflRevProper.{u, w} K =
      ∃ D : ContingencyFormula K → ContingencyFormula K, ∀ φ : ContingencyFormula K,
        ValidOverReflRevProperBiFrames.{u, w}
          ((toIRIFormula φ).rumsIgn.iff (toIRIFormula (D φ))) := rfl
@[simp, grind =] theorem isRumsIgnDefinableOverReflRevProper_iff :
    IsRumsIgnDefinableOverReflRevProper.{u, w} K ↔
      ∃ D : ContingencyFormula K → ContingencyFormula K, ∀ φ : ContingencyFormula K,
        ValidOverReflRevProperBiFrames.{u, w}
          ((toIRIFormula φ).rumsIgn.iff (toIRIFormula (D φ))) :=
  Iff.rfl

end DefinabilityPredicates

section GeneralUndefinabilityCriterion
universe w₁ w₂
variable {K : Type u} {W₁ : Type w₁} {W₂ : Type w₂}

/-- General $\Delta$-bisimulation undefinability criterion: if two pointed bi-models are
$\Delta$-bisimilar along their first accessibility relations yet disagree on $\mathit{I}^R\varphi$,
then no $\mathcal{L}(\mathit{I})$ formula $\psi$ can be equivalent to $\mathit{I}^R\varphi$ on both
underlying bi-frames. -/
theorem not_validOnBiFrame_rumsIgn_iff_of_deltaBisimilarBetween
    {R₁ Rb₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {s₁ : W₁}
    {R₂ Rb₂ : SetRel W₂ W₂} {V₂ : K → Set W₂} {s₂ : W₂} {φ : IRIFormula K}
    (hdelta : R₁.DeltaBisimilarBetween V₁ s₁ R₂ V₂ s₂)
    (h₁ : ¬ φ.rumsIgn.Satisfies R₁ Rb₁ V₁ s₁) (h₂ : φ.rumsIgn.Satisfies R₂ Rb₂ V₂ s₂)
    (ψ : ContingencyFormula K)
    (hv₁ : (φ.rumsIgn.iff (toIRIFormula ψ)).ValidOnBiFrame R₁ Rb₁)
    (hv₂ : (φ.rumsIgn.iff (toIRIFormula ψ)).ValidOnBiFrame R₂ Rb₂) : False :=
  h₁ ((satisfies_iff.mp (hv₁ V₁ s₁)).mpr
    ((deltaBisimilarBetween_satisfies_toIRIFormula_iff hdelta Rb₁ Rb₂ ψ).mpr
      ((satisfies_iff.mp (hv₂ V₂ s₂)).mp h₂)))

end GeneralUndefinabilityCriterion

section ProperUndefinability
variable {K : Type u}

private def propEightRel₁ : SetRel (Fin 4) (Fin 4) :=
  {(0, 1), (0, 2), (3, 1), (3, 2), (1, 1), (1, 2), (2, 1), (2, 2)}
private def propEightRumsRel₁ : SetRel (Fin 4) (Fin 4) := propEightRel₁ ∪ {(0, 3)}
private def propEightRel₂ : SetRel (Fin 4) (Fin 4) :=
  {(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2)}
private def propEightRumsRel₂ : SetRel (Fin 4) (Fin 4) := propEightRel₂ ∪ {(0, 3)}

private lemma mem_propEightRel₁_iff {x y : Fin 4} :
    (x, y) ∈ propEightRel₁ ↔ y = 1 ∨ y = 2 := by
  revert x y; simp [propEightRel₁, Fin.forall_fin_succ]

private lemma mem_propEightRel₂_iff {x y : Fin 4} :
    (x, y) ∈ propEightRel₂ ↔ x ≠ 3 ∧ (y = 1 ∨ y = 2) := by
  revert x y; simp [propEightRel₂, Fin.forall_fin_succ]

private lemma isBisimulationBetween_propEight (V : K → Set (Fin 4)) :
    propEightRel₁.IsBisimulationBetween V propEightRel₂ V
      ({(0, 0), (1, 1), (2, 2)} : SetRel (Fin 4) (Fin 4)) := by
  have hZ : ∀ x y : Fin 4,
      (x, y) ∈ ({(0, 0), (1, 1), (2, 2)} : SetRel (Fin 4) (Fin 4)) ↔ x = y ∧ x ≠ 3 := by
    simp [Fin.forall_fin_succ]
  rw [SetRel.isBisimulationBetween_iff]; intro w₁ w₂ hw
  obtain ⟨rfl, hw3⟩ := (hZ w₁ w₂).mp hw
  refine ⟨fun _ ↦ Iff.rfl, fun t₁ ht₁ ↦ ?_, fun t₂ ht₂ ↦ ?_⟩
  · have ht12 : t₁ = 1 ∨ t₁ = 2 := mem_propEightRel₁_iff.mp ht₁
    have ht3 : t₁ ≠ 3 := by rcases ht12 with rfl | rfl <;> decide
    exact ⟨t₁, mem_propEightRel₂_iff.mpr ⟨hw3, ht12⟩, (hZ t₁ t₁).mpr ⟨rfl, ht3⟩⟩
  · have ht12 : t₂ = 1 ∨ t₂ = 2 := (mem_propEightRel₂_iff.mp ht₂).2
    have ht3 : t₂ ≠ 3 := by rcases ht12 with rfl | rfl <;> decide
    exact ⟨t₂, mem_propEightRel₁_iff.mpr ht12, (hZ t₂ t₂).mpr ⟨rfl, ht3⟩⟩

private lemma not_satisfies_rumsIgn_of_propEightRel₁_subset {R Rb : SetRel (Fin 4) (Fin 4)}
    (h : propEightRel₁ ⊆ R) (p : K) (s : Fin 4) :
    ¬ (var p).rumsIgn.Satisfies R Rb (fun _ ↦ ({0, 1, 3} : Set (Fin 4))) s := by
  rw [satisfies_rumsIgn]; rintro ⟨_, t, _, hnt⟩
  exact hnt (satisfies_ign.mpr ⟨⟨1, h (mem_propEightRel₁_iff.mpr (Or.inl rfl)), by simp⟩,
    ⟨2, h (mem_propEightRel₁_iff.mpr (Or.inr rfl)), by simp⟩⟩)

/-- For every variable $p \in K$, there exist two pointed proper bi-models
($R_i \subseteq R_i^\bullet$) on a nonempty carrier in universe `w` that are $\Delta$-bisimilar
(hence agree on every $\mathcal{L}(\mathit{I})$ formula) yet disagree on $\mathit{I}^R p$. -/
theorem exists_proper_deltaBisimilarBetween_rumsIgn_sep (p : K) :
    ∃ (W : Type w) (_ : Nonempty W) (R₁ Rb₁ R₂ Rb₂ : SetRel W W) (V : K → Set W) (s : W),
      R₁ ⊆ Rb₁ ∧ R₂ ⊆ Rb₂ ∧ R₁.DeltaBisimilarBetween V s R₂ V s ∧
        (∀ ψ : ContingencyFormula K,
          (toIRIFormula ψ).Satisfies R₁ Rb₁ V s ↔ (toIRIFormula ψ).Satisfies R₂ Rb₂ V s) ∧
        ¬ (var p).rumsIgn.Satisfies R₁ Rb₁ V s ∧ (var p).rumsIgn.Satisfies R₂ Rb₂ V s := by
  let V₀ : K → Set (Fin 4) := fun _ ↦ {0, 1, 3}
  let e : ULift.{w} (Fin 4) ≃ Fin 4 := Equiv.ulift
  have hdelta := (isBisimulationBetween_comap_equiv e e
    (isBisimulationBetween_propEight V₀)).deltaBisimilarBetween
    (w₁ := ULift.up (0 : Fin 4)) (w₂ := ULift.up (0 : Fin 4)) (by simp [e])
  have hrums₂ : (var p).rumsIgn.Satisfies propEightRel₂ propEightRumsRel₂ V₀ 0 :=
    satisfies_rumsIgn.mpr ⟨satisfies_ign.mpr
      ⟨⟨1, mem_propEightRel₂_iff.mpr ⟨by decide, Or.inl rfl⟩, by simp [V₀]⟩,
       ⟨2, mem_propEightRel₂_iff.mpr ⟨by decide, Or.inr rfl⟩, by simp [V₀]⟩⟩,
      3, Set.mem_union_right _ (by simp),
      fun ⟨⟨_, h3t, _⟩, _⟩ ↦ absurd rfl (mem_propEightRel₂_iff.mp h3t).1⟩
  refine ⟨ULift.{w} (Fin 4), inferInstance, relComap e propEightRel₁,
    relComap e propEightRumsRel₁, relComap e propEightRel₂, relComap e propEightRumsRel₂,
    comapVal e V₀, ULift.up 0, relComap_mono e Set.subset_union_left,
    relComap_mono e Set.subset_union_left, hdelta,
    fun ψ ↦ deltaBisimilarBetween_satisfies_toIRIFormula_iff hdelta _ _ ψ,
    by rw [satisfies_equiv_iff]; exact not_satisfies_rumsIgn_of_propEightRel₁_subset le_rfl p 0,
    by rw [satisfies_equiv_iff]; exact hrums₂⟩

/-- Pointwise undefinability of $\mathit{I}^R p$ in $\mathcal{L}(\mathit{I})$ over proper bi-frames
($R \subseteq R^\bullet$) for any propositional variable $p \in K$. -/
theorem not_exists_validOverProperBiFrames_rumsIgn_var_iff (p : K) :
    ¬ ∃ ψ : ContingencyFormula K,
        ValidOverProperBiFrames.{u, w} ((var p).rumsIgn.iff (toIRIFormula ψ)) := by
  rintro ⟨ψ, hψ⟩
  obtain ⟨W, _, R₁, Rb₁, R₂, Rb₂, V, s, hsub₁, hsub₂, hdelta, _, h₁, h₂⟩ :=
    exists_proper_deltaBisimilarBetween_rumsIgn_sep.{u, w} p
  exact not_validOnBiFrame_rumsIgn_iff_of_deltaBisimilarBetween hdelta h₁ h₂ ψ
    (validOverProperBiFrames_iff.mp hψ W R₁ Rb₁ hsub₁)
    (validOverProperBiFrames_iff.mp hψ W R₂ Rb₂ hsub₂)

/-- When $K$ is nonempty, Rumsfeld ignorance $\mathit{I}^R$ is not definable in
$\mathcal{L}(\mathit{I})$ over proper bi-frames ($R \subseteq R^\bullet$) in universe `w`. -/
theorem not_isRumsIgnDefinableOverProper [Nonempty K] :
    ¬ IsRumsIgnDefinableOverProper.{u, w} K :=
  let ⟨p⟩ := ‹Nonempty K›
  fun ⟨D, hD⟩ ↦ not_exists_validOverProperBiFrames_rumsIgn_var_iff p ⟨D (.var p), hD (.var p)⟩

/-- For every variable $p \in K$, there exist two pointed reflexive proper bi-models
($R_i \subseteq R_i^\bullet$ with $R_i, R_i^\bullet$ reflexive) on a nonempty carrier in universe
`w` that are $\Delta$-bisimilar yet disagree on $\mathit{I}^R p$. -/
theorem exists_reflProper_deltaBisimilarBetween_rumsIgn_sep (p : K) :
    ∃ (W : Type w) (_ : Nonempty W) (R₁ Rb₁ R₂ Rb₂ : SetRel W W)
        (_ : R₁.IsRefl) (_ : Rb₁.IsRefl) (_ : R₂.IsRefl) (_ : Rb₂.IsRefl)
        (V : K → Set W) (s : W),
      R₁ ⊆ Rb₁ ∧ R₂ ⊆ Rb₂ ∧ R₁.DeltaBisimilarBetween V s R₂ V s ∧
        (∀ ψ : ContingencyFormula K,
          (toIRIFormula ψ).Satisfies R₁ Rb₁ V s ↔ (toIRIFormula ψ).Satisfies R₂ Rb₂ V s) ∧
        ¬ (var p).rumsIgn.Satisfies R₁ Rb₁ V s ∧ (var p).rumsIgn.Satisfies R₂ Rb₂ V s := by
  let V₀ : K → Set (Fin 4) := fun _ ↦ {0, 1, 3}
  let e : ULift.{w} (Fin 4) ≃ Fin 4 := Equiv.ulift
  have hdelta := (isBisimulationBetween_comap_equiv e e
    (isBisimulationBetween_reflClosure (isBisimulationBetween_propEight V₀))).deltaBisimilarBetween
    (w₁ := ULift.up (0 : Fin 4)) (w₂ := ULift.up (0 : Fin 4)) (by simp [e])
  have hrums₂ : (var p).rumsIgn.Satisfies
      propEightRel₂.reflClosure propEightRumsRel₂.reflClosure V₀ 0 := by
    rw [satisfies_rumsIgn]
    refine ⟨satisfies_ign.mpr
      ⟨⟨1, SetRel.subset_reflClosure (mem_propEightRel₂_iff.mpr ⟨by decide, Or.inl rfl⟩),
        by simp [V₀]⟩,
       ⟨2, SetRel.subset_reflClosure (mem_propEightRel₂_iff.mpr ⟨by decide, Or.inr rfl⟩),
        by simp [V₀]⟩⟩,
      3, SetRel.subset_reflClosure (Set.mem_union_right _ (by simp)), ?_⟩
    rintro ⟨_, ⟨u, h3u, hu⟩⟩
    rcases SetRel.mem_reflClosure_iff.mp h3u with h3u | rfl
    · exact absurd rfl (mem_propEightRel₂_iff.mp h3u).1
    · simp [V₀] at hu
  refine ⟨ULift.{w} (Fin 4), inferInstance, relComap e propEightRel₁.reflClosure,
    relComap e propEightRumsRel₁.reflClosure, relComap e propEightRel₂.reflClosure,
    relComap e propEightRumsRel₂.reflClosure, inferInstance, inferInstance, inferInstance,
    inferInstance, comapVal e V₀, ULift.up 0,
    relComap_mono e (SetRel.reflClosure_mono Set.subset_union_left),
    relComap_mono e (SetRel.reflClosure_mono Set.subset_union_left), hdelta,
    fun ψ ↦ deltaBisimilarBetween_satisfies_toIRIFormula_iff hdelta _ _ ψ,
    by rw [satisfies_equiv_iff]; exact
      not_satisfies_rumsIgn_of_propEightRel₁_subset SetRel.subset_reflClosure p 0,
    by rw [satisfies_equiv_iff]; exact hrums₂⟩

/-- Pointwise undefinability of $\mathit{I}^R p$ in $\mathcal{L}(\mathit{I})$ over reflexive proper
bi-frames for any propositional variable $p \in K$. -/
theorem not_exists_validOverReflProperBiFrames_rumsIgn_var_iff (p : K) :
    ¬ ∃ ψ : ContingencyFormula K,
        ValidOverReflProperBiFrames.{u, w} ((var p).rumsIgn.iff (toIRIFormula ψ)) := by
  rintro ⟨ψ, hψ⟩
  obtain ⟨W, _, R₁, Rb₁, R₂, Rb₂, _, _, _, _, V, s, hsub₁, hsub₂, hdelta, _, h₁, h₂⟩ :=
    exists_reflProper_deltaBisimilarBetween_rumsIgn_sep.{u, w} p
  exact not_validOnBiFrame_rumsIgn_iff_of_deltaBisimilarBetween hdelta h₁ h₂ ψ
    (validOverReflProperBiFrames_iff.mp hψ W R₁ Rb₁ hsub₁)
    (validOverReflProperBiFrames_iff.mp hψ W R₂ Rb₂ hsub₂)

/-- When $K$ is nonempty, Rumsfeld ignorance $\mathit{I}^R$ is not definable in
$\mathcal{L}(\mathit{I})$ over reflexive proper bi-frames in universe `w`. -/
theorem not_isRumsIgnDefinableOverReflProper [Nonempty K] :
    ¬ IsRumsIgnDefinableOverReflProper.{u, w} K :=
  let ⟨p⟩ := ‹Nonempty K›
  fun ⟨D, hD⟩ ↦ not_exists_validOverReflProperBiFrames_rumsIgn_var_iff p ⟨D (.var p), hD (.var p)⟩

end ProperUndefinability

section RevProperUndefinability
variable {K : Type u}

private def propNineRel : SetRel (Fin 3) (Fin 3) := {(0, 1), (0, 2)}
private def propNineRumsRel₂ : SetRel (Fin 3) (Fin 3) := {(0, 2)}
private lemma propNineRumsRel₂_subset : propNineRumsRel₂ ⊆ propNineRel := fun _ ↦ Or.inr

/-- For every variable $p \in K$, there exist two pointed reverse-proper bi-models
($R_i^\bullet \subseteq R_i$) on a nonempty carrier in universe `w` that are $\Delta$-bisimilar yet
disagree on $\mathit{I}^R p$. -/
theorem exists_revProper_deltaBisimilarBetween_rumsIgn_sep (p : K) :
    ∃ (W : Type w) (_ : Nonempty W) (R Rb₁ Rb₂ : SetRel W W) (V : K → Set W) (s : W),
      Rb₁ ⊆ R ∧ Rb₂ ⊆ R ∧ R.DeltaBisimilarBetween V s R V s ∧
        (∀ ψ : ContingencyFormula K,
          (toIRIFormula ψ).Satisfies R Rb₁ V s ↔ (toIRIFormula ψ).Satisfies R Rb₂ V s) ∧
        ¬ (var p).rumsIgn.Satisfies R Rb₁ V s ∧ (var p).rumsIgn.Satisfies R Rb₂ V s := by
  let V₀ : K → Set (Fin 3) := fun _ ↦ {0, 1}
  let e : ULift.{w} (Fin 3) ≃ Fin 3 := Equiv.ulift
  have hdelta := SetRel.DeltaBisimilarBetween.refl (relComap e propNineRel) (comapVal e V₀)
    (ULift.up 0)
  have hnrums₁ : ¬ (var p).rumsIgn.Satisfies propNineRel ∅ V₀ 0 := by
    rw [satisfies_iff_mem_truthSet, truthSet_rumsIgn]; simp
  have hrums₂ : (var p).rumsIgn.Satisfies propNineRel propNineRumsRel₂ V₀ 0 :=
    satisfies_rumsIgn.mpr ⟨satisfies_ign.mpr
      ⟨⟨1, by simp [propNineRel], by simp [V₀]⟩, ⟨2, by simp [propNineRel], by simp [V₀]⟩⟩,
      2, by simp [propNineRumsRel₂], fun ⟨⟨t, h2t, _⟩, _⟩ ↦ by simp [propNineRel] at h2t⟩
  refine ⟨ULift.{w} (Fin 3), inferInstance, relComap e propNineRel,
    relComap e (∅ : SetRel (Fin 3) (Fin 3)), relComap e propNineRumsRel₂, comapVal e V₀,
    ULift.up 0, relComap_mono e (Set.empty_subset _),
    relComap_mono e propNineRumsRel₂_subset, hdelta,
    fun ψ ↦ deltaBisimilarBetween_satisfies_toIRIFormula_iff hdelta _ _ ψ,
    by rw [satisfies_equiv_iff]; exact hnrums₁, by rw [satisfies_equiv_iff]; exact hrums₂⟩

/-- Pointwise undefinability of $\mathit{I}^R p$ in $\mathcal{L}(\mathit{I})$ over reverse-proper
bi-frames ($R^\bullet \subseteq R$) for any propositional variable $p \in K$. -/
theorem not_exists_validOverRevProperBiFrames_rumsIgn_var_iff (p : K) :
    ¬ ∃ ψ : ContingencyFormula K,
        ValidOverRevProperBiFrames.{u, w} ((var p).rumsIgn.iff (toIRIFormula ψ)) := by
  rintro ⟨ψ, hψ⟩
  obtain ⟨W, _, R, Rb₁, Rb₂, V, s, hsub₁, hsub₂, hdelta, _, h₁, h₂⟩ :=
    exists_revProper_deltaBisimilarBetween_rumsIgn_sep.{u, w} p
  exact not_validOnBiFrame_rumsIgn_iff_of_deltaBisimilarBetween hdelta h₁ h₂ ψ
    (validOverRevProperBiFrames_iff.mp hψ W R Rb₁ hsub₁)
    (validOverRevProperBiFrames_iff.mp hψ W R Rb₂ hsub₂)

/-- When $K$ is nonempty, $\mathit{I}^R$ is not definable in $\mathcal{L}(\mathit{I})$ over
reverse-proper bi-frames ($R^\bullet \subseteq R$) in universe `w`. -/
theorem not_isRumsIgnDefinableOverRevProper [Nonempty K] :
    ¬ IsRumsIgnDefinableOverRevProper.{u, w} K :=
  let ⟨p⟩ := ‹Nonempty K›
  fun ⟨D, hD⟩ ↦ not_exists_validOverRevProperBiFrames_rumsIgn_var_iff p ⟨D (.var p), hD (.var p)⟩

/-- For every variable $p \in K$, there exist two pointed reflexive reverse-proper bi-models
($R_i^\bullet \subseteq R_i$ with $R_i, R_i^\bullet$ reflexive) on a nonempty carrier in universe
`w` that are $\Delta$-bisimilar yet disagree on $\mathit{I}^R p$. -/
theorem exists_reflRevProper_deltaBisimilarBetween_rumsIgn_sep (p : K) :
    ∃ (W : Type w) (_ : Nonempty W) (R Rb₁ Rb₂ : SetRel W W)
        (_ : R.IsRefl) (_ : Rb₁.IsRefl) (_ : Rb₂.IsRefl) (V : K → Set W) (s : W),
      Rb₁ ⊆ R ∧ Rb₂ ⊆ R ∧ R.DeltaBisimilarBetween V s R V s ∧
        (∀ ψ : ContingencyFormula K,
          (toIRIFormula ψ).Satisfies R Rb₁ V s ↔ (toIRIFormula ψ).Satisfies R Rb₂ V s) ∧
        ¬ (var p).rumsIgn.Satisfies R Rb₁ V s ∧ (var p).rumsIgn.Satisfies R Rb₂ V s := by
  let V₀ : K → Set (Fin 3) := fun _ ↦ {0, 1}
  let e : ULift.{w} (Fin 3) ≃ Fin 3 := Equiv.ulift
  have hdelta := SetRel.DeltaBisimilarBetween.refl (relComap e propNineRel.reflClosure)
    (comapVal e V₀) (ULift.up 0)
  have hnrums₁ : ¬ (var p).rumsIgn.Satisfies
      propNineRel.reflClosure (∅ : SetRel (Fin 3) (Fin 3)).reflClosure V₀ 0 := by
    rw [satisfies_rumsIgn]; rintro ⟨hign0, t, h0t, hnt⟩
    rcases SetRel.mem_reflClosure_iff.mp h0t with h0t | rfl
    · exact False.elim h0t
    · exact hnt hign0
  have hrums₂ : (var p).rumsIgn.Satisfies
      propNineRel.reflClosure propNineRumsRel₂.reflClosure V₀ 0 := by
    refine satisfies_rumsIgn.mpr ⟨satisfies_ign.mpr
      ⟨⟨1, SetRel.subset_reflClosure (by simp [propNineRel]), by simp [V₀]⟩,
       ⟨2, SetRel.subset_reflClosure (by simp [propNineRel]), by simp [V₀]⟩⟩,
      2, SetRel.subset_reflClosure (by simp [propNineRumsRel₂]), fun ⟨⟨t, h2t, ht⟩, _⟩ ↦ ?_⟩
    rcases SetRel.mem_reflClosure_iff.mp h2t with h2t | rfl
    · simp [propNineRel] at h2t
    · simp [V₀] at ht
  refine ⟨ULift.{w} (Fin 3), inferInstance, relComap e propNineRel.reflClosure,
    relComap e (∅ : SetRel (Fin 3) (Fin 3)).reflClosure, relComap e propNineRumsRel₂.reflClosure,
    inferInstance, inferInstance, inferInstance, comapVal e V₀, ULift.up 0,
    relComap_mono e (SetRel.reflClosure_mono (Set.empty_subset _)),
    relComap_mono e (SetRel.reflClosure_mono propNineRumsRel₂_subset), hdelta,
    fun ψ ↦ deltaBisimilarBetween_satisfies_toIRIFormula_iff hdelta _ _ ψ,
    by rw [satisfies_equiv_iff]; exact hnrums₁, by rw [satisfies_equiv_iff]; exact hrums₂⟩

/-- Pointwise undefinability of $\mathit{I}^R p$ in $\mathcal{L}(\mathit{I})$ over reflexive
reverse-proper bi-frames for any propositional variable $p \in K$. -/
theorem not_exists_validOverReflRevProperBiFrames_rumsIgn_var_iff (p : K) :
    ¬ ∃ ψ : ContingencyFormula K,
        ValidOverReflRevProperBiFrames.{u, w} ((var p).rumsIgn.iff (toIRIFormula ψ)) := by
  rintro ⟨ψ, hψ⟩
  obtain ⟨W, _, R, Rb₁, Rb₂, _, _, _, V, s, hsub₁, hsub₂, hdelta, _, h₁, h₂⟩ :=
    exists_reflRevProper_deltaBisimilarBetween_rumsIgn_sep.{u, w} p
  exact not_validOnBiFrame_rumsIgn_iff_of_deltaBisimilarBetween hdelta h₁ h₂ ψ
    (validOverReflRevProperBiFrames_iff.mp hψ W R Rb₁ hsub₁)
    (validOverReflRevProperBiFrames_iff.mp hψ W R Rb₂ hsub₂)

/-- When $K$ is nonempty, $\mathit{I}^R$ is not definable in $\mathcal{L}(\mathit{I})$ over
reflexive reverse-proper bi-frames in universe `w`. -/
theorem not_isRumsIgnDefinableOverReflRevProper [Nonempty K] :
    ¬ IsRumsIgnDefinableOverReflRevProper.{u, w} K :=
  let ⟨p⟩ := ‹Nonempty K›
  fun ⟨D, hD⟩ ↦
    not_exists_validOverReflRevProperBiFrames_rumsIgn_var_iff p ⟨D (.var p), hD (.var p)⟩

end RevProperUndefinability
end IRIFormula
end UndefinabilityTheorems
end DeltaBisimulationUndefinability

end Papers.arxiv_2507_17776
