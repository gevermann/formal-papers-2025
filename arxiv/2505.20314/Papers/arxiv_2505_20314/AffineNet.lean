module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Augusto Rizzi Salvadori, "$Δ$-Nets:
   Interaction-Based System for Optimal Parallel $λ$-Reduction", arXiv:2505.20314,
   https://arxiv.org/abs/2505.20314. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20314.AffineStepDecay

import Cslib.Foundations.Relation.Confluence

/-!
# $\Delta A$-Nets: Confluence, Pure Canonicalization, Normalization, and Optimal Partial Order

This module assembles the complete metatheory of the affine $\Delta A$-Nets system
(Section 4, `main.tex:623-680`; Definition 2, `main.tex:847-849`) from the five-rule structural
preservation theorem `affRootedNet_of_deltaAStepWith`, the canonical-normal-form theorem
`affRootedNet_canonical_of_pureCanon_normal`, and unconditional strong normalization
(`terminating_deltaAStepQ`, `terminating_pureCanonAStepQ`, `terminating_optimalDeltaAStepQ`).

## Main definitions

- `psiA`: total pure canonicalizer $\Psi_A : \Delta_A^p \to \Delta_A^c$ via the four
  pure-canonicalization rules (`fanEra`, `eraAnn`, `fanDecay`, `fvarEra`), preserving the encoded
  $\lambda A$-term verbatim.
- `omegaA`: total canonicalizing normalizer $\Omega_A : \Delta_A^p \to \Delta_A^c$ via all five
  $\Delta A$-rules (Definition 2 for $S = A$, `main.tex:848`).

## Main results

- `properDeltaANet_exists_affRootedNet`: every proper $\Delta A$-net admits an `AffRootedNet`
  decomposition with `LiveNoEra`.
- `properDeltaANet_canonical_of_pureCanon_normal`: every `PureCanonAStepQ`-normal proper
  $\Delta A$-net is canonical (`CanonicalNet .A`).
- `normal_pureCanonAStepQ_phiQ`: every canonical $\Delta A$-net is `PureCanonAStepQ`-normal.
- `existsUnique_pureCanonA`, `psiA_reaches`, `psiA_normal`, `psiA_unique`, `psiA_idempotent`,
  `psiA_phiQ`, `range_phiInv_psiA`, `confluent_pureCanonAStepQ_on_proper`: complete metatheory of
  pure $\Delta A$-canonicalization.
- `existsUnique_normal_A`, `confluent_deltaAStepQ_on_proper`,
  `churchRosser_deltaAStepQ_on_proper`: confluence and Church–Rosser of full $\Delta A$-Nets on
  $\Delta_A^p$ (`main.tex:680`).
- `omegaA_reaches`, `omegaA_normal`, `omegaA_unique`, `omegaA_idempotent`, `omegaA_def2`:
  complete normalization and Definition 2 (`main.tex:848`) for $S = A$.
- `optimal_deltaA_reaches_omegaA`, `optimal_deltaA_normal_eq_omegaA`: completeness of the
  optimal partial order (`OptimalDeltaAStepQ`, `main.tex:680`).
-/

public section

namespace Papers.arxiv_2505_20314

open Cslib
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

universe u

/-! ### Well-Founded Existence of Normal Forms -/

private theorem exists_normal_of_terminating {α : Type*} {r : α → α → Prop}
    (ht : Relation.Terminating r) (x : α) :
    ∃ y : α, Relation.ReflTransGen r x y ∧ Relation.Normal r y := by
  classical
  refine WellFounded.induction
    (C := fun a ↦ ∃ y : α, Relation.ReflTransGen r a y ∧ Relation.Normal r y) ht x fun a ih ↦ ?_
  by_cases hred : ∃ b, r a b
  · obtain ⟨b, hab⟩ := hred
    obtain ⟨y, hby, hny⟩ := ih b hab
    exact ⟨y, Relation.ReflTransGen.head hab hby, hny⟩
  · exact ⟨a, Relation.ReflTransGen.refl, hred⟩

/-! ### Quotient-Level `AffRootedNet` Preservation -/

/-- Lift `affRootedNet_of_deltaAStepWith` across a single quotient step `DeltaAStepQ`. -/
theorem affRootedNet_of_deltaAStepQ {Var : Type u} {N N' : DeltaNet Var} {T : AffTerm Var}
    (h : AffRootedNet N T) (hlive : LiveNoEra T) (hstep : DeltaAStepQ (toNetQ N) (toNetQ N')) :
    ∃ T' : AffTerm Var,
      AffRootedNet N' T' ∧ LiveNoEra T' ∧
      (DirectBeta (liveTerm T) (liveTerm T') ∨ liveTerm T' = liveTerm T) := by
  obtain ⟨M₁, M₂, h1, h2, rk, hw⟩ := hstep
  obtain ⟨e₁⟩ := toNetQ_eq_iff.1 h1
  obtain ⟨e₂⟩ := toNetQ_eq_iff.1 h2
  have hM1 : AffRootedNet M₁ T := affRootedNet_of_netIso e₁ h
  obtain ⟨T', hM2, hl', hrel⟩ := affRootedNet_of_deltaAStepWith hM1 hlive hw
  refine ⟨T', affRootedNet_of_netIso e₂.symm hM2, hl', ?_⟩
  rcases hrel with ⟨_, hdb⟩ | heq
  · exact Or.inl hdb
  · exact Or.inr heq

/-- Lift `affRootedNet_of_deltaAStepWith` across a single pure-canonicalization step
`PureCanonAStepQ`, preserving `liveTerm` verbatim. -/
theorem affRootedNet_of_pureCanonAStepQ {Var : Type u} {N N' : DeltaNet Var} {T : AffTerm Var}
    (h : AffRootedNet N T) (hlive : LiveNoEra T)
    (hstep : PureCanonAStepQ (toNetQ N) (toNetQ N')) :
    ∃ T' : AffTerm Var,
      AffRootedNet N' T' ∧ LiveNoEra T' ∧ liveTerm T' = liveTerm T := by
  obtain ⟨M₁, M₂, h1, h2, rk, hne, hw⟩ := hstep
  obtain ⟨e₁⟩ := toNetQ_eq_iff.1 h1
  obtain ⟨e₂⟩ := toNetQ_eq_iff.1 h2
  have hM1 : AffRootedNet M₁ T := affRootedNet_of_netIso e₁ h
  obtain ⟨T', hM2, hl', hrel⟩ := affRootedNet_of_deltaAStepWith hM1 hlive hw
  refine ⟨T', affRootedNet_of_netIso e₂.symm hM2, hl', ?_⟩
  rcases hrel with ⟨hrk, _⟩ | heq
  · exact absurd hrk hne
  · exact heq

/-- Multi-step `AffRootedNet` preservation along `DeltaAStepQ`, with `liveTerm` advancing by
zero or more `Term.FullBeta` steps. -/
theorem affRootedNet_of_deltaAStepQ_steps {Var : Type u} [HasFresh Var]
    {q₁ q₂ : DeltaNetQ Var} (hsteps : Relation.ReflTransGen DeltaAStepQ q₁ q₂) :
    ∀ {N₁ : DeltaNet Var} {T₁ : AffTerm Var},
      q₁ = toNetQ N₁ → AffRootedNet N₁ T₁ → LiveNoEra T₁ →
      ∃ (N₂ : DeltaNet Var) (T₂ : AffTerm Var),
        q₂ = toNetQ N₂ ∧ AffRootedNet N₂ T₂ ∧ LiveNoEra T₂ ∧
        (liveTerm T₁) ↠βᶠ (liveTerm T₂) := by
  induction hsteps with
  | refl =>
    intro N₁ T₁ hq hroot hlive
    exact ⟨N₁, T₁, hq, hroot, hlive, Relation.ReflTransGen.refl⟩
  | @tail qm qn _ hstep ih =>
    intro N₁ T₁ hq hroot hlive
    obtain ⟨Nm, Tm, rfl, hrm, hlm, hbeta⟩ := ih hq hroot hlive
    obtain ⟨Nn, rfl⟩ := Quotient.exists_rep qn
    obtain ⟨Tn, hrn, hln, hrel⟩ := affRootedNet_of_deltaAStepQ hrm hlm hstep
    refine ⟨Nn, Tn, rfl, hrn, hln, ?_⟩
    rcases hrel with hdb | heq
    · obtain ⟨_, _, _, _, _, _, _, hnetm⟩ := hrm
      have hlc : (liveTerm Tm).LC := (Term.lcAt_iff_LC _).1 (affNet_liveTerm_inA hnetm hlm).2
      exact Relation.ReflTransGen.tail hbeta (fullBeta_of_directBeta hlc hdb)
    · rwa [heq]

/-- Multi-step `AffRootedNet` preservation along `PureCanonAStepQ`, preserving `liveTerm`
verbatim. -/
theorem affRootedNet_of_pureCanonAStepQ_steps {Var : Type u}
    {q₁ q₂ : DeltaNetQ Var} (hsteps : Relation.ReflTransGen PureCanonAStepQ q₁ q₂) :
    ∀ {N₁ : DeltaNet Var} {T₁ : AffTerm Var},
      q₁ = toNetQ N₁ → AffRootedNet N₁ T₁ → LiveNoEra T₁ →
      ∃ (N₂ : DeltaNet Var) (T₂ : AffTerm Var),
        q₂ = toNetQ N₂ ∧ AffRootedNet N₂ T₂ ∧ LiveNoEra T₂ ∧
        liveTerm T₂ = liveTerm T₁ := by
  induction hsteps with
  | refl =>
    intro N₁ T₁ hq hroot hlive
    exact ⟨N₁, T₁, hq, hroot, hlive, rfl⟩
  | @tail qm qn _ hstep ih =>
    intro N₁ T₁ hq hroot hlive
    obtain ⟨Nm, Tm, rfl, hrm, hlm, hlt⟩ := ih hq hroot hlive
    obtain ⟨Nn, rfl⟩ := Quotient.exists_rep qn
    obtain ⟨Tn, hrn, hln, hlt'⟩ := affRootedNet_of_pureCanonAStepQ hrm hlm hstep
    exact ⟨Nn, Tn, rfl, hrn, hln, hlt'.trans hlt⟩

/-- Every proper $\Delta A$-net has a representative admitting an `AffRootedNet` decomposition with
`LiveNoEra`. -/
theorem properDeltaANet_exists_affRootedNet {Var : Type u} [HasFresh Var]
    {q : DeltaNetQ Var} (h : ProperDeltaANet q) :
    ∃ (N : DeltaNet Var) (T : AffTerm Var),
      q = toNetQ N ∧ AffRootedNet N T ∧ LiveNoEra T := by
  obtain ⟨_, ⟨t, rfl⟩, hsteps⟩ := h
  obtain ⟨N, T, hq, hroot, hlive, _⟩ := affRootedNet_of_deltaAStepQ_steps hsteps
    rfl (affRootedNet_translateTerm_A t) (liveNoEra_toAffTerm t.term)
  exact ⟨N, T, hq, hroot, hlive⟩

/-- `ProperDeltaANet` is closed under `DeltaAStepQ` reductions. -/
theorem properDeltaANet_of_deltaAStepQ_steps {Var : Type u} [HasFresh Var]
    {q₁ q₂ : DeltaNetQ Var} (h : ProperDeltaANet q₁)
    (hsteps : Relation.ReflTransGen DeltaAStepQ q₁ q₂) : ProperDeltaANet q₂ := by
  obtain ⟨q₀, hc, h01⟩ := h
  exact ⟨q₀, hc, h01.trans hsteps⟩

/-- Every canonical $\Delta A$-net is a proper $\Delta A$-net. -/
theorem canonical_A_imp_properDeltaA {Var : Type u} [HasFresh Var]
    {q : DeltaNetQ Var} (h : CanonicalNet .A q) : ProperDeltaANet q :=
  ⟨q, h, Relation.ReflTransGen.refl⟩

/-! ### Normal-Form Transfers and Canonicity of Normal Proper $\Delta A$-Nets -/

/-- Normality under `PureCanonAStepQ` descends to concrete representatives. -/
theorem normal_pureCanonAStep_of_normal_Q {Var : Type u} {N : DeltaNet Var}
    (h : Relation.Normal PureCanonAStepQ (toNetQ N)) : Relation.Normal PureCanonAStep N := by
  rintro ⟨N', rk, hne, hw⟩
  exact h ⟨toNetQ N', N, N', rfl, rfl, rk, hne, hw⟩

/-- Normality under `DeltaAStepQ` implies normality under `PureCanonAStepQ`. -/
theorem normal_pureCanonAStepQ_of_normal_deltaAStepQ {Var : Type u} {q : DeltaNetQ Var}
    (h : Relation.Normal DeltaAStepQ q) : Relation.Normal PureCanonAStepQ q := by
  rintro ⟨q', hstep⟩
  exact h ⟨q', pureCanonAStepQ_imp_deltaAStepQ hstep⟩

/-- Normality under `DeltaAStepQ` implies normality under `CoreStepQ .A`. -/
theorem normal_coreStepQ_A_of_normal_deltaAStepQ {Var : Type u} {q : DeltaNetQ Var}
    (h : Relation.Normal DeltaAStepQ q) : Relation.Normal (CoreStepQ .A) q := by
  rintro ⟨q', hstep⟩
  exact h ⟨q', coreStepQ_A_imp_deltaAStepQ hstep⟩

/-- Every `PureCanonAStepQ`-normal proper $\Delta A$-net is canonical (`main.tex:679`). -/
theorem properDeltaANet_canonical_of_pureCanon_normal {Var : Type u} [HasFresh Var]
    {q : DeltaNetQ Var} (h : ProperDeltaANet q) (hnorm : Relation.Normal PureCanonAStepQ q) :
    CanonicalNet .A q := by
  obtain ⟨N, T, rfl, hroot, hlive⟩ := properDeltaANet_exists_affRootedNet h
  obtain ⟨hin, hphi⟩ := affRootedNet_canonical_of_pureCanon_normal hroot hlive
    (normal_pureCanonAStep_of_normal_Q hnorm)
  exact ⟨LambdaTerm.ofInLambda hin, hphi⟩

/-- Every `DeltaAStepQ`-normal proper $\Delta A$-net is canonical and encodes a $\beta$-normal
$\lambda A$-term. -/
theorem properDeltaANet_canonical_betaNormal_of_normal {Var : Type u} [HasFresh Var]
    {q : DeltaNetQ Var} (h : ProperDeltaANet q) (hnorm : Relation.Normal DeltaAStepQ q) :
    ∃ t : LambdaTerm .A Var, q = phiQ .A t ∧ BetaNormal t.term := by
  obtain ⟨t, ht⟩ := properDeltaANet_canonical_of_pureCanon_normal h
    (normal_pureCanonAStepQ_of_normal_deltaAStepQ hnorm)
  have hcore : Relation.Normal (CoreStepQ .A) (phiQ .A t) := by
    rw [← ht]; exact normal_coreStepQ_A_of_normal_deltaAStepQ hnorm
  exact ⟨t, ht, (normal_coreStepQ_phiQ_iff .A t).1 hcore⟩

private theorem affineMeasureQ_le_of_deltaAStepQ_steps {Var : Type u}
    {q₁ q₂ : DeltaNetQ Var} (h : Relation.ReflTransGen DeltaAStepQ q₁ q₂) :
    affineMeasureQ q₂ ≤ affineMeasureQ q₁ := by
  induction h with
  | refl => exact le_refl _
  | tail _ hstep ih => exact le_trans (Nat.le_of_lt (affineMeasureQ_lt_of_deltaAStepQ hstep)) ih

private theorem pureCanonAStepQ_steps_imp_deltaAStepQ_steps {Var : Type u}
    {q₁ q₂ : DeltaNetQ Var} (h : Relation.ReflTransGen PureCanonAStepQ q₁ q₂) :
    Relation.ReflTransGen DeltaAStepQ q₁ q₂ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (pureCanonAStepQ_imp_deltaAStepQ hstep)

/-- Every canonical $\Delta A$-net `phiQ .A t` is normal under pure canonicalization
`PureCanonAStepQ`. -/
theorem normal_pureCanonAStepQ_phiQ {Var : Type u} [HasFresh Var] (t : LambdaTerm .A Var) :
    Relation.Normal PureCanonAStepQ (phiQ .A t) := by
  rintro ⟨q₁, hstep⟩
  obtain ⟨q₂, h12, hnorm₂⟩ := exists_normal_of_terminating terminating_pureCanonAStepQ q₁
  have h02 : Relation.ReflTransGen PureCanonAStepQ (phiQ .A t) q₂ :=
    Relation.ReflTransGen.head hstep h12
  obtain ⟨N₂, T₂, rfl, hroot₂, hlive₂, hlt₂⟩ := affRootedNet_of_pureCanonAStepQ_steps h02
    rfl (affRootedNet_translateTerm_A t) (liveNoEra_toAffTerm t.term)
  obtain ⟨hin₂, hphi₂⟩ := affRootedNet_canonical_of_pureCanon_normal hroot₂ hlive₂
    (normal_pureCanonAStep_of_normal_Q hnorm₂)
  have hteq : LambdaTerm.ofInLambda hin₂ = t := by
    ext
    exact hlt₂.trans (liveTerm_toAffTerm t.term)
  rw [hteq] at hphi₂
  have hlt_meas : affineMeasureQ (toNetQ N₂) < affineMeasureQ (phiQ .A t) :=
    lt_of_le_of_lt (affineMeasureQ_le_of_deltaAStepQ_steps
      (pureCanonAStepQ_steps_imp_deltaAStepQ_steps h12))
      (affineMeasureQ_lt_of_deltaAStepQ (pureCanonAStepQ_imp_deltaAStepQ hstep))
  rw [hphi₂] at hlt_meas
  exact Nat.lt_irrefl _ hlt_meas

/-! ### Pure Canonicalization $\Psi_A : \Delta_A^p \to \Delta_A^c$ -/

/-- Every proper $\Delta A$-net reduces via `PureCanonAStepQ` to a unique normal canonical
$\Delta A$-net. -/
theorem existsUnique_pureCanonA {Var : Type u} [HasFresh Var]
    (q : { q : DeltaNetQ Var // ProperDeltaANet q }) :
    ∃! q' : { q : DeltaNetQ Var // CanonicalNet .A q },
      Relation.ReflTransGen PureCanonAStepQ q.1 q'.1 ∧ Relation.Normal PureCanonAStepQ q'.1 := by
  obtain ⟨N, T, hq, hroot, hlive⟩ := properDeltaANet_exists_affRootedNet q.2
  obtain ⟨q', hsteps, hnorm⟩ := exists_normal_of_terminating terminating_pureCanonAStepQ q.1
  obtain ⟨N', T', hq', hroot', hlive', hlt'⟩ :=
    affRootedNet_of_pureCanonAStepQ_steps hsteps hq hroot hlive
  obtain ⟨hin', hphi'⟩ := affRootedNet_canonical_of_pureCanon_normal hroot' hlive'
    (normal_pureCanonAStep_of_normal_Q (hq' ▸ hnorm))
  have hcan' : CanonicalNet .A q' := ⟨LambdaTerm.ofInLambda hin', hq'.trans hphi'⟩
  refine ⟨⟨q', hcan'⟩, ⟨hsteps, hnorm⟩, ?_⟩
  rintro ⟨q'', hcan''⟩ ⟨hs'', hn''⟩
  obtain ⟨N'', T'', hq'', hroot'', hlive'', hlt''⟩ :=
    affRootedNet_of_pureCanonAStepQ_steps hs'' hq hroot hlive
  obtain ⟨hin'', hphi''⟩ := affRootedNet_canonical_of_pureCanon_normal hroot'' hlive''
    (normal_pureCanonAStep_of_normal_Q (hq'' ▸ hn''))
  have hteq : LambdaTerm.ofInLambda hin'' = LambdaTerm.ofInLambda hin' := by
    ext
    exact hlt''.trans hlt'.symm
  apply Subtype.ext
  exact hq''.trans (hphi''.trans ((congrArg (phiQ .A) hteq).trans (hphi'.symm.trans hq'.symm)))

/-- Total pure canonicalizer $\Psi_A : \Delta_A^p \to \Delta_A^c$ performing only the four
pure-canonicalization rules (`fanEra`, `eraAnn`, `fanDecay`, `fvarEra`). -/
noncomputable def psiA {Var : Type u} [HasFresh Var]
    (q : { q : DeltaNetQ Var // ProperDeltaANet q }) :
    { q : DeltaNetQ Var // CanonicalNet .A q } :=
  Classical.choose (existsUnique_pureCanonA q)

/-- `psiA q` is reachable from `q` via `PureCanonAStepQ`. -/
theorem psiA_reaches {Var : Type u} [HasFresh Var]
    (q : { q : DeltaNetQ Var // ProperDeltaANet q }) :
    Relation.ReflTransGen PureCanonAStepQ q.1 (psiA q).1 :=
  (Classical.choose_spec (existsUnique_pureCanonA q)).1.1

/-- `psiA q` is normal under `PureCanonAStepQ`. -/
theorem psiA_normal {Var : Type u} [HasFresh Var]
    (q : { q : DeltaNetQ Var // ProperDeltaANet q }) :
    Relation.Normal PureCanonAStepQ (psiA q).1 :=
  (Classical.choose_spec (existsUnique_pureCanonA q)).1.2

/-- Uniqueness of `psiA q`: any `PureCanonAStepQ`-normal canonical net reachable from `q` equals
`psiA q`. -/
theorem psiA_unique {Var : Type u} [HasFresh Var]
    (q : { q : DeltaNetQ Var // ProperDeltaANet q })
    (q' : { q : DeltaNetQ Var // CanonicalNet .A q })
    (hr : Relation.ReflTransGen PureCanonAStepQ q.1 q'.1)
    (hn : Relation.Normal PureCanonAStepQ q'.1) : q' = psiA q :=
  (Classical.choose_spec (existsUnique_pureCanonA q)).2 q' ⟨hr, hn⟩

/-- `psiA` fixes every canonical $\Delta A$-net `phiQ .A t`. -/
theorem psiA_phiQ {Var : Type u} [HasFresh Var] (t : LambdaTerm .A Var) :
    psiA ⟨phiQ .A t, canonical_A_imp_properDeltaA ⟨t, rfl⟩⟩ = ⟨phiQ .A t, ⟨t, rfl⟩⟩ :=
  (psiA_unique _ ⟨phiQ .A t, ⟨t, rfl⟩⟩ Relation.ReflTransGen.refl
    (normal_pureCanonAStepQ_phiQ t)).symm

/-- Idempotence of `psiA`. -/
theorem psiA_idempotent {Var : Type u} [HasFresh Var]
    (q : { q : DeltaNetQ Var // ProperDeltaANet q }) :
    psiA ⟨(psiA q).1, canonical_A_imp_properDeltaA (psiA q).2⟩ = psiA q :=
  (psiA_unique _ (psiA q) Relation.ReflTransGen.refl (psiA_normal q)).symm

/-- Pure canonicalization $\Psi_A$ followed by $\phi_A^{-1}$ surjects onto all of $\Lambda_A$. -/
theorem range_phiInv_psiA {Var : Type u} [HasFresh Var] :
    Set.range (fun q : { q : DeltaNetQ Var // ProperDeltaANet q } ↦ phiInv .A (psiA q)) =
      Set.univ := by
  ext t
  simp only [Set.mem_range, Set.mem_univ, iff_true]
  refine ⟨⟨phiQ .A t, canonical_A_imp_properDeltaA ⟨t, rfl⟩⟩, ?_⟩
  rw [psiA_phiQ]
  exact phiQ_injective .A (phiQ_phiInv .A ⟨phiQ .A t, ⟨t, rfl⟩⟩)

/-- Confluence of `PureCanonAStepQ` restricted to proper $\Delta A$-nets. -/
theorem confluent_pureCanonAStepQ_on_proper {Var : Type u} [HasFresh Var] :
    Relation.Confluent (fun q₁ q₂ : { q : DeltaNetQ Var // ProperDeltaANet q } ↦
      PureCanonAStepQ q₁.1 q₂.1) := by
  have hlift : ∀ {a b : { q : DeltaNetQ Var // ProperDeltaANet q }},
      Relation.ReflTransGen (fun q₁ q₂ : { q : DeltaNetQ Var // ProperDeltaANet q } ↦
        PureCanonAStepQ q₁.1 q₂.1) a b → Relation.ReflTransGen PureCanonAStepQ a.1 b.1 := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact Relation.ReflTransGen.tail ih hs
  have hdown : ∀ {a : { q : DeltaNetQ Var // ProperDeltaANet q }} {u : DeltaNetQ Var},
      Relation.ReflTransGen PureCanonAStepQ a.1 u →
      ∃ b : { q : DeltaNetQ Var // ProperDeltaANet q }, b.1 = u ∧
        Relation.ReflTransGen (fun q₁ q₂ : { q : DeltaNetQ Var // ProperDeltaANet q } ↦
          PureCanonAStepQ q₁.1 q₂.1) a b := by
    intro a u h
    induction h with
    | refl => exact ⟨a, rfl, Relation.ReflTransGen.refl⟩
    | @tail x y _ hxy ih =>
      obtain ⟨b, rfl, hab⟩ := ih
      have hy : ProperDeltaANet y :=
        properDeltaANet_of_deltaAStepQ_steps b.2
          (Relation.ReflTransGen.single (pureCanonAStepQ_imp_deltaAStepQ hxy))
      exact ⟨⟨y, hy⟩, rfl, Relation.ReflTransGen.tail hab hxy⟩
  intro q q₁ q₂ hq1 hq2
  have h1 : psiA q₁ = psiA q :=
    psiA_unique q (psiA q₁) ((hlift hq1).trans (psiA_reaches q₁)) (psiA_normal q₁)
  have h2 : psiA q₂ = psiA q :=
    psiA_unique q (psiA q₂) ((hlift hq2).trans (psiA_reaches q₂)) (psiA_normal q₂)
  obtain ⟨w₁, hw₁, hr₁⟩ := hdown (psiA_reaches q₁)
  obtain ⟨w₂, hw₂, hr₂⟩ := hdown (psiA_reaches q₂)
  have hweq : w₁ = w₂ := Subtype.ext (hw₁.trans ((congrArg Subtype.val (h1.trans h2.symm)).trans
    hw₂.symm))
  exact ⟨w₁, hr₁, hweq ▸ hr₂⟩

/-! ### Full $\Delta A$-Normalization $\Omega_A$, Confluence, Church–Rosser, and Optimal Order -/

/-- Every proper $\Delta A$-net reduces via `DeltaAStepQ` to a unique normal canonical
$\Delta A$-net (`main.tex:680, 848`). -/
theorem existsUnique_normal_A {Var : Type u} [HasFresh Var]
    (q : { q : DeltaNetQ Var // ProperDeltaANet q }) :
    ∃! q' : { q : DeltaNetQ Var // CanonicalNet .A q },
      Relation.ReflTransGen DeltaAStepQ q.1 q'.1 ∧ Relation.Normal DeltaAStepQ q'.1 := by
  obtain ⟨N, T, hq, hroot, hlive⟩ := properDeltaANet_exists_affRootedNet q.2
  obtain ⟨q', hsteps, hnorm⟩ := exists_normal_of_terminating terminating_deltaAStepQ q.1
  have hprop' : ProperDeltaANet q' := properDeltaANet_of_deltaAStepQ_steps q.2 hsteps
  obtain ⟨t', hq't', hbn'⟩ := properDeltaANet_canonical_betaNormal_of_normal hprop' hnorm
  obtain ⟨N', T', hq'N', hroot', hlive', hbeta'⟩ :=
    affRootedNet_of_deltaAStepQ_steps hsteps hq hroot hlive
  obtain ⟨hin', hphi'⟩ := affRootedNet_canonical_of_pureCanon_normal hroot' hlive'
    (normal_pureCanonAStep_of_normal_Q (hq'N' ▸ normal_pureCanonAStepQ_of_normal_deltaAStepQ hnorm))
  have ht'_eq : t' = LambdaTerm.ofInLambda hin' :=
    phiQ_injective .A (hq't'.symm.trans (hq'N'.trans hphi'))
  have hT_in : InLambda .A (liveTerm T) := by
    obtain ⟨_, _, _, _, _, _, _, hnet⟩ := hroot
    have ⟨hA, hlc⟩ := affNet_liveTerm_inA hnet hlive
    exact ⟨(Term.lcAt_iff_LC _).1 hlc, hA⟩
  let t₀ : LambdaTerm .A Var := LambdaTerm.ofInLambda hT_in
  have ht'_nf : t₀.term ↠βᶠ t'.term ∧ BetaNormal t'.term :=
    ⟨by simpa [t₀, ht'_eq] using hbeta', hbn'⟩
  refine ⟨⟨q', ⟨t', hq't'⟩⟩, ⟨hsteps, hnorm⟩, ?_⟩
  rintro ⟨q'', hcan''⟩ ⟨hs'', hn''⟩
  have hprop'' : ProperDeltaANet q'' := properDeltaANet_of_deltaAStepQ_steps q.2 hs''
  obtain ⟨t'', hq''t'', hbn''⟩ := properDeltaANet_canonical_betaNormal_of_normal hprop'' hn''
  obtain ⟨N'', T'', hq''N'', hroot'', hlive'', hbeta''⟩ :=
    affRootedNet_of_deltaAStepQ_steps hs'' hq hroot hlive
  obtain ⟨hin'', hphi''⟩ := affRootedNet_canonical_of_pureCanon_normal hroot'' hlive''
    (normal_pureCanonAStep_of_normal_Q
      (hq''N'' ▸ normal_pureCanonAStepQ_of_normal_deltaAStepQ hn''))
  have ht''_eq : t'' = LambdaTerm.ofInLambda hin'' :=
    phiQ_injective .A (hq''t''.symm.trans (hq''N''.trans hphi''))
  have ht''_nf : t₀.term ↠βᶠ t''.term ∧ BetaNormal t''.term :=
    ⟨by simpa [t₀, ht''_eq] using hbeta'', hbn''⟩
  obtain ⟨nf, _, honly⟩ := existsUnique_betaNormal_A t₀
  have hEq : t'' = t' := (honly t'' ht''_nf).trans (honly t' ht'_nf).symm
  apply Subtype.ext
  exact hq''t''.trans ((congrArg (phiQ .A) hEq).trans hq't'.symm)

/-- Total canonicalizing normalizer $\Omega_A : \Delta_A^p \to \Delta_A^c$
(Definition 2 for $S = A$, `main.tex:848`). -/
noncomputable def omegaA {Var : Type u} [HasFresh Var]
    (q : { q : DeltaNetQ Var // ProperDeltaANet q }) :
    { q : DeltaNetQ Var // CanonicalNet .A q } :=
  Classical.choose (existsUnique_normal_A q)

/-- `omegaA q` is reachable from `q` via $\Delta A$-reductions. -/
theorem omegaA_reaches {Var : Type u} [HasFresh Var]
    (q : { q : DeltaNetQ Var // ProperDeltaANet q }) :
    Relation.ReflTransGen DeltaAStepQ q.1 (omegaA q).1 :=
  (Classical.choose_spec (existsUnique_normal_A q)).1.1

/-- `omegaA q` is normal under $\Delta A$-reductions. -/
theorem omegaA_normal {Var : Type u} [HasFresh Var]
    (q : { q : DeltaNetQ Var // ProperDeltaANet q }) :
    Relation.Normal DeltaAStepQ (omegaA q).1 :=
  (Classical.choose_spec (existsUnique_normal_A q)).1.2

/-- Uniqueness of `omegaA q`: any `DeltaAStepQ`-normal canonical net reachable from `q` equals
`omegaA q`. -/
theorem omegaA_unique {Var : Type u} [HasFresh Var]
    (q : { q : DeltaNetQ Var // ProperDeltaANet q })
    (q' : { q : DeltaNetQ Var // CanonicalNet .A q })
    (hr : Relation.ReflTransGen DeltaAStepQ q.1 q'.1)
    (hn : Relation.Normal DeltaAStepQ q'.1) : q' = omegaA q :=
  (Classical.choose_spec (existsUnique_normal_A q)).2 q' ⟨hr, hn⟩

/-- Idempotence of $\Omega_A$ (`main.tex:852`). -/
theorem omegaA_idempotent {Var : Type u} [HasFresh Var]
    (q : { q : DeltaNetQ Var // ProperDeltaANet q }) :
    omegaA ⟨(omegaA q).1, canonical_A_imp_properDeltaA (omegaA q).2⟩ = omegaA q :=
  (omegaA_unique _ (omegaA q) Relation.ReflTransGen.refl (omegaA_normal q)).symm

/-- Confluence of full $\Delta A$-Nets (`DeltaAStepQ`) on $\Delta_A^p$ (`main.tex:680`). -/
theorem confluent_deltaAStepQ_on_proper {Var : Type u} [HasFresh Var] :
    Relation.Confluent (fun q₁ q₂ : { q : DeltaNetQ Var // ProperDeltaANet q } ↦
      DeltaAStepQ q₁.1 q₂.1) := by
  have hlift : ∀ {a b : { q : DeltaNetQ Var // ProperDeltaANet q }},
      Relation.ReflTransGen (fun q₁ q₂ : { q : DeltaNetQ Var // ProperDeltaANet q } ↦
        DeltaAStepQ q₁.1 q₂.1) a b → Relation.ReflTransGen DeltaAStepQ a.1 b.1 := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact Relation.ReflTransGen.tail ih hs
  have hdown : ∀ {a : { q : DeltaNetQ Var // ProperDeltaANet q }} {u : DeltaNetQ Var},
      Relation.ReflTransGen DeltaAStepQ a.1 u →
      ∃ b : { q : DeltaNetQ Var // ProperDeltaANet q }, b.1 = u ∧
        Relation.ReflTransGen (fun q₁ q₂ : { q : DeltaNetQ Var // ProperDeltaANet q } ↦
          DeltaAStepQ q₁.1 q₂.1) a b := by
    intro a u h
    induction h with
    | refl => exact ⟨a, rfl, Relation.ReflTransGen.refl⟩
    | @tail x y _ hxy ih =>
      obtain ⟨b, rfl, hab⟩ := ih
      exact ⟨⟨y, properDeltaANet_of_deltaAStepQ_steps b.2 (Relation.ReflTransGen.single hxy)⟩,
        rfl, Relation.ReflTransGen.tail hab hxy⟩
  intro q q₁ q₂ hq1 hq2
  have h1 : omegaA q₁ = omegaA q :=
    omegaA_unique q (omegaA q₁) ((hlift hq1).trans (omegaA_reaches q₁)) (omegaA_normal q₁)
  have h2 : omegaA q₂ = omegaA q :=
    omegaA_unique q (omegaA q₂) ((hlift hq2).trans (omegaA_reaches q₂)) (omegaA_normal q₂)
  obtain ⟨w₁, hw₁, hr₁⟩ := hdown (omegaA_reaches q₁)
  obtain ⟨w₂, hw₂, hr₂⟩ := hdown (omegaA_reaches q₂)
  have hweq : w₁ = w₂ := Subtype.ext (hw₁.trans ((congrArg Subtype.val (h1.trans h2.symm)).trans
    hw₂.symm))
  exact ⟨w₁, hr₁, hweq ▸ hr₂⟩

/-- Church–Rosser property of full $\Delta A$-Nets on $\Delta_A^p$ (`main.tex:680`). -/
theorem churchRosser_deltaAStepQ_on_proper {Var : Type u} [HasFresh Var] :
    Relation.ChurchRosser (fun q₁ q₂ : { q : DeltaNetQ Var // ProperDeltaANet q } ↦
      DeltaAStepQ q₁.1 q₂.1) :=
  (Relation.confluent_iff_churchRosser).1 confluent_deltaAStepQ_on_proper

/-- Definition 2 (`main.tex:848`) for $S = A$: every $t \in \Lambda_A$ $\beta$-reduces to the
normal form $\phi_A^{-1}(\Omega_A(\phi_A(t)))$. -/
theorem omegaA_def2 {Var : Type u} [HasFresh Var] (t : LambdaTerm .A Var) :
    let nf := phiInv .A (omegaA ⟨phiQ .A t, canonical_A_imp_properDeltaA ⟨t, rfl⟩⟩)
    t.term ↠βᶠ nf.term ∧ BetaNormal nf.term := by
  intro nf
  set q₀ : { q : DeltaNetQ Var // ProperDeltaANet q } :=
    ⟨phiQ .A t, canonical_A_imp_properDeltaA ⟨t, rfl⟩⟩
  have hphi : phiQ .A nf = (omegaA q₀).1 := phiQ_phiInv .A (omegaA q₀)
  have hsteps : Relation.ReflTransGen DeltaAStepQ (phiQ .A t) (omegaA q₀).1 := omegaA_reaches q₀
  have hnorm : Relation.Normal DeltaAStepQ (omegaA q₀).1 := omegaA_normal q₀
  obtain ⟨N', T', hq', hroot', hlive', hbeta'⟩ := affRootedNet_of_deltaAStepQ_steps hsteps
    rfl (affRootedNet_translateTerm_A t) (liveNoEra_toAffTerm t.term)
  obtain ⟨hin', hphi'⟩ := affRootedNet_canonical_of_pureCanon_normal hroot' hlive'
    (normal_pureCanonAStep_of_normal_Q (hq' ▸ normal_pureCanonAStepQ_of_normal_deltaAStepQ hnorm))
  have hnf_eq : nf = LambdaTerm.ofInLambda hin' :=
    phiQ_injective .A (hphi.trans (hq'.trans hphi'))
  have hcore : Relation.Normal (CoreStepQ .A) (phiQ .A nf) := by
    rw [hphi]; exact normal_coreStepQ_A_of_normal_deltaAStepQ hnorm
  refine ⟨?_, (normal_coreStepQ_phiQ_iff .A nf).1 hcore⟩
  rw [liveTerm_toAffTerm] at hbeta'
  simpa [hnf_eq] using hbeta'

private theorem optimalDeltaAStepQ_steps_imp_deltaAStepQ_steps {Var : Type u}
    {q₁ q₂ : DeltaNetQ Var} (h : Relation.ReflTransGen OptimalDeltaAStepQ q₁ q₂) :
    Relation.ReflTransGen DeltaAStepQ q₁ q₂ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail ih (optimalDeltaAStepQ_imp_deltaAStepQ hstep)

/-- Completeness of the optimal partial order on $\Delta A$-Nets (`main.tex:680`): any
`OptimalDeltaAStepQ`-normal form reachable from a proper $\Delta A$-net `q` equals `omegaA q`. -/
theorem optimal_deltaA_normal_eq_omegaA {Var : Type u} [HasFresh Var]
    (q : { q : DeltaNetQ Var // ProperDeltaANet q }) {q' : DeltaNetQ Var}
    (hr : Relation.ReflTransGen OptimalDeltaAStepQ q.1 q')
    (hn : Relation.Normal OptimalDeltaAStepQ q') : q' = (omegaA q).1 := by
  have hrA := optimalDeltaAStepQ_steps_imp_deltaAStepQ_steps hr
  have hnA := normal_optimalDeltaAStepQ_iff.1 hn
  have hcan := properDeltaANet_canonical_of_pureCanon_normal
    (properDeltaANet_of_deltaAStepQ_steps q.2 hrA)
      (normal_pureCanonAStepQ_of_normal_deltaAStepQ hnA)
  exact congrArg Subtype.val (omegaA_unique q ⟨q', hcan⟩ hrA hnA)

/-- Every proper $\Delta A$-net reaches `omegaA q` via the optimal partial-order reduction
`OptimalDeltaAStepQ` (`main.tex:680`). -/
theorem optimal_deltaA_reaches_omegaA {Var : Type u} [HasFresh Var]
    (q : { q : DeltaNetQ Var // ProperDeltaANet q }) :
    Relation.ReflTransGen OptimalDeltaAStepQ q.1 (omegaA q).1 ∧
      Relation.Normal OptimalDeltaAStepQ (omegaA q).1 := by
  obtain ⟨q', hr, hn⟩ := exists_normal_of_terminating terminating_optimalDeltaAStepQ q.1
  have hEq : q' = (omegaA q).1 := optimal_deltaA_normal_eq_omegaA q hr hn
  subst hEq
  exact ⟨hr, hn⟩

end Papers.arxiv_2505_20314

end
