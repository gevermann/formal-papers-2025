module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janez Ignacij Jereb, Alex Simpson, "Safety,
   Relative Tightness and the Probabilistic Frame Rule", arXiv:2506.01626,
   https://arxiv.org/abs/2506.01626, DOI: https://doi.org/10.46298/entics.16743. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01626.Assertions
public import Papers.arxiv_2506_01626.ExecutionPaths
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Specifications, Relative Tightness, and Soundness of the Probabilistic Frame Rule

Formalization of Sections 5 and 6 (`section:specifications`, `section:frame`) of Jereb & Simpson,
*Safety, Relative Tightness and the Probabilistic Frame Rule* (`arXiv:2506.01626`).

## Main definitions

* `RandomConfig.FaultFree`, `RandomConfig.Terminating`: fault-freeness and almost sure
  termination for random configurations `C, Σ` (Section 5).
* `termSampleSpace`, `termProj`, `termRandomState`: termination sample space `Ω_{C, Σ}`,
  projection morphism `q_{C, Σ} : Ω_{C, Σ} ↠ Ω`, and termination random state `T_{C, Σ}`.
* `PartiallyCorrect`: Definition 1 (`definition:partial-correctness`) with built-in safety.
* `TotallyCorrect`: Definition 2 (total correctness).

## Main results

* `TotallyCorrect.partiallyCorrect`: every totally correct specification is partially correct.
* `mv_random`: Lemma 2 (`lemma:MV-random`).
* `relative_tightness`: Theorem 1 (`theorem:independence`, Eq. 15 / `eqn:relative-tightness`).
* `frame_rule_partial`, `frame_rule_total`: Corollary 1 (`corollary:frame`), plus semantic-MV
  generalizations (`frame_rule_partial_of_semantic_mv`, `frame_rule_total_of_semantic_mv`).
-/

public section

namespace Papers.arxiv_2506_01626

open scoped ENNReal

universe u

/-! ### Random configurations, termination sample space, and specifications (Section 5) -/

namespace RandomConfig

variable {Var : Type u} {L : ExprSignature Var}

/-- A random configuration `C, S` is fault-free if `Pr[C, S is fault-free] = 1` (Section 5). -/
def FaultFree (c : Cmd L) (Ω : SampleSpace.{u}) (S : Ω → State Var) : Prop :=
  eventProb Ω (fun ω ↦ Papers.arxiv_2506_01626.FaultFree c (S ω)) = 1

/-- Equivalent pointwise characterization of random-configuration fault-freeness (Footnote 3). -/
theorem faultFree_iff_forall (c : Cmd L) (Ω : SampleSpace.{u}) (S : Ω → State Var) :
    FaultFree c Ω S ↔ ∀ ω : Ω, Papers.arxiv_2506_01626.FaultFree c (S ω) :=
  eventProb_eq_one_iff Ω _

/-- A random configuration `C, S` is terminating if `Pr[C, S is terminating] = 1` (Section 5). -/
def Terminating (c : Cmd L) (Ω : SampleSpace.{u}) (S : Ω → State Var) : Prop :=
  eventProb Ω (fun ω ↦ Papers.arxiv_2506_01626.Terminating c (S ω)) = 1

/-- Equivalent pointwise characterization of random-configuration termination. -/
theorem terminating_iff_forall (c : Cmd L) (Ω : SampleSpace.{u}) (S : Ω → State Var) :
    Terminating c Ω S ↔ ∀ ω : Ω, Papers.arxiv_2506_01626.Terminating c (S ω) :=
  eventProb_eq_one_iff Ω _

/-- Every terminating random configuration is fault-free. -/
theorem Terminating.faultFree {c : Cmd L} {Ω : SampleSpace.{u}} {S : Ω → State Var}
    (h : Terminating c Ω S) : FaultFree c Ω S := by
  rw [faultFree_iff_forall]
  intro ω
  exact ((terminating_iff_forall c Ω S).mp h ω).faultFree

end RandomConfig

/-- The termination sample space `Ω_{C, S} := {(ω, π) | ω ∈ Ω, π ∈ TP_{C, S(ω)}}` with
distribution `p_{Ω_{C, S}}(ω, π) = p_Ω(ω) · Pr(π)` (Section 5). -/
@[expose] noncomputable def termSampleSpace {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (Ω : SampleSpace.{u}) (S : Ω → State Var)
    (hTerm : RandomConfig.Terminating c Ω S) : SampleSpace.{u} where
  Carrier := Σ ω : Ω, TerminalPath c (S ω)
  prob :=
    ⟨fun x ↦ Ω.prob x.1 * x.2.prob, CompleteLattice.summable.hasSum_iff.mpr <| by
      rw [tsum_sigma']
      have hall := (RandomConfig.terminating_iff_forall c Ω S).mp hTerm
      have hinner : ∀ ω : Ω, (∑' π : TerminalPath c (S ω), Ω.prob ω * π.prob) = Ω.prob ω := by
        intro ω
        rw [ENNReal.tsum_mul_left]
        have hω : (∑' π : TerminalPath c (S ω), π.prob) = 1 :=
          (terminating_iff_tsum_prob c (S ω)).mp (hall ω)
        rw [hω, mul_one]
      simp_rw [hinner]
      exact Ω.prob.tsum_coe⟩
  fullSupport x := mul_ne_zero (Ω.fullSupport x.1) x.2.prob_ne_zero

/-- The projection sample space morphism `q_{C, S} : Ω_{C, S} ↠ Ω`, `(ω, π) ↦ ω` (Section 5). -/
noncomputable def termProj {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (Ω : SampleSpace.{u}) (S : Ω → State Var)
    (hTerm : RandomConfig.Terminating c Ω S) :
    SampleSpaceHom (termSampleSpace c Ω S hTerm) Ω where
  toFun x := x.1
  map_prob := by
    classical
    refine PMF.ext fun ω ↦ ?_
    have hmap : ((termSampleSpace c Ω S hTerm).prob.map
        (fun x : Σ ω' : Ω, TerminalPath c (S ω') ↦ x.1)) ω =
        ∑' x : Σ ω' : Ω, TerminalPath c (S ω'),
          if ω = x.1 then Ω.prob x.1 * x.2.prob else 0 := by
      convert PMF.map_apply (fun x : Σ ω' : Ω, TerminalPath c (S ω') ↦ x.1)
        (termSampleSpace c Ω S hTerm).prob ω using 2
      ext x
      split_ifs <;> rfl
    change ((termSampleSpace c Ω S hTerm).prob.map
        (fun x : Σ ω' : Ω, TerminalPath c (S ω') ↦ x.1)) ω = Ω.prob ω
    rw [hmap, tsum_sigma']
    have hall := (RandomConfig.terminating_iff_forall c Ω S).mp hTerm
    have hsplit : ∀ ω' : Ω,
        (∑' π : TerminalPath c (S ω'), if ω = ω' then Ω.prob ω' * π.prob else 0) =
        if ω' = ω then Ω.prob ω else 0 := by
      intro ω'
      by_cases h : ω' = ω
      · subst h
        simp only [ite_true, ENNReal.tsum_mul_left]
        have hω : (∑' π : TerminalPath c (S ω'), π.prob) = 1 :=
          (terminating_iff_tsum_prob c (S ω')).mp (hall ω')
        rw [hω, mul_one]
      · simp [h, Ne.symm h]
    simp_rw [hsplit]
    exact tsum_ite_eq ω (fun _ ↦ Ω.prob ω)

/-- Evaluation of `termProj`. -/
theorem termProj_apply {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (Ω : SampleSpace.{u}) (S : Ω → State Var)
    (hTerm : RandomConfig.Terminating c Ω S) (x : termSampleSpace c Ω S hTerm) :
    termProj c Ω S hTerm x = x.1 := by
  rfl

/-- The induced termination random state `T_{C, S} : Ω_{C, S} → State Var`,
`(ω, π) ↦ final(π)` (Section 5). -/
def termRandomState {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (Ω : SampleSpace.{u}) (S : Ω → State Var)
    (hTerm : RandomConfig.Terminating c Ω S) :
    termSampleSpace c Ω S hTerm → State Var :=
  fun x ↦ x.2.final

/-- Evaluation of `termRandomState`. -/
theorem termRandomState_apply {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (Ω : SampleSpace.{u}) (S : Ω → State Var)
    (hTerm : RandomConfig.Terminating c Ω S) (x : termSampleSpace c Ω S hTerm) :
    termRandomState c Ω S hTerm x = x.2.final := by
  rfl

/-- Definition 1 (`definition:partial-correctness`): partial correctness of a Hoare triple
`{Φ} C {Ψ}` with built-in safety guarantee. -/
def PartiallyCorrect {Var : Type u} {L : ExprSignature Var}
    (Φ : SemanticAssertion Var) (c : Cmd L) (Ψ : SemanticAssertion Var) : Prop :=
  ∀ (Ω : SampleSpace.{u}) (S : Ω → State Var),
    Φ.Satisfies Ω S →
      RandomConfig.FaultFree c Ω S ∧
      ∀ hTerm : RandomConfig.Terminating c Ω S,
        Ψ.Satisfies (termSampleSpace c Ω S hTerm) (termRandomState c Ω S hTerm)

/-- Characterization of `PartiallyCorrect` (Definition 1). -/
theorem partiallyCorrect_iff {Var : Type u} {L : ExprSignature Var}
    (Φ : SemanticAssertion Var) (c : Cmd L) (Ψ : SemanticAssertion Var) :
    PartiallyCorrect Φ c Ψ ↔
      ∀ (Ω : SampleSpace.{u}) (S : Ω → State Var),
        Φ.Satisfies Ω S →
          RandomConfig.FaultFree c Ω S ∧
          ∀ hTerm : RandomConfig.Terminating c Ω S,
            Ψ.Satisfies (termSampleSpace c Ω S hTerm) (termRandomState c Ω S hTerm) :=
  Iff.rfl

/-- Definition 2: total correctness of a Hoare triple `{Φ} C {Ψ}`. -/
def TotallyCorrect {Var : Type u} {L : ExprSignature Var}
    (Φ : SemanticAssertion Var) (c : Cmd L) (Ψ : SemanticAssertion Var) : Prop :=
  ∀ (Ω : SampleSpace.{u}) (S : Ω → State Var),
    Φ.Satisfies Ω S →
      ∃ hTerm : RandomConfig.Terminating c Ω S,
        Ψ.Satisfies (termSampleSpace c Ω S hTerm) (termRandomState c Ω S hTerm)

/-- Characterization of `TotallyCorrect` (Definition 2). -/
theorem totallyCorrect_iff {Var : Type u} {L : ExprSignature Var}
    (Φ : SemanticAssertion Var) (c : Cmd L) (Ψ : SemanticAssertion Var) :
    TotallyCorrect Φ c Ψ ↔
      ∀ (Ω : SampleSpace.{u}) (S : Ω → State Var),
        Φ.Satisfies Ω S →
          ∃ hTerm : RandomConfig.Terminating c Ω S,
            Ψ.Satisfies (termSampleSpace c Ω S hTerm) (termRandomState c Ω S hTerm) :=
  Iff.rfl

/-- Every totally correct specification is partially correct (Section 5). -/
theorem TotallyCorrect.partiallyCorrect {Var : Type u} {L : ExprSignature Var}
    {Φ Ψ : SemanticAssertion Var} {c : Cmd L}
    (hTC : TotallyCorrect Φ c Ψ) : PartiallyCorrect Φ c Ψ := by
  intro Ω S hΦ
  obtain ⟨hTerm, hΨ⟩ := hTC Ω S hΦ
  exact ⟨hTerm.faultFree, fun _ ↦ hΨ⟩

/-! ### Lemma 2: Random-state preservation of non-modified variables (Section 6) -/

/-- Lemma 2 (`lemma:MV-random`): if `V ∩ MV(C) = ∅` and `C, S` is terminating, then
`T_{C, S}|_V = S|_V ∘ q_{C, S}`. -/
theorem mv_random {Var : Type u} {L : ExprSignature Var} {V : Set Var}
    {c : Cmd L} {Ω : SampleSpace.{u}} {S : Ω → State Var}
    (hdisj : Disjoint V c.modVars) (hTerm : RandomConfig.Terminating c Ω S) :
    RandomState.restrict (termRandomState c Ω S hTerm) V =
      RandomState.restrict S V ∘ termProj c Ω S hTerm := by
  funext x
  rw [RandomState.restrict_apply, termRandomState_apply, Function.comp_apply,
    termProj_apply, RandomState.restrict_apply]
  exact mv_deterministic hdisj x.2.toReflTransGen

/-- Semantic-MV version of Lemma 2 (remark after Lemma 2 in Section 6). -/
theorem mv_random_of_semantic_mv {Var : Type u} {L : ExprSignature Var} {V : Set Var}
    {c : Cmd L} {Ω : SampleSpace.{u}} {S : Ω → State Var}
    (hsem : ∀ (σ τ : State Var),
      Relation.ReflTransGen StepAny (.running c σ) (.terminal τ) → τ.restrict V = σ.restrict V)
    (hTerm : RandomConfig.Terminating c Ω S) :
    RandomState.restrict (termRandomState c Ω S hTerm) V =
      RandomState.restrict S V ∘ termProj c Ω S hTerm := by
  funext x
  rw [RandomState.restrict_apply, termRandomState_apply, Function.comp_apply,
    termProj_apply, RandomState.restrict_apply]
  exact hsem (S x.1) x.2.final x.2.toReflTransGen

/-! ### Theorem 1: Relative tightness (Section 6) -/

/-- Conditioning `T_{C, S}` on `S ∘ q_{C, S} = σ` yields `p_{C, σ}` (Section 6, proof of
Theorem 1). -/
theorem rvDist_cond_termRandomState {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (Ω : SampleSpace.{u}) (S : Ω → State Var)
    (hTerm : RandomConfig.Terminating c Ω S)
    (σ : State Var)
    (hσ : σ ∈ rvSupp (termSampleSpace c Ω S hTerm) (S ∘ termProj c Ω S hTerm))
    (hσTerm : Terminating c σ) :
    rvDist
      (condSampleSpace (termSampleSpace c Ω S hTerm) (S ∘ termProj c Ω S hTerm) σ hσ)
      (condRV (ha := hσ) (termRandomState c Ω S hTerm)) =
    termDist c σ hσTerm := by
  classical
  ext τ
  rw [rvDist_condRV]
  have hden : rvDist (termSampleSpace c Ω S hTerm) (S ∘ termProj c Ω S hTerm) σ =
      rvDist Ω S σ := rvDist_comp_hom (termProj c Ω S hTerm) S ▸ rfl
  have hnum : rvDist (termSampleSpace c Ω S hTerm)
      (fun x ↦ ((S ∘ termProj c Ω S hTerm) x, termRandomState c Ω S hTerm x)) (σ, τ) =
      rvDist Ω S σ * termDist c σ hσTerm τ := by
    rw [rvDist_apply]
    trans (∑' x : Σ ω : Ω, TerminalPath c (S ω),
        if (σ, τ) = (S x.1, x.2.final) then Ω.prob x.1 * x.2.prob else 0)
    · congr 1
      ext x
      have h1 : (S ∘ termProj c Ω S hTerm) x = S x.1 := by
        simp only [Function.comp_apply, termProj_apply]
      have h2 : termRandomState c Ω S hTerm x = x.2.final :=
        termRandomState_apply c Ω S hTerm x
      rw [h1, h2]
      split_ifs <;> rfl
    · rw [tsum_sigma']
      have hinner : ∀ ω : Ω,
          (∑' π : TerminalPath c (S ω),
            if (σ, τ) = (S ω, π.final) then Ω.prob ω * π.prob else 0) =
          (if σ = S ω then Ω.prob ω else 0) * termDist c σ hσTerm τ := by
        intro ω
        by_cases hEq : σ = S ω
        · subst hEq
          simp only [Prod.mk.injEq, true_and, ite_true]
          have hpull : (∑' π : TerminalPath c (S ω), if τ = π.final then Ω.prob ω * π.prob else 0) =
              Ω.prob ω * ∑' π : TerminalPath c (S ω), if τ = π.final then π.prob else 0 := by
            rw [← ENNReal.tsum_mul_left]
            congr 1
            ext π
            split_ifs <;> simp
          rw [hpull, termDist_apply]
        · simp [hEq]
      simp_rw [hinner]
      rw [ENNReal.tsum_mul_right, rvDist_apply]
  rw [hnum, hden]
  have hσ0 : rvDist Ω S σ ≠ 0 := by
    rw [← hden]
    exact (PMF.mem_support_iff _ _).mp hσ
  have hσTop : rvDist Ω S σ ≠ ⊤ := PMF.apply_ne_top _ _
  rw [mul_comm, mul_div_assoc, ENNReal.div_self hσ0 hσTop, mul_one]

/-- First main step of Theorem 1: if `{Φ} C {Ψ}` is partially correct, `S ⊨ Φ`, and `C, S` is
terminating, then `C, S|_{FV(Φ)}` is also terminating. -/
theorem terminating_restrict_of_partiallyCorrect {Var : Type u} {L : ExprSignature Var}
    {Φ Ψ : SemanticAssertion Var} {c : Cmd L} {Ω : SampleSpace.{u}} {S : Ω → State Var}
    (hPC : PartiallyCorrect Φ c Ψ) (hΦ : Φ.Satisfies Ω S)
    (hTerm : RandomConfig.Terminating c Ω S) :
    RandomConfig.Terminating c Ω (RandomState.restrict S Φ.fv) := by
  have hΦR : Φ.Satisfies Ω (RandomState.restrict S Φ.fv) :=
    (Φ.satisfies_restrict_iff Ω S).mpr hΦ
  have hFFR : RandomConfig.FaultFree c Ω (RandomState.restrict S Φ.fv) :=
    (hPC Ω (RandomState.restrict S Φ.fv) hΦR).1
  rw [RandomConfig.terminating_iff_forall]
  intro ω
  have hωTerm : Terminating c (S ω) := (RandomConfig.terminating_iff_forall c Ω S).mp hTerm ω
  have hωFF : FaultFree c ((S ω).restrict Φ.fv) := by
    have := (RandomConfig.faultFree_iff_forall c Ω (RandomState.restrict S Φ.fv)).mp hFFR ω
    rwa [RandomState.restrict_apply] at this
  have hdiv_le : divProb c ((S ω).restrict Φ.fv) ≤ divProb c (S ω) := by
    have hmask : (S ω).mask ((S ω).restrict Φ.fv) = S ω :=
      State.mask_eq_of_le (State.restrict_le (S ω) Φ.fv)
    simpa [hmask] using divProb_le_mask c (S ω) ((S ω).restrict Φ.fv)
  have hdiv0 : divProb c ((S ω).restrict Φ.fv) = 0 :=
    le_antisymm (hdiv_le.trans (le_of_eq hωTerm.divProb_eq_zero)) zero_le
  have hsum1 : termProb c ((S ω).restrict Φ.fv) + divProb c ((S ω).restrict Φ.fv) = 1 :=
    (termProb_add_divProb_eq_one_iff_faultFree c ((S ω).restrict Φ.fv)).mpr hωFF
  rw [hdiv0, add_zero] at hsum1
  rw [RandomState.restrict_apply, terminating_iff]
  exact hsum1

/-- Equation (`actual-shown`) in the proof of Theorem 1: conditioning `T_{C, S}|_{FV(Ψ)}` on
`S ∘ q_{C, S} = σ` equals `(τ' ↦ τ'|_{FV(Ψ)})_!(p_{C, σ|_{FV(Φ)}})` and hence depends only on
`σ|_{FV(Φ)}`. -/
theorem rvDist_cond_restrict_termRandomState {Var : Type u} {L : ExprSignature Var}
    {Φ Ψ : SemanticAssertion Var} {c : Cmd L} {Ω : SampleSpace.{u}} {S : Ω → State Var}
    (hPC : PartiallyCorrect Φ c Ψ) (hΦ : Φ.Satisfies Ω S)
    (hTerm : RandomConfig.Terminating c Ω S)
    (σ : State Var)
    (hσ : σ ∈ rvSupp (termSampleSpace c Ω S hTerm) (S ∘ termProj c Ω S hTerm))
    (hσR : Terminating c (σ.restrict Φ.fv)) :
    rvDist
      (condSampleSpace (termSampleSpace c Ω S hTerm) (S ∘ termProj c Ω S hTerm) σ hσ)
      (condRV (ha := hσ) (RandomState.restrict (termRandomState c Ω S hTerm) Ψ.fv)) =
    (termDist c (σ.restrict Φ.fv) hσR).map (fun τ' ↦ τ'.restrict Ψ.fv) := by
  have hσ_supp : σ ∈ rvSupp Ω S := by
    rwa [rvSupp_comp_hom] at hσ
  obtain ⟨ω₀, hω₀⟩ := (mem_rvSupp_iff Ω S σ).mp hσ_supp
  have hσTerm : Terminating c σ := by
    rw [← hω₀]
    exact (RandomConfig.terminating_iff_forall c Ω S).mp hTerm ω₀
  have hTermR : RandomConfig.Terminating c Ω (RandomState.restrict S Φ.fv) :=
    terminating_restrict_of_partiallyCorrect hPC hΦ hTerm
  have hΦR : Φ.Satisfies Ω (RandomState.restrict S Φ.fv) :=
    (Φ.satisfies_restrict_iff Ω S).mpr hΦ
  have hΨR : Ψ.Satisfies
      (termSampleSpace c Ω (RandomState.restrict S Φ.fv) hTermR)
      (termRandomState c Ω (RandomState.restrict S Φ.fv) hTermR) :=
    (hPC Ω (RandomState.restrict S Φ.fv) hΦR).2 hTermR
  have hTotR : RandomState.IsTotalOn
      (termSampleSpace c Ω (RandomState.restrict S Φ.fv) hTermR)
      (termRandomState c Ω (RandomState.restrict S Φ.fv) hTermR) Ψ.fv :=
    SemanticAssertion.isTotalOn_of_satisfies hΨR
  have hmaskEq : σ.mask (σ.restrict Φ.fv) = σ := State.mask_eq_of_le (State.restrict_le σ Φ.fv)
  have hσMaskTerm : Terminating c (σ.mask (σ.restrict Φ.fv)) := by rwa [hmaskEq]
  have hpush : termDist c σ hσTerm = (termDist c (σ.restrict Φ.fv) hσR).map σ.mask :=
    (termDist_congr_state c hmaskEq.symm hσTerm hσMaskTerm).trans
      (termDist_mask_eq_map c σ (σ.restrict Φ.fv) hσR hσMaskTerm)
  have hcompRV : RandomState.restrict (termRandomState c Ω S hTerm) Ψ.fv =
      (fun τ' : State Var ↦ τ'.restrict Ψ.fv) ∘ termRandomState c Ω S hTerm :=
    RandomState.restrict_eq_comp _ _
  rw [hcompRV, rvDist_condRV_comp, rvDist_cond_termRandomState c Ω S hTerm σ hσ hσTerm,
    hpush, PMF.map_comp]
  have hsupp_tot : ∀ τ ∈ (termDist c (σ.restrict Φ.fv) hσR).support, τ.IsTotalOn Ψ.fv := by
    intro τ hτ
    obtain ⟨π, rfl⟩ := (mem_support_termDist_iff c (σ.restrict Φ.fv) hσR τ).mp hτ
    have hEqR : RandomState.restrict S Φ.fv ω₀ = σ.restrict Φ.fv := by
      rw [RandomState.restrict_apply, hω₀]
    let hπR : TerminalPath c (RandomState.restrict S Φ.fv ω₀) := hEqR.symm ▸ π
    let xR : termSampleSpace c Ω (RandomState.restrict S Φ.fv) hTermR := ⟨ω₀, hπR⟩
    have htot_pt : (termRandomState c Ω (RandomState.restrict S Φ.fv) hTermR xR).IsTotalOn Ψ.fv :=
      (RandomState.isTotalOn_iff_forall _ _ _).mp hTotR xR
    rw [termRandomState_apply] at htot_pt
    have hfin : hπR.final = π.final := by
      have aux : ∀ {σ₁ σ₂ : State Var} (h : σ₁ = σ₂) (p : TerminalPath c σ₁),
          (h ▸ p).final = p.final := by
        rintro σ₁ _ rfl p
        rfl
      exact aux hEqR.symm π
    rwa [← hfin]
  refine PMF.ext fun u ↦ ?_
  classical
  rw [PMF.map_apply, PMF.map_apply]
  congr 1
  ext τ
  by_cases hτ : τ ∈ (termDist c (σ.restrict Φ.fv) hσR).support
  · have hEq : (σ.mask τ).restrict Ψ.fv = τ.restrict Ψ.fv :=
      State.restrict_mask_eq_of_isTotalOn σ τ (hsupp_tot τ hτ)
    simp only [Function.comp_apply, hEq]
  · have hzero : termDist c (σ.restrict Φ.fv) hσR τ = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr hτ
    simp [hzero]

/-- Theorem 1 (`theorem:independence`, Eq. 15 / `eqn:relative-tightness`):
if `{Φ} C {Ψ}` is partially correct, `S ⊨ Φ`, and `C, S` is terminating, then
`T_{C, S}|_{FV(Ψ)} ⊥⊥ (S ∘ q_{C, S}) | (S|_{FV(Φ)} ∘ q_{C, S})`. -/
theorem relative_tightness {Var : Type u} {L : ExprSignature Var}
    {Φ Ψ : SemanticAssertion Var} {c : Cmd L} {Ω : SampleSpace.{u}} {S : Ω → State Var}
    (hPC : PartiallyCorrect Φ c Ψ) (hΦ : Φ.Satisfies Ω S)
    (hTerm : RandomConfig.Terminating c Ω S) :
    CondIndep (termSampleSpace c Ω S hTerm)
      (RandomState.restrict (termRandomState c Ω S hTerm) Ψ.fv)
      (S ∘ termProj c Ω S hTerm)
      (RandomState.restrict S Φ.fv ∘ termProj c Ω S hTerm) := by
  let Ω' := termSampleSpace c Ω S hTerm
  let q := termProj c Ω S hTerm
  let T : Ω' → State Var := RandomState.restrict (termRandomState c Ω S hTerm) Ψ.fv
  let S' : Ω' → State Var := S ∘ q
  let R : Ω' → State Var := RandomState.restrict S Φ.fv ∘ q
  have hTermR : RandomConfig.Terminating c Ω (RandomState.restrict S Φ.fv) :=
    terminating_restrict_of_partiallyCorrect hPC hΦ hTerm
  rw [condIndep_iff]
  intro ρ hρ
  rw [indep_iff_cond_eq]
  intro σ hσ σ' hσ'
  have hRcomp : R = (fun s : State Var ↦ s.restrict Φ.fv) ∘ S' := by
    funext x
    simp [R, S', RandomState.restrict_apply]
  have hpair : ∀ (s : State Var),
      s ∈ rvSupp (condSampleSpace Ω' R ρ hρ) (condRV (ha := hρ) S') →
      s ∈ rvSupp Ω' S' ∧ s.restrict Φ.fv = ρ := by
    intro s hs
    have hmem := (mem_rvSupp_condRV_iff Ω' R S' ρ hρ s).mp hs
    rw [mem_rvSupp_iff] at hmem
    obtain ⟨x, hx⟩ := hmem
    have hRx : R x = ρ := congr_arg Prod.fst hx
    have hSx : S' x = s := congr_arg Prod.snd hx
    refine ⟨(mem_rvSupp_iff Ω' S' s).mpr ⟨x, hSx⟩, ?_⟩
    rw [← hSx, ← hRx, hRcomp, Function.comp_apply]
  obtain ⟨hσS', hσEq⟩ := hpair σ hσ
  obtain ⟨hσ'S', hσ'Eq⟩ := hpair σ' hσ'
  have hiter : ∀ (s : State Var)
      (hs : s ∈ rvSupp (condSampleSpace Ω' R ρ hρ) (condRV (ha := hρ) S'))
      (hsS' : s ∈ rvSupp Ω' S') (hsEq : s.restrict Φ.fv = ρ),
      rvDist (condSampleSpace (condSampleSpace Ω' R ρ hρ) (condRV (ha := hρ) S') s hs)
        (condRV (ha := hs) (condRV (ha := hρ) T)) =
      rvDist (condSampleSpace Ω' S' s hsS') (condRV (ha := hsS') T) := by
    intro s hs hsS' hsEq
    rw [rvDist_iterated_cond Ω' R S' T ρ hρ s hs]
    have hRval : ∀ x : Ω', R x = (S' x).restrict Φ.fv := by
      intro x
      rw [hRcomp, Function.comp_apply]
    have hred := rvDist_condRV_pair_comp Ω' S' T (fun u : State Var ↦ u.restrict Φ.fv) s hsS'
    rw [← hred]
    ext τ
    rw [rvDist_condRV, rvDist_condRV]
    simp_rw [hRval, hsEq]
  rw [hiter σ hσ hσS' hσEq, hiter σ' hσ' hσ'S' hσ'Eq]
  have hσR : Terminating c (σ.restrict Φ.fv) := by
    have hσ_supp : σ ∈ rvSupp Ω S := by rwa [rvSupp_comp_hom] at hσS'
    obtain ⟨ω, hω⟩ := (mem_rvSupp_iff Ω S σ).mp hσ_supp
    have hωR := (RandomConfig.terminating_iff_forall c Ω (RandomState.restrict S Φ.fv)).mp hTermR ω
    rwa [RandomState.restrict_apply, hω] at hωR
  have hσ'R : Terminating c (σ'.restrict Φ.fv) := by
    have hσ'_supp : σ' ∈ rvSupp Ω S := by rwa [rvSupp_comp_hom] at hσ'S'
    obtain ⟨ω, hω⟩ := (mem_rvSupp_iff Ω S σ').mp hσ'_supp
    have hωR := (RandomConfig.terminating_iff_forall c Ω (RandomState.restrict S Φ.fv)).mp hTermR ω
    rwa [RandomState.restrict_apply, hω] at hωR
  rw [rvDist_cond_restrict_termRandomState hPC hΦ hTerm σ hσS' hσR,
    rvDist_cond_restrict_termRandomState hPC hΦ hTerm σ' hσ'S' hσ'R]
  have hresEq : σ.restrict Φ.fv = σ'.restrict Φ.fv := hσEq.trans hσ'Eq.symm
  revert hσR hσ'R
  rw [hresEq]
  intro _ _
  rfl

/-! ### Corollary 1: Soundness of the probabilistic frame rule (Section 6) -/

/-- Semantic-MV version of Corollary 1 for partial correctness (remark after Lemma 2 in
Section 6). -/
theorem frame_rule_partial_of_semantic_mv {Var : Type u} {L : ExprSignature Var}
    {Φ Ψ Θ : SemanticAssertion Var} {c : Cmd L}
    (hPC : PartiallyCorrect Φ c Ψ)
    (hsem : ∀ (σ τ : State Var),
      Relation.ReflTransGen StepAny (.running c σ) (.terminal τ) →
        τ.restrict Θ.fv = σ.restrict Θ.fv) :
    PartiallyCorrect (Φ.sepConj Θ) c (Ψ.sepConj Θ) := by
  intro Ω S hPre
  obtain ⟨hΦ, hΘ, hIndPre⟩ := (SemanticAssertion.satisfies_sepConj_iff Φ Θ Ω S).mp hPre
  refine ⟨(hPC Ω S hΦ).1, fun hTerm ↦ ?_⟩
  let Ω' := termSampleSpace c Ω S hTerm
  let q := termProj c Ω S hTerm
  let T := termRandomState c Ω S hTerm
  have hΨ : Ψ.Satisfies Ω' T := (hPC Ω S hΦ).2 hTerm
  have hEqΘ : RandomState.restrict T Θ.fv = RandomState.restrict S Θ.fv ∘ q :=
    mv_random_of_semantic_mv hsem hTerm
  have hΘT : Θ.Satisfies Ω' T := by
    have hΘR : Θ.Satisfies Ω (RandomState.restrict S Θ.fv) :=
      (Θ.satisfies_restrict_iff Ω S).mpr hΘ
    have hΘRq : Θ.Satisfies Ω' (RandomState.restrict S Θ.fv ∘ q) :=
      (Θ.satisfies_comp_hom q (RandomState.restrict S Θ.fv)).mpr hΘR
    rw [← hEqΘ] at hΘRq
    exact (Θ.satisfies_restrict_iff Ω' T).mp hΘRq
  have hIndA : Indep Ω' (RandomState.restrict T Θ.fv) (RandomState.restrict S Φ.fv ∘ q) := by
    rw [hEqΘ]
    exact (hIndPre.comp_hom q).symm
  have hRT := relative_tightness hPC hΦ hTerm
  have hCondB : CondIndep Ω' (RandomState.restrict T Ψ.fv)
      (RandomState.restrict T Θ.fv) (RandomState.restrict S Φ.fv ∘ q) := by
    have h := hRT.comp_right (fun σ : State Var ↦ σ.restrict Θ.fv)
    have hcomp : (fun σ : State Var ↦ σ.restrict Θ.fv) ∘ (S ∘ q) = RandomState.restrict T Θ.fv := by
      rw [hEqΘ]
      funext x
      simp [RandomState.restrict_apply]
    rwa [hcomp] at h
  have hPairInd : Indep Ω' (RandomState.restrict T Θ.fv)
      (fun x ↦ (RandomState.restrict T Ψ.fv x, (RandomState.restrict S Φ.fv ∘ q) x)) :=
    indep_pair_of_condIndep hCondB.symm hIndA
  have hIndPost : Indep Ω' (RandomState.restrict T Ψ.fv) (RandomState.restrict T Θ.fv) :=
    (hPairInd.comp_right Prod.fst).symm
  exact (SemanticAssertion.satisfies_sepConj_iff Ψ Θ Ω' T).mpr ⟨hΨ, hΘT, hIndPost⟩

/-- Corollary 1 (`corollary:frame`, partial correctness): if `{Φ} C {Ψ}` is partially correct and
`FV(Θ) ∩ MV(C) = ∅`, then `{Φ * Θ} C {Ψ * Θ}` is partially correct. -/
theorem frame_rule_partial {Var : Type u} {L : ExprSignature Var}
    {Φ Ψ Θ : SemanticAssertion Var} {c : Cmd L}
    (hPC : PartiallyCorrect Φ c Ψ) (hdisj : Disjoint Θ.fv c.modVars) :
    PartiallyCorrect (Φ.sepConj Θ) c (Ψ.sepConj Θ) :=
  frame_rule_partial_of_semantic_mv hPC (fun _ _ hsteps ↦ mv_deterministic hdisj hsteps)

/-- Semantic-MV version of Corollary 1 for total correctness. -/
theorem frame_rule_total_of_semantic_mv {Var : Type u} {L : ExprSignature Var}
    {Φ Ψ Θ : SemanticAssertion Var} {c : Cmd L}
    (hTC : TotallyCorrect Φ c Ψ)
    (hsem : ∀ (σ τ : State Var),
      Relation.ReflTransGen StepAny (.running c σ) (.terminal τ) →
        τ.restrict Θ.fv = σ.restrict Θ.fv) :
    TotallyCorrect (Φ.sepConj Θ) c (Ψ.sepConj Θ) := by
  have hPC : PartiallyCorrect (Φ.sepConj Θ) c (Ψ.sepConj Θ) :=
    frame_rule_partial_of_semantic_mv hTC.partiallyCorrect hsem
  intro Ω S hPre
  obtain ⟨hΦ, _, _⟩ := (SemanticAssertion.satisfies_sepConj_iff Φ Θ Ω S).mp hPre
  obtain ⟨hTerm, _⟩ := hTC Ω S hΦ
  exact ⟨hTerm, (hPC Ω S hPre).2 hTerm⟩

/-- Corollary 1 (`corollary:frame`, total correctness): if `{Φ} C {Ψ}` is totally correct and
`FV(Θ) ∩ MV(C) = ∅`, then `{Φ * Θ} C {Ψ * Θ}` is totally correct. -/
theorem frame_rule_total {Var : Type u} {L : ExprSignature Var}
    {Φ Ψ Θ : SemanticAssertion Var} {c : Cmd L}
    (hTC : TotallyCorrect Φ c Ψ) (hdisj : Disjoint Θ.fv c.modVars) :
    TotallyCorrect (Φ.sepConj Θ) c (Ψ.sepConj Θ) :=
  frame_rule_total_of_semantic_mv hTC (fun _ _ hsteps ↦ mv_deterministic hdisj hsteps)

end Papers.arxiv_2506_01626
