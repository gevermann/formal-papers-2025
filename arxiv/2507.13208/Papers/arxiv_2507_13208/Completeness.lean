module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Besik Dundua, Temur Kutsia, "Higher-Order
   Pattern Unification Modulo Similarity Relations", arXiv:2507.13208 (v1),
   https://arxiv.org/abs/2507.13208. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13208.CompletenessStep
public import Papers.arxiv_2507_13208.Lemma2Counterexamples
public import Papers.arxiv_2507_13208.Soundness

import Mathlib.Tactic

/-!
# Completeness, MGU Property, and Degree-Maximality of `hopsu`

This module formalizes **Theorem 4** (`\label{thm:completeness:hopsu}`,
`TR-DK-Fuzzy-hopu.tex`, lines 752–782): completeness of $\textsc{Hops}$ (`hopsu_complete`),
unreachable failure on solvable problems (`stepsu_not_reachable_fail_of_sim_pos`,
`hopsu_eq_fail_iff_not_unifiable`), the combined MGU and degree-maximality theorems
(`hopsu_isMGU`, `hopsu_degree_maximal`), a conditional `dom(τ)` variant
(`hopsu_complete_of_dom_subset_fv`), and a compiling counterexample refuting the literal
`dom(τ)` scope claim (`thm4_dom_tau_counterexample`).

Unlike the informal proof of Lemma 2 in `TR-DK-Fuzzy-hopu.tex` (which assumed idempotence of $\tau$
and stated $\mathrm{dom}(\varphi_1) = \mathrm{fv}(P_1) \setminus \mathrm{fv}(P_0)$ — both refuted in
`Lemma2Counterexamples.lean`), `stepsu_chain_complete` and `hopsu_complete` proceed directly from
the unconditional single-step lemma `stepsu_complete_step` without any idempotence assumption on
the given unifier $\tau$.

## Main declarations

- `stepsu_chain_complete`: multi-step completeness along any normalizing `StepSU` derivation from a
  solvable `StepSUConfigInv` configuration.
- `stepsu_not_reachable_fail_of_sim_pos`: `.fail` is unreachable from any solvable configuration.
- `hopsu_complete`: **Theorem 4** — every $(\mathcal{R}, \mu)$-unifier $\tau$ with degree
  $\mathrm{deg}_\tau \ge \mu > 0$ is witnessed by a terminating computed answer $(\sigma,
  \mathrm{deg})$ of `hopsu` with $\sigma \preceq_{\mathcal{R},\mu}^{\mathrm{fv}(eq)} \tau$ and
  $\mathrm{deg}_\tau \le \mathrm{deg}$.
- `hopsu_isMGU`, `hopsu_degree_maximal`: every computed answer of `hopsu` is both a most general
  $(\mathcal{R}, \mu)$-unifier and degree-maximal among all $(\mathcal{R}, \mu)$-unifiers.
- `hopsu_eq_fail_iff_not_unifiable`: `hopsu` fails on `UnifConfig.init eq` if and only if
  `PatternUnifProb.toUnifProb [eq]` admits no $(\mathcal{R}, \mu)$-unifier.
- `hopsu_complete_of_dom_subset_fv`: conditional `dom(τ)` completeness when `dom(τ) ⊆ fv(eq)`.
- `thm4_dom_tau_counterexample`: compiling counterexample disproving literal Theorem 4 on `dom(τ)`
  when `τ` binds a fresh variable chosen by `hopsu`.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 3 (`\label{thm:completeness:hopsu}`, lines 752–782): `stepsu_chain_complete`,
  `hopsu_complete`, `hopsu_isMGU`, `hopsu_degree_maximal`, `hopsu_complete_of_dom_subset_fv`,
  `thm4_dom_tau_counterexample`.

## Formalization Notes

- Theorem 4 (`TR-DK-Fuzzy-hopu.tex`, lines 752–782): the paper's proof delegates to Lemma 2's
  idempotence assumption and writes $\precsim_{\mathcal{R},\mu}^{\mathrm{dom}(\tau)}$ assuming
  fresh variables avoid $\mathrm{dom}(\tau)$ (line 780), which fails when $\tau$ already binds a
  fresh variable chosen by `hopsu` (`thm4_dom_tau_counterexample`). Here `hopsu_complete` proves
  completeness unconditionally for arbitrary well-typed $\tau$ on
  $\mathrm{fv}(eq) = \mathrm{fv}(\mathrm{toUnifProb}\,[eq])$ matching Definition 4 (`IsMGU`), and
  `hopsu_complete_of_dom_subset_fv` recovers $\mathrm{dom}(\tau)$ when $\mathrm{dom}(\tau)
  \subseteq \mathrm{fv}(eq)$.
-/

universe u v w

public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

section ChainCompleteness

variable {B : Type u} {F : Type v} {V : Type w}

/-- Free variables of `P.toUnifProb` coincide with `P.fv`. -/
lemma PatternUnifProb.toUnifProb_fv_eq [DecidableEq V] {sig : Signature B F V} :
    ∀ P : PatternUnifProb sig, P.toUnifProb.fv = P.fv
  | [] => rfl
  | eq :: P => by
    rw [PatternUnifProb.toUnifProb_cons, PatternUnifProb.fv_cons, PatternUnifEq.fv_apply]
    change eq.toUnifEq.lhs.fv ∪ eq.toUnifEq.rhs.fv ∪
        UnifProb.fv (PatternUnifProb.toUnifProb P) =
      eq.lhs.toTerm.fv ∪ eq.rhs.toTerm.fv ∪ PatternUnifProb.fv P
    rw [PatternUnifProb.toUnifProb_fv_eq P]
    rfl

private lemma unifDegree_congr_fv_eq [DecidableEq B] [DecidableEq V]
    (T : TNorm) (R_A : FuzzyRel (HeadAtom F V)) {sig : Signature B F V}
    (P : PatternUnifProb sig) {τ₁ τ₂ : Subst B F V}
    (hτ₁ : IsWellTypedSubst sig τ₁) (hτ₂ : IsWellTypedSubst sig τ₂)
    (hagree : ∀ X ∈ P.fv, τ₁ X = τ₂ X) :
    unifDegree T R_A P.toUnifProb hτ₁ = unifDegree T R_A P.toUnifProb hτ₂ := by
  induction P with
  | nil => rfl
  | cons eq P ih =>
    rw [PatternUnifProb.toUnifProb_cons, unifDegree_cons, unifDegree_cons]
    have hL : eq.toUnifEq.lhs.subst τ₁ = eq.toUnifEq.lhs.subst τ₂ :=
      subst_eq_of_eqOn_fv fun X hX ↦ hagree X (by
        rw [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hX))
    have hR : eq.toUnifEq.rhs.subst τ₁ = eq.toUnifEq.rhs.subst τ₂ :=
      subst_eq_of_eqOn_fv fun X hX ↦ hagree X (by
        rw [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hX))
    have hsim := termSim_congr_eta T R_A
      (hasType_subst hτ₁ eq.toUnifEq.lhs_wt) (hasType_subst hτ₁ eq.toUnifEq.rhs_wt)
      (hasType_subst hτ₂ eq.toUnifEq.lhs_wt) (hasType_subst hτ₂ eq.toUnifEq.rhs_wt)
      (etaLongBetaNorm_congr_term hL _ _) (etaLongBetaNorm_congr_term hR _ _)
    rw [hsim, ih fun X hX ↦ hagree X (by
      rw [PatternUnifProb.fv_cons]; exact Finset.mem_union_right _ hX)]

/-- Multi-step unconditional completeness along any normalizing `StepSU` derivation from a
solvable `StepSUConfigInv` configuration. -/
theorem stepsu_chain_complete [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsSimilarityRel TNorm.godel R_A)
    {μ d : unitInterval} (hd_pos : 0 < d) (hμd : μ ≤ d)
    {hfresh : HasFreshVars sig} {V_init : Finset V}
    {C C_final : UnifConfig sig}
    (hrtc : Relation.ReflTransGen (StepSU sig TNorm.godel R_A μ hfresh) C C_final)
    (hnf : Relation.IsNormalForm (StepSU sig TNorm.godel R_A μ hfresh) C_final) :
    ∀ {P : PatternUnifProb sig} {σ₀ : Subst B F V} {deg₀ : unitInterval} {used : Finset V}
      {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ),
      C = .running P σ₀ deg₀ used →
      StepSUConfigInv sig V_init C →
      d ≤ deg₀ →
      d ≤ unifDegree TNorm.godel R_A P.toUnifProb hτ →
      (∀ X ∉ used, τ X = .fvar X) →
      ∃ (σ_final : Subst B F V) (deg_final : unitInterval) (used_final : Finset V)
        (θ ψ : Subst B F V) (hθ : IsWellTypedSubst sig θ) (hψ : IsWellTypedSubst sig ψ),
        C_final = .running [] σ_final deg_final used_final ∧
        σ_final = compSubst σ₀ θ ∧
        d ≤ deg_final ∧
        ∀ X ∈ used, d ≤ termSim TNorm.godel R_A (hasType_subst hψ (hθ X)) (hτ X) := by
  induction hrtc using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro P σ₀ deg₀ used τ hτ hC _ hdeg₀ _ _
    subst hC
    rcases (isNormalForm_stepSU_iff sig TNorm.godel R_A μ hfresh _).mp hnf with
      hfail | ⟨σ', deg', used', hrun⟩
    · cases hfail
    · cases hrun
      refine ⟨σ₀, deg₀, used, idSubst, τ, isWellTypedSubst_id sig, hτ, rfl,
        (comp_idSubst σ₀).symm, hdeg₀, fun X _ ↦ ?_⟩
      rw [termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel hR.isProximityRel _ _
        (etaLongBetaNorm_congr_term (by simp) _ _)]
      exact le_top
  | @head C₁ C₂ hstep _ ih =>
    intro P σ₀ deg₀ used τ hτ hC hinv hdeg₀ hdeg_P hτ_none
    subst hC
    cases P with
    | nil => cases hstep
    | cons eq₁ P₀ =>
      cases C₂ with
      | fail =>
        exact False.elim
          (not_stepSU_fail_of_sim_pos hA hR hd_pos hμd (hμd.trans hdeg₀) hτ hdeg_P hstep)
      | running P₁ σ₁ deg₁ used₁ =>
        have hinv₁ := stepSU_preserves_inv hinv hstep
        obtain ⟨ϑ, deg_step, τ₁, hϑ, hτ₁, hσ₁, hdeg₁, hd_step, hϑ_fv, _, _, hd_P₁,
          hτ₁_none, _, _, hsim_used⟩ :=
          stepsu_complete_step hA hR hinv hstep hd_pos hτ hdeg_P hτ_none
        have hdeg₁' : d ≤ deg₁ := by
          rw [hdeg₁, TNorm.godel_apply]
          exact le_min hdeg₀ hd_step
        obtain ⟨σ_final, deg_final, used_final, θ₂, ψ, hθ₂, hψ, hC_final, hσ_final,
          hd_final, hsim₂⟩ :=
          ih hτ₁ rfl hinv₁ hdeg₁' hd_P₁ hτ₁_none
        refine ⟨σ_final, deg_final, used_final, compSubst ϑ θ₂, ψ, hϑ.comp hθ₂, hψ,
          hC_final, ?_, hd_final, fun X hX ↦ ?_⟩
        · rw [hσ_final, hσ₁, compSubst_assoc]
        · have hL : d ≤ termSim TNorm.godel R_A
              (hasType_subst (hθ₂.comp hψ) (hϑ X)) (hasType_subst hτ₁ (hϑ X)) := by
            refine termSim_subst_congr_fv hA hR.isProximityRel (hθ₂.comp hψ) hτ₁ (hϑ X)
              fun Y hY ↦ ?_
            have hsimY := hsim₂ Y (hϑ_fv X hX hY)
            have hcongr := termSim_congr_eta TNorm.godel R_A
              (hasType_subst hψ (hθ₂ Y)) (hτ₁ Y) ((hθ₂.comp hψ) Y) (hτ₁ Y)
              (etaLongBetaNorm_irrel _ _) rfl
            exact hsimY.trans_eq hcongr
          have hR' := hsim_used X hX
          have htr := (termSim_similarity TNorm.godel hR
            (hasType_subst (hθ₂.comp hψ) (hϑ X)) (hasType_subst hτ₁ (hϑ X)) (hτ X)).2.2
          rw [TNorm.godel_apply] at htr
          have hmid := (le_min hL hR').trans htr
          have hcomp_eq :
              etaLongBetaNorm (hasType_subst hψ ((hϑ.comp hθ₂) X)) =
              etaLongBetaNorm (hasType_subst (hθ₂.comp hψ) (hϑ X)) :=
            etaLongBetaNorm_congr_term (by simp [compSubst_apply, subst_comp]) _ _
          exact hmid.trans_eq (termSim_congr_eta TNorm.godel R_A _ _ _ _ hcomp_eq.symm rfl)

/-- Any solvable `StepSUConfigInv` configuration cannot reach `.fail` under `StepSU`. -/
theorem stepsu_not_reachable_fail_of_sim_pos [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsSimilarityRel TNorm.godel R_A)
    {μ d : unitInterval} (hd_pos : 0 < d) (hμd : μ ≤ d)
    {hfresh : HasFreshVars sig} {V_init : Finset V}
    {P : PatternUnifProb sig} {σ₀ : Subst B F V} {deg₀ : unitInterval} {used : Finset V}
    (hinv : StepSUConfigInv sig V_init (.running P σ₀ deg₀ used))
    (hdeg₀ : d ≤ deg₀)
    {τ : Subst B F V} (hτ : IsWellTypedSubst sig τ)
    (hdeg_P : d ≤ unifDegree TNorm.godel R_A P.toUnifProb hτ)
    (hτ_none : ∀ X ∉ used, τ X = .fvar X) :
    ¬ Relation.ReflTransGen (StepSU sig TNorm.godel R_A μ hfresh)
      (.running P σ₀ deg₀ used) .fail := by
  intro hrtc
  have hnf : Relation.IsNormalForm (StepSU sig TNorm.godel R_A μ hfresh) (.fail : UnifConfig sig) :=
    (isNormalForm_stepSU_iff sig TNorm.godel R_A μ hfresh .fail).mpr (Or.inl rfl)
  obtain ⟨_, _, _, _, _, _, _, hfail, _⟩ :=
    stepsu_chain_complete hA hR hd_pos hμd hrtc hnf hτ rfl hinv hdeg₀ hdeg_P hτ_none
  cases hfail

end ChainCompleteness

/-! ### Theorem 4: Completeness, MGU Property, and Degree-Maximality of `hopsu` -/

section MainCompleteness

variable {B : Type u} {F : Type v} {V : Type w}

/-- **Theorem 4** (`\label{thm:completeness:hopsu}`, `TR-DK-Fuzzy-hopu.tex`, lines 752–782):
if there exists an `(R, μ)`-unifier `τ` of `PatternUnifProb.toUnifProb [eq]` with degree
`deg_τ ≥ μ > 0`, then `hopsu` computes an answer `(.running [] σ deg used)` such that
`σ ≼_{R, μ}^{eq.fv} τ` and `deg_τ ≤ deg`. -/
theorem hopsu_complete [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsSimilarityRel TNorm.godel R_A)
    {μ : unitInterval} (hμ_pos : 0 < μ) (hfresh : HasFreshVars sig)
    (eq : PatternUnifEq sig) {τ : Subst B F V} {deg_τ : unitInterval}
    (huni : IsUnifier TNorm.godel R_A μ (PatternUnifProb.toUnifProb [eq]) τ deg_τ) :
    ∃ (σ : Subst B F V) (deg : unitInterval) (used : Finset V),
      hopsu sig TNorm.godel R_A μ hfresh (UnifConfig.init eq) = .running [] σ deg used ∧
      MoreGeneral sig TNorm.godel R_A μ eq.fv σ τ ∧
      deg_τ ≤ deg := by
  obtain ⟨hτ, hdeg_τ, hμ_τ⟩ := huni
  have hterm := (hopsu_termination sig TNorm.godel R_A μ hfresh (UnifConfig.init eq)).2.1
  have hdeg_pos : 0 < deg_τ := lt_of_lt_of_le hμ_pos hμ_τ
  let τ₀ : Subst B F V := restrictSubst eq.fv τ
  have hτ₀ : IsWellTypedSubst sig τ₀ := hτ.restrict
  have hfv_eq : PatternUnifProb.fv ([eq] : PatternUnifProb sig) = eq.fv := by
    simp [PatternUnifProb.fv_cons, PatternUnifProb.fv_nil]
  have hdeg_τ₀ : deg_τ ≤ unifDegree TNorm.godel R_A (PatternUnifProb.toUnifProb [eq]) hτ₀ := by
    have hcongr := unifDegree_congr_fv_eq TNorm.godel R_A [eq] hτ₀ hτ fun X hX ↦ by
      rw [hfv_eq] at hX
      simp [τ₀, restrictSubst_apply, hX]
    rw [hcongr, hdeg_τ]
  have hτ₀_none : ∀ X ∉ eq.fv, τ₀ X = .fvar X := fun X hX ↦ by
    simp [τ₀, restrictSubst_apply, hX]
  obtain ⟨σ, deg, used, θ, ψ, hθ, hψ, hres, hσ_eq, hdeg_le, hsim⟩ :=
    stepsu_chain_complete hA hR hdeg_pos hμ_τ hterm.1 hterm.2 hτ₀ rfl
      (stepSUConfigInv_init eq Finset.Subset.rfl) le_top hdeg_τ₀ hτ₀_none
  rw [idSubst_comp] at hσ_eq
  have hσ : IsWellTypedSubst sig σ := hσ_eq ▸ hθ
  refine ⟨σ, deg, used, hres, ⟨ψ, hψ, fun X hX ↦ ⟨hasType_subst hψ (hσ X), hτ X, ?_⟩⟩,
    hdeg_le⟩
  have hcongr := termSim_congr_eta TNorm.godel R_A
    (hasType_subst hψ (hθ X)) (hτ₀ X) (hasType_subst hψ (hσ X)) (hτ X)
    (etaLongBetaNorm_congr_term (by rw [hσ_eq]) _ _)
    (etaLongBetaNorm_congr_term (by simp [τ₀, restrictSubst_apply, hX]) _ _)
  exact hμ_τ.trans ((hsim X hX).trans_eq hcongr)

/-- Every computed answer of `hopsu` on a solvable equation is both a most general
`(R, μ)`-unifier (`IsMGU`) and degree-maximal among all `(R, μ)`-unifiers. -/
theorem hopsu_degree_maximal [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsSimilarityRel TNorm.godel R_A)
    {μ : unitInterval} (hμ_pos : 0 < μ) (hfresh : HasFreshVars sig)
    {eq : PatternUnifEq sig} {σ : Subst B F V} {deg : unitInterval} {used : Finset V}
    (hres : hopsu sig TNorm.godel R_A μ hfresh (UnifConfig.init eq) = .running [] σ deg used) :
    IsMGU TNorm.godel R_A μ (PatternUnifProb.toUnifProb [eq]) σ ∧
    (∀ τ' deg', IsUnifier TNorm.godel R_A μ (PatternUnifProb.toUnifProb [eq]) τ' deg' →
      deg' ≤ deg) := by
  have ⟨_, huni_σ, _⟩ := hopsu_sound hR.isProximityRel hres
  have hmax : ∀ τ' deg', IsUnifier TNorm.godel R_A μ (PatternUnifProb.toUnifProb [eq]) τ' deg' →
      MoreGeneral sig TNorm.godel R_A μ eq.fv σ τ' ∧ deg' ≤ deg := by
    intro τ' deg' huni'
    obtain ⟨σ', deg', used', hres', hmg', hle'⟩ :=
      hopsu_complete hA hR hμ_pos hfresh eq huni'
    rw [hres] at hres'
    cases hres'
    exact ⟨hmg', hle'⟩
  have hfv : (PatternUnifProb.toUnifProb [eq]).fv = eq.fv := by
    have h1 := PatternUnifProb.toUnifProb_fv_eq [eq]
    simpa [PatternUnifProb.fv_cons, PatternUnifProb.fv_nil] using h1
  refine ⟨⟨⟨deg, huni_σ⟩, fun ϑ deg' huni' ↦ ?_⟩, fun τ' deg' huni' ↦ (hmax τ' deg' huni').2⟩
  rw [hfv]
  exact (hmax ϑ deg' huni').1

/-- Combining soundness and completeness: if `PatternUnifProb.toUnifProb [eq]` admits any
`(R, μ)`-unifier (`0 < μ`), then `hopsu` computes a most general `(R, μ)`-unifier with maximal
unification degree. -/
theorem hopsu_isMGU [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsSimilarityRel TNorm.godel R_A)
    {μ : unitInterval} (hμ_pos : 0 < μ) (hfresh : HasFreshVars sig)
    (eq : PatternUnifEq sig) {τ : Subst B F V} {deg_τ : unitInterval}
    (huni : IsUnifier TNorm.godel R_A μ (PatternUnifProb.toUnifProb [eq]) τ deg_τ) :
    ∃ (σ : Subst B F V) (deg : unitInterval) (used : Finset V),
      hopsu sig TNorm.godel R_A μ hfresh (UnifConfig.init eq) = .running [] σ deg used ∧
      IsMGU TNorm.godel R_A μ (PatternUnifProb.toUnifProb [eq]) σ ∧
      (∀ τ' deg', IsUnifier TNorm.godel R_A μ (PatternUnifProb.toUnifProb [eq]) τ' deg' →
        deg' ≤ deg) := by
  obtain ⟨σ, deg, used, hres, _, _⟩ := hopsu_complete hA hR hμ_pos hfresh eq huni
  exact ⟨σ, deg, used, hres, hopsu_degree_maximal hA hR hμ_pos hfresh hres⟩

/-- `hopsu` returns `.fail` on `UnifConfig.init eq` if and only if
`PatternUnifProb.toUnifProb [eq]` has no `(R, μ)`-unifier (`0 < μ`). -/
theorem hopsu_eq_fail_iff_not_unifiable [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsSimilarityRel TNorm.godel R_A)
    {μ : unitInterval} (hμ_pos : 0 < μ) (hfresh : HasFreshVars sig)
    (eq : PatternUnifEq sig) :
    hopsu sig TNorm.godel R_A μ hfresh (UnifConfig.init eq) = .fail ↔
      ¬ ∃ τ deg_τ, IsUnifier TNorm.godel R_A μ (PatternUnifProb.toUnifProb [eq]) τ deg_τ := by
  constructor
  · rintro hfail ⟨τ, deg_τ, huni⟩
    obtain ⟨_, _, _, hres, _⟩ := hopsu_complete hA hR hμ_pos hfresh eq huni
    rw [hfail] at hres
    cases hres
  · intro hnot
    rcases (hopsu_terminates_from_eq sig TNorm.godel R_A μ hfresh eq).2 with
      ⟨σ, deg, used, hrun⟩ | hfail
    · have ⟨_, huni_σ, _⟩ := hopsu_sound hR.isProximityRel hrun
      exact absurd ⟨σ, deg, huni_σ⟩ hnot
    · exact hfail

/-- Conditional `dom(τ)` form of **Theorem 4** (`TR-DK-Fuzzy-hopu.tex`, line 754): whenever
`dom(τ) ⊆ eq.fv`, the computed answer `σ` of `hopsu` is `(R, μ)`-more general than `τ` on
`dom(τ)`. -/
theorem hopsu_complete_of_dom_subset_fv [DecidableEq B] [DecidableEq V]
    {sig : Signature B F V} {R_A : FuzzyRel (HeadAtom F V)}
    (hA : IsAlphabetFuzzyRel sig R_A) (hR : IsSimilarityRel TNorm.godel R_A)
    {μ : unitInterval} (hμ_pos : 0 < μ) (hfresh : HasFreshVars sig)
    (eq : PatternUnifEq sig) {τ : Subst B F V} {deg_τ : unitInterval}
    (huni : IsUnifier TNorm.godel R_A μ (PatternUnifProb.toUnifProb [eq]) τ deg_τ)
    (hdom_sub : ∀ X, τ X ≠ .fvar X → X ∈ eq.fv)
    (dom : Finset V) (hdom : ∀ X, X ∈ dom ↔ τ X ≠ .fvar X) :
    ∃ (σ : Subst B F V) (deg : unitInterval) (used : Finset V),
      hopsu sig TNorm.godel R_A μ hfresh (UnifConfig.init eq) = .running [] σ deg used ∧
      MoreGeneral sig TNorm.godel R_A μ dom σ τ ∧
      deg_τ ≤ deg := by
  obtain ⟨σ, deg, used, hres, ⟨ψ, hψ, hgen⟩, hdeg⟩ :=
    hopsu_complete hA hR hμ_pos hfresh eq huni
  exact ⟨σ, deg, used, hres,
    ⟨ψ, hψ, fun X hX ↦ hgen X (hdom_sub X ((hdom X).mp hX))⟩, hdeg⟩

private def cexConstToNat_c : CexConst → ℕ
  | .a => 0
  | .b => 1
  | .c => 2

private lemma cexConstToNat_c_inj : Function.Injective cexConstToNat_c := by
  intro x y h
  cases x <;> cases y <;> cases h <;> rfl

private def simpleTypeUnitToNat_c : SimpleType Unit → ℕ
  | .base _ => 0
  | .arrow a b => Nat.pair (simpleTypeUnitToNat_c a) (simpleTypeUnitToNat_c b) + 1

private lemma simpleTypeUnitToNat_c_inj : Function.Injective simpleTypeUnitToNat_c
  | .base _, .base _, _ => rfl
  | .base _, .arrow _ _, h => by simp [simpleTypeUnitToNat_c] at h
  | .arrow _ _, .base _, h => by simp [simpleTypeUnitToNat_c] at h
  | .arrow a₁ b₁, .arrow a₂ b₂, h => by
    simp only [simpleTypeUnitToNat_c, Nat.add_right_cancel_iff] at h
    have hp := congrArg Nat.unpair h
    simp only [Nat.unpair_pair, Prod.mk.injEq] at hp
    exact congrArg₂ SimpleType.arrow
      (simpleTypeUnitToNat_c_inj hp.1) (simpleTypeUnitToNat_c_inj hp.2)

private lemma ve2Subst_apply_comp {B F V : Type*} [DecidableEq V]
    (F₀ G₀ : V) (tF tG : NipkowTerm B F V) (X : V) :
    ve2Subst F₀ G₀ tF tG X =
      if X = F₀ then some tF else if X = G₀ then some tG else none :=
  rfl

private lemma cexRel_def_comp (h₁ h₂ : HeadAtom (CexConst ⊕ ℕ) (SimpleType Unit × ℕ)) :
    cexRel h₁ h₂ =
      match h₁, h₂ with
      | .const (.inl .a), .const (.inl .b) => halfUnitInterval
      | .const (.inl .b), .const (.inl .a) => halfUnitInterval
      | _, _ => if h₁ = h₂ then 1 else 0 := by
  cases h₁ with
  | bvar _ =>
    cases h₂ with
    | bvar _ | fvar _ => rfl
    | const c₂ => cases c₂ with | inr _ => rfl | inl c₂ => cases c₂ <;> rfl
  | fvar _ =>
    cases h₂ with
    | bvar _ | fvar _ => rfl
    | const c₂ => cases c₂ with | inr _ => rfl | inl c₂ => cases c₂ <;> rfl
  | const c₁ =>
    cases c₁ with
    | inr _ =>
      cases h₂ with
      | bvar _ | fvar _ => rfl
      | const c₂ => cases c₂ with | inr _ => rfl | inl c₂ => cases c₂ <;> rfl
    | inl c₁ =>
      cases c₁ <;> cases h₂ with
      | bvar _ | fvar _ => rfl
      | const c₂ => cases c₂ with | inr _ => rfl | inl c₂ => cases c₂ <;> rfl

/-- Counterexample disproving the literal `dom(τ)` conclusion in **Theorem 4**
(`TR-DK-Fuzzy-hopu.tex`, lines 754 and 780) under all standing paper assumptions on
`(cexSig, cexRel)`: on `eq = (F ≃^? G)`, `hopsu` binds both `F` and `G` to a fresh variable `H`,
yet the unifier `τ = {F ↦ a, G ↦ a, H ↦ c}` (`R_A(a, c) = 0`) solves `[eq]` with degree `1 ≥ μ`
while `¬ MoreGeneral cexSig TNorm.godel cexRel μ dom_τ σ τ` for `dom_τ = {F, G, H}`. -/
theorem thm4_dom_tau_counterexample
    (hfresh : HasFreshVars cexSig) {μ : unitInterval} (hμ_pos : 0 < μ) :
    Infinite (CexConst ⊕ ℕ) ∧
    Countable (CexConst ⊕ ℕ) ∧
    Infinite (SimpleType Unit × ℕ) ∧
    Countable (SimpleType Unit × ℕ) ∧
    (∀ δ : Unit, ∃ cst : CexConst ⊕ ℕ, cexSig.constType cst = .base δ) ∧
    (∀ τ : SimpleType Unit, Infinite { X : SimpleType Unit × ℕ // cexSig.varType X = τ }) ∧
    IsAlphabetFuzzyRel cexSig cexRel ∧
    IsSimilarityRel TNorm.godel cexRel ∧
    ∃ (eq : PatternUnifEq cexSig) (τ : Subst Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ))
      (dom_τ : Finset (SimpleType Unit × ℕ)) (σ : Subst Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ))
      (deg : unitInterval) (used : Finset (SimpleType Unit × ℕ)),
      (∀ X, X ∈ dom_τ ↔ τ X ≠ .fvar X) ∧
      { X : SimpleType Unit × ℕ | τ X ≠ .fvar X }.Finite ∧
      IsUnifier TNorm.godel cexRel μ (PatternUnifProb.toUnifProb [eq]) τ 1 ∧
      hopsu cexSig TNorm.godel cexRel μ hfresh (UnifConfig.init eq) = .running [] σ deg used ∧
      ¬ MoreGeneral cexSig TNorm.godel cexRel μ dom_τ σ τ := by
  have hcnt_F : Countable (CexConst ⊕ ℕ) :=
    @instCountableSum _ _ cexConstToNat_c_inj.countable inferInstance
  have hcnt_V : Countable (SimpleType Unit × ℕ) :=
    @instCountableProd _ _ simpleTypeUnitToNat_c_inj.countable inferInstance
  have hinf_V : Infinite (SimpleType Unit × ℕ) :=
    @Prod.infinite_of_right _ _ ⟨.base ()⟩ inferInstance
  refine ⟨inferInstance, hcnt_F, hinf_V, hcnt_V,
    fun _ ↦ ⟨.inl .a, rfl⟩, ?_, cexRel_isAlphabetFuzzyRel, cexRel_isSimilarityRel, ?_⟩
  · intro τ
    exact (Equiv.infinite_iff (α := ℕ)
      { toFun := fun n ↦ ⟨(τ, n), rfl⟩
        invFun := fun x ↦ x.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨τ', n⟩, h⟩ ↦ by cases h; rfl }).mp inferInstance
  · let F₀ : SimpleType Unit × ℕ := (.base (), 0)
    let G₀ : SimpleType Unit × ℕ := (.base (), 1)
    have hF_ne_G : F₀ ≠ G₀ := by simp [F₀, G₀]
    let eq : PatternUnifEq cexSig :=
      { ctx := []
        lhs := .flex F₀ []
        rhs := .flex G₀ []
        ty := .base ()
        lhs_wt := .flex (τs := []) rfl rfl (fun _ hk ↦ by simp at hk)
        rhs_wt := .flex (τs := []) rfl rfl (fun _ hk ↦ by simp at hk)
        lhs_pat := by simp [isNipkowPattern_flex]
        rhs_pat := by simp [isNipkowPattern_flex] }
    have heq_fv : eq.fv = {F₀, G₀} := by
      simp [PatternUnifEq.fv_apply, eq]
    have hprob_fv : PatternUnifProb.fv [eq] = {F₀, G₀} := by
      simp [PatternUnifProb.fv_cons, PatternUnifProb.fv_nil, heq_fv]
    let avoid₀ : Finset (SimpleType Unit × ℕ) := {F₀, G₀} ∪ PatternUnifProb.fv [eq]
    have havoid₀_eq : avoid₀ = {F₀, G₀} := by
      simp [avoid₀, hprob_fv]
    have hex_ve2 : ∃ s', VarElimStep cexSig ([eq], idPatternSubst, avoid₀) s' := by
      let H₀ := (hfresh.freshVar (.base ()) (avoid₀ ∪ PatternUnifProb.fv [eq])).1
      have hH₀_fresh : H₀ ∉ avoid₀ ∪ PatternUnifProb.fv [eq] := (hfresh.freshVar _ _).2.1
      have hH₀_ty : cexSig.varType H₀ = .base () := (hfresh.freshVar _ _).2.2
      let pH : NipkowTerm Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ) :=
        projFlexTerm (CexConst ⊕ ℕ) [] [] H₀ (commonBoundVars [] [])
      let ϑ₀ := ve2Subst F₀ G₀ pH pH
      have hpH_eq : pH = .flex H₀ [] := by
        change NipkowTerm.lams [] (.flex H₀ (posInBoundVars [] [])) = .flex H₀ []
        rfl
      have hwt₀ : IsWellTypedPatternSubst cexSig ϑ₀ := by
        intro X u hu
        simp only [ϑ₀, ve2Subst_apply_comp] at hu
        split_ifs at hu with h1 h2
        · subst h1; cases hu; rw [hpH_eq]
          exact .flex (τs := []) hH₀_ty rfl (fun _ hk ↦ by simp at hk)
        · subst h2; cases hu; rw [hpH_eq]
          exact .flex (τs := []) hH₀_ty rfl (fun _ hk ↦ by simp at hk)
      have hpat₀ : IsPatternPatternSubst ϑ₀ := by
        intro X u hu
        simp only [ϑ₀, ve2Subst_apply_comp] at hu
        split_ifs at hu <;> cases hu <;> rw [hpH_eq] <;> simp [isNipkowPattern_flex]
      exact ⟨_, VarElimStep.ve2 (τs := []) (σs := []) (δ := ()) (H := H₀)
        rfl rfl rfl hF_ne_G rfl rfl rfl rfl hH₀_fresh hwt₀ hpat₀⟩
    have hstep1 := varelimsu_eq cexSig [eq] idPatternSubst avoid₀
    cases hdet1 : varelimStepDet cexSig ([eq], idPatternSubst, avoid₀) with
    | none => exact False.elim ((varelimStepDet_eq_none_iff _ _).mp hdet1 hex_ve2)
    | some p =>
      rcases p with ⟨⟨Q₁, φ₁, av₁⟩, hve⟩
      rw [hdet1] at hstep1; dsimp only at hstep1
      cases hve with
      | abs hl _ _ _ _ _ _ => cases hl
      | ve1 _ hr _ _ _ _ _ _ _ _ _ => cases hr
      | @ve2 _ _ _ _ F₁ G₁ xs₁ ys₁ τs₁ σs₁ δ₁ H hl₁ hr₁ _ _ hF₁ hlen_xs hG₁ hlen_ys
          hH_fresh hwt_ve2 hpat_ve2 =>
        have hF₁_eq : F₁ = F₀ := by cases hl₁; rfl
        have hG₁_eq : G₁ = G₀ := by cases hr₁; rfl
        have hxs₁_eq : xs₁ = [] := by cases hl₁; rfl
        have hys₁_eq : ys₁ = [] := by cases hr₁; rfl
        subst hF₁_eq; subst hG₁_eq; subst hxs₁_eq; subst hys₁_eq
        cases δ₁
        have hτs₁ : τs₁ = [] := by cases τs₁ <;> simp at hlen_xs ⊢
        have hσs₁ : σs₁ = [] := by cases σs₁ <;> simp at hlen_ys ⊢
        subst hτs₁; subst hσs₁
        have hQ_nil : PatternUnifProb.subst hwt_ve2 hpat_ve2 ([] : PatternUnifProb cexSig) = [] :=
          rfl
        let φ₂_end : PatternSubst Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ) :=
          compPatternSubst idPatternSubst (ve2Subst F₀ G₀
            (projFlexTerm (CexConst ⊕ ℕ) [] ([] : List (SimpleType Unit)) H
              (commonBoundVars [] []))
            (projFlexTerm (CexConst ⊕ ℕ) [] ([] : List (SimpleType Unit)) H
              (commonBoundVars [] [])))
        let av₂_end := insert H (avoid₀ ∪ PatternUnifProb.fv [eq])
        have hstep2 := varelimsu_eq cexSig [] φ₂_end av₂_end
        have hdet2 : varelimStepDet cexSig ([], φ₂_end, av₂_end) = none :=
          (varelimStepDet_eq_none_iff _ _).mpr fun ⟨_, hs⟩ ↦ by cases hs
        rw [hdet2] at hstep2; dsimp only at hstep2
        rw [hQ_nil] at hstep1
        have hve_tot := hstep1.trans hstep2
        have hH_not_mem : H ∉ ({F₀, G₀} : Finset (SimpleType Unit × ℕ)) := fun hmem ↦
          hH_fresh (Finset.mem_union_right _ (hprob_fv ▸ hmem))
        have hH_ne_F : H ≠ F₀ := fun h ↦ hH_not_mem (by simp [h])
        have hH_ne_G : H ≠ G₀ := fun h ↦ hH_not_mem (by simp [h])
        have hp_eq :
            projFlexTerm (CexConst ⊕ ℕ) [] ([] : List (SimpleType Unit)) H
              (commonBoundVars [] []) = .flex H [] := rfl
        have hH_ty : cexSig.varType H = .base () := by
          have hwtF : NipkowTerm.WellTyped cexSig [] (.flex H []) (.base ()) :=
            hwt_ve2 F₀ (.flex H []) (by rw [← hp_eq, ve2Subst_apply_comp, ite_eq_left rfl])
          exact match hwtF with
          | .flex (τs := τs) (δ := δ) hty hlen _ => by
            cases δ
            rw [List.eq_nil_of_length_eq_zero hlen.symm, mkArrow_nil] at hty
            exact hty
        have hve_nil : (varelimsu cexSig [eq] idPatternSubst avoid₀).1 = [] := by rw [hve_tot]
        have hnotmem_F : F₀ ∉ eq.rhs.toTerm.fv := by
          simp [eq, hF_ne_G]
        have hsub_ins : insert F₀ eq.rhs.toTerm.fv ⊆ avoid₀ := by
          intro X hX; rw [havoid₀_eq]; simpa [eq, nipkowTerm_toTerm_fv_flex] using hX
        have hspec := varelimsu_spec cexSig eq F₀ [] avoid₀ rfl hnotmem_F hsub_ins
        let ϑ := restrictPatternSubst (insert F₀ eq.rhs.toTerm.fv)
          (varelimsu cexSig [eq] idPatternSubst avoid₀).2.1
        let σ := compSubst idSubst ϑ.toSubst
        let used := (varelimsu cexSig [eq] idPatternSubst avoid₀).2.2
        have hstep_lf : StepSU cexSig TNorm.godel cexRel μ hfresh (UnifConfig.init eq)
            (.running ([] : PatternUnifProb cexSig) σ 1 used) := by
          have hav_init : eq.fv ∪ PatternUnifProb.fv [eq] = avoid₀ := by
            rw [heq_fv, hprob_fv, havoid₀_eq, Finset.union_self]
          have hve_init : (varelimsu cexSig [eq] idPatternSubst
              (eq.fv ∪ PatternUnifProb.fv [eq])).1 = [] := by
            rwa [hav_init]
          have hspec' := varelimsu_spec cexSig eq F₀ []
            (eq.fv ∪ PatternUnifProb.fv [eq]) rfl hnotmem_F
            (by rwa [hav_init])
          have hlf := StepSU.lf (T := TNorm.godel) (R_A := cexRel) (μ := μ) (hfresh := hfresh)
            (eq := eq) (P := []) (σ := idSubst) (deg := 1)
            (used := eq.fv) rfl hnotmem_F hve_init hspec'.1 hspec'.2.1 rfl
          have hP_nil : PatternUnifProb.subst hspec'.1 hspec'.2.1
              ([] : PatternUnifProb cexSig) = [] := rfl
          rw [hP_nil, hav_init] at hlf
          exact hlf
        have hnf : Relation.IsNormalForm (StepSU cexSig TNorm.godel cexRel μ hfresh)
            (.running ([] : PatternUnifProb cexSig) σ 1 used) :=
          (isNormalForm_stepSU_iff cexSig TNorm.godel cexRel μ hfresh _).mpr
            (Or.inr ⟨σ, 1, used, rfl⟩)
        have hhopsu : hopsu cexSig TNorm.godel cexRel μ hfresh (UnifConfig.init eq) =
            .running [] σ 1 used :=
          (stepSU_eq_hopsu_of_hasNormalForm (Relation.ReflTransGen.single hstep_lf) hnf).symm
        have hϑ_F : ϑ F₀ = some (.flex H []) := by
          dsimp only [ϑ]
          rw [hve_tot, restrictPatternSubst_apply, ite_eq_left (by simp [eq])]
          dsimp only [φ₂_end]
          rw [compPatternSubst_apply, idPatternSubst_apply, ve2Subst_apply_comp,
            ite_eq_left rfl, hp_eq]
        have hϑ_H : ϑ H = none := by
          dsimp only [ϑ]
          rw [restrictPatternSubst_apply, ite_eq_right (by simp [eq, hH_ne_F, hH_ne_G])]
        have hσ_F : σ F₀ = .fvar H := by
          simp [σ, idSubst_comp, PatternSubst.toSubst_apply, hϑ_F, NipkowTerm.toTerm_flex]
        have hσ_H : σ H = .fvar H := by
          simp [σ, idSubst_comp, PatternSubst.toSubst_apply, hϑ_H]
        let τ : Subst Unit (CexConst ⊕ ℕ) (SimpleType Unit × ℕ) :=
          fun X ↦ if X = F₀ then .const (.inl .a)
            else if X = G₀ then .const (.inl .a)
            else if X = H then .const (.inl .c)
            else .fvar X
        let dom_τ : Finset (SimpleType Unit × ℕ) := {F₀, G₀, H}
        have hτ_wt : IsWellTypedSubst cexSig τ := fun X ↦ by
          dsimp only [τ]
          split_ifs with h1 h2 h3
          · subst h1; exact .const
          · subst h2; exact .const
          · subst h3; exact hH_ty ▸ .const
          · exact .fvar
        have hdom_iff : ∀ X, X ∈ dom_τ ↔ τ X ≠ .fvar X := by
          intro X
          simp only [dom_τ, Finset.mem_insert, Finset.mem_singleton, τ]
          constructor
          · rintro (rfl | rfl | rfl)
            · simp
            · simp [hF_ne_G.symm]
            · simp [hH_ne_F, hH_ne_G]
          · intro hne
            by_cases h1 : X = F₀
            · exact Or.inl h1
            · by_cases h2 : X = G₀
              · exact Or.inr (Or.inl h2)
              · by_cases h3 : X = H
                · exact Or.inr (Or.inr h3)
                · simp [h1, h2, h3] at hne
        have hdom_fin : { X : SimpleType Unit × ℕ | τ X ≠ .fvar X }.Finite :=
          dom_τ.finite_toSet.subset fun X hX ↦ (hdom_iff X).mpr hX
        have hτ_F : τ F₀ = .const (.inl .a) := by simp [τ]
        have hτ_H : τ H = .const (.inl .c) := by simp [τ, hH_ne_F, hH_ne_G]
        have huni_τ : IsUnifier TNorm.godel cexRel μ (PatternUnifProb.toUnifProb [eq]) τ 1 := by
          refine ⟨hτ_wt, ?_, le_top⟩
          rw [PatternUnifProb.toUnifProb_cons, PatternUnifProb.toUnifProb_nil,
            unifDegree_cons, unifDegree_nil, TNorm.godel.one_right]
          have hnorm_eq :
              etaLongBetaNorm (hasType_subst hτ_wt eq.toUnifEq.lhs_wt) =
              etaLongBetaNorm (hasType_subst hτ_wt eq.toUnifEq.rhs_wt) := by
            refine etaLongBetaNorm_congr_term ?_ _ _
            change eq.lhs.toTerm.subst τ = eq.rhs.toTerm.subst τ
            simp [eq, NipkowTerm.toTerm_flex, τ, hF_ne_G.symm]
          exact termSim_eq_one_of_etaLongBetaNorm_eq TNorm.godel
            cexRel_isSimilarityRel.isProximityRel _ _ hnorm_eq
        refine ⟨eq, τ, dom_τ, σ, 1, used, hdom_iff, hdom_fin, huni_τ, hhopsu, ?_⟩
        rintro ⟨ψ, hψ, hgen⟩
        obtain ⟨hF1, hF2, hsimF⟩ := hgen F₀ (by simp [dom_τ])
        obtain ⟨hH1, hH2, hsimH⟩ := hgen H (by simp [dom_τ])
        have hψH_base : HasType cexSig [] (ψ H) (.base ()) := hH_ty ▸ hψ H
        have heta_cast : etaLongBetaNorm hψH_base = etaLongBetaNorm (hψ H) := by
          have hcast : ∀ {τ₁ τ₂ : SimpleType Unit} (h : τ₁ = τ₂)
              (ht : HasType cexSig [] (ψ H) τ₁),
              etaLongBetaNorm (h ▸ ht) = etaLongBetaNorm ht := by
            intro τ₁ τ₂ h ht; subst h; rfl
          exact hcast hH_ty (hψ H)
        have hcongrF := termSim_congr_eta TNorm.godel cexRel hF1 hF2
          (hψ H) (hτ_wt F₀)
          ((etaLongBetaNorm_congr_term (by rw [hσ_F, subst_fvar]) hF1 hψH_base).trans heta_cast)
          rfl
        have hcongrH := termSim_congr_eta TNorm.godel cexRel hH1 hH2
          (hψ H) (hτ_wt H)
          (etaLongBetaNorm_congr_term (by rw [hσ_H, subst_fvar]) hH1 (hψ H)) rfl
        have hμ_F : μ ≤ termSim TNorm.godel cexRel (hτ_wt F₀) (hψ H) := by
          have h1 : μ ≤ termSim TNorm.godel cexRel (hψ H) (hτ_wt F₀) :=
            hsimF.trans_eq hcongrF
          rwa [(termSim_similarity TNorm.godel cexRel_isSimilarityRel
            (hτ_wt F₀) (hψ H) (hτ_wt H)).2.1]
        have hμ_H : μ ≤ termSim TNorm.godel cexRel (hψ H) (hτ_wt H) :=
          hsimH.trans_eq hcongrH
        have htr := (termSim_similarity TNorm.godel cexRel_isSimilarityRel
          (hτ_wt F₀) (hψ H) (hτ_wt H)).2.2
        rw [TNorm.godel_apply] at htr
        have hμ_ac : μ ≤ termSim TNorm.godel cexRel (hτ_wt F₀) (hτ_wt H) :=
          (le_min hμ_F hμ_H).trans htr
        have hwt_a : NormalTerm.WellTyped cexSig [] (.neutral (.const (.inl .a)) []) (.base ()) :=
          .neutral (τs := []) rfl rfl (fun _ hk ↦ by simp at hk)
        have hwt_c : NormalTerm.WellTyped cexSig [] (.neutral (.const (.inl .c)) []) (.base ()) :=
          .neutral (τs := []) rfl rfl (fun _ hk ↦ by simp at hk)
        have hna : etaLongBetaNorm (hτ_wt F₀) = .neutral (.const (.inl .a)) [] :=
          (etaLongBetaNorm_congr_term (by simp [hτ_F]) _ hwt_a.toTerm_hasType).trans
            (etaLongBetaNorm_eq_self hwt_a)
        have hwc_base : HasType cexSig [] (.const (.inl .c)) (.base ()) :=
          HasType.const (sig := cexSig) (Γ := []) (c := Sum.inl .c)
        have hwc : HasType cexSig [] (.const (.inl .c)) (cexSig.varType H) :=
          hH_ty.symm ▸ hwc_base
        have hwc_cast : etaLongBetaNorm hwc = etaLongBetaNorm hwc_base := by
          have hcast : ∀ {τ₁ τ₂ : SimpleType Unit} (h : τ₁ = τ₂)
              (ht : HasType cexSig [] (.const (.inl .c)) τ₁),
              etaLongBetaNorm (h ▸ ht) = etaLongBetaNorm ht := by
            intro τ₁ τ₂ h ht; subst h; rfl
          exact hcast hH_ty.symm hwc_base
        have hnc : etaLongBetaNorm (hτ_wt H) = .neutral (.const (.inl .c)) [] :=
          (etaLongBetaNorm_congr_term hτ_H (hτ_wt H) hwc).trans
            (hwc_cast.trans ((etaLongBetaNorm_congr_term
              (by rw [NormalTerm.toTerm_neutral, List.map_nil, Term.apps_nil,
                HeadAtom.toTerm_const])
              hwc_base hwt_c.toTerm_hasType).trans (etaLongBetaNorm_eq_self hwt_c)))
        have hzero : termSim TNorm.godel cexRel (hτ_wt F₀) (hτ_wt H) = 0 := by
          change normalTermSim TNorm.godel cexRel
            (etaLongBetaNorm (hτ_wt F₀)) (etaLongBetaNorm (hτ_wt H)) = 0
          rw [hna, hnc, normalTermSim_neutral_neutral]
          simp [cexRel_def_comp]
        rw [hzero] at hμ_ac
        exact absurd (lt_of_lt_of_le hμ_pos hμ_ac) (lt_irrefl 0)

end MainCompleteness

end Papers.arxiv_2507_13208
