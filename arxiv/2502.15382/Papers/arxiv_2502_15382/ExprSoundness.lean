module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Rubbens, Petra van den Bos, Marieke
   Huisman, "Verified Parameterized Choreographies Technical Report", arXiv:2502.15382,
   https://arxiv.org/abs/2502.15382. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15382.Syntax
public import Papers.arxiv_2502_15382.ChorProjection
public import Papers.arxiv_2502_15382.EndpointProjection
public import Papers.arxiv_2502_15382.Semantics

/-!
# Soundness of `sort`, Expression Projections, Unanimity, and Index Inversion

Proves the semantic correctness of the auxiliary definitions (`sort`, `invertIndexExpr`) and
expression-level choreographic and endpoint projection rules from Sections 2–4 of
*Verified Parameterized Choreographies Technical Report* (`arXiv:2502.15382`).

## Main results

- `sort_ne_imp_runtime_ne`, `sort_ne_imp_not_mem_target`, `sort_eq_not_imp_runtime_eq`:
  soundness and strict over-approximation of `sort` (`main.tex:867, 899`).
- `cpChorHeapConfined_eq_epChorHeap`: exact pointwise equivalence between confined choreographic
  projection `⦃H_chor⦄_p` and endpoint projection `⟦H_chor⟧_p`.
- `cpExprSkip_sound`, `cpExprIndex_sound`, `cpExprRange_sound`, `cpExpr_global_iff_forall_epExpr`:
  soundness of `CpExpr`, `CpExprSkip`, `CpExprIndex`, and `CpExprRange` (`main.tex:899, 909, 911`).
- `unanimous_implies_singular_ep_agrees` and `semUnanimous_iff_ep_agrees_with_cp`:
  branch unanimity guarantees every participating endpoint agrees with the global choreographic
  condition (`main.tex:842, 903, 911`).
- `invertIndexExpr_sound` and `invertIndexExpr_injective`: soundness and global injectivity of
  VeyMont's pattern-matching index inverter (`main.tex:960`).
-/

public section

namespace Papers.arxiv_2502_15382

/-! ## Section 2: Soundness and Strict Approximation of `sort` (`main.tex:848-868`) -/

/-- If two singular endpoint references have distinct sorts, their runtime endpoints are distinct
(Section 2, `main.tex:867`: "if `sort(F[i]) ≠ sort(G[j])`, then `F[i]` and `G[j]` are distinct"). -/
theorem sort_ne_imp_runtime_ne {σ : Store} {r₁ r₂ : SingularRef} {p₁ p₂ : RuntimeEndpoint}
    (hne : r₁.sort ≠ r₂.sort) (h₁ : evalSingular σ r₁ = some p₁)
    (h₂ : evalSingular σ r₂ = some p₂) :
    p₁ ≠ p₂ := by
  intro heq
  subst heq
  exact hne ((evalSingular_sort h₁).symm.trans (evalSingular_sort h₂))

/-- If `sort(α) ≠ sort(r)`, then the runtime endpoint denoted by `r` does not belong to `α`
(Section 3, `main.tex:899`: "`sort(α) ≠ sort(r)` guarantees that the expression is not relevant
to `r`"). -/
theorem sort_ne_imp_not_mem_target {σ : Store} {α : EndpointTarget} {r : SingularRef}
    {p : RuntimeEndpoint} (hne : α.sort ≠ r.sort) (hr : evalSingular σ r = some p) :
    p ∉ evalTarget σ α := by
  intro hmem
  exact hne ((evalTarget_sort hmem).symm.trans (evalSingular_sort hr))

/-- `sort` is a strict sound approximation: two distinct indexed family members `F[0]` and `F[1]`
share the same sort `F` while denoting distinct runtime endpoints (`main.tex:867`). -/
theorem sort_eq_not_imp_runtime_eq (σ : Store) :
    ∃ r₁ r₂ : SingularRef, ∃ p₁ p₂ : RuntimeEndpoint,
      r₁.sort = r₂.sort ∧
      evalSingular σ r₁ = some p₁ ∧
      evalSingular σ r₂ = some p₂ ∧
      p₁ ≠ p₂ := by
  refine ⟨.famIdx "F" (.intLit 0), .famIdx "F" (.intLit 1),
    .familyMember "F" 0, .familyMember "F" 1, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · intro h
    cases h

/-! ## Choreographic vs. Endpoint Expression Projection Equivalence (`main.tex:899, 909, 911`) -/

/-- Exact pointwise correspondence between confined choreographic expression projection `⦃H⦄_p`
(evaluated globally) and endpoint projection `⟦H⟧_p` (evaluated in `p`'s confined memory). -/
theorem cpChorHeapConfined_eq_epChorHeap (σ : Store) (h : StratifiedHeap)
    (p : RuntimeEndpoint) :
    ∀ H : ChorHeapExpr,
      evalHeap σ h none none (cpChorHeapConfined p.toSingularRef H) =
        evalHeap σ h none (some p) (epChorHeap p.toSingularRef H)
  | .endpoint α expr => by
      by_cases hsort : α.sort ≠ p.toSingularRef.sort
      · rw [cpExprSkip_eq α p.toSingularRef expr hsort,
          epExprSkip_eq α p.toSingularRef expr hsort,
          evalHeap_trueExpr, evalHeap_trueExpr]
      · push Not at hsort
        cases p with
        | singular e =>
            cases α with
            | single r =>
                cases r with
                | singular e' =>
                    simp only [RuntimeEndpoint.toSingularRef_singular, EndpointTarget.sort_single,
                      SingularRef.sort_singular, EndpointSort.singular.injEq] at hsort
                    subst e'
                    simp only [RuntimeEndpoint.toSingularRef_singular,
                      cpChorHeapConfined_singular_self, epExpr_eq]
                    exact evalHeap_confined_eq σ h none none (.singular e) expr
                      (evalSingular_singular σ e)
                | famIdx F idx =>
                    simp at hsort
            | range F j lo hi =>
                simp at hsort
        | familyMember F k =>
            cases α with
            | single r =>
                cases r with
                | singular e' =>
                    simp at hsort
                | famIdx F' idx =>
                    simp only [RuntimeEndpoint.toSingularRef_familyMember,
                      EndpointTarget.sort_single, SingularRef.sort_famIdx,
                      EndpointSort.family.injEq] at hsort
                    subst F'
                    simp only [RuntimeEndpoint.toSingularRef_familyMember,
                      cpChorHeapConfined_famIdx_same, epExprIndex_eq]
                    rw [evalHeap_imp_eq, evalHeap_imp_eq, evalHeap_pure, evalHeap_pure]
                    cases evalPure σ (.eq (.intLit k) idx) with
                    | none => rfl
                    | some v =>
                        cases v with
                        | bool b =>
                            cases b with
                            | false => rfl
                            | true =>
                                dsimp only
                                rw [evalHeap_confined_eq σ h none none (.famIdx F (.intLit k)) expr
                                  (evalSingular_famIdx_intLit σ F k)]
                        | _ => rfl
            | range F' j lo hi =>
                simp only [RuntimeEndpoint.toSingularRef_familyMember,
                  EndpointTarget.sort_range, SingularRef.sort_famIdx,
                  EndpointSort.family.injEq] at hsort
                subst F'
                simp only [RuntimeEndpoint.toSingularRef_familyMember, cpExprIndex_eq, epRange_eq]
                rw [evalHeap_imp_eq, evalHeap_imp_eq, HeapExpr.rangeGuard_eq,
                  evalHeap_pure, evalHeap_pure]
                cases evalPure σ (.and (.le lo (.intLit k)) (.lt (.intLit k) hi)) with
                | none => rfl
                | some v =>
                    cases v with
                    | bool b =>
                        cases b with
                        | false => rfl
                        | true =>
                            dsimp only
                            rw [evalHeap_confined_eq σ h none none (.famIdx F (.intLit k)) _
                              (evalSingular_famIdx_intLit σ F k)]
                    | _ => rfl
  | .and h₁ h₂ => by
      simp only [cpChorHeapConfined_and, epAnd_eq]
      rw [evalHeap_and_eq, evalHeap_and_eq,
        cpChorHeapConfined_eq_epChorHeap σ h p h₁,
        cpChorHeapConfined_eq_epChorHeap σ h p h₂]

/-- Evaluating `HeapExpr.rangeGuard lo hi (.intLit k)` when `lo` and `hi` evaluate to `l` and
`u`. -/
theorem evalHeap_rangeGuard_intLit (σ : Store) (h : StratifiedHeap)
    (thisObj owner : Option RuntimeEndpoint) (lo hi : PureExpr) {l u : ℤ} (k : ℤ)
    (hlo : evalPureInt σ lo = some l) (hhi : evalPureInt σ hi = some u) :
    evalHeap σ h thisObj owner (HeapExpr.rangeGuard lo hi (.intLit k)) =
      some (.bool (decide (l ≤ k) && decide (k < u))) := by
  have hl : evalPure σ lo = some (.int l) := (evalPureInt_eq_some_iff σ lo l).mp hlo
  have hu : evalPure σ hi = some (.int u) := (evalPureInt_eq_some_iff σ hi u).mp hhi
  rw [HeapExpr.rangeGuard_eq, evalHeap_pure, evalPure_and_eq, evalPure_le_eq, evalPure_lt_eq,
    hl, hu, evalPure_intLit]

/-- Soundness of `CpExprSkip` (`main.tex:899`): when `sort(α) ≠ sort(r)`, `r` is outside `α`
and the confined projection evaluates to `true`. -/
theorem cpExprSkip_sound {σ : Store} {h : StratifiedHeap} {α : EndpointTarget}
    {r : SingularRef} {p : RuntimeEndpoint} (E : HeapExpr)
    (hne : α.sort ≠ r.sort) (hr : evalSingular σ r = some p) :
    p ∉ evalTarget σ α ∧
      evalHeap σ h none none (cpChorHeapConfined r (.endpoint α E)) = some (.bool true) := by
  refine ⟨sort_ne_imp_not_mem_target hne hr, ?_⟩
  rw [cpExprSkip_eq α r E hne, evalHeap_trueExpr]

/-- Soundness of `CpExprIndex` (`main.tex:911`): projecting `(\endpoint F[j := lo .. hi]; E)`
under confinement target `F[k]` evaluates to `true` iff whenever `k ∈ [l, u)`, `E[j := k]` holds
in `F[k]`'s memory stratum. -/
theorem cpExprIndex_sound (σ : Store) (h : StratifiedHeap) (F : FamilyName) (j : VarName)
    (lo hi : PureExpr) (E : HeapExpr) {l u : ℤ} (k : ℤ)
    (hlo : evalPureInt σ lo = some l) (hhi : evalPureInt σ hi = some u) :
    evalHeap σ h none none
      (cpChorHeapConfined (.famIdx F (.intLit k)) (.endpoint (.range F j lo hi) E)) =
        some (.bool true) ↔
      (l ≤ k → k < u →
        evalHeap (Function.update σ j (.int k)) h none (some (.familyMember F k)) E =
          some (.bool true)) := by
  rw [cpExprIndex_eq]
  have hrg := evalHeap_rangeGuard_intLit σ h none none lo hi k hlo hhi
  rw [evalHeap_imp_eq_true_of_bool σ h none none _ _ hrg]
  rw [evalHeap_confined_eq σ h none none (.famIdx F (.intLit k)) _
    (evalSingular_famIdx_intLit σ F k)]
  rw [evalHeap_substVar σ h none j (.intLit k) (.int k) (evalPure_intLit σ k)
    (PureExpr.freeVars_intLit k)]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_imp]

/-- Soundness of `CpExprRange` (`main.tex:909`): `⦃(\endpoint F[i := lo .. hi]; E)⦄` evaluates to
`true` iff `E[i := k]` evaluates to `true` in `F[k]`'s stratum for all `k ∈ [l, u)`. -/
theorem cpExprRange_sound (σ : Store) (h : StratifiedHeap) (F : FamilyName) (i : VarName)
    (lo hi : PureExpr) (E : HeapExpr) {l u : ℤ}
    (hlo : evalPureInt σ lo = some l) (hhi : evalPureInt σ hi = some u) :
    evalHeap σ h none none (cpChorHeap (.endpoint (.range F i lo hi) E)) = some (.bool true) ↔
      ∀ k : ℤ, l ≤ k → k < u →
        evalHeap (Function.update σ i (.int k)) h none (some (.familyMember F k)) E =
          some (.bool true) := by
  rw [cpExprRange_eq, evalHeap_forallRange_eq_true]
  constructor
  · rintro ⟨l', u', hl', hu', hall⟩ k hlk hku
    rw [hlo, Option.some.injEq] at hl'
    rw [hhi, Option.some.injEq] at hu'
    subst hl'
    subst hu'
    have hk := hall k hlk hku
    have hsing : evalSingular (Function.update σ i (.int k)) (.famIdx F (.var i)) =
        some (.familyMember F k) := by
      rw [evalSingular_famIdx_eq_some_iff]
      refine ⟨k, ?_, rfl⟩
      rw [evalPureInt_eq_some_iff, evalPure_var, Function.update_self]
    rwa [evalHeap_confined_eq _ _ _ _ _ _ hsing] at hk
  · intro hall
    refine ⟨l, u, hlo, hhi, ?_⟩
    intro k hlk hku
    have hsing : evalSingular (Function.update σ i (.int k)) (.famIdx F (.var i)) =
        some (.familyMember F k) := by
      rw [evalSingular_famIdx_eq_some_iff]
      refine ⟨k, ?_, rfl⟩
      rw [evalPureInt_eq_some_iff, evalPure_var, Function.update_self]
    rw [evalHeap_confined_eq _ _ _ _ _ _ hsing]
    exact hall k hlk hku

/-- Well-formedness of targets in a choreographic expression: every singular index and range bound
evaluates to an integer under store `σ`. -/
def ChorHeapExpr.WellScoped (σ : Store) : ChorHeapExpr → Prop
  | .endpoint (.single r) _ => ∃ p, evalSingular σ r = some p
  | .endpoint (.range _ _ lo hi) _ =>
      (∃ l, evalPureInt σ lo = some l) ∧ (∃ u, evalPureInt σ hi = some u)
  | .and h₁ h₂ => h₁.WellScoped σ ∧ h₂.WellScoped σ

/-- Well-scopedness characterization for a singular endpoint expression. -/
theorem ChorHeapExpr.wellScoped_single_iff (σ : Store) (r : SingularRef) (E : HeapExpr) :
    (ChorHeapExpr.endpoint (.single r) E).WellScoped σ ↔ ∃ p, evalSingular σ r = some p := by
  rw [ChorHeapExpr.WellScoped]

/-- Well-scopedness characterization for a range endpoint expression. -/
theorem ChorHeapExpr.wellScoped_range_iff (σ : Store) (F : FamilyName) (i : VarName)
    (lo hi : PureExpr) (E : HeapExpr) :
    (ChorHeapExpr.endpoint (.range F i lo hi) E).WellScoped σ ↔
      (∃ l, evalPureInt σ lo = some l) ∧ (∃ u, evalPureInt σ hi = some u) := by
  rw [ChorHeapExpr.WellScoped]

/-- Well-scopedness characterization for a choreographic conjunction. -/
theorem ChorHeapExpr.wellScoped_and_iff (σ : Store) (h₁ h₂ : ChorHeapExpr) :
    (ChorHeapExpr.and h₁ h₂).WellScoped σ ↔ h₁.WellScoped σ ∧ h₂.WellScoped σ := by
  rw [ChorHeapExpr.WellScoped]

/-- Master equivalence between global choreographic projection and endpoint projections
(`main.tex:842, 909`): for any well-scoped choreographic heap expression `H`, `⦃H⦄` holds globally
if and only if every runtime endpoint `p` evaluates its endpoint projection `⟦H⟧_p` to `true`. -/
theorem cpExpr_global_iff_forall_epExpr (σ : Store) (h : StratifiedHeap) :
    ∀ H : ChorHeapExpr, H.WellScoped σ →
      (evalHeap σ h none none (cpChorHeap H) = some (.bool true) ↔
        ∀ p : RuntimeEndpoint,
          evalHeap σ h none (some p) (epChorHeap p.toSingularRef H) = some (.bool true))
  | .endpoint (.single (.singular e)) E, _ => by
      rw [cpExpr_eq, evalHeap_confined_eq σ h none none (.singular e) E (evalSingular_singular σ e)]
      constructor
      · intro he p
        by_cases hp : p = .singular e
        · subst hp
          simpa only [RuntimeEndpoint.toSingularRef_singular, epExpr_eq] using he
        · have hne : (EndpointTarget.single (.singular e)).sort ≠ p.toSingularRef.sort := by
            cases p with
            | singular e' =>
                have : e ≠ e' := fun hEq => hp (by rw [hEq])
                simp [this]
            | familyMember F k => simp
          rw [epExprSkip_eq _ _ _ hne, evalHeap_trueExpr]
      · intro hall
        have he := hall (.singular e)
        simpa only [RuntimeEndpoint.toSingularRef_singular, epExpr_eq] using he
  | .endpoint (.single (.famIdx F idx)) E, hws => by
      rcases hws with ⟨p0, hp0⟩
      rw [evalSingular_famIdx_eq_some_iff] at hp0
      rcases hp0 with ⟨k0, hidx, rfl⟩
      have hidxPure : evalPure σ idx = some (.int k0) :=
        (evalPureInt_eq_some_iff σ idx k0).mp hidx
      have hsing : evalSingular σ (.famIdx F idx) = some (.familyMember F k0) :=
        (evalSingular_famIdx_eq_some_iff σ F idx (.familyMember F k0)).mpr ⟨k0, hidx, rfl⟩
      rw [cpExpr_eq, evalHeap_confined_eq σ h none none (.famIdx F idx) E hsing]
      constructor
      · intro hE p
        cases p with
        | singular e =>
            have hne : (EndpointTarget.single (.famIdx F idx)).sort ≠
                (RuntimeEndpoint.singular e).toSingularRef.sort := by simp
            rw [epExprSkip_eq _ _ _ hne, evalHeap_trueExpr]
        | familyMember F' k =>
            by_cases hF : F = F'
            · subst hF
              simp only [RuntimeEndpoint.toSingularRef_familyMember, epExprIndex_eq]
              have heq : evalHeap σ h none (some (.familyMember F k))
                  (.pure (.eq (.intLit k) idx)) = some (.bool (decide (k = k0))) := by
                rw [evalHeap_pure, evalPure_eq_eq, evalPure_intLit, hidxPure]
                simp
              rw [evalHeap_imp_eq_true_of_bool _ _ _ _ _ _ heq]
              intro hk
              have hkk : k = k0 := by simpa using hk
              subst hkk
              exact hE
            · have hne : (EndpointTarget.single (.famIdx F idx)).sort ≠
                  (RuntimeEndpoint.familyMember F' k).toSingularRef.sort := by
                simp [hF]
              rw [epExprSkip_eq _ _ _ hne, evalHeap_trueExpr]
      · intro hall
        have hk0 := hall (.familyMember F k0)
        simp only [RuntimeEndpoint.toSingularRef_familyMember, epExprIndex_eq] at hk0
        have heq : evalHeap σ h none (some (.familyMember F k0))
            (.pure (.eq (.intLit k0) idx)) = some (.bool true) := by
          rw [evalHeap_pure, evalPure_eq_eq, evalPure_intLit, hidxPure]
          simp
        exact (evalHeap_imp_eq_true_of_bool _ _ _ _ _ _ heq).mp hk0 rfl
  | .endpoint (.range F j lo hi) E, ⟨⟨l, hlo⟩, ⟨u, hhi⟩⟩ => by
      rw [cpExprRange_sound σ h F j lo hi E hlo hhi]
      constructor
      · intro hall p
        rw [← cpChorHeapConfined_eq_epChorHeap]
        cases p with
        | singular e =>
            have hne : (EndpointTarget.range F j lo hi).sort ≠
                (RuntimeEndpoint.singular e).toSingularRef.sort := by simp
            rw [cpExprSkip_eq _ _ _ hne, evalHeap_trueExpr]
        | familyMember F' k =>
            by_cases hF : F = F'
            · subst hF
              rw [RuntimeEndpoint.toSingularRef_familyMember]
              exact (cpExprIndex_sound σ h F j lo hi E k hlo hhi).mpr (hall k)
            · have hne : (EndpointTarget.range F j lo hi).sort ≠
                  (RuntimeEndpoint.familyMember F' k).toSingularRef.sort := by
                simp [hF]
              rw [cpExprSkip_eq _ _ _ hne, evalHeap_trueExpr]
      · intro hall k hlk hku
        have hp := hall (.familyMember F k)
        rw [← cpChorHeapConfined_eq_epChorHeap, RuntimeEndpoint.toSingularRef_familyMember] at hp
        exact (cpExprIndex_sound σ h F j lo hi E k hlo hhi).mp hp hlk hku
  | .and h₁ h₂, ⟨hw₁, hw₂⟩ => by
      simp only [cpChorHeap_and, evalHeap_and_eq_true, epAnd_eq]
      rw [cpExpr_global_iff_forall_epExpr σ h h₁ hw₁,
        cpExpr_global_iff_forall_epExpr σ h h₂ hw₂, forall_and]

/-! ## Branch Unanimity Soundness (`main.tex:842, 903, 911`) -/

private theorem evalHeap_conjAll_eq_true (σ : Store) (h : StratifiedHeap)
    (thisObj owner : Option RuntimeEndpoint) :
    ∀ es : List HeapExpr,
      evalHeap σ h thisObj owner (HeapExpr.conjAll es) = some (.bool true) ↔
        ∀ e ∈ es, evalHeap σ h thisObj owner e = some (.bool true)
  | [] => by simp
  | [e] => by simp
  | e₁ :: e₂ :: es => by
      rw [HeapExpr.conjAll_cons_cons, evalHeap_and_eq_true,
        evalHeap_conjAll_eq_true σ h thisObj owner (e₂ :: es)]
      simp only [List.mem_cons, forall_eq_or_imp]

/-- Endpoint projection of any choreographic heap expression at an endpoint `p` not covered by
any target of `H` always evaluates to `true` (`main.tex:842, 946`). -/
theorem epChorHeap_uncovered_eq_true (σ : Store) (h : StratifiedHeap) (p : RuntimeEndpoint) :
    ∀ H : ChorHeapExpr, H.WellScoped σ →
      (∀ α ∈ H.targets, p ∉ evalTarget σ α) →
      evalHeap σ h none (some p) (epChorHeap p.toSingularRef H) = some (.bool true)
  | .endpoint (.single (.singular e)) E, _, hnot => by
      have hne : p ≠ .singular e := by
        intro hp
        apply hnot (.single (.singular e)) (by simp)
        rw [mem_evalTarget_single, evalSingular_singular, hp]
      have hsort : (EndpointTarget.single (.singular e)).sort ≠ p.toSingularRef.sort := by
        cases p with
        | singular e' =>
            have : e ≠ e' := fun he => hne (by rw [he])
            simp [this]
        | familyMember F k => simp
      rw [epExprSkip_eq _ _ _ hsort, evalHeap_trueExpr]
  | .endpoint (.single (.famIdx F idx)) E, ⟨p0, hp0⟩, hnot => by
      cases p with
      | singular e =>
          have hsort : (EndpointTarget.single (.famIdx F idx)).sort ≠
              (RuntimeEndpoint.singular e).toSingularRef.sort := by simp
          rw [epExprSkip_eq _ _ _ hsort, evalHeap_trueExpr]
      | familyMember F' k =>
          by_cases hF : F = F'
          · subst hF
            rw [evalSingular_famIdx_eq_some_iff] at hp0
            rcases hp0 with ⟨k0, hidx, rfl⟩
            have hne : k ≠ k0 := by
              intro hk
              subst hk
              apply hnot (.single (.famIdx F idx)) (by simp)
              rw [mem_evalTarget_single, evalSingular_famIdx_eq_some_iff]
              exact ⟨k, hidx, rfl⟩
            have hidxPure : evalPure σ idx = some (.int k0) :=
              (evalPureInt_eq_some_iff σ idx k0).mp hidx
            simp only [RuntimeEndpoint.toSingularRef_familyMember, epExprIndex_eq]
            have hfalse : evalHeap σ h none (some (.familyMember F k))
                (.pure (.eq (.intLit k) idx)) = some (.bool false) := by
              rw [evalHeap_pure, evalPure_eq_eq, evalPure_intLit, hidxPure]
              simp [hne]
            rw [evalHeap_imp_eq_true_of_bool _ _ _ _ _ _ hfalse]
            intro hc
            exact absurd hc (by decide)
          · have hsort : (EndpointTarget.single (.famIdx F idx)).sort ≠
                (RuntimeEndpoint.familyMember F' k).toSingularRef.sort := by simp [hF]
            rw [epExprSkip_eq _ _ _ hsort, evalHeap_trueExpr]
  | .endpoint (.range F j lo hi) E, ⟨⟨l, hlo⟩, ⟨u, hhi⟩⟩, hnot => by
      cases p with
      | singular e =>
          have hsort : (EndpointTarget.range F j lo hi).sort ≠
              (RuntimeEndpoint.singular e).toSingularRef.sort := by simp
          rw [epExprSkip_eq _ _ _ hsort, evalHeap_trueExpr]
      | familyMember F' k =>
          by_cases hF : F = F'
          · subst hF
            rw [← cpChorHeapConfined_eq_epChorHeap, RuntimeEndpoint.toSingularRef_familyMember]
            rw [cpExprIndex_sound σ h F j lo hi E k hlo hhi]
            intro hlk hku
            exfalso
            apply hnot (.range F j lo hi) (by simp)
            rw [mem_evalTarget_range]
            exact ⟨l, u, k, hlo, hhi, hlk, hku, rfl⟩
          · have hsort : (EndpointTarget.range F j lo hi).sort ≠
                (RuntimeEndpoint.familyMember F' k).toSingularRef.sort := by simp [hF]
            rw [epExprSkip_eq _ _ _ hsort, evalHeap_trueExpr]
  | .and h₁ h₂, ⟨hw₁, hw₂⟩, hnot => by
      simp only [ChorHeapExpr.targets_and, List.mem_append] at hnot
      rw [epAnd_eq, evalHeap_and_eq_true]
      exact ⟨epChorHeap_uncovered_eq_true σ h p h₁ hw₁ (fun α hα => hnot α (Or.inl hα)),
        epChorHeap_uncovered_eq_true σ h p h₂ hw₂ (fun α hα => hnot α (Or.inr hα))⟩

/-- Branch unanimity theorem for singular-endpoint targets (`main.tex:842, 903`): whenever
`unanimousExpr H` evaluates to `true` and `cpChorHeap H` evaluates to `b`, every closed singular
target `p.toSingularRef` occurring in `H` evaluates its endpoint projection `⟦H⟧_p` to `b`. -/
theorem unanimous_implies_singular_ep_agrees (σ : Store) (h : StratifiedHeap)
    (H : ChorHeapExpr) (p : RuntimeEndpoint) (b : Bool)
    (hmem : EndpointTarget.single p.toSingularRef ∈ H.targets)
    (hun : evalHeap σ h none none (unanimousExpr H) = some (.bool true))
    (hglob : evalHeap σ h none none (cpChorHeap H) = some (.bool b)) :
    evalHeap σ h none (some p) (epChorHeap p.toSingularRef H) = some (.bool b) := by
  rw [unanimousExpr_eq_conjAll, evalHeap_conjAll_eq_true] at hun
  have hat := hun (unanimousAtTarget H (.single p.toSingularRef))
    (List.mem_map.mpr ⟨.single p.toSingularRef, hmem, rfl⟩)
  rw [unanimousAtTarget_single, evalHeap_eq_eq, hglob,
    cpChorHeapConfined_eq_epChorHeap σ h p H] at hat
  cases hev : evalHeap σ h none (some p) (epChorHeap p.toSingularRef H) with
  | none => simp [hev] at hat
  | some v =>
      simp only [hev, Option.some.injEq, Val.bool.injEq, decide_eq_true_eq] at hat
      rw [hat]

/-- Semantic branch unanimity predicate: all runtime endpoints covered by `H` evaluate their
endpoint projection `⟦H⟧_p` identically to each other (`main.tex:842, 903, 911`). -/
def SemUnanimous (σ : Store) (h : StratifiedHeap) (H : ChorHeapExpr) : Prop :=
  ∀ p q : RuntimeEndpoint,
    (∃ α ∈ H.targets, p ∈ evalTarget σ α) →
    (∃ β ∈ H.targets, q ∈ evalTarget σ β) →
    evalHeap σ h none (some p) (epChorHeap p.toSingularRef H) =
      evalHeap σ h none (some q) (epChorHeap q.toSingularRef H)

/-- Characterization of `SemUnanimous`. -/
theorem semUnanimous_iff (σ : Store) (h : StratifiedHeap) (H : ChorHeapExpr) :
    SemUnanimous σ h H ↔
      ∀ p q : RuntimeEndpoint,
        (∃ α ∈ H.targets, p ∈ evalTarget σ α) →
        (∃ β ∈ H.targets, q ∈ evalTarget σ β) →
        evalHeap σ h none (some p) (epChorHeap p.toSingularRef H) =
          evalHeap σ h none (some q) (epChorHeap q.toSingularRef H) := by
  rw [SemUnanimous]

/-- Master unanimity soundness theorem (`main.tex:842, 903`): under `SemUnanimous σ h H`,
every covered endpoint `p` evaluates `⟦H⟧_p` to `true` if and only if the global choreographic
projection `⦃H⦄` evaluates to `true`. -/
theorem semUnanimous_iff_ep_agrees_with_cp (σ : Store) (h : StratifiedHeap)
    (H : ChorHeapExpr) (hws : H.WellScoped σ)
    (hun : SemUnanimous σ h H)
    {p : RuntimeEndpoint} (hcov : ∃ α ∈ H.targets, p ∈ evalTarget σ α) :
    evalHeap σ h none (some p) (epChorHeap p.toSingularRef H) = some (.bool true) ↔
      evalHeap σ h none none (cpChorHeap H) = some (.bool true) := by
  rw [cpExpr_global_iff_forall_epExpr σ h H hws]
  constructor
  · intro hp q
    by_cases hqcov : ∃ β ∈ H.targets, q ∈ evalTarget σ β
    · rw [← hun p q hcov hqcov]
      exact hp
    · push Not at hqcov
      exact epChorHeap_uncovered_eq_true σ h q H hws hqcov
  · intro hall
    exact hall p

/-! ## Section 4: Soundness of Symbolic Index Inversion (`main.tex:960`) -/

/-- Exact two-sided inverse soundness of VeyMont's pattern-matching index inverter
(`main.tex:960`): whenever `invertIndexExpr v d (.intLit b) = some dInv`, `d` maps `a` to `b`
if and only if `dInv` evaluates to `a` (for all `a, b : ℤ`). -/
theorem invertIndexExpr_sound (σ : Store) (v : VarName) (d dInv : PureExpr) (a b : ℤ)
    (hinv : invertIndexExpr v d (.intLit b) = some dInv) :
    evalPureInt (Function.update σ v (.int a)) d = some b ↔
      evalPureInt σ dInv = some a := by
  rcases invertIndexExpr_eq_some_cases hinv with
    ⟨rfl, rfl⟩ | ⟨c, hnot, rfl, rfl⟩ | ⟨c, hnot, rfl, rfl⟩ |
    ⟨c, hnot, rfl, rfl⟩ | ⟨c, hnot, rfl, rfl⟩
  · simp only [evalPureInt_eq_some_iff, evalPure_var, evalPure_intLit, Function.update_self,
      Option.some.injEq, Val.int.injEq]
    exact eq_comm
  · simp only [evalPureInt_eq_some_iff, evalPure_add_eq, evalPure_sub_eq,
      evalPure_var, evalPure_intLit, Function.update_self,
      evalPure_update_of_not_mem _ _ _ _ hnot]
    cases evalPure σ c with
    | none => simp
    | some v =>
        cases v with
        | int cv =>
            simp only [Option.some.injEq, Val.int.injEq]
            omega
        | _ => simp
  · simp only [evalPureInt_eq_some_iff, evalPure_add_eq, evalPure_sub_eq,
      evalPure_var, evalPure_intLit, Function.update_self,
      evalPure_update_of_not_mem _ _ _ _ hnot]
    cases evalPure σ c with
    | none => simp
    | some v =>
        cases v with
        | int cv =>
            simp only [Option.some.injEq, Val.int.injEq]
            omega
        | _ => simp
  · simp only [evalPureInt_eq_some_iff, evalPure_add_eq, evalPure_sub_eq,
      evalPure_var, evalPure_intLit, Function.update_self,
      evalPure_update_of_not_mem _ _ _ _ hnot]
    cases evalPure σ c with
    | none => simp
    | some v =>
        cases v with
        | int cv =>
            simp only [Option.some.injEq, Val.int.injEq]
            omega
        | _ => simp
  · simp only [evalPureInt_eq_some_iff, evalPure_sub_eq,
      evalPure_var, evalPure_intLit, Function.update_self,
      evalPure_update_of_not_mem _ _ _ _ hnot]
    cases evalPure σ c with
    | none => simp
    | some v =>
        cases v with
        | int cv =>
            simp only [Option.some.injEq, Val.int.injEq]
            omega
        | _ => simp

/-- Every index expression accepted by `invertIndexExpr` is globally injective on `ℤ`
(automatically satisfying the `CpCommRange` injectivity check on every range `[lo, hi)`). -/
theorem invertIndexExpr_injective (σ : Store) (v : VarName) (d : PureExpr)
    (hinv : ∀ b : ℤ, ∃ dInv, invertIndexExpr v d (.intLit b) = some dInv)
    {a₁ a₂ b : ℤ}
    (h₁ : evalPureInt (Function.update σ v (.int a₁)) d = some b)
    (h₂ : evalPureInt (Function.update σ v (.int a₂)) d = some b) :
    a₁ = a₂ := by
  obtain ⟨dInv, hd⟩ := hinv b
  have ha₁ := (invertIndexExpr_sound σ v d dInv a₁ b hd).mp h₁
  have ha₂ := (invertIndexExpr_sound σ v d dInv a₂ b hd).mp h₂
  rw [ha₁, Option.some.injEq] at ha₂
  exact ha₂

end Papers.arxiv_2502_15382
