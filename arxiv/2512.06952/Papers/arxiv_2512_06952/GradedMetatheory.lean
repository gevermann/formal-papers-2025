module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirco A. Mannucci, Corey Thuro,
   "Resource-Bounded Type Theory: Compositional Cost Analysis via Graded Modalities",
   arXiv:2512.06952 (v1), https://arxiv.org/abs/2512.06952. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06952.GradedSyntax

/-!
# Graded-Arrow Metatheory: Kripke Logical Relation and Unconditional Cost Soundness

Formalization of the Kripke logical relation and unconditional cost soundness metatheory for the
graded-arrow resource-bounded lambda calculus (`Papers.arxiv_2512_06952.GradedSyntax`),
repairing the unguarded substitution, preservation, and cost-soundness gaps of Mannucci and Thuro,
*Resource-Bounded Type Theory: Compositional Cost Analysis via Graded Modalities*
(`arXiv:2512.06952v1`) in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2512_06952.gHasType_gsubstEnv_closed`,
  `Papers.arxiv_2512_06952.gHasType_gsubstEnv`: closed simultaneous substitution typing
  preserving synthesized cost bounds.
- `Papers.arxiv_2512_06952.GSemVal`, `Papers.arxiv_2512_06952.gSemVal_isValue`,
  `Papers.arxiv_2512_06952.gSemVal_hasType`, `Papers.arxiv_2512_06952.gSemVal_mono`,
  `Papers.arxiv_2512_06952.gSemVal_box_mono`, `Papers.arxiv_2512_06952.gSemVal_arr_mono`:
  Kripke logical relation on closed values indexed by types and resource budgets, together with
  budget monotonicity and grade-subtyping monotonicity.
- `Papers.arxiv_2512_06952.GSubstSem`, `Papers.arxiv_2512_06952.gFundamental`,
  `Papers.arxiv_2512_06952.gSemVal_of_hasType_value`: semantic substitution environments, the
  fundamental theorem of the Kripke logical relation, and semantic membership of typed values.
- `Papers.arxiv_2512_06952.gCost_subst`, `Papers.arxiv_2512_06952.gProgress`,
  `Papers.arxiv_2512_06952.gCost_soundness`,
  `Papers.arxiv_2512_06952.gCost_soundness_within`,
  `Papers.arxiv_2512_06952.gCost_bounded_by_grade_of_hasType`,
  `Papers.arxiv_2512_06952.gCost_bounded_by_grade`: unconditional evaluation cost soundness,
  progress, substitution cost preservation, and graded box operational bounds.
- `Papers.arxiv_2512_06952.gBox_counit`, `Papers.arxiv_2512_06952.gBox_monotone`,
  `Papers.arxiv_2512_06952.gBox_promote`,
  `Papers.arxiv_2512_06952.gNo_unconditional_box_promotion`,
  `Papers.arxiv_2512_06952.benchTerm_cost_soundness`,
  `Papers.arxiv_2512_06952.gCost_soundness_multiDim_witness`,
  `Papers.arxiv_2512_06952.gCost_soundness_gas_witness`: graded feasibility modality laws,
  promotion counterexample, and concrete time/multi-dimensional/gas soundness witnesses.

## Source correspondence

Formalizes and repairs the metatheory of `main.tex`
(`arXiv:2512.06952v1`) over the graded-arrow calculus `Papers.arxiv_2512_06952.GradedSyntax`:
- Progress, cost soundness, and substitution cost preservation: `gCost_subst`, `gProgress`,
  `gCost_soundness`, `gCost_soundness_within`, `gCost_bounded_by_grade_of_hasType`, and
  `gCost_bounded_by_grade`.
- Graded feasibility modality laws: `gBox_counit`, `gBox_monotone`, `gBox_promote`, and
  `gNo_unconditional_box_promotion`.

## Formalization Notes

See `Papers/arxiv_2512_06952/README.md` (`## Formalization Notes`) for the unguarded substitution,
preservation, and function-interpretation issues in the ungraded calculus of `arXiv:2512.06952v1`;
the graded-arrow calculus here restores unconditional metatheory.
-/

@[expose] public section

namespace Papers.arxiv_2512_06952

universe u

section SimultaneousSubstitutionTyping

private theorem gLiftN_apply {L : Type u} (k : ℕ) (σ : ℕ → GTerm L) (i : ℕ) :
    gLiftN k σ i = if i < k then .var i else gshift k 0 (σ (i - k)) := by
  induction k generalizing i with
  | zero =>
      simp [gLiftN_zero]
  | succ k ih =>
      rw [← gLift_gLiftN]
      cases i with
      | zero => simp
      | succ j =>
          rw [gLift_succ, ih j]
          split_ifs with h1 h2 h2
          · simp [gshift_var]
          · omega
          · omega
          · rw [gshift_gshift_add]
            have hj : j + 1 - (k + 1) = j - k := by omega
            rw [hj]

/-- Generalized closed simultaneous substitution typing under a local prefix context `Δ`:
replacing the tail context `Γ` with closed typed values preserves typing and cost bound `b`. -/
theorem gHasType_gsubstEnv_closed {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Δ Γ : List (GTy L)} {r b : L} {t : GTerm L} {B : GTy L} {σ : ℕ → GTerm L}
    (hσ : ∀ i A', Γ[i]? = some A' → GIsValue (σ i) ∧ GHasType δ [] r ⊥ (σ i) A')
    (ht : GHasType δ (Δ ++ Γ) r b t B) :
    GHasType δ Δ r b (gsubstEnv (gLiftN Δ.length σ) t) B := by
  generalize hCtx : Δ ++ Γ = ctx at ht
  induction ht generalizing Δ with
  | @var _ _ x B' hget =>
      subst hCtx
      simp only [gsubstEnv_var, gLiftN_apply]
      split_ifs with hlt
      · refine .var ?_
        simpa [List.getElem?_append_left hlt] using hget
      · have hle : Δ.length ≤ x := Nat.le_of_not_lt hlt
        rw [List.getElem?_append_right hle] at hget
        have hty := (hσ (x - Δ.length) B' hget).2
        simpa [List.append_nil] using gHasType_weaken_prefix Δ hty
  | tt =>
      simp only [gsubstEnv_tt]
      exact .tt
  | ff =>
      simp only [gsubstEnv_ff]
      exact .ff
  | natLit n =>
      simp only [gsubstEnv_natLit]
      exact .natLit n
  | @lam _ _ b₀ c A' B' body _ hbc ih =>
      simp only [gsubstEnv_lam]
      have hbody := ih (Δ := A' :: Δ) hσ (by simp [hCtx])
      rw [List.length_cons, ← gsubstEnv_ext (gLift_gLiftN Δ.length σ) body] at hbody
      exact .lam hbody hbc
  | app _ _ ihf iha =>
      simp only [gsubstEnv_app]
      exact .app (ihf hσ hCtx) (iha hσ hCtx)
  | pair _ _ iha ihb =>
      simp only [gsubstEnv_pair]
      exact .pair (iha hσ hCtx) (ihb hσ hCtx)
  | fst _ ih =>
      simp only [gsubstEnv_fst]
      exact .fst (ih hσ hCtx)
  | snd _ ih =>
      simp only [gsubstEnv_snd]
      exact .snd (ih hσ hCtx)
  | ite _ _ _ ihc iht ihf =>
      simp only [gsubstEnv_ite]
      exact .ite (ihc hσ hCtx) (iht hσ hCtx) (ihf hσ hCtx)
  | box _ hbs ih =>
      simp only [gsubstEnv_box]
      exact .box (ih hσ hCtx) hbs
  | unbox _ ih =>
      simp only [gsubstEnv_unbox]
      exact .unbox (ih hσ hCtx)
  | monotone _ hs ih =>
      exact .monotone (ih hσ hCtx) hs
  | arrMono _ hc ih =>
      exact .arrMono (ih hσ hCtx) hc

/-- Closed simultaneous substitution typing: closing a well-typed term `Γ ⊢_{r; b} t : B` with
closed typed values for all variables in `Γ` yields a closed term of type `B` with bound `b`. -/
theorem gHasType_gsubstEnv {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b : L} {t : GTerm L} {B : GTy L} {σ : ℕ → GTerm L}
    (hσ : ∀ i A', Γ[i]? = some A' → GIsValue (σ i) ∧ GHasType δ [] r ⊥ (σ i) A')
    (ht : GHasType δ Γ r b t B) :
    GHasType δ [] r b (gsubstEnv σ t) B := by
  have h := gHasType_gsubstEnv_closed (Δ := []) hσ (by simpa using ht)
  simpa [gsubstEnv_ext (gLiftN_zero σ) t] using h

end SimultaneousSubstitutionTyping

section KripkeLogicalRelation

/-- Kripke logical relation `GSemVal δ A r v` characterizing semantically well-typed closed
values at type `A` and resource budget `r`. Arrows quantify over all future budgets `r' ≥ r`
to ensure Kripke monotonicity. -/
def GSemVal {L : Type u} [ResourceLattice L] (δ : CostParams L) :
    GTy L → L → GTerm L → Prop
  | .bool => fun r v => GHasType δ [] r ⊥ v .bool ∧ (v = .tt ∨ v = .ff)
  | .nat => fun r v => GHasType δ [] r ⊥ v .nat ∧ ∃ n, v = .natLit n
  | .prod A B => fun r v =>
      ∃ v₁ v₂, v = .pair v₁ v₂ ∧ GSemVal δ A r v₁ ∧ GSemVal δ B r v₂
  | .box s A => fun r v =>
      ∃ s' v', s' ≤ s ∧ v = .box s' v' ∧ GSemVal δ A r v'
  | .arr c A B => fun r v =>
      GHasType δ [] r ⊥ v (.arr c A B) ∧
        ∃ body, v = .lam A body ∧
          ∀ r', r ≤ r' → ∀ u, GSemVal δ A r' u →
            ∃ w kb, GEval δ (gsubst0 u body) w kb ∧ kb ≤ c ∧ GSemVal δ B r' w

/-- Unfolding characterization of `GSemVal` at `.bool`. -/
@[simp]
theorem gSemVal_bool {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (r : L) (v : GTerm L) :
    GSemVal δ .bool r v ↔ GHasType δ [] r ⊥ v .bool ∧ (v = .tt ∨ v = .ff) :=
  Iff.rfl

/-- Unfolding characterization of `GSemVal` at `.nat`. -/
@[simp]
theorem gSemVal_nat {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (r : L) (v : GTerm L) :
    GSemVal δ .nat r v ↔ GHasType δ [] r ⊥ v .nat ∧ ∃ n, v = .natLit n :=
  Iff.rfl

/-- Unfolding characterization of `GSemVal` at `.prod A B`. -/
@[simp]
theorem gSemVal_prod {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (A B : GTy L) (r : L) (v : GTerm L) :
    GSemVal δ (.prod A B) r v ↔
      ∃ v₁ v₂, v = .pair v₁ v₂ ∧ GSemVal δ A r v₁ ∧ GSemVal δ B r v₂ :=
  Iff.rfl

/-- Unfolding characterization of `GSemVal` at `.box s A`. -/
@[simp]
theorem gSemVal_box {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (s : L) (A : GTy L) (r : L) (v : GTerm L) :
    GSemVal δ (.box s A) r v ↔
      ∃ s' v', s' ≤ s ∧ v = .box s' v' ∧ GSemVal δ A r v' :=
  Iff.rfl

/-- Unfolding characterization of `GSemVal` at `.arr c A B`. -/
@[simp]
theorem gSemVal_arr {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (c : L) (A B : GTy L) (r : L) (v : GTerm L) :
    GSemVal δ (.arr c A B) r v ↔
      GHasType δ [] r ⊥ v (.arr c A B) ∧
        ∃ body, v = .lam A body ∧
          ∀ r', r ≤ r' → ∀ u, GSemVal δ A r' u →
            ∃ w kb, GEval δ (gsubst0 u body) w kb ∧ kb ≤ c ∧ GSemVal δ B r' w :=
  Iff.rfl

/-- Every value in the Kripke logical relation `GSemVal` is a syntactic value. -/
theorem gSemVal_isValue {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {A : GTy L} {r : L} {v : GTerm L} (hv : GSemVal δ A r v) : GIsValue v := by
  induction A generalizing r v with
  | bool =>
      rcases (gSemVal_bool δ r v).mp hv with ⟨_, rfl | rfl⟩ <;> simp
  | nat =>
      rcases (gSemVal_nat δ r v).mp hv with ⟨_, n, rfl⟩
      simp
  | prod A B ihA ihB =>
      rcases (gSemVal_prod δ A B r v).mp hv with ⟨v₁, v₂, rfl, h₁, h₂⟩
      exact .pair (ihA h₁) (ihB h₂)
  | arr c A B _ _ =>
      rcases (gSemVal_arr δ c A B r v).mp hv with ⟨_, body, rfl, _⟩
      exact .lam A body
  | box s A ihA =>
      rcases (gSemVal_box δ s A r v).mp hv with ⟨s', v', _, rfl, hv'⟩
      exact .box s' (ihA hv')

/-- Every value in `GSemVal δ A r v` is well-typed in the empty context with immediate bound
`⊥`. -/
theorem gSemVal_hasType {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {A : GTy L} {r : L} {v : GTerm L} (hv : GSemVal δ A r v) :
    GHasType δ [] r ⊥ v A := by
  induction A generalizing r v with
  | bool =>
      exact ((gSemVal_bool δ r v).mp hv).1
  | nat =>
      exact ((gSemVal_nat δ r v).mp hv).1
  | prod A B ihA ihB =>
      rcases (gSemVal_prod δ A B r v).mp hv with ⟨v₁, v₂, rfl, h₁, h₂⟩
      simpa only [add_bot] using GHasType.pair (ihA h₁) (ihB h₂)
  | arr c A B _ _ =>
      exact ((gSemVal_arr δ c A B r v).mp hv).1
  | box s A ihA =>
      rcases (gSemVal_box δ s A r v).mp hv with ⟨s', v', hs', rfl, hv'⟩
      exact .monotone (.box (ihA hv') bot_le) hs'

/-- Kripke monotonicity of `GSemVal`: increasing the resource budget `r ≤ r'` preserves
semantic value membership. -/
theorem gSemVal_mono {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {A : GTy L} {r r' : L} {v : GTerm L} (hr : r ≤ r') (hv : GSemVal δ A r v) :
    GSemVal δ A r' v := by
  induction A generalizing v with
  | bool =>
      rcases (gSemVal_bool δ r v).mp hv with ⟨hty, hval⟩
      exact (gSemVal_bool δ r' v).mpr ⟨gHasType_rebudget hty, hval⟩
  | nat =>
      rcases (gSemVal_nat δ r v).mp hv with ⟨hty, hval⟩
      exact (gSemVal_nat δ r' v).mpr ⟨gHasType_rebudget hty, hval⟩
  | prod A B ihA ihB =>
      rcases (gSemVal_prod δ A B r v).mp hv with ⟨v₁, v₂, rfl, h₁, h₂⟩
      exact (gSemVal_prod δ A B r' (.pair v₁ v₂)).mpr ⟨v₁, v₂, rfl, ihA h₁, ihB h₂⟩
  | box s A ihA =>
      rcases (gSemVal_box δ s A r v).mp hv with ⟨s', v', hs', rfl, hv'⟩
      exact (gSemVal_box δ s A r' (.box s' v')).mpr ⟨s', v', hs', rfl, ihA hv'⟩
  | arr c A B _ _ =>
      rcases (gSemVal_arr δ c A B r v).mp hv with ⟨hty, body, rfl, hfun⟩
      refine (gSemVal_arr δ c A B r' (.lam A body)).mpr
        ⟨gHasType_rebudget hty, body, rfl, ?_⟩
      intro r'' hr' u hu
      exact hfun r'' (hr.trans hr') u hu

/-- Grade monotonicity of `GSemVal` on graded feasibility box types `□_s A`. -/
theorem gSemVal_box_mono {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {s₁ s₂ r : L} {A : GTy L} {v : GTerm L}
    (hv : GSemVal δ (.box s₁ A) r v) (hs : s₁ ≤ s₂) :
    GSemVal δ (.box s₂ A) r v := by
  rcases (gSemVal_box δ s₁ A r v).mp hv with ⟨s', v', hs', rfl, hv'⟩
  exact (gSemVal_box δ s₂ A r (.box s' v')).mpr ⟨s', v', hs'.trans hs, rfl, hv'⟩

/-- Grade monotonicity of `GSemVal` on graded arrow types `A →[c] B`. -/
theorem gSemVal_arr_mono {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {c₁ c₂ r : L} {A B : GTy L} {v : GTerm L}
    (hv : GSemVal δ (.arr c₁ A B) r v) (hc : c₁ ≤ c₂) :
    GSemVal δ (.arr c₂ A B) r v := by
  rcases (gSemVal_arr δ c₁ A B r v).mp hv with ⟨hty, body, rfl, hfun⟩
  refine (gSemVal_arr δ c₂ A B r (.lam A body)).mpr ⟨.arrMono hty hc, body, rfl, ?_⟩
  intro r' hr' u hu
  obtain ⟨w, kb, he, hkb, hw⟩ := hfun r' hr' u hu
  exact ⟨w, kb, he, hkb.trans hc, hw⟩

/-- Semantic substitution environment predicate: `σ` maps every variable bound in `Γ` to a
closed semantic value at budget `r`. -/
def GSubstSem {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (Γ : List (GTy L)) (r : L) (σ : ℕ → GTerm L) : Prop :=
  ∀ idx A, Γ[idx]? = some A → GSemVal δ A r (σ idx)

/-- Definitional unfolding of `GSubstSem`. -/
theorem gSubstSem_def {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r : L} {σ : ℕ → GTerm L} :
    GSubstSem δ Γ r σ = (∀ idx A, Γ[idx]? = some A → GSemVal δ A r (σ idx)) :=
  rfl

/-- Characterization of `GSubstSem`. -/
@[simp]
theorem gSubstSem_iff {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r : L} {σ : ℕ → GTerm L} :
    GSubstSem δ Γ r σ ↔ ∀ idx A, Γ[idx]? = some A → GSemVal δ A r (σ idx) :=
  Iff.rfl

/-- Every substitution environment satisfies `GSubstSem` for the empty context `[]`. -/
theorem gSubstSem_nil {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (r : L) (σ : ℕ → GTerm L) :
    GSubstSem δ [] r σ := by
  intro idx A hget
  simp at hget

/-- Extending a semantic substitution environment `σ` for `Γ` by a semantic value `u` of type
`A` at budget `r` yields a semantic substitution environment for `A :: Γ`. -/
theorem gSubstSem_cons {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r : L} {σ : ℕ → GTerm L} {A : GTy L} {u : GTerm L}
    (hσ : GSubstSem δ Γ r σ) (hu : GSemVal δ A r u) :
    GSubstSem δ (A :: Γ) r (gcons u σ) := by
  intro idx B hget
  cases idx with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      exact hu
  | succ n =>
      simp only [List.getElem?_cons_succ] at hget
      exact hσ n B hget

/-- Kripke monotonicity of `GSubstSem`: increasing the resource budget `r ≤ r'` preserves
semantic substitution environment membership. -/
theorem gSubstSem_mono {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r r' : L} {σ : ℕ → GTerm L}
    (hr : r ≤ r') (hσ : GSubstSem δ Γ r σ) :
    GSubstSem δ Γ r' σ :=
  fun idx A hget => gSemVal_mono hr (hσ idx A hget)

private theorem gFundamental_kripke {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b : L} {t : GTerm L} {A : GTy L}
    (ht : GHasType δ Γ r b t A) {r' : L} (hr : r ≤ r') {σ : ℕ → GTerm L}
    (hσ : GSubstSem δ Γ r' σ) :
    ∃ v k, GEval δ (gsubstEnv σ t) v k ∧ k ≤ b ∧ GSemVal δ A r' v := by
  induction ht generalizing r' σ with
  | @var _ _ idx' A' hget =>
      have hv := hσ idx' A' hget
      exact ⟨σ idx', ⊥, .val (gSemVal_isValue hv), le_rfl, hv⟩
  | tt =>
      exact ⟨.tt, ⊥, .val .tt, le_rfl, (gSemVal_bool δ r' .tt).mpr ⟨.tt, Or.inl rfl⟩⟩
  | ff =>
      exact ⟨.ff, ⊥, .val .ff, le_rfl, (gSemVal_bool δ r' .ff).mpr ⟨.ff, Or.inr rfl⟩⟩
  | natLit n =>
      exact ⟨.natLit n, ⊥, .val (.natLit n), le_rfl,
        (gSemVal_nat δ r' (.natLit n)).mpr ⟨.natLit n, n, rfl⟩⟩
  | @lam _ _ b₀ c A' B body hbody hbc ih =>
      simp only [gsubstEnv_lam]
      refine ⟨.lam A' (gsubstEnv (gLift σ) body), ⊥, .val (.lam _ _), le_rfl, ?_⟩
      refine (gSemVal_arr δ c A' B r' _).mpr ⟨?_, gsubstEnv (gLift σ) body, rfl, ?_⟩
      · have hlam_ty : GHasType δ _ r' ⊥ (.lam A' body) (.arr c A' B) :=
          gHasType_rebudget (.lam hbody hbc)
        have hsub := gHasType_gsubstEnv
          (fun i C h => ⟨gSemVal_isValue (hσ i C h), gSemVal_hasType (hσ i C h)⟩) hlam_ty
        rw [gsubstEnv_lam] at hsub
        exact hsub
      · intro r'' hr' u hu
        obtain ⟨w, kb, hew, hkb, hw⟩ :=
          ih (hr.trans hr') (gSubstSem_cons (gSubstSem_mono hr' hσ) hu)
        rw [← gsubst0_gsubstEnv_lift] at hew
        exact ⟨w, kb, hew, hkb.trans hbc, hw⟩
  | @app _ _ bf ba c f a A' B _ _ ihf iha =>
      obtain ⟨vf, kf, hef, hkf, hvf⟩ := ihf hr hσ
      rw [gSemVal_arr] at hvf
      obtain ⟨_, body, rfl, hfun⟩ := hvf
      obtain ⟨va, ka, hea, hka, hva⟩ := iha hr hσ
      obtain ⟨w, kb, heb, hkb, hw⟩ := hfun r' le_rfl va hva
      refine ⟨w, kf + ka + δ.appCost + kb, .app hef hea heb, ?_, hw⟩
      rw [add_right_comm (kf + ka) δ.appCost kb]
      exact add_le_add_of_resourceLattice
        (add_le_add_of_resourceLattice (add_le_add_of_resourceLattice hkf hka) hkb) le_rfl
  | pair _ _ iha ihb =>
      obtain ⟨va, ka, hea, hka, hva⟩ := iha hr hσ
      obtain ⟨vb, kb, heb, hkb, hvb⟩ := ihb hr hσ
      exact ⟨.pair va vb, ka + kb, .pair hea heb, add_le_add_of_resourceLattice hka hkb,
        (gSemVal_prod δ _ _ r' _).mpr ⟨va, vb, rfl, hva, hvb⟩⟩
  | fst _ ih =>
      obtain ⟨v, k, he, hk, hv⟩ := ih hr hσ
      rw [gSemVal_prod] at hv
      obtain ⟨v₁, v₂, rfl, hv₁, _⟩ := hv
      exact ⟨v₁, k + δ.projCost, .fst he, add_le_add_of_resourceLattice hk le_rfl, hv₁⟩
  | snd _ ih =>
      obtain ⟨v, k, he, hk, hv⟩ := ih hr hσ
      rw [gSemVal_prod] at hv
      obtain ⟨v₁, v₂, rfl, _, hv₂⟩ := hv
      exact ⟨v₂, k + δ.projCost, .snd he, add_le_add_of_resourceLattice hk le_rfl, hv₂⟩
  | @ite _ _ bc bt bf c t₁ t₂ A' _ _ _ ihc iht ihf =>
      obtain ⟨vc, kc, hec, hkc, hvc⟩ := ihc hr hσ
      rw [gSemVal_bool] at hvc
      rcases hvc.2 with rfl | rfl
      · obtain ⟨vt, kt, het, hkt, hvt⟩ := iht hr hσ
        refine ⟨vt, kc + kt + δ.ifCost, .iteTrue hec het, ?_, hvt⟩
        exact add_le_add_of_resourceLattice
          (add_le_add_of_resourceLattice hkc (hkt.trans le_sup_left)) le_rfl
      · obtain ⟨vf, kf, hef, hkf, hvf⟩ := ihf hr hσ
        refine ⟨vf, kc + kf + δ.ifCost, .iteFalse hec hef, ?_, hvf⟩
        exact add_le_add_of_resourceLattice
          (add_le_add_of_resourceLattice hkc (hkf.trans le_sup_right)) le_rfl
  | @box _ _ b₀ s t₀ A' _ hbs ih =>
      obtain ⟨v, k, he, hk, hv⟩ := ih hr hσ
      exact ⟨.box s v, k, .box he, hk,
        (gSemVal_box δ s A' r' (.box s v)).mpr ⟨s, v, le_rfl, rfl, hv⟩⟩
  | unbox _ ih =>
      obtain ⟨v, k, he, hk, hv⟩ := ih hr hσ
      rw [gSemVal_box] at hv
      obtain ⟨s', v', _, rfl, hv'⟩ := hv
      exact ⟨v', k + δ.unboxCost, .unbox he, add_le_add_of_resourceLattice hk le_rfl, hv'⟩
  | monotone _ hs ih =>
      obtain ⟨v, k, he, hk, hv⟩ := ih hr hσ
      exact ⟨v, k, he, hk, gSemVal_box_mono hv hs⟩
  | arrMono _ hc ih =>
      obtain ⟨v, k, he, hk, hv⟩ := ih hr hσ
      exact ⟨v, k, he, hk, gSemVal_arr_mono hv hc⟩

/-- Fundamental theorem of the Kripke logical relation: closing a well-typed term
`Γ ⊢_{r; b} t : A` with a semantic substitution `σ` yields an evaluation to a semantic value
of type `A` with operational cost `k ≤ b`. -/
theorem gFundamental {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b : L} {t : GTerm L} {A : GTy L}
    (ht : GHasType δ Γ r b t A) {σ : ℕ → GTerm L} (hσ : GSubstSem δ Γ r σ) :
    ∃ v k, GEval δ (gsubstEnv σ t) v k ∧ k ≤ b ∧ GSemVal δ A r v :=
  gFundamental_kripke ht le_rfl hσ

/-- Every closed typed syntactic value belongs to the Kripke logical relation `GSemVal`. -/
theorem gSemVal_of_hasType_value {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r bv : L} {v : GTerm L} {A : GTy L}
    (hv : GIsValue v) (ht : GHasType δ [] r bv v A) :
    GSemVal δ A r v := by
  obtain ⟨w, k, he, _, hw⟩ := gFundamental ht (gSubstSem_nil δ r .var)
  rw [gsubstEnv_var_id] at he
  obtain ⟨rfl, _⟩ := gDeterminism he (.val hv)
  exact hw

end KripkeLogicalRelation

section UnconditionalMetatheory

/-- Unconditional substitution cost soundness: substituting a closed typed value `v : A` into
`[A] ⊢_{r; b} t : B` yields an evaluation with operational cost `k ≤ b`. -/
theorem gCost_subst {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b bv : L} {t v : GTerm L} {A B : GTy L}
    (ht : GHasType δ [A] r b t B) (hvt : GHasType δ [] r bv v A) (hv : GIsValue v) :
    ∃ w k, GEval δ (gsubst0 v t) w k ∧ k ≤ b := by
  have hv_sem := gSemVal_of_hasType_value hv hvt
  have hσ := gSubstSem_cons (gSubstSem_nil δ r .var) hv_sem
  obtain ⟨w, k, he, hk, _⟩ := gFundamental ht hσ
  rw [← gsubst0_eq_gsubstEnv] at he
  exact ⟨w, k, he, hk⟩

/-- Unconditional progress for the graded-arrow calculus: every closed well-typed term is
either a value or evaluates to a value under `GEval`. -/
theorem gProgress {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b : L} {t : GTerm L} {A : GTy L} (ht : GHasType δ [] r b t A) :
    GIsValue t ∨ ∃ v k, GEval δ t v k := by
  by_cases hv : GIsValue t
  · exact Or.inl hv
  · refine Or.inr ?_
    obtain ⟨v, k, he, _, _⟩ := gFundamental ht (gSubstSem_nil δ r .var)
    rw [gsubstEnv_var_id] at he
    exact ⟨v, k, he⟩

/-- Unconditional progress for budget-checked closed terms `GHasTypeWithin δ [] r b t A`. -/
theorem gProgress_within {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b : L} {t : GTerm L} {A : GTy L} (ht : GHasTypeWithin δ [] r b t A) :
    GIsValue t ∨ ∃ v k, GEval δ t v k :=
  gProgress ((gHasTypeWithin_iff).mp ht).1

/-- Unconditional cost soundness: every closed well-typed term `∅ ⊢_{r; b} t : A` evaluates
to a semantic value `v` of type `A` with operational cost `k ≤ b`. -/
theorem gCost_soundness {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b : L} {t : GTerm L} {A : GTy L} (ht : GHasType δ [] r b t A) :
    ∃ v k, GEval δ t v k ∧ k ≤ b ∧ GSemVal δ A r v := by
  have h := gFundamental ht (gSubstSem_nil δ r .var)
  rwa [gsubstEnv_var_id] at h

/-- Budget-checked unconditional cost soundness: a term satisfying `GHasTypeWithin δ [] r b t A`
evaluates with operational cost `k ≤ b` within the budget `b ≤ r`. -/
theorem gCost_soundness_within {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b : L} {t : GTerm L} {A : GTy L} (ht : GHasTypeWithin δ [] r b t A) :
    ∃ v k, GEval δ t v k ∧ k ≤ b ∧ b ≤ r := by
  rcases (gHasTypeWithin_iff).mp ht with ⟨ht', hbr⟩
  obtain ⟨v, k, he, hkb, _⟩ := gCost_soundness ht'
  exact ⟨v, k, he, hkb, hbr⟩

/-- Graded box cost soundness: a well-typed boxed term `box_{s₀}(t)` at type `□_s A`
evaluates its body `t` with operational cost `k ≤ s` without requiring `b ≤ r`. -/
theorem gCost_bounded_by_grade_of_hasType {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b s₀ s : L} {t : GTerm L} {A : GTy L}
    (ht : GHasType δ [] r b (.box s₀ t) (.box s A)) :
    ∃ v k, GEval δ t v k ∧ k ≤ s := by
  rcases gHasType_box_val_inv ht with ⟨s', hs', _, hbs, ht_sub⟩
  obtain ⟨v, k, he, hkb, _⟩ := gCost_soundness ht_sub
  exact ⟨v, k, he, (hkb.trans hbs).trans hs'⟩

/-- Budget-checked graded box cost soundness: a boxed term `box_{s₀}(t)` satisfying
`GHasTypeWithin δ [] r b (box s₀ t) (□_s A)` evaluates its body `t` with operational cost
`k ≤ s`. -/
theorem gCost_bounded_by_grade {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {r b s₀ s : L} {t : GTerm L} {A : GTy L}
    (ht : GHasTypeWithin δ [] r b (.box s₀ t) (.box s A)) :
    ∃ v k, GEval δ t v k ∧ k ≤ s :=
  gCost_bounded_by_grade_of_hasType ((gHasTypeWithin_iff).mp ht).1

end UnconditionalMetatheory

section GradedFeasibilityModality

/-- Typing counit law for the graded feasibility modality: unboxing `□_s A` yields `A` while
adding `δ.unboxCost` to the synthesized bound. -/
theorem gBox_counit {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b s : L} {t : GTerm L} {A : GTy L}
    (ht : GHasType δ Γ r b t (.box s A)) :
    GHasType δ Γ r (b + δ.unboxCost) (.unbox t) A :=
  .unbox ht

/-- Operational counit law for the graded feasibility modality: unboxing executes `t` to a
boxed value `box_{s'}(v)` and charges `δ.unboxCost`. -/
theorem gEval_box_counit {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {s' : L} {t v : GTerm L} {k : L} (he : GEval δ t (.box s' v) k) :
    GEval δ (.unbox t) v (k + δ.unboxCost) :=
  .unbox he

/-- Budget-checked typing counit law for the graded feasibility modality. -/
theorem gBox_counit_within {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b s : L} {t : GTerm L} {A : GTy L}
    (ht : GHasTypeWithin δ Γ r b t (.box s A)) (hbd : b + δ.unboxCost ≤ r) :
    GHasTypeWithin δ Γ r (b + δ.unboxCost) (.unbox t) A :=
  (gHasTypeWithin_iff).mpr ⟨gBox_counit ((gHasTypeWithin_iff).mp ht).1, hbd⟩

/-- Monotonicity law for the graded feasibility modality: enlarging grade `s₁ ≤ s₂` preserves
typing and synthesized bound `b`. -/
theorem gBox_monotone {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b s₁ s₂ : L} {t : GTerm L} {A : GTy L}
    (ht : GHasType δ Γ r b t (.box s₁ A)) (hs : s₁ ≤ s₂) :
    GHasType δ Γ r b t (.box s₂ A) :=
  .monotone ht hs

/-- Budget-checked monotonicity law for the graded feasibility modality. -/
theorem gBox_monotone_within {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b s₁ s₂ : L} {t : GTerm L} {A : GTy L}
    (ht : GHasTypeWithin δ Γ r b t (.box s₁ A)) (hs : s₁ ≤ s₂) :
    GHasTypeWithin δ Γ r b t (.box s₂ A) :=
  (gHasTypeWithin_iff).mpr
    ⟨gBox_monotone ((gHasTypeWithin_iff).mp ht).1 hs, ((gHasTypeWithin_iff).mp ht).2⟩

/-- Cost-aware promotion law for the graded feasibility modality: boxing `t : A` at grade `s`
requires `b ≤ s`. -/
theorem gBox_promote {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b s : L} {t : GTerm L} {A : GTy L}
    (ht : GHasType δ Γ r b t A) (hbs : b ≤ s) :
    GHasType δ Γ r b (.box s t) (.box s A) :=
  .box ht hbs

/-- Budget-checked cost-aware promotion law for the graded feasibility modality. -/
theorem gBox_promote_within {L : Type u} [ResourceLattice L] {δ : CostParams L}
    {Γ : List (GTy L)} {r b s : L} {t : GTerm L} {A : GTy L}
    (ht : GHasTypeWithin δ Γ r b t A) (hbs : b ≤ s) :
    GHasTypeWithin δ Γ r b (.box s t) (.box s A) :=
  (gHasTypeWithin_iff).mpr
    ⟨gBox_promote ((gHasTypeWithin_iff).mp ht).1 hbs, ((gHasTypeWithin_iff).mp ht).2⟩

/-- Internal graded-arrow form of the feasibility counit `□_s A →[δ.unboxCost] A`. -/
theorem gBox_counit_arr {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (Γ : List (GTy L)) (r s : L) (A : GTy L) :
    GHasType δ Γ r ⊥ (.lam (.box s A) (.unbox (.var 0))) (.arr δ.unboxCost (.box s A) A) := by
  have hvar : GHasType δ (.box s A :: Γ) r ⊥ (.var 0) (.box s A) := .var rfl
  have hunbox := gBox_counit hvar
  rw [bot_add'] at hunbox
  exact .lam hunbox le_rfl

/-- Internal graded-arrow form of the feasibility monotonicity law `□_{s₁} A →[⊥] □_{s₂} A`
for `s₁ ≤ s₂`. -/
theorem gBox_monotone_arr {L : Type u} [ResourceLattice L] (δ : CostParams L)
    (Γ : List (GTy L)) (r : L) {s₁ s₂ : L} (A : GTy L) (hs : s₁ ≤ s₂) :
    GHasType δ Γ r ⊥ (.lam (.box s₁ A) (.var 0)) (.arr ⊥ (.box s₁ A) (.box s₂ A)) := by
  have hvar : GHasType δ (.box s₁ A :: Γ) r ⊥ (.var 0) (.box s₁ A) := .var rfl
  exact .lam (gBox_monotone hvar hs) le_rfl

private theorem gTimeCostParams_ifCost : timeCostParams.ifCost = 1 := rfl

private theorem gMultiDimCostParams_ifCost : multiDimCostParams.ifCost = (1, 0, 1) := rfl

private theorem gMultiDimCostParams_unboxCost : multiDimCostParams.unboxCost = (1, 0, 0) := rfl

/-- Counterexample showing that unconditional box promotion fails in the graded-arrow calculus:
`t = if tt then tt else ff` is typed within budget `10` at bound `1`, whereas `box_0(t)` has no
typing derivation at `□_0 Bool` with bound `1`. -/
theorem gNo_unconditional_box_promotion :
    let t : GTerm ℕ := .ite .tt .tt .ff
    GHasTypeWithin timeCostParams [] 10 1 t .bool ∧
      ¬ GHasType timeCostParams [] 10 1 (.box 0 t) (.box 0 .bool) := by
  intro t
  have ht : GHasType timeCostParams [] 10 1 t .bool := by
    simpa [t, gTimeCostParams_ifCost, nat_bot_eq_zero] using
      (GHasType.ite (δ := timeCostParams) (Γ := []) (r := 10) .tt .tt .ff)
  refine ⟨(gHasTypeWithin_iff).mpr ⟨ht, by decide⟩, ?_⟩
  intro hbox
  rcases gHasType_box_val_inv hbox with ⟨s', hs', _, hbs, _⟩
  omega

/-- Strengthened counterexample to unconditional box promotion over `ℕ` with `timeCostParams`
for arbitrary budget `r` and bound `b'`. -/
theorem gNo_unconditional_box_promotion_general (r b' : ℕ) :
    let t : GTerm ℕ := .ite .tt .tt .ff
    (1 ≤ r → GHasTypeWithin timeCostParams [] r 1 t .bool) ∧
      ¬ GHasType timeCostParams [] r b' (.box 0 t) (.box 0 .bool) := by
  intro t
  refine ⟨fun hr => ?_, fun hbox => ?_⟩
  · have ht : GHasType timeCostParams [] r 1 t .bool := by
      simpa [t, gTimeCostParams_ifCost, nat_bot_eq_zero] using
        (GHasType.ite (δ := timeCostParams) (Γ := []) (r := r) .tt .tt .ff)
    exact (gHasTypeWithin_iff).mpr ⟨ht, hr⟩
  · rcases gHasType_box_val_inv hbox with ⟨s', hs', _, hbs, hite⟩
    rcases gHasType_ite_inv hite with ⟨_, _, _, _, hb, _, _, _, _⟩
    rw [gTimeCostParams_ifCost] at hb
    omega

end GradedFeasibilityModality

section BenchmarkMetatheory

/-- Cost soundness applied to `benchTerm_hasTypeWithin`: the closed benchmark term evaluates
with operational cost `k ≤ 5` within budget `5 ≤ 10`. -/
theorem benchTerm_cost_soundness :
    ∃ v k, GEval timeCostParams benchTerm v k ∧ k ≤ 5 ∧ (5 : ℕ) ≤ 10 :=
  gCost_soundness_within benchTerm_hasTypeWithin

/-- Exact benchmark soundness witness confirming that `benchTerm_cost_soundness` evaluates to
`⟨tt, tt⟩` with operational cost `5`. -/
theorem benchTerm_cost_soundness_exact :
    GEval timeCostParams benchTerm (.pair .tt .tt) 5 ∧ (5 : ℕ) ≤ 5 ∧ (5 : ℕ) ≤ 10 := by
  obtain ⟨v, k, he, hk5, h510⟩ := benchTerm_cost_soundness
  obtain ⟨rfl, rfl⟩ := gDeterminism he benchTerm_eval
  exact ⟨he, hk5, h510⟩

/-- Concrete three-dimensional `MultiDimResource` witness combining `gBox_promote`,
`gBox_monotone`, `gBox_counit`, `gCost_bounded_by_grade`, and `gCost_soundness_within`. -/
theorem gCost_soundness_multiDim_witness :
    let inner : GTerm MultiDimResource := .box (1, 0, 1) (.ite .tt .tt .ff)
    let t : GTerm MultiDimResource := .unbox inner
    GHasTypeWithin multiDimCostParams [] (3, 1, 1) (2, 0, 1) t .bool ∧
      (∃ v k, GEval multiDimCostParams (.ite .tt .tt .ff) v k ∧ k ≤ (2, 1, 1)) ∧
      (∃ v k, GEval multiDimCostParams t v k ∧ k ≤ (2, 0, 1) ∧
        ((2, 0, 1) : MultiDimResource) ≤ (3, 1, 1)) := by
  intro inner t
  have hite :
      GHasType multiDimCostParams [] (3, 1, 1) (1, 0, 1) (.ite .tt .tt .ff) .bool := by
    simpa [gMultiDimCostParams_ifCost, multiDimResource_bot_eq_zero] using
      (GHasType.ite (δ := multiDimCostParams) (Γ := []) (r := (3, 1, 1)) .tt .tt .ff)
  have hbox₁ :
      GHasType multiDimCostParams [] (3, 1, 1) (1, 0, 1) inner (.box (1, 0, 1) .bool) :=
    gBox_promote hite le_rfl
  have hbox₂ :
      GHasType multiDimCostParams [] (3, 1, 1) (1, 0, 1) inner (.box (2, 1, 1) .bool) :=
    gBox_monotone hbox₁ (by rw [multiDimResource_le_iff]; decide)
  have hbox₂_within :
      GHasTypeWithin multiDimCostParams [] (3, 1, 1) (1, 0, 1) inner (.box (2, 1, 1) .bool) :=
    (gHasTypeWithin_iff).mpr ⟨hbox₂, by rw [multiDimResource_le_iff]; decide⟩
  have hunbox : GHasType multiDimCostParams [] (3, 1, 1) (2, 0, 1) t .bool := by
    simpa [t, gMultiDimCostParams_unboxCost, multiDimResource_add] using gBox_counit hbox₂
  have hunbox_within :
      GHasTypeWithin multiDimCostParams [] (3, 1, 1) (2, 0, 1) t .bool :=
    (gHasTypeWithin_iff).mpr ⟨hunbox, by rw [multiDimResource_le_iff]; decide⟩
  exact ⟨hunbox_within, gCost_bounded_by_grade hbox₂_within, gCost_soundness_within hunbox_within⟩

private theorem gGasCostParams_ifCost : gasCostParams.ifCost = 10 := rfl

private theorem gGasCostParams_unboxCost : gasCostParams.unboxCost = 3 := rfl

/-- Concrete gas-budget witness over `ℕ` with `gasCostParams` instantiating
`gCost_soundness_within` and `gCost_bounded_by_grade_of_hasType` (completing the time,
multi-dimensional, and gas instantiations). -/
theorem gCost_soundness_gas_witness :
    let inner : GTerm ℕ := .box 10 (.ite .tt .tt .ff)
    let t : GTerm ℕ := .unbox inner
    GHasTypeWithin gasCostParams [] 20 13 t .bool ∧
      (∃ v k, GEval gasCostParams (.ite .tt .tt .ff) v k ∧ k ≤ 10) ∧
      (∃ v k, GEval gasCostParams t v k ∧ k ≤ 13 ∧ (13 : ℕ) ≤ 20) := by
  intro inner t
  have hite : GHasType gasCostParams [] 20 10 (.ite .tt .tt .ff) .bool := by
    simpa [gGasCostParams_ifCost, nat_bot_eq_zero] using
      (GHasType.ite (δ := gasCostParams) (Γ := []) (r := 20) .tt .tt .ff)
  have hbox : GHasType gasCostParams [] 20 10 inner (.box 10 .bool) :=
    gBox_promote hite le_rfl
  have hunbox : GHasType gasCostParams [] 20 13 t .bool := by
    simpa [t, gGasCostParams_unboxCost] using gBox_counit hbox
  have hunbox_within : GHasTypeWithin gasCostParams [] 20 13 t .bool :=
    (gHasTypeWithin_iff).mpr ⟨hunbox, by decide⟩
  exact ⟨hunbox_within, gCost_bounded_by_grade_of_hasType hbox,
    gCost_soundness_within hunbox_within⟩

end BenchmarkMetatheory

end Papers.arxiv_2512_06952
