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

public import Papers.arxiv_2507_13208.BVarSimInvariance
public import Papers.arxiv_2507_13208.Soundness

import Mathlib.Tactic

/-!
# Range and Idempotence Invariant for Variable Elimination

This module establishes the range-isolation and idempotence invariant `VarElimRangeInv` for the
variable elimination subalgorithm `varelimsu`, together with helper lemmas on normalization of
iterated $\lambda$-abstractions and preservation of bound-variable contexts under reverse-range
instantiation (`NormalTerm.instBVar_reverse_range`).

## Main declarations

- `VarElimRangeInv`: invariant ensuring that every variable in `φ`'s range is fresh outside
  `avoid₀`, every variable in `V₀` is either still in `Q` or bound by `φ`, and `φ` is idempotent.
- `varElimStep_rangeInv`, `varelimsu_rangeInv`, `varelimsu_range_spec`: preservation of
  `VarElimRangeInv` under `VarElimStep` and `varelimsu`.
- `avoid_subset_varelimsu`: monotonicity of `avoid` during `varelimsu`.
- `NormalTerm.instBVar_reverse_range`, `etaLongBetaNorm_subst_lams`: `NormalTerm` spine helpers
  for completeness proofs.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 3 (`\label{sect:sim:unif}`, lines 436–464, and `\label{lem:completeness:stepsu}`,
  lines 703–710): fresh-variable isolation and idempotence of $\varelimsu$.

## Formalization Notes

None in this module.
-/

universe u v w

public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

/-! ### Normal-Form Spine and Free-Variable Helpers -/

section Helpers

variable {B : Type u} {F : Type v} {V : Type w}

private lemma etaLongBetaNorm_congr_ctx {sig : Signature B F V} {Γ₁ Γ₂ : List (SimpleType B)}
    (hΓ : Γ₁ = Γ₂) {t : Term B F V} {σ : SimpleType B}
    (ht₁ : HasType sig Γ₁ t σ) (ht₂ : HasType sig Γ₂ t σ) :
    etaLongBetaNorm ht₁ = etaLongBetaNorm ht₂ := by
  subst hΓ; exact etaLongBetaNorm_irrel ht₁ ht₂

lemma etaLongBetaNorm_subst_lams {sig : Signature B F V} {τ : Subst B F V}
    (hτ : IsWellTypedSubst sig τ) :
    ∀ {Γ Δ : List (SimpleType B)} {body : NipkowTerm B F V} {σ : SimpleType B}
      (hwt : NipkowTerm.WellTyped sig Γ (NipkowTerm.lams Δ body) (mkArrow Δ σ))
      (hbody : NipkowTerm.WellTyped sig (Δ.reverse ++ Γ) body σ),
      etaLongBetaNorm (hasType_subst hτ hwt.toTerm_hasType) =
        NormalTerm.lams Δ (etaLongBetaNorm (hasType_subst hτ hbody.toTerm_hasType))
  | _, [], body, _, hwt, hbody => by
    rw [NormalTerm.lams_nil]
    exact etaLongBetaNorm_irrel
      (hasType_subst hτ hwt.toTerm_hasType) (hasType_subst hτ hbody.toTerm_hasType)
  | Γ, σ₁ :: Δ, body, σ, hwt, hbody => by
    have hlam : NipkowTerm.WellTyped sig (σ₁ :: Γ) (NipkowTerm.lams Δ body) (mkArrow Δ σ) := by
      cases hwt; assumption
    have hbody' : NipkowTerm.WellTyped sig (Δ.reverse ++ (σ₁ :: Γ)) body σ := by
      simpa [List.append_assoc] using hbody
    have hsub := etaLongBetaNorm_subst_lam hτ hlam.toTerm_hasType
    refine (etaLongBetaNorm_congr_term (by simp [NipkowTerm.toTerm_lam]) _
      (hasType_subst hτ (HasType.lam hlam.toTerm_hasType))).trans ?_
    rw [hsub, NormalTerm.lams_cons]
    exact congrArg (NormalTerm.lam σ₁)
      ((etaLongBetaNorm_subst_lams hτ hlam hbody').trans
        (congrArg (NormalTerm.lams Δ)
          (etaLongBetaNorm_congr_ctx (by simp [List.append_assoc]) _ _)))

private lemma instIdx_reverse_range (r i : ℕ) (hi : i < r) :
    NipkowTerm.instIdx (List.range r).reverse i = i := by
  have hilt : i < (List.range r).reverse.length := by simpa using hi
  rw [instIdx_lt (List.range r).reverse i hilt]
  simp only [List.length_reverse, List.length_range, List.getElem_reverse, List.getElem_range]
  omega

lemma NormalTerm.instBVar_reverse_range {sig : Signature B F V}
    {Δ : List (SimpleType B)} {nt : NormalTerm B F V} {τ : SimpleType B}
    (hwt : NormalTerm.WellTyped sig Δ.reverse nt τ) :
    nt.instBVar (List.range Δ.length).reverse = nt := by
  generalize hE : Δ.reverse = E at hwt
  induction hwt generalizing Δ with
  | @lam E σ₁ _ body _ ih =>
    subst hE
    simp only [NormalTerm.instBVar_lam]
    have hshift : (List.range Δ.length).reverse.map (· + 1) ++ [0] =
        (List.range (Δ ++ [σ₁]).length).reverse := by
      have h := map_add_one_append_reverse_range ([] : List ℕ) Δ.length
      simpa using h
    rw [hshift]
    exact congrArg (NormalTerm.lam σ₁) (ih (by simp))
  | @neutral E ha _ _ args hh _ _ ih =>
    subst hE
    have hargs : args.map (NormalTerm.instBVar (List.range Δ.length).reverse) = args := by
      refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
      simp only [List.getElem_map]
      exact ih k hk₂ rfl
    cases ha with
    | const c => simp [hargs]
    | fvar X => simp [hargs]
    | bvar i =>
      simp only [NormalTerm.instBVar_neutral_bvar, hargs]
      rw [HeadAtom.hasType_bvar] at hh
      have hi : i < Δ.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by simp; omega)] at hh
        cases hh
      rw [instIdx_reverse_range Δ.length i hi]

private lemma mem_foldr_fv_iff [DecidableEq V] (Y : V) :
    ∀ (l : List (NipkowTerm B F V)),
      Y ∈ l.foldr (fun a acc ↦ a.toTerm.fv ∪ acc) ∅ ↔ ∃ a ∈ l, Y ∈ a.toTerm.fv
  | [] => by simp
  | a :: l => by simp [mem_foldr_fv_iff Y l]

lemma nipkowTerm_fv_subst_of_none [DecidableEq V] {ϑ : PatternSubst B F V} {Y : V}
    (hY : ϑ Y = none) :
    ∀ {t : NipkowTerm B F V}, Y ∈ t.toTerm.fv → Y ∈ (t.subst ϑ).toTerm.fv
  | .lam _ body, h => by
    simp only [NipkowTerm.subst_lam, nipkowTerm_toTerm_fv_lam] at h ⊢
    exact nipkowTerm_fv_subst_of_none hY h
  | .rigid hr args, h => by
    simp only [NipkowTerm.subst_rigid, nipkowTerm_toTerm_fv_rigid, Finset.mem_union] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · right
      rw [mem_foldr_fv_iff] at h ⊢
      obtain ⟨u, hu, hYu⟩ := h
      exact ⟨u.subst ϑ, List.mem_map_of_mem hu, nipkowTerm_fv_subst_of_none hY hYu⟩
  | .flex X xs, h => by
    simp only [nipkowTerm_toTerm_fv_flex, Finset.mem_singleton] at h; subst h
    simp only [NipkowTerm.subst_flex, hY, nipkowTerm_toTerm_fv_flex, Finset.mem_singleton]
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  · have := List.sizeOf_lt_of_mem hu; omega

lemma patternUnifProb_fv_subst_of_none [DecidableEq V] {sig : Signature B F V}
    {ϑ : PatternSubst B F V} (hwt : IsWellTypedPatternSubst sig ϑ)
    (hpat : IsPatternPatternSubst ϑ) {Y : V} (hY : ϑ Y = none) :
    ∀ {P : PatternUnifProb sig}, Y ∈ PatternUnifProb.fv P →
      Y ∈ PatternUnifProb.fv (P.subst hwt hpat)
  | [], h => by simp [PatternUnifProb.fv_nil] at h
  | eq :: P, h => by
    simp only [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, PatternUnifProb.subst_def,
      List.map_cons, PatternUnifEq.subst_lhs, PatternUnifEq.subst_rhs, Finset.mem_union] at h ⊢
    rcases h with (hL | hR) | hP
    · exact Or.inl (Or.inl (nipkowTerm_fv_subst_of_none hY hL))
    · exact Or.inl (Or.inr (nipkowTerm_fv_subst_of_none hY hR))
    · exact Or.inr (patternUnifProb_fv_subst_of_none hwt hpat hY hP)

lemma mem_lhsVars_of_mem' [DecidableEq V] {sig : Signature B F V} :
    ∀ {Q : PatternUnifProb sig} {e : PatternUnifEq sig},
      e ∈ Q → e.lhs.toTerm.fv ⊆ PatternUnifProb.lhsVars Q
  | [], _, he => by cases he
  | _ :: Q, e, he => by
    change _ ⊆ _ ∪ PatternUnifProb.lhsVars Q
    rcases List.mem_cons.mp he with rfl | he
    · exact Finset.subset_union_left
    · exact (mem_lhsVars_of_mem' he).trans Finset.subset_union_right

lemma mem_rhsVars_of_mem' [DecidableEq V] {sig : Signature B F V} :
    ∀ {Q : PatternUnifProb sig} {e : PatternUnifEq sig},
      e ∈ Q → e.rhs.toTerm.fv ⊆ PatternUnifProb.rhsVars Q
  | [], _, he => by cases he
  | _ :: Q, e, he => by
    change _ ⊆ _ ∪ PatternUnifProb.rhsVars Q
    rcases List.mem_cons.mp he with rfl | he
    · exact Finset.subset_union_left
    · exact (mem_rhsVars_of_mem' he).trans Finset.subset_union_right

end Helpers

/-! ### Range Isolation and Idempotence Invariant for `varelimsu` -/

section VarElimRange

variable {B : Type u} {F : Type v} {V : Type w}

/-- Range-isolation and idempotence invariant preserved by `varelimsu` alongside `VarElimInv`:
1. every free variable in `φ`'s range lies in `avoid \ avoid₀`;
2. every initial variable in `V₀` still occurs in `Q` or has been solved in `φ`;
3. `φ` is idempotent: no free variable in `φ`'s range is mapped by `φ`. -/
def VarElimRangeInv [DecidableEq V] (sig : Signature B F V) (V₀ avoid₀ : Finset V)
    (Q : PatternUnifProb sig) (φ : PatternSubst B F V) (avoid : Finset V) : Prop :=
  (∀ X u, φ X = some u → u.toTerm.fv ⊆ avoid \ avoid₀) ∧
  (∀ X ∈ V₀, X ∈ PatternUnifProb.fv Q ∨ ∃ u, φ X = some u) ∧
  (∀ X u, φ X = some u → ∀ Y ∈ u.toTerm.fv, φ Y = none)

/-- `VarElimStep` monotonically grows `avoid`. -/
lemma varElimStep_avoid_subset [DecidableEq V] {sig : Signature B F V}
    {s₁ s₂ : PatternUnifProb sig × PatternSubst B F V × Finset V}
    (hstep : VarElimStep sig s₁ s₂) : s₁.2.2 ⊆ s₂.2.2 := by
  cases hstep with
  | abs => exact Finset.Subset.rfl
  | ve1 => exact Finset.subset_union_left.trans Finset.subset_union_left
  | ve2 => exact Finset.subset_union_left.trans (Finset.subset_insert _ _)

/-- `varelimsu` monotonically grows `avoid`. -/
theorem avoid_subset_varelimsu [DecidableEq V] (sig : Signature B F V) :
    ∀ (Q : PatternUnifProb sig) (φ : PatternSubst B F V) (avoid : Finset V),
      avoid ⊆ (varelimsu sig Q φ avoid).2.2 := by
  intro Q
  induction Q using (InvImage.wf PatternUnifProb.rhsSizeMultiset
    Multiset.wellFounded_isDershowitzMannaLT).induction with
  | h Q ih =>
    intro φ avoid
    rw [varelimsu_eq]
    cases hdet : varelimStepDet sig (Q, φ, avoid) with
    | none => exact Finset.Subset.rfl
    | some p =>
      rcases p with ⟨s', hstep⟩
      exact (varElimStep_avoid_subset hstep).trans
        (ih s'.1 (varElimStep_measure_lt hstep) s'.2.1 s'.2.2)

/-- `VarElimRangeInv` holds at initialization for `[eq]`, `idPatternSubst`, `avoid₀`. -/
theorem varElimRangeInv_init [DecidableEq V] (sig : Signature B F V)
    (eq : PatternUnifEq sig) (F₀ : V) (xs : List ℕ) (avoid₀ : Finset V)
    (hlhs : eq.lhs = .flex F₀ xs) :
    VarElimRangeInv sig (insert F₀ eq.rhs.toTerm.fv) avoid₀ [eq] idPatternSubst avoid₀ := by
  refine ⟨fun _ _ h ↦ by simp [idPatternSubst_apply] at h, fun X hX ↦ ?_,
    fun _ _ h ↦ by simp [idPatternSubst_apply] at h⟩
  left
  simp only [PatternUnifProb.fv_cons, PatternUnifProb.fv_nil, Finset.union_empty,
    PatternUnifEq.fv_apply, hlhs, nipkowTerm_toTerm_fv_flex, Finset.singleton_union]
  exact hX

private lemma ve1SubEqs_def' {sig : Signature B F V} (eq : PatternUnifEq sig) (xs : List ℕ)
    (hxs_nodup : xs.Nodup) {τs : List (SimpleType B)} (hlen_xs : xs.length = τs.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), eq.ctx[xs[k]]? = some (τs[k]'(hlen_xs ▸ hk)))
    (ss : List (NipkowTerm B F V)) (σs : List (SimpleType B))
    (hlen_ss : ss.length = σs.length)
    (hss : ∀ (k : ℕ) (hk : k < ss.length), ss[k].WellTyped sig eq.ctx (σs[k]'(hlen_ss ▸ hk)))
    (hss_pat : ∀ u ∈ ss, IsNipkowPattern u)
    (Hs : List V) (hHs_len : Hs.length = σs.length)
    (hHs_ty : ∀ (k : ℕ) (hk : k < Hs.length), sig.varType Hs[k] = (σs.map (mkArrow τs))[k]?) :
    ve1SubEqs eq xs hxs_nodup hlen_xs hxs ss σs hlen_ss hss hss_pat Hs hHs_len hHs_ty =
      List.ofFn fun k : Fin ss.length ↦
        { ctx := eq.ctx
          lhs := NipkowTerm.etaExpandFlex (Hs[k.1]'(by omega)) xs (σs[k.1]'(by omega))
          rhs := ss[k.1]
          ty := σs[k.1]'(by omega)
          lhs_wt := by
            have htyk := hHs_ty k.1 (by omega)
            rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map, Option.some.injEq]
              at htyk
            exact NipkowTerm.WellTyped.etaExpandFlex htyk hlen_xs hxs
          rhs_wt := hss k.1 k.2
          lhs_pat := IsNipkowPattern.etaExpandFlex _ hxs_nodup _
          rhs_pat := hss_pat ss[k.1] (List.getElem_mem k.2) } :=
  rfl

private lemma rhsVars_def' [DecidableEq V] {sig : Signature B F V} (Q : PatternUnifProb sig) :
    Q.rhsVars = Q.foldr (fun eq acc ↦ eq.rhs.toTerm.fv ∪ acc) ∅ :=
  rfl

private lemma ve2Subst_apply' [DecidableEq V] (F₀ G₀ : V) (tF tG : NipkowTerm B F V) (X : V) :
    ve2Subst F₀ G₀ tF tG X = if X = F₀ then some tF else if X = G₀ then some tG else none :=
  rfl

private lemma varElimRangeInv_step_ve1 [DecidableEq V] {sig : Signature B F V}
    {V₀ avoid₀ : Finset V} {k : ℕ} {eq₁ : PatternUnifEq sig} {Q₀ : PatternUnifProb sig}
    {φ : PatternSubst B F V} {avoid : Finset V}
    {F₁ : V} {xs₁ : List ℕ} {τs : List (SimpleType B)} {δ : B}
    {a : HeadAtom F V} {ss : List (NipkowTerm B F V)} {σs : List (SimpleType B)} {Hs : List V}
    (hinv : VarElimInv sig V₀ avoid₀ k (eq₁ :: Q₀) φ avoid)
    (hrange : VarElimRangeInv sig V₀ avoid₀ (eq₁ :: Q₀) φ avoid)
    (hlhs₁ : eq₁.lhs = .flex F₁ xs₁) (hrhs₁ : eq₁.rhs = .rigid a ss)
    (_hF : sig.varType F₁ = mkArrow τs (.base δ)) (hlen_xs : xs₁.length = τs.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs₁.length), eq₁.ctx[xs₁[k]]? = some (τs[k]'(hlen_xs ▸ hk)))
    (hr : IsRigid a) (_ha : a.hasType sig eq₁.ctx (mkArrow σs (.base δ)))
    (_hin : a.inContext xs₁) (hlen_ss : ss.length = σs.length)
    (hss : ∀ (k : ℕ) (hk : k < ss.length), ss[k].WellTyped sig eq₁.ctx (σs[k]'(hlen_ss ▸ hk)))
    (hHs_len : Hs.length = σs.length)
    (hHs_fresh : ∀ H ∈ Hs, H ∉ avoid ∪ PatternUnifProb.fv (eq₁ :: Q₀))
    (hHs_ty : ∀ (k : ℕ) (hk : k < Hs.length), sig.varType Hs[k] = (σs.map (mkArrow τs))[k]?)
    (hxs_nodup : xs₁.Nodup) (hss_pat : ∀ u ∈ ss, IsNipkowPattern u) :
    VarElimRangeInv sig V₀ avoid₀
      (ve1SubEqs eq₁ xs₁ hxs_nodup hlen_xs hxs ss σs hlen_ss hss hss_pat Hs hHs_len hHs_ty ++ Q₀)
      (compPatternSubst φ (singlePatternSubst F₁ (ve1Term xs₁ τs a σs Hs hHs_len)))
      (avoid ∪ PatternUnifProb.fv (eq₁ :: Q₀) ∪ Hs.toFinset) := by
  obtain ⟨_, hpat, _, _, _, havoid₀, _, _, _, hφ_none, _, _⟩ := hinv
  obtain ⟨hφ_ran, hV₀_cov, hφ_idem⟩ := hrange
  let t₁ := ve1Term xs₁ τs a σs Hs hHs_len
  let ϑ := singlePatternSubst F₁ t₁
  let subEqs := ve1SubEqs eq₁ xs₁ hxs_nodup hlen_xs hxs ss σs hlen_ss hss hss_pat Hs hHs_len hHs_ty
  let avoid' := avoid ∪ PatternUnifProb.fv (eq₁ :: Q₀) ∪ Hs.toFinset
  have havoid_sub : avoid ⊆ avoid' :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hHs_sub_new : Hs.toFinset ⊆ avoid' \ avoid₀ := by
    intro H hH
    have hnot : H ∉ avoid ∪ PatternUnifProb.fv (eq₁ :: Q₀) :=
      hHs_fresh H (List.mem_toFinset.mp hH)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hH,
      fun h0 ↦ hnot (Finset.mem_union_left _ (havoid₀ h0))⟩
  have hsub_rhs : subEqs.rhsVars = eq₁.rhs.toTerm.fv := by
    ext Z
    dsimp only [subEqs]
    rw [rhsVars_def', ve1SubEqs_def', hrhs₁, nipkowTerm_toTerm_fv_rigid,
      headAtom_fv_eq_empty_of_isRigid hr, Finset.empty_union]
    have hmem_fold : ∀ (l : List (PatternUnifEq sig)),
        Z ∈ l.foldr (fun eq acc ↦ eq.rhs.toTerm.fv ∪ acc) ∅ ↔
          ∃ eq ∈ l, Z ∈ eq.rhs.toTerm.fv := by
      intro l; induction l with
      | nil => simp
      | cons _ _ ihl => simp [ihl]
    rw [hmem_fold, mem_foldr_fv_iff Z ss]
    simp only [List.mem_iff_getElem]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, hZ⟩
      have hk' : k < ss.length := by simp at hk; omega
      simp only [List.getElem_ofFn] at hZ
      exact ⟨ss[k]'hk', ⟨k, hk', rfl⟩, hZ⟩
    · rintro ⟨u, ⟨k, hk, rfl⟩, hZ⟩
      refine ⟨_, ⟨k, by simp; omega, rfl⟩, ?_⟩
      simp only [List.getElem_ofFn]
      exact hZ
  refine ⟨?_, ?_, ?_⟩
  · intro X u hu
    rw [compPatternSubst_apply] at hu
    cases h1 : φ X with
    | none =>
      rw [h1] at hu
      simp only [singlePatternSubst_apply] at hu
      split_ifs at hu with hXF
      cases hu
      exact (ve1Term_fv_subset hr σs Hs hHs_len).trans hHs_sub_new
    | some u₀ =>
      rw [h1] at hu; injection hu with hu_eq; subst hu_eq
      intro Y hY
      obtain ⟨Z, hZ, hYZ⟩ := Finset.mem_biUnion.mp
        (NipkowTerm.toTerm_fv_subst_subset ϑ (hpat X u₀ h1) hY)
      simp only [ϑ, singlePatternSubst_apply] at hYZ
      split_ifs at hYZ with hZF
      · exact hHs_sub_new (ve1Term_fv_subset hr σs Hs hHs_len hYZ)
      · rw [Finset.mem_singleton] at hYZ; subst hYZ
        have hdiff := hφ_ran X u₀ h1 hZ
        exact Finset.mem_sdiff.mpr
          ⟨havoid_sub (Finset.mem_sdiff.mp hdiff).1, (Finset.mem_sdiff.mp hdiff).2⟩
  · intro X hX
    rcases hV₀_cov X hX with hQ | ⟨u, hφX⟩
    · simp only [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs₁,
        nipkowTerm_toTerm_fv_flex, Finset.mem_union, Finset.mem_singleton] at hQ
      rcases hQ with (rfl | hR) | hQ₀
      · right
        rw [compPatternSubst_apply]
        cases h1 : φ X with
        | none => exact ⟨t₁, by rw [singlePatternSubst_apply, ite_eq_left rfl]⟩
        | some u₀ => exact ⟨u₀.subst ϑ, rfl⟩
      · left
        rw [PatternUnifProb.fv_eq_lhsVars_union_rhsVars, PatternUnifProb.rhsVars_append, hsub_rhs]
        exact Finset.mem_union_right _ (Finset.mem_union_left _ hR)
      · left
        rw [PatternUnifProb.fv_eq_lhsVars_union_rhsVars, PatternUnifProb.lhsVars_append,
          PatternUnifProb.rhsVars_append]
        rw [PatternUnifProb.fv_eq_lhsVars_union_rhsVars] at hQ₀
        rcases Finset.mem_union.mp hQ₀ with hL | hR
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hL)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hR)
    · right
      exact ⟨u.subst ϑ, by rw [compPatternSubst_apply, hφX]⟩
  · intro X u hu Y hY
    rw [compPatternSubst_apply] at hu
    cases h1 : φ X with
    | none =>
      rw [h1] at hu
      simp only [singlePatternSubst_apply] at hu
      split_ifs at hu with hXF
      cases hu
      have hY_Hs := ve1Term_fv_subset hr σs Hs hHs_len hY
      have hnot := hHs_fresh Y (List.mem_toFinset.mp hY_Hs)
      have hYF₁ : Y ≠ F₁ := by
        rintro rfl
        exact hnot (Finset.mem_union_right _ (by
          simp [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs₁, Term.fv_apps]))
      simp [compPatternSubst_apply, hφ_none Y fun h ↦ hnot (Finset.mem_union_left _ h),
        singlePatternSubst_apply, hYF₁]
    | some u₀ =>
      rw [h1] at hu; injection hu with hu_eq; subst hu_eq
      obtain ⟨Z, hZ, hYZ⟩ := Finset.mem_biUnion.mp
        (NipkowTerm.toTerm_fv_subst_subset ϑ (hpat X u₀ h1) hY)
      simp only [ϑ, singlePatternSubst_apply] at hYZ
      split_ifs at hYZ with hZF
      · have hY_Hs := ve1Term_fv_subset hr σs Hs hHs_len hYZ
        have hnot := hHs_fresh Y (List.mem_toFinset.mp hY_Hs)
        have hYF₁ : Y ≠ F₁ := by
          rintro rfl
          exact hnot (Finset.mem_union_right _ (by
            simp [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs₁, Term.fv_apps]))
        simp [compPatternSubst_apply, hφ_none Y fun h ↦ hnot (Finset.mem_union_left _ h),
          singlePatternSubst_apply, hYF₁]
      · rw [Finset.mem_singleton] at hYZ; subst hYZ
        simp [compPatternSubst_apply, hφ_idem X u₀ h1 Y hZ, singlePatternSubst_apply, hZF]

private lemma varElimRangeInv_step_ve2 [DecidableEq V] {sig : Signature B F V}
    {V₀ avoid₀ : Finset V} {k : ℕ} {eq₁ : PatternUnifEq sig} {Q₀ : PatternUnifProb sig}
    {φ : PatternSubst B F V} {avoid : Finset V}
    {F₁ G₁ H : V} {xs₁ ys₁ : List ℕ} {ϑ : PatternSubst B F V}
    (hinv : VarElimInv sig V₀ avoid₀ k (eq₁ :: Q₀) φ avoid)
    (hrange : VarElimRangeInv sig V₀ avoid₀ (eq₁ :: Q₀) φ avoid)
    (hlhs₁ : eq₁.lhs = .flex F₁ xs₁) (hrhs₁ : eq₁.rhs = .flex G₁ ys₁)
    (hH_fresh : H ∉ avoid ∪ PatternUnifProb.fv (eq₁ :: Q₀))
    (hwt₂ : IsWellTypedPatternSubst sig ϑ) (hpat₂ : IsPatternPatternSubst ϑ)
    (hϑ_supp : ∀ X, X ≠ F₁ → X ≠ G₁ → ϑ X = none)
    (hϑ_F : ∃ tF, ϑ F₁ = some tF) (hϑ_G : ∃ tG, ϑ G₁ = some tG)
    (hϑ_fv : ∀ X u, ϑ X = some u → u.toTerm.fv = {H}) :
    VarElimRangeInv sig V₀ avoid₀ (Q₀.subst hwt₂ hpat₂) (compPatternSubst φ ϑ)
      (insert H (avoid ∪ PatternUnifProb.fv (eq₁ :: Q₀))) := by
  obtain ⟨_, hpat, _, _, _, havoid₀, _, _, _, hφ_none, _, _⟩ := hinv
  obtain ⟨hφ_ran, hV₀_cov, hφ_idem⟩ := hrange
  let avoid' := insert H (avoid ∪ PatternUnifProb.fv (eq₁ :: Q₀))
  have havoid_sub : avoid ⊆ avoid' :=
    Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have hH_new : H ∈ avoid' \ avoid₀ :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,
      fun h0 ↦ hH_fresh (Finset.mem_union_left _ (havoid₀ h0))⟩
  have hH_ne_F₁ : H ≠ F₁ := fun h ↦ hH_fresh (Finset.mem_union_right _ (by
    simp [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs₁, Term.fv_apps, h]))
  have hH_ne_G₁ : H ≠ G₁ := fun h ↦ hH_fresh (Finset.mem_union_right _ (by
    simp [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hrhs₁, Term.fv_apps, h]))
  refine ⟨?_, ?_, ?_⟩
  · intro X u hu
    rw [compPatternSubst_apply] at hu
    cases h1 : φ X with
    | none =>
      rw [h1] at hu
      intro Y hY
      rw [hϑ_fv X u hu, Finset.mem_singleton] at hY; subst hY
      exact hH_new
    | some u₀ =>
      rw [h1] at hu; injection hu with hu_eq; subst hu_eq
      intro Y hY
      obtain ⟨Z, hZ, hYZ⟩ := Finset.mem_biUnion.mp
        (NipkowTerm.toTerm_fv_subst_subset ϑ (hpat X u₀ h1) hY)
      cases h2 : ϑ Z with
      | some tZ =>
        rw [h2] at hYZ; dsimp only at hYZ
        rw [hϑ_fv Z tZ h2, Finset.mem_singleton] at hYZ; subst hYZ
        exact hH_new
      | none =>
        rw [h2, Finset.mem_singleton] at hYZ; subst hYZ
        have hdiff := hφ_ran X u₀ h1 hZ
        exact Finset.mem_sdiff.mpr
          ⟨havoid_sub (Finset.mem_sdiff.mp hdiff).1, (Finset.mem_sdiff.mp hdiff).2⟩
  · intro X hX
    rcases hV₀_cov X hX with hQ | ⟨u, hφX⟩
    · simp only [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs₁, hrhs₁,
        nipkowTerm_toTerm_fv_flex, Finset.mem_union, Finset.mem_singleton] at hQ
      rcases hQ with (rfl | rfl) | hQ₀
      · right
        rw [compPatternSubst_apply]
        cases h1 : φ X with
        | none => exact hϑ_F
        | some u₀ => exact ⟨u₀.subst ϑ, rfl⟩
      · right
        rw [compPatternSubst_apply]
        cases h1 : φ X with
        | none => exact hϑ_G
        | some u₀ => exact ⟨u₀.subst ϑ, rfl⟩
      · by_cases hXF : X = F₁
        · subst hXF; right
          rw [compPatternSubst_apply]
          cases h1 : φ X with
          | none => exact hϑ_F
          | some u₀ => exact ⟨u₀.subst ϑ, rfl⟩
        · by_cases hXG : X = G₁
          · subst hXG; right
            rw [compPatternSubst_apply]
            cases h1 : φ X with
            | none => exact hϑ_G
            | some u₀ => exact ⟨u₀.subst ϑ, rfl⟩
          · left
            exact patternUnifProb_fv_subst_of_none hwt₂ hpat₂ (hϑ_supp X hXF hXG) hQ₀
    · right
      exact ⟨u.subst ϑ, by simp [compPatternSubst_apply, hφX]⟩
  · intro X u hu Y hY
    rw [compPatternSubst_apply] at hu
    cases h1 : φ X with
    | none =>
      rw [h1] at hu
      rw [hϑ_fv X u hu, Finset.mem_singleton] at hY; subst hY
      simp [compPatternSubst_apply, hφ_none Y fun h ↦ hH_fresh (Finset.mem_union_left _ h),
        hϑ_supp Y hH_ne_F₁ hH_ne_G₁]
    | some u₀ =>
      rw [h1] at hu; injection hu with hu_eq; subst hu_eq
      obtain ⟨Z, hZ, hYZ⟩ := Finset.mem_biUnion.mp
        (NipkowTerm.toTerm_fv_subst_subset ϑ (hpat X u₀ h1) hY)
      cases h2 : ϑ Z with
      | some tZ =>
        rw [h2] at hYZ; dsimp only at hYZ
        rw [hϑ_fv Z tZ h2, Finset.mem_singleton] at hYZ; subst hYZ
        simp [compPatternSubst_apply, hφ_none Y fun h ↦ hH_fresh (Finset.mem_union_left _ h),
          hϑ_supp Y hH_ne_F₁ hH_ne_G₁]
      | none =>
        rw [h2, Finset.mem_singleton] at hYZ; subst hYZ
        simp [compPatternSubst_apply, hφ_idem X u₀ h1 Y hZ, h2]

/-- Every `VarElimStep` preserves `VarElimRangeInv`. -/
theorem varElimStep_rangeInv [DecidableEq V] {sig : Signature B F V}
    {V₀ avoid₀ : Finset V} {k : ℕ}
    {s s' : PatternUnifProb sig × PatternSubst B F V × Finset V}
    (hinv : VarElimInv sig V₀ avoid₀ k s.1 s.2.1 s.2.2)
    (hrange : VarElimRangeInv sig V₀ avoid₀ s.1 s.2.1 s.2.2)
    (hstep : VarElimStep sig s s') :
    VarElimRangeInv sig V₀ avoid₀ s'.1 s'.2.1 s'.2.2 := by
  cases hstep with
  | @abs eq₁ Q₀ φ avoid τ τ' lhs' rhs' hlhs₁ hrhs₁ hty hlhs_wt hrhs_wt hlhs_pat hrhs_pat =>
    obtain ⟨hφ_ran, hV₀_cov, hφ_idem⟩ := hrange
    refine ⟨hφ_ran, fun X hX ↦ ?_, hφ_idem⟩
    rcases hV₀_cov X hX with hQ | hφ
    · left
      simpa [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs₁, hrhs₁] using hQ
    · exact Or.inr hφ
  | @ve1 eq₁ Q₀ _ _ F₁ xs₁ τs δ a ss σs Hs hlhs₁ hrhs₁ _ hF hlen_xs hxs hr ha hin
      hlen_ss hss hHs_len _ hHs_fresh hHs_ty hxs_nodup hss_pat =>
    exact varElimRangeInv_step_ve1 hinv hrange hlhs₁ hrhs₁ hF hlen_xs hxs hr ha hin hlen_ss hss
      hHs_len hHs_fresh hHs_ty hxs_nodup hss_pat
  | @ve2 eq₁ Q₀ _ _ F₁ G₁ xs₁ ys₁ τs σs δ H hlhs₁ hrhs₁ _ hF_ne_G _ _ _ _
      hH_fresh hwt₂ hpat₂ =>
    exact varElimRangeInv_step_ve2 hinv hrange hlhs₁ hrhs₁ hH_fresh hwt₂ hpat₂
      (fun X hXF hXG ↦ by simp [ve2Subst_apply', hXF, hXG])
      ⟨projFlexTerm F xs₁ τs H (commonBoundVars xs₁ ys₁), by simp [ve2Subst_apply']⟩
      ⟨projFlexTerm F ys₁ σs H (commonBoundVars xs₁ ys₁),
        by simp [ve2Subst_apply', hF_ne_G.symm]⟩
      (fun X u hu ↦ by
        simp only [ve2Subst_apply'] at hu
        split_ifs at hu <;> cases hu <;> simp)

/-- `varelimsu` preserves `VarElimRangeInv`. -/
theorem varelimsu_rangeInv [DecidableEq V] (sig : Signature B F V) (V₀ avoid₀ : Finset V) (k : ℕ) :
    ∀ (Q : PatternUnifProb sig) (φ : PatternSubst B F V) (avoid : Finset V),
      VarElimInv sig V₀ avoid₀ k Q φ avoid →
      VarElimRangeInv sig V₀ avoid₀ Q φ avoid →
      let res := varelimsu sig Q φ avoid
      VarElimRangeInv sig V₀ avoid₀ res.1 res.2.1 res.2.2 := by
  intro Q
  induction Q using (InvImage.wf PatternUnifProb.rhsSizeMultiset
    Multiset.wellFounded_isDershowitzMannaLT).induction with
  | h Q ih =>
    intro φ avoid hinv hrange
    rw [varelimsu_eq]
    cases hdet : varelimStepDet sig (Q, φ, avoid) with
    | none => exact hrange
    | some p =>
      rcases p with ⟨s', hstep⟩
      exact ih s'.1 (varElimStep_measure_lt hstep) s'.2.1 s'.2.2
        (varElimStep_inv hinv hstep) (varElimStep_rangeInv hinv hrange hstep)

/-- When `varelimsu` succeeds (`res.1 = []`) on `eq : F₀(xs) ≃^? rhs`, every variable in
`V₀ = insert F₀ eq.rhs.fv` is mapped by `ϑ = restrictPatternSubst V₀ res.2.1` to a term whose
free variables lie strictly in `res.2.2 \ avoid₀` (disjoint from `avoid₀` and `V₀`), and `ϑ` is
idempotent. -/
theorem varelimsu_range_spec [DecidableEq V] (sig : Signature B F V)
    (eq : PatternUnifEq sig) (F₀ : V) (xs : List ℕ) (avoid₀ : Finset V)
    (hlhs : eq.lhs = .flex F₀ xs) (hnotmem : F₀ ∉ eq.rhs.toTerm.fv)
    (hsub : insert F₀ eq.rhs.toTerm.fv ⊆ avoid₀)
    (hve : (varelimsu sig [eq] idPatternSubst avoid₀).1 = []) :
    let res := varelimsu sig [eq] idPatternSubst avoid₀
    let V₀ := insert F₀ eq.rhs.toTerm.fv
    let ϑ := restrictPatternSubst V₀ res.2.1
    (∀ X ∈ V₀, ∃ u, ϑ X = some u) ∧
    (∀ X u, ϑ X = some u → u.toTerm.fv ⊆ res.2.2 \ avoid₀) ∧
    (∀ X u, ϑ X = some u → ∀ Y ∈ u.toTerm.fv, ϑ Y = none) := by
  let V₀ := insert F₀ eq.rhs.toTerm.fv
  have hinv := varElimInv_init sig eq F₀ xs avoid₀ hlhs hnotmem hsub
  have hrange := varElimRangeInv_init sig eq F₀ xs avoid₀ hlhs
  obtain ⟨hφ_ran, hV₀_cov, hφ_idem⟩ := varelimsu_rangeInv sig V₀ avoid₀
    eq.rhs.toTerm.fv.card [eq] idPatternSubst avoid₀ hinv hrange
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    rcases hV₀_cov X hX with hQ | ⟨u, hu⟩
    · simp [hve, PatternUnifProb.fv_nil] at hQ
    · exact ⟨u, by simp [restrictPatternSubst_apply, hX, hu]⟩
  · intro X u hu
    by_cases hX : X ∈ V₀
    · rw [restrictPatternSubst_apply, ite_eq_left hX] at hu
      exact hφ_ran X u hu
    · rw [restrictPatternSubst_apply, ite_eq_right hX] at hu
      cases hu
  · intro X u hu Y hY
    by_cases hX : X ∈ V₀
    · rw [restrictPatternSubst_apply, ite_eq_left hX] at hu
      have hY_sub := hφ_ran X u hu hY
      have hY_not_V₀ : Y ∉ V₀ := fun h ↦ (Finset.mem_sdiff.mp hY_sub).2 (hsub h)
      rw [restrictPatternSubst_apply, ite_eq_right hY_not_V₀]
    · rw [restrictPatternSubst_apply, ite_eq_right hX] at hu
      cases hu

end VarElimRange

end Papers.arxiv_2507_13208
