module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenji Saotome, Koji Nakazawa,
   "Admissibility of Substitution Rule in Cyclic-Proof Systems", arXiv:2510.14749,
   https://arxiv.org/abs/2510.14749. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14749.CompositeElim
import Mathlib.Data.Finset.Max
import TauCeti.ModelTheory.Term.Substitution

/-!
# Admissibility in Other Cyclic-Proof Systems: `CLKID_- + (fresh L)` and `(UL')` Counterexample

This module formalizes the first two results of Section 4 (`main.tex:926-949`) and the companion
cyclic proof from Section 5 (`main.tex:974-993`) of Kenji Saotome and Koji Nakazawa,
*Admissibility of Substitution Rule in Cyclic-Proof Systems* (`arXiv:2510.14749`):

* **`CLKID^ω + (fresh L)`** (`clkidFreshSystem`, `clkidFresh_satisfiesSubstApp`,
  `subst_admissible_clkid_freshL`, `main.tex:944-949`): adding the `(fresh L)` rule
  `y = t, Γ ⊢ Δ / Γ ⊢ Δ` (`y` fresh in `Γ ⊢ Δ` and `t`) renders `(Subst)` admissible even
  in the cut-free fragment `CLKID_- + (fresh L)`.
* **Failure of `(Subst)` admissibility under `(UL')`** (`ulPrimeSystem`,
  `ulPrime_provable_with_subst`, `ulPrime_not_provable_without_subst`, `main.tex:926-942`):
  for `P(x) := P(s(x))`, in the restricted system with only `(UL')`, `(UR)`, `(Axiom)`, `(Wk)`,
  and `(Subst)`, the sequent `P(x) ⊢ ∅` is provable with `(Subst)` but admits no `(Subst)`-free
  cyclic proof.
* **Section 5 contrast** (`ulPrime_clkid_cutFree_substFree`, `main.tex:974-993`): in standard
  cut-free `CLKID^ω` (with standard `(UL)`), `P(x) ⊢ ∅` *is* provable without `(Subst)` or `(Cut)`.
-/

namespace Papers.arxiv_2510_14749

open FirstOrder (Language)
open FirstOrder.Language (Term)

public section

universe u v w z

/-! ### Section 4: Cut-Free `CLKID_- + (fresh L)` (`main.tex:944-949`) -/

section CLKIDFreshL

/-- Rule kinds for `CLKID^ω + (fresh L)`: all `CLKID^ω` rule kinds plus `(fresh L)`. -/
inductive CLKIDFreshRuleKind where
  | base (k : CLKIDRuleKind)
  | freshL
  deriving DecidableEq

/-- Concrete inference rules of `CLKID^ω + (fresh L)`. -/
inductive CLKIDFreshRule (S : FOLIDSignature.{u, v, w}) (Var : Type z) where
  | base (r : CLKIDRule S Var)
  | freshL (Γ Δ : Finset (Formula S Var)) (y : Var) (t : S.funcLang.Term Var)

namespace CLKIDFreshRule

variable {S : FOLIDSignature.{u, v, w}} {Var : Type z}

/-- Classify a `CLKIDFreshRule` by its rule kind. -/
@[expose]
def kind : CLKIDFreshRule S Var → CLKIDFreshRuleKind
  | .base r => .base r.kind
  | .freshL .. => .freshL

/-- Extract the substitution payload if the rule is `(Subst θ)`. -/
@[expose]
def asSubst : CLKIDFreshRule S Var → Option (Subst S.funcLang Var)
  | .base r => r.asSubst
  | .freshL .. => none

end CLKIDFreshRule

variable {S : FOLIDSignature.{u, v, w}} {Var : Type z} [DecidableEq Var]

/-- Rule validity for `CLKID^ω + (fresh L)` (`main.tex:944-948`). -/
@[expose]
def ValidCLKIDFreshRule (Φ : IndDefSet S) (r : CLKIDFreshRule S Var) (concl : Sequent S Var)
    {n : ℕ} (prems : Fin n → Sequent S Var) : Prop := by
  classical
  exact match r with
  | .base r₀ => ValidCLKIDRule Φ r₀ concl prems
  | .freshL Γ Δ y t =>
      ∃ h : n = 1,
        concl = ⟨Γ, Δ⟩ ∧
        y ∉ concl.fv ∧
        y ∉ t.varFinset ∧
        prems ⟨0, by omega⟩ = ⟨insert (Formula.eqTerm (.var y) t) Γ, Δ⟩

/-- Single-step trace relation for `CLKID^ω + (fresh L)`: `(fresh L)` preserves antecedent
inductive atoms identically without progressing. -/
@[expose]
def CLKIDFreshTraceStep (r : CLKIDFreshRule S Var) (concl : Sequent S Var) {n : ℕ}
    (prems : Fin n → Sequent S Var) (i : Fin n) (a b : IndAtom S Var) (prog : Bool) : Prop :=
  match r with
  | .base r₀ => CLKIDTraceStep r₀ concl prems i a b prog
  | .freshL .. => prog = false ∧ a = b ∧ a ∈ concl.antIndAtoms ∧ b ∈ (prems i).antIndAtoms

/-- The `CLKID^ω + (fresh L)` cyclic-proof system. -/
@[expose]
noncomputable def clkidFreshSystem (Φ : IndDefSet S) : CyclicSystem S.funcLang Var where
  Seq := Sequent S Var
  Rule := CLKIDFreshRule S Var
  RuleKind := CLKIDFreshRuleKind
  IndAtom := IndAtom S Var
  ruleKind := CLKIDFreshRule.kind
  asSubst := CLKIDFreshRule.asSubst
  mkSubst θ := .base (.subst θ)
  asSubst_mkSubst _ := rfl
  fv := Sequent.fv
  substSeq := Sequent.subst
  substSeq_id := Sequent.subst_id
  substSeq_comp := Sequent.subst_comp
  substSeq_congr e _ _ h := Sequent.subst_congr e h
  antAtoms := Sequent.antIndAtoms
  substAtom := IndAtom.subst
  substAtom_id := IndAtom.subst_id
  substAtom_comp := IndAtom.subst_comp
  substAtom_congr {e a} _ _ ha h := by
    apply IndAtom.subst_congr
    intro x hx
    apply h
    rw [Sequent.mem_fv_iff]
    exact Or.inl ⟨Formula.ofIndAtom a, (Sequent.mem_antIndAtoms_iff _ _).mp ha,
      by rwa [BoundedFormula.ofIndAtom_fv]⟩
  substAtom_mem {e a} θ ha := Sequent.subst_antIndAtoms_mem ha θ
  ValidRule := ValidCLKIDFreshRule Φ
  validRule_subst_iff {r θ} hr {e n prems} := by
    cases r with
    | base r₀ => exact (clkidSystem Φ).validRule_subst_iff hr
    | freshL => simp [CLKIDFreshRule.asSubst] at hr
  TraceStep := CLKIDFreshTraceStep
  traceStep_mem {r concl n prems i a b prog} h := by
    cases r with
    | base r₀ => exact clkidTraceStep_mem h
    | freshL => exact ⟨h.2.2.1, h.2.2.2⟩
  traceStep_subst_iff {r θ} hr {e n prems i a b prog} hval := by
    cases r with
    | base r₀ => exact (clkidSystem Φ).traceStep_subst_iff hr hval
    | freshL => simp [CLKIDFreshRule.asSubst] at hr

/-- `CLKID^ω + (fresh L)` satisfies the atomic substitution-application property over any infinite
variable set `Var`. -/
theorem clkidFresh_satisfiesSubstApp [Infinite Var] (Φ : IndDefSet S) :
    (clkidFreshSystem (Var := Var) Φ).SatisfiesSubstApp := by
  classical
  rw [CyclicSystem.satisfiesSubstApp_iff]
  intro r concl n prems hr hval θ hθ
  dsimp only [clkidFreshSystem] at concl prems hr hval ⊢
  cases r with
  | base r₀ =>
    rcases (CyclicSystem.satisfiesSubstApp_iff _).mp (clkid_satisfiesSubstApp (Var := Var) Φ)
        r₀ concl n prems hr hval θ hθ with ⟨r', θs, hkind, has', hval', hpsc, hfv, htr⟩
    refine ⟨.base r', θs, congrArg CLKIDFreshRuleKind.base hkind, has', hval', hpsc, hfv, htr⟩
  | freshL Γ Δ y t =>
    rcases hval with ⟨rfl, rfl, hy_concl, hy_t, hprem0⟩
    let concl0 : Sequent S Var := ⟨Γ, Δ⟩
    let A₀ : Finset Var := concl0.fv
    let B₀ : Finset Var := t.varFinset \ concl0.fv
    let A : Finset Var := concl0.fv ∪ t.varFinset
    let B : Finset Var := {y}
    have hA_eq : A₀ ∪ B₀ = A := by
      ext v; simp only [A₀, B₀, A, Finset.mem_union, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_singleton_right]
      intro hyA
      rcases Finset.mem_union.mp hyA with h1 | h2
      · exact hy_concl h1
      · exact hy_t h2
    have hX : A ∪ B = (prems ⟨0, by omega⟩).fv ∪ concl0.fv := by
      rw [hprem0]
      ext v
      simp only [A, B, Finset.mem_union, Finset.mem_singleton, Sequent.mem_fv_iff,
        Finset.mem_insert]
      constructor
      · rintro (((⟨φ, hφ, hv⟩ | ⟨ψ, hψ, hv⟩) | hvt) | hvy)
        · exact Or.inr (Or.inl ⟨φ, hφ, hv⟩)
        · exact Or.inr (Or.inr ⟨ψ, hψ, hv⟩)
        · left; left
          refine ⟨Formula.eqTerm (.var y) t, Or.inl rfl, ?_⟩
          rw [BoundedFormula.eqTerm_fv]
          exact Finset.mem_union_right _ hvt
        · left; left
          refine ⟨Formula.eqTerm (.var y) t, Or.inl rfl, ?_⟩
          rw [BoundedFormula.eqTerm_fv]
          exact Finset.mem_union_left _ (by simp [Term.varFinset, hvy])
      · rintro ((⟨φ, rfl | hφ, hv⟩ | ⟨ψ, hψ, hv⟩) | (⟨φ, hφ, hv⟩ | ⟨ψ, hψ, hv⟩))
        · rw [BoundedFormula.eqTerm_fv, Finset.mem_union] at hv
          rcases hv with hvy | hvt
          · exact Or.inr (by simpa [Term.varFinset] using hvy)
          · exact Or.inl (Or.inr hvt)
        · exact Or.inl (Or.inl (Or.inl ⟨φ, hφ, hv⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨ψ, hψ, hv⟩))
        · exact Or.inl (Or.inl (Or.inl ⟨φ, hφ, hv⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨ψ, hψ, hv⟩))
    rcases exists_atomic_id_on_extra θ A₀ B₀ disjoint_sdiff_self_right with
      ⟨θ₀, hpsc₀, hθ₀_A, hθ₀_B⟩
    have hpsc₀_X : PSClosure {θ} (A ∪ B) θ₀ := by
      rw [hA_eq] at hpsc₀
      exact psClosure_mono Set.Subset.rfl Finset.subset_union_left hpsc₀
    have hθ₀_at : θ₀.IsAtomic :=
      psClosure_isAtomic (fun σ hσ => by rwa [Set.mem_singleton_iff.mp hσ]) hpsc₀_X
    rcases exists_atomic_fresh_rename hθ₀_at A B hdisj with
      ⟨θ', hpsc₁, hagreeA, f, hf_eq, hf_mem, _⟩
    have hpsc' : PSClosure {θ} (A ∪ B) θ' :=
      psClosure_idem (fun σ hσ => by rwa [Set.mem_singleton_iff.mp hσ]) Finset.Subset.rfl hpsc₁
    let y' : Var := f y
    have hy'_eq : θ' y = .var y' := hf_eq y (Finset.mem_singleton_self y)
    have hy'_memX : y' ∈ A ∪ B :=
      (Finset.mem_sdiff.mp (hf_mem y (Finset.mem_singleton_self y))).1
    have hy'_notV : y' ∉ A.biUnion fun a => (θ₀ a).varFinset :=
      (Finset.mem_sdiff.mp (hf_mem y (Finset.mem_singleton_self y))).2
    have hagree_concl : ∀ v ∈ concl0.fv, θ' v = θ v := fun v hv => by
      rw [hagreeA v (Finset.mem_union_left _ hv), hθ₀_A v hv]
    have hy'_concl : y' ∉ (concl0.subst θ).fv := by
      rw [Sequent.mem_fv_subst_iff]
      rintro ⟨a, ha, hya⟩
      rw [← hθ₀_A a ha] at hya
      exact hy'_notV (Finset.mem_biUnion.mpr ⟨a, Finset.mem_union_left _ ha, hya⟩)
    have hy'_t : y' ∉ (t.subst θ').varFinset := by
      rw [varFinset_subst_eq, Finset.mem_biUnion]
      rintro ⟨a, ha, hya⟩
      rw [hagreeA a (Finset.mem_union_right _ ha)] at hya
      exact hy'_notV (Finset.mem_biUnion.mpr ⟨a, Finset.mem_union_right _ ha, hya⟩)
    have hconcl_θ' : concl0.subst θ' = concl0.subst θ :=
      Sequent.subst_congr concl0 hagree_concl
    refine ⟨.freshL (concl0.subst θ).ant (concl0.subst θ).suc y' (t.subst θ'),
      fun _ => θ', rfl, rfl, ?_, ?_, ?_, ?_⟩
    · refine ⟨rfl, rfl, hy'_concl, hy'_t, ?_⟩
      change (prems ⟨0, by omega⟩).subst θ' =
        ⟨insert (Formula.eqTerm (.var y') (t.subst θ')) (concl0.subst θ).ant,
          (concl0.subst θ).suc⟩
      have hant : Γ.image (·.subst θ') = (concl0.subst θ).ant := by
        rw [← Sequent.subst_ant (e := concl0), hconcl_θ']
      have hsuc : Δ.image (·.subst θ') = (concl0.subst θ).suc := by
        rw [← Sequent.subst_suc (e := concl0), hconcl_θ']
      rw [hprem0]
      ext φ
      · simp only [Sequent.subst_ant, Finset.image_insert, BoundedFormula.eqTerm_subst,
          Term.subst, hy'_eq, hant]
      · simp only [Sequent.subst_suc, hsuc]
    · intro i
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi
      rwa [← hX]
    · intro i x hx
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi
      rcases (Sequent.mem_fv_subst_iff (prems ⟨0, by omega⟩) θ' x).mp hx with ⟨v, hv, hxv⟩
      have hvX : v ∈ A ∪ B := hX.symm ▸ Finset.mem_union_left _ hv
      rcases Finset.mem_union.mp hvX with hvA | hvB
      · rcases Finset.mem_union.mp hvA with hvc | hvt
        · rw [hagree_concl v hvc] at hxv
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            ((Sequent.mem_fv_subst_iff concl0 θ x).mpr ⟨v, hvc, hxv⟩))
        · by_cases hvc : v ∈ concl0.fv
          · rw [hagree_concl v hvc] at hxv
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              ((Sequent.mem_fv_subst_iff concl0 θ x).mpr ⟨v, hvc, hxv⟩))
          · rw [hagreeA v (Finset.mem_union_right _ hvt),
              hθ₀_B v (Finset.mem_sdiff.mpr ⟨hvt, hvc⟩)] at hxv
            have hxv' : x = v := by simpa [Term.varFinset] using hxv
            subst hxv'
            exact Finset.mem_union_left _ (Finset.mem_union_right _ hv)
      · have hvy : v = y := Finset.mem_singleton.mp hvB
        subst hvy
        rw [hy'_eq] at hxv
        have hxy' : x = y' := by simpa [Term.varFinset] using hxv
        subst hxy'
        rw [hX] at hy'_memX
        rcases Finset.mem_union.mp hy'_memX with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
        · exact Finset.mem_union_right _ h2
    · intro i a b prog hts
      rcases hts with ⟨rfl, rfl, ha_concl, hb_prem⟩
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi
      have ha_θ' : a.subst θ' = a.subst θ := by
        apply IndAtom.subst_congr
        intro v hv
        apply hagree_concl v
        exact (Sequent.mem_fv_iff concl0 v).mpr
          (Or.inl ⟨Formula.ofIndAtom a, (Sequent.mem_antIndAtoms_iff _ _).mp ha_concl,
            by rwa [BoundedFormula.ofIndAtom_fv]⟩)
      refine ⟨rfl, ha_θ'.symm, Sequent.subst_antIndAtoms_mem ha_concl θ, ?_⟩
      exact Sequent.subst_antIndAtoms_mem hb_prem θ'

/-- Cut-free 3-node single-variable micro-gadget in `CLKID_- + (fresh L)` bridging
`e₁ = e₀[y ↦ t]` to `e₀` via `(fresh L)` followed by `(=L)` (zero cuts introduced!). -/
private noncomputable def freshLSingleVarGadget (Φ : IndDefSet S)
    (e₀ e₁ : Sequent S Var) (y z : Var) (t : S.funcLang.Term Var)
    (hzy : z ≠ y) (hy_t : y ∉ t.varFinset) (hy_e1 : y ∉ e₁.fv) (hz_e0 : z ∉ e₀.fv)
    (hswap1 : e₀.subst (swapSubst z y (.var y) t) = e₁) :
    BridgeGadget (clkidFreshSystem Φ) e₁ e₀ (fun a => a.subst (swapSubst z y (.var y) t)) := by
  classical
  have hswap0_id : ∀ v ∈ e₀.fv, swapSubst z y t (.var y) v = .var v := by
    intro v hv
    have hvz : v ≠ z := fun h => hz_e0 (h ▸ hv)
    by_cases hvy : v = y
    · rw [hvy]; exact swapSubst_apply_y z y t (.var y)
    · exact swapSubst_apply_other hvz hvy t (.var y)
  have hswap0 : e₀.subst (swapSubst z y t (.var y)) = e₀ := by
    rw [Sequent.subst_congr e₀ (θ₂ := Subst.id)
        (fun v hv => by rw [hswap0_id v hv, Subst.id_apply]),
      Sequent.subst_id]
  let eqφ : Formula S Var := Formula.eqTerm (.var y) t
  let s0 : Sequent S Var := ⟨insert eqφ e₁.ant, e₁.suc⟩
  refine
    { nodes := {[], [0], [0, 0]}
      root_mem := by simp
      parent_mem := fun p i hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with h | h | h
        · cases p <;> simp at h
        · have : p = [] := by
            cases p with
            | nil => rfl
            | cons _ p' =>
              simp only [List.cons_append, List.cons.injEq] at h
              cases p' <;> simp at h
          simp [this]
        · have : p = [0] := by
            cases p with
            | nil => simp at h
            | cons a p' =>
              cases p' with
              | nil => simp at h; simp [h.1]
              | cons _ p'' =>
                simp only [List.cons_append, List.cons.injEq] at h
                cases p'' <;> simp at h
          simp [this]
      seq := fun p =>
        match p with
        | [] => e₁
        | [0] => s0
        | _ => e₀
      rule := fun p =>
        match p with
        | [] => .freshL e₁.ant e₁.suc y t
        | _ => .base (.eqL e₀.ant e₀.suc z y (.var y) t)
      arity := fun p =>
        match p with
        | [] => 1
        | [0] => 1
        | _ => 0
      exit := [0, 0]
      exit_mem := by simp
      exit_ne_nil := by decide
      child_mem := fun p hp hne i => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · simp
        · simp [List.cons_append]
        · exact absurd rfl hne
      exit_no_child := fun i h => by simp at h
      rule_valid := fun p hp hne => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨rfl, rfl, hy_e1, hy_t, rfl⟩
        · refine ⟨rfl, hzy, ?_, ?_⟩
          · have h1ant : e₀.ant.image (·.subst (swapSubst z y (.var y) t)) = e₁.ant := by
              rw [← Sequent.subst_ant, hswap1]
            have h1suc : e₀.suc.image (·.subst (swapSubst z y (.var y) t)) = e₁.suc := by
              rw [← Sequent.subst_suc, hswap1]
            change s0 = _
            dsimp only [s0, eqφ]
            rw [h1ant, h1suc]
          · have h0ant : e₀.ant.image (·.subst (swapSubst z y t (.var y))) = e₀.ant := by
              rw [← Sequent.subst_ant, hswap0]
            have h0suc : e₀.suc.image (·.subst (swapSubst z y t (.var y))) = e₀.suc := by
              rw [← Sequent.subst_suc, hswap0]
            change e₀ = _
            rw [h0ant, h0suc]
        · exact absurd rfl hne
      root_seq := rfl
      exit_seq := rfl
      all_atomic := fun p hp hne σ hσ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · have h : none = some σ := hσ; cases h
        · have h : none = some σ := hσ; cases h
        · exact absurd rfl hne
      spine_trace := fun a ha => by
        dsimp only [clkidFreshSystem] at a ha
        let a₁ : IndAtom S Var := a.subst (swapSubst z y (.var y) t)
        have ha₁_e1 : a₁ ∈ e₁.antIndAtoms := by
          rw [← hswap1]
          exact Sequent.subst_antIndAtoms_mem ha _
        have ha₁_s0 : a₁ ∈ s0.antIndAtoms := by
          rw [Sequent.mem_antIndAtoms_iff] at ha₁_e1 ⊢
          exact Finset.mem_insert_of_mem ha₁_e1
        have ha0_eq : a.subst (swapSubst z y t (.var y)) = a := by
          rw [IndAtom.subst_congr a (θ₂ := Subst.id), IndAtom.subst_id]
          intro v hv
          have hv_e0 : v ∈ e₀.fv := (Sequent.mem_fv_iff e₀ v).mpr
            (Or.inl ⟨Formula.ofIndAtom a, (Sequent.mem_antIndAtoms_iff _ _).mp ha,
              by rwa [BoundedFormula.ofIndAtom_fv]⟩)
          rw [hswap0_id v hv_e0, Subst.id_apply]
        refine ⟨fun k => if k.val < 2 then a₁ else a, rfl, rfl, ?_⟩
        intro k
        match k with
        | ⟨0, _⟩ =>
          refine ⟨by simp, ?_⟩
          exact ⟨rfl, rfl, ha₁_e1, ha₁_s0⟩
        | ⟨1, _⟩ =>
          refine ⟨by simp, ?_⟩
          exact ⟨rfl, a, (Sequent.mem_antIndAtoms_iff _ _).mp ha, rfl, ha0_eq.symm, ha₁_s0, ha⟩
        | ⟨_ + 2, hk⟩ => exfalso; simp only [List.length_cons, List.length_nil] at hk; omega }

private theorem congr_rule_mem {L : Language.{u, v}} {V : Type w} [DecidableEq V]
    {Sys : CyclicSystem L V} {e₁ e₂ e₁' e₂' : Sys.Seq} {f f' : Sys.IndAtom → Sys.IndAtom}
    (G : BridgeGadget Sys e₁ e₂ f) (h1 : e₁ = e₁') (h2 : e₂ = e₂')
    (hf : ∀ a ∈ Sys.antAtoms e₂', f a = f' a) (K : Set Sys.RuleKind)
    (hG : ∀ g ∈ G.nodes, g ≠ G.exit → Sys.ruleKind (G.rule g) ∈ K) :
    ∀ g ∈ (G.congr h1 h2 hf).nodes, g ≠ (G.congr h1 h2 hf).exit →
      Sys.ruleKind ((G.congr h1 h2 hf).rule g) ∈ K := by
  intro g hg hne
  rw [BridgeGadget.congr_nodes] at hg
  rw [BridgeGadget.congr_exit] at hne
  rw [BridgeGadget.congr_rule]
  exact hG g hg hne

private theorem exists_clkidFresh_composite_gadget [Infinite Var] (Φ : IndDefSet S)
    (e : Sequent S Var) (θ : Subst S.funcLang Var) :
    ∃ G : BridgeGadget (clkidFreshSystem Φ) (e.subst θ) e (fun a => a.subst θ),
      ∀ g ∈ G.nodes, g ≠ G.exit →
        (clkidFreshSystem Φ).ruleKind (G.rule g) ∈
          ({CLKIDFreshRuleKind.freshL, .base .eqL, .base .subst} : Set CLKIDFreshRuleKind) := by
  classical
  let K : Set (clkidFreshSystem (Var := Var) Φ).RuleKind :=
    ({CLKIDFreshRuleKind.freshL, .base .eqL, .base .subst} : Set CLKIDFreshRuleKind)
  let xs : List Var := e.fv.toList
  have hnodup : xs.Nodup := Finset.nodup_toList e.fv
  have hxs : ∀ v, v ∈ xs ↔ v ∈ e.fv := fun v => Finset.mem_toList
  let avoid : Finset Var := e.fv ∪ e.fv.biUnion fun w => (θ w).varFinset
  obtain ⟨fresh, hfresh_inj, hfresh_avoid⟩ := exists_fresh_fin avoid (xs.length + xs.length)
  let ys : Fin xs.length → Var := fun i => fresh ⟨i.val, by omega⟩
  let zs : Fin xs.length → Var := fun i => fresh ⟨xs.length + i.val, by omega⟩
  have hy_inj : Function.Injective ys := fun i j h => by
    have := congrArg Fin.val (hfresh_inj h)
    exact Fin.ext this
  have hy_avoid : ∀ i : Fin xs.length, ∀ w ∈ xs, ys i ∉ (θ w).varFinset := by
    intro i w hw hmem
    exact hfresh_avoid ⟨i.val, by omega⟩
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, (hxs w).mp hw, hmem⟩))
  have hz_avoid : ∀ i : Fin xs.length, ∀ w ∈ xs, zs i ∉ (θ w).varFinset := by
    intro i w hw hmem
    exact hfresh_avoid ⟨xs.length + i.val, by omega⟩
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, (hxs w).mp hw, hmem⟩))
  have hyz_disj : ∀ i k : Fin xs.length, ys i ≠ zs k := by
    intro i k h
    have hval : i.val = xs.length + k.val := congrArg Fin.val (hfresh_inj h)
    have := i.isLt
    omega
  have hz_not_fv : ∀ (j : Fin xs.length) (k : ℕ),
      zs j ∉ (e.subst (teleSubst xs ys θ k)).fv := by
    intro j k
    rw [Sequent.mem_fv_subst_iff]
    rintro ⟨v, hv, hzv⟩
    rcases List.mem_iff_getElem.mp ((hxs v).mpr hv) with ⟨m, hm, rfl⟩
    rw [teleSubst_apply_getElem hnodup ys θ k ⟨m, hm⟩] at hzv
    by_cases hlt : m < k
    · simp only [hlt, ↓reduceIte] at hzv
      exact hz_avoid j xs[m] ((hxs _).mpr hv) hzv
    · simp only [hlt, ↓reduceIte] at hzv
      have hEq : zs j = ys ⟨m, hm⟩ := by simpa [Term.varFinset] using hzv
      exact hyz_disj ⟨m, hm⟩ j hEq.symm
  have hbuild : ∀ k ≤ xs.length,
      ∃ G : BridgeGadget (clkidFreshSystem Φ)
          (e.subst (teleSubst xs ys θ k)) e (fun a => a.subst (teleSubst xs ys θ k)),
        ∀ g ∈ G.nodes, g ≠ G.exit → (clkidFreshSystem Φ).ruleKind (G.rule g) ∈ K := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨BridgeGadget.ofAtomic (S := clkidFreshSystem Φ) e (teleSubst xs ys θ 0)
        (teleSubst_zero_isAtomic xs ys θ), ?_⟩
      intro g _ _
      have hrule := BridgeGadget.ofAtomic_rule (S := clkidFreshSystem Φ) e
        (teleSubst xs ys θ 0) (teleSubst_zero_isAtomic xs ys θ) g
      rw [hrule]
      exact Or.inr (Or.inr rfl)
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨G_k, hGk_K⟩
      let j : Fin xs.length := ⟨k, by omega⟩
      let yj := ys j
      let zj := zs j
      let tj := θ xs[j.val]
      have hstep_v : ∀ v ∈ e.fv,
          (teleSubst xs ys θ k v).subst (swapSubst zj yj (.var yj) tj) =
            teleSubst xs ys θ (k + 1) v := fun v hv =>
        (teleSubst_step_swap_rev hnodup ys zs hy_inj θ hy_avoid hz_avoid hyz_disj j
          ((hxs v).mpr hv)).1
      have hswap1 : (e.subst (teleSubst xs ys θ k)).subst (swapSubst zj yj (.var yj) tj) =
          e.subst (teleSubst xs ys θ (k + 1)) := by
        rw [Sequent.subst_comp]
        exact Sequent.subst_congr e fun v hv => by rw [Subst.comp_apply]; exact hstep_v v hv
      let G_step := freshLSingleVarGadget Φ (e.subst (teleSubst xs ys θ k))
        (e.subst (teleSubst xs ys θ (k + 1))) yj zj tj
        (hyz_disj j j).symm (hy_avoid j xs[j.val] (List.getElem_mem j.isLt))
        (teleSubst_yj_not_mem_fv hnodup hxs ys hy_inj θ hy_avoid j)
        (hz_not_fv j k) hswap1
      have hGstep_K : ∀ g ∈ G_step.nodes, g ≠ G_step.exit →
          (clkidFreshSystem Φ).ruleKind (G_step.rule g) ∈ K := by
        intro g hg hne
        simp only [G_step, freshLSingleVarGadget, Finset.mem_insert, Finset.mem_singleton] at hg hne
        rcases hg with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl hne
      let G_raw := G_step.trans G_k (fun a ha => Sequent.subst_antIndAtoms_mem ha _)
      refine ⟨G_raw.congr rfl rfl ?_, ?_⟩
      · intro a ha
        dsimp only [clkidFreshSystem] at a ha ⊢
        change (a.subst (teleSubst xs ys θ k)).subst (swapSubst zj yj (.var yj) tj) =
          a.subst (teleSubst xs ys θ (k + 1))
        rw [IndAtom.subst_comp]
        apply IndAtom.subst_congr
        intro v hv
        have hv_e : v ∈ e.fv := (Sequent.mem_fv_iff e v).mpr
          (Or.inl ⟨Formula.ofIndAtom a, (Sequent.mem_antIndAtoms_iff _ _).mp ha,
            by rwa [BoundedFormula.ofIndAtom_fv]⟩)
        rw [Subst.comp_apply]
        exact hstep_v v hv_e
      · exact congr_rule_mem G_raw rfl rfl _ K fun g hg hne => by
          rcases BridgeGadget.trans_rule_mem G_step G_k _ hg hne with
            ⟨g₁, hg₁, hne₁, hEq⟩ | ⟨g₂, hg₂, hne₂, hEq⟩
          · rw [hEq]; exact hGstep_K g₁ hg₁ hne₁
          · rw [hEq]; exact hGk_K g₂ hg₂ hne₂
  rcases hbuild xs.length (le_refl _) with ⟨G_full, hGfull_K⟩
  have hconcl_eq : e.subst (teleSubst xs ys θ xs.length) = e.subst θ :=
    Sequent.subst_congr e fun v hv => teleSubst_length_eq hnodup ys θ ((hxs v).mpr hv)
  refine ⟨G_full.congr hconcl_eq rfl ?_, ?_⟩
  · intro a ha
    dsimp only [clkidFreshSystem] at a ha ⊢
    apply IndAtom.subst_congr
    intro v hv
    have hv_e : v ∈ e.fv := (Sequent.mem_fv_iff e v).mpr
      (Or.inl ⟨Formula.ofIndAtom a, (Sequent.mem_antIndAtoms_iff _ _).mp ha,
        by rwa [BoundedFormula.ofIndAtom_fv]⟩)
    exact teleSubst_length_eq hnodup ys θ ((hxs v).mpr hv_e)
  · exact congr_rule_mem G_full hconcl_eq rfl _ K hGfull_K

/-- **Section 4 (`main.tex:944-949`): Admissibility of `(Subst)` in cut-free
`CLKID_- + (fresh L)`**: Every cut-free `CLKID^ω + (fresh L)` proof (possibly with composite
substitutions) yields a `(Subst)`-free, cut-free `CLKID^ω + (fresh L)` proof of the same sequent. -/
theorem subst_admissible_clkid_freshL [Infinite Var] (Φ : IndDefSet S)
    (P : CyclicProof (clkidFreshSystem (Var := Var) Φ))
    (hCutFree : CLKIDFreshRuleKind.base .cut ∉ P.pre.usedRules) :
    ∃ Q : CyclicProof (clkidFreshSystem (Var := Var) Φ),
      Q.pre.conclusion = P.pre.conclusion ∧
      Q.pre.IsSubstFree ∧
      CLKIDFreshRuleKind.base .cut ∉ Q.pre.usedRules := by
  let K : Set CLKIDFreshRuleKind := {.freshL, .base .eqL, .base .subst}
  rcases elim_composite_subst_of_gadgets (clkidFreshSystem Φ) K
      (fun e θ _ => exists_clkidFresh_composite_gadget Φ e θ) P with
    ⟨P_var, hconcl1, hAt, hrules1⟩
  rcases atomic_subst_admissible_rules (clkidFresh_satisfiesSubstApp Φ) P_var hAt with
    ⟨Q, hconcl2, hfree, hrules2⟩
  refine ⟨Q, hconcl2.trans hconcl1, hfree, ?_⟩
  intro hcut
  rcases hrules1 (hrules2 hcut) with hP | hK
  · exact hCutFree hP
  · rcases hK with h | h | h <;> cases h

end CLKIDFreshL

/-! ### Section 4: Non-Admissibility of `(Subst)` in the `(UL')` System (`main.tex:926-942`) -/

section ULPrimeCounterexample

/-- Signature for the `(UL')` counterexample (`main.tex:927-942`): a single unary function `s`
and a single unary inductive predicate `P`. -/
@[expose]
def ulPrimeSig : FOLIDSignature.{0, 0, 0} where
  Func
    | 1 => Unit
    | _ => PEmpty
  OrdPred := PEmpty
  ordArity := PEmpty.elim
  IndPred := Unit
  indArity _ := 1

/-- Unary successor term `s(t)` in `ulPrimeSig`. -/
@[expose]
def ulSucc (t : ulPrimeSig.funcLang.Term ℕ) : ulPrimeSig.funcLang.Term ℕ :=
  .func (l := 1) () ![t]

/-- Inductive atom `P(t)` in `ulPrimeSig`. -/
@[expose]
def ulPAtom (t : ulPrimeSig.funcLang.Term ℕ) : IndAtom ulPrimeSig ℕ :=
  ⟨(), ![t]⟩

/-- Formula `P(t)` in `ulPrimeSig`. -/
@[expose]
def ulPForm (t : ulPrimeSig.funcLang.Term ℕ) : Formula ulPrimeSig ℕ :=
  Formula.ofIndAtom (ulPAtom t)

/-- Production `P(x) ← P(s(x))` (`main.tex:927`). -/
@[expose]
def ulPrimeProd : Production ulPrimeSig where
  numVars := 1
  headPred := ()
  headArgs := ![.var 0]
  ordPrems := []
  indPrems := [⟨(), ![.func (l := 1) () ![.var 0]]⟩]

/-- Inductive definition set `{P(x) ← P(s(x))}`. -/
@[expose]
def ulPrimePhi : IndDefSet ulPrimeSig := {ulPrimeProd}

/-- Rule kinds for the restricted `(UL')` system (`main.tex:936`): `(UL')`, `(UR)`, `(Axiom)`,
`(Wk)`, and `(Subst)`. -/
inductive ULPrimeRuleKind where
  | ulPrime
  | ur
  | ax
  | wk
  | subst
  deriving DecidableEq

/-- Concrete inference rules of the restricted `(UL')` system (`main.tex:933-936`). -/
inductive ULPrimeRule where
  | ulPrime (Γ Δ : Finset (Formula ulPrimeSig ℕ)) (t : ulPrimeSig.funcLang.Term ℕ)
  | ur (Γ Δ : Finset (Formula ulPrimeSig ℕ)) (t : ulPrimeSig.funcLang.Term ℕ)
  | ax
  | wk
  | subst (θ : Subst ulPrimeSig.funcLang ℕ)

namespace ULPrimeRule

/-- Rule-name tag of a `ULPrimeRule`. -/
@[expose]
def kind : ULPrimeRule → ULPrimeRuleKind
  | .ulPrime .. => .ulPrime
  | .ur .. => .ur
  | .ax => .ax
  | .wk => .wk
  | .subst _ => .subst

/-- Substitution extractor: `some θ` iff the rule is `(Subst)` with `θ`. -/
@[expose]
def asSubst : ULPrimeRule → Option (Subst ulPrimeSig.funcLang ℕ)
  | .subst θ => some θ
  | _ => none

end ULPrimeRule

/-- Rule validity for the restricted `(UL')` system (`main.tex:933-936`). -/
@[expose]
def ValidULPrimeRule (r : ULPrimeRule) (concl : Sequent ulPrimeSig ℕ) {n : ℕ}
    (prems : Fin n → Sequent ulPrimeSig ℕ) : Prop := by
  classical
  exact match r with
  | .ulPrime Γ Δ t =>
      ∃ h : n = 1,
        concl = ⟨insert (ulPForm t) Γ, Δ⟩ ∧
        prems ⟨0, by omega⟩ = ⟨insert (ulPForm (ulSucc t)) Γ, Δ⟩
  | .ur Γ Δ t =>
      ∃ h : n = 1,
        concl = ⟨Γ, insert (ulPForm t) Δ⟩ ∧
        prems ⟨0, by omega⟩ = ⟨Γ, insert (ulPForm (ulSucc t)) Δ⟩
  | .ax =>
      n = 0 ∧ ∃ φ, φ ∈ concl.ant ∧ φ ∈ concl.suc
  | .wk =>
      ∃ h : n = 1,
        (prems ⟨0, by omega⟩).ant ⊆ concl.ant ∧ (prems ⟨0, by omega⟩).suc ⊆ concl.suc
  | .subst θ =>
      ∃ h : n = 1, concl = (prems ⟨0, by omega⟩).subst θ

/-- Trace steps for the restricted `(UL')` system: `(UL')` progresses from `P(t)` to `P(s(t))`. -/
@[expose]
def ULPrimeTraceStep (r : ULPrimeRule) (concl : Sequent ulPrimeSig ℕ) {n : ℕ}
    (prems : Fin n → Sequent ulPrimeSig ℕ) (i : Fin n)
    (a b : IndAtom ulPrimeSig ℕ) (prog : Bool) : Prop :=
  match r with
  | .subst θ =>
      prog = false ∧ b ∈ (prems i).antIndAtoms ∧ a = b.subst θ ∧ a ∈ concl.antIndAtoms
  | .ulPrime Γ _ t =>
      (prog = false ∧ a = b ∧ Formula.ofIndAtom a ∈ Γ ∧
        a ∈ concl.antIndAtoms ∧ b ∈ (prems i).antIndAtoms) ∨
      (prog = true ∧ a = ulPAtom t ∧ b = ulPAtom (ulSucc t) ∧
        a ∈ concl.antIndAtoms ∧ b ∈ (prems i).antIndAtoms)
  | _ =>
      prog = false ∧ a = b ∧ a ∈ concl.antIndAtoms ∧ b ∈ (prems i).antIndAtoms

/-- The restricted `(UL')` cyclic-proof system (`main.tex:933-936`). -/
@[expose]
noncomputable def ulPrimeSystem : CyclicSystem ulPrimeSig.funcLang ℕ where
  Seq := Sequent ulPrimeSig ℕ
  Rule := ULPrimeRule
  RuleKind := ULPrimeRuleKind
  IndAtom := IndAtom ulPrimeSig ℕ
  ruleKind := ULPrimeRule.kind
  asSubst := ULPrimeRule.asSubst
  mkSubst := ULPrimeRule.subst
  asSubst_mkSubst _ := rfl
  fv := Sequent.fv
  substSeq := Sequent.subst
  substSeq_id := Sequent.subst_id
  substSeq_comp := Sequent.subst_comp
  substSeq_congr e _ _ h := Sequent.subst_congr e h
  antAtoms := Sequent.antIndAtoms
  substAtom := IndAtom.subst
  substAtom_id := IndAtom.subst_id
  substAtom_comp := IndAtom.subst_comp
  substAtom_congr {e a} _ _ ha h := by
    apply IndAtom.subst_congr
    intro x hx
    apply h
    rw [Sequent.mem_fv_iff]
    exact Or.inl ⟨Formula.ofIndAtom a, (Sequent.mem_antIndAtoms_iff _ _).mp ha,
      by rwa [BoundedFormula.ofIndAtom_fv]⟩
  substAtom_mem {e a} θ ha := Sequent.subst_antIndAtoms_mem ha θ
  ValidRule := ValidULPrimeRule
  validRule_subst_iff {r θ} hr {e n prems} := by
    cases r with
    | subst θ' =>
      simp only [ULPrimeRule.asSubst, Option.some.injEq] at hr
      subst hr; rfl
    | _ => simp [ULPrimeRule.asSubst] at hr
  TraceStep := ULPrimeTraceStep
  traceStep_mem {r concl n prems i a b prog} h := by
    cases r with
    | subst θ => exact ⟨h.2.2.2, h.2.1⟩
    | ulPrime Γ Δ t =>
      rcases h with ⟨_, _, _, ha, hb⟩ | ⟨_, _, _, ha, hb⟩ <;> exact ⟨ha, hb⟩
    | _ => exact ⟨h.2.2.1, h.2.2.2⟩
  traceStep_subst_iff {r θ} hr {e n prems i a b prog} hval := by
    cases r with
    | subst θ' =>
      simp only [ULPrimeRule.asSubst, Option.some.injEq] at hr
      subst hr
      rcases hval with ⟨rfl, rfl⟩
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi
      simp only [ULPrimeTraceStep]
      exact ⟨fun ⟨hp, hb, ha, _⟩ => ⟨hp, hb, ha⟩,
        fun ⟨hp, hb, ha⟩ => ⟨hp, hb, ha, ha ▸ Sequent.subst_antIndAtoms_mem hb θ'⟩⟩
    | _ => simp [ULPrimeRule.asSubst] at hr

/-- The target sequent `P(x) ⊢ ∅` (written `P(x) ⊢ ⊥` in `main.tex:941`). -/
@[expose]
def ulPrimeTarget : Sequent ulPrimeSig ℕ :=
  ⟨{ulPForm (.var 0)}, ∅⟩

/-- **Section 4 (`main.tex:937-941`)**: With `(Subst)`, `P(x) ⊢ ∅` is provable in `ulPrimeSystem`
via `[] : P(x) ⊢ ∅` --(`(UL')`)--> `[0] : P(s(x)) ⊢ ∅` --(`(Subst [s(x)/x])`)--> `[0, 0] : P(x) ⊢ ∅`
(bud with companion `[]`). -/
theorem ulPrime_provable_with_subst :
    ∃ P : CyclicProof ulPrimeSystem, P.pre.conclusion = ulPrimeTarget := by
  let θ : Subst ulPrimeSig.funcLang ℕ := Subst.single 0 (ulSucc (.var 0))
  let s1 : Sequent ulPrimeSig ℕ := ⟨{ulPForm (ulSucc (.var 0))}, ∅⟩
  let pre : CyclicPreProof ulPrimeSystem :=
    { nodes := {[], [0], [0, 0]}
      root_mem := by simp
      parent_mem := fun p i hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with h | h | h
        · cases p <;> simp at h
        · have : p = [] := by
            cases p with
            | nil => rfl
            | cons _ p' =>
              simp only [List.cons_append, List.cons.injEq] at h
              cases p' <;> simp at h
          simp [this]
        · have : p = [0] := by
            cases p with
            | nil => simp at h
            | cons a p' =>
              cases p' with
              | nil => simp at h; simp [h.1]
              | cons _ p'' =>
                simp only [List.cons_append, List.cons.injEq] at h
                cases p'' <;> simp at h
          simp [this]
      seq := fun p => if p = [0] then s1 else ulPrimeTarget
      companion := fun p => if p = [0, 0] then some [] else none
      rule := fun p =>
        if p = [] then .ulPrime ∅ ∅ (.var 0) else .subst θ
      arity := fun p => if p = [0, 0] then 0 else 1
      child_mem := fun p hp i => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · simp
        · simp [List.cons_append]
        · simp
      companion_spec := fun p hp c hc => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · simp at hc
        · simp at hc
        · simp only [↓reduceIte, Option.some.injEq] at hc
          subst hc
          exact ⟨by simp, by simp, by simp, rfl⟩
      rule_valid := fun p hp hcomp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨rfl, rfl, rfl⟩
        · refine ⟨rfl, ?_⟩
          change s1 = ulPrimeTarget.subst θ
          have hatom : (ulPAtom (.var 0)).subst θ = ulPAtom (ulSucc (.var 0)) := by
            refine (IndAtom.subst_mk (S := ulPrimeSig) (P := ()) ![.var 0] θ).trans ?_
            congr 1; funext j
            have hj : j = ⟨0, by decide⟩ :=
              Fin.ext (by change j.val = 0; have hlt : j.val < 1 := j.isLt; omega)
            rw [hj]; exact Subst.update_self _ _ _
          ext φ
          · simp only [s1, ulPrimeTarget, Sequent.subst_ant, Finset.image_singleton,
              Finset.mem_singleton, ulPForm, BoundedFormula.ofIndAtom_subst, hatom]
          · simp [s1, ulPrimeTarget, Sequent.subst_suc]
        · simp at hcomp }
  refine ⟨⟨pre, ?_⟩, by rw [CyclicPreProof.conclusion_eq]; rfl⟩
  rw [CyclicPreProof.globalTraceCondition_iff]
  intro π
  -- Every step in `pre` deterministically cycles `[] → [0] → [0, 0] → []`.
  have hnext : ∀ k,
      (π.node k = [] → π.node (k + 1) = [0]) ∧
      (π.node k = [0] → π.node (k + 1) = [0, 0]) ∧
      (π.node k = [0, 0] → π.node (k + 1) = []) := by
    intro k
    have hstep := (CyclicPreProof.cyclicStep_iff pre _ _).mp (π.step k)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [h] at hstep
      rcases hstep with hbad | ⟨_, ⟨i, hi⟩⟩
      · simp [pre] at hbad
      · have hi0 : i.val = 0 := by have hlt : i.val < 1 := i.isLt; omega
        simpa [hi0] using hi
    · rw [h] at hstep
      rcases hstep with hbad | ⟨_, ⟨i, hi⟩⟩
      · simp [pre] at hbad
      · have hi0 : i.val = 0 := by have hlt : i.val < 1 := i.isLt; omega
        simpa [hi0] using hi
    · rw [h] at hstep
      rcases hstep with hbud | ⟨hbad, _⟩
      · simpa [pre] using hbud.symm
      · simp [pre] at hbad
  have ha0 : ulPAtom (.var 0) ∈ ulPrimeTarget.antIndAtoms :=
    (Sequent.mem_antIndAtoms_iff _ _).mpr (Finset.mem_singleton_self _)
  have ha1 : ulPAtom (ulSucc (.var 0)) ∈ s1.antIndAtoms :=
    (Sequent.mem_antIndAtoms_iff _ _).mpr (Finset.mem_singleton_self _)
  let C : ℕ → ulPrimeSystem.IndAtom := fun k =>
    if π.node k = [0] then ulPAtom (ulSucc (.var 0)) else ulPAtom (.var 0)
  let prog : ℕ → Bool := fun k => decide (π.node k = [])
  rw [CyclicPreProof.hasInfProgressingTrace_iff]
  refine ⟨0, C, prog, ?_, ?_⟩
  · intro k
    simp only [Nat.zero_add]
    have hmem := π.mem k
    simp only [pre, Finset.mem_insert, Finset.mem_singleton] at hmem
    rw [CyclicPreProof.cyclicStepTrace_iff]
    rcases hmem with hk | hk | hk
    · have hk1 := (hnext k).1 hk
      right
      refine ⟨by simp [pre, hk], ⟨0, by simp [pre, hk]⟩, by simp [hk, hk1], ?_⟩
      rw [funext (CyclicPreProof.prems_apply pre (π.node k))]
      simp only [C, prog, hk, hk1, pre, ↓reduceIte, decide_true]
      exact Or.inr ⟨rfl, rfl, rfl, ha0, ha1⟩
    · have hk1 := (hnext k).2.1 hk
      right
      refine ⟨by simp [pre, hk], ⟨0, by simp [pre, hk]⟩, by simp [hk, hk1], ?_⟩
      have hne01 : ([0] : List ℕ) ≠ [] := by decide
      have hne02 : ([0, 0] : List ℕ) ≠ [0] := by decide
      rw [funext (CyclicPreProof.prems_apply pre (π.node k))]
      simp only [C, prog, hk, hk1, pre, hne01, hne02, ↓reduceIte, decide_false]
      refine ⟨rfl, ha0, ?_, ha1⟩
      symm
      refine (IndAtom.subst_mk (S := ulPrimeSig) (P := ()) ![.var 0] θ).trans ?_
      congr 1; funext j
      have hj : j = (0 : Fin 1) :=
        Fin.ext (show j.val = 0 by have hlt : j.val < 1 := j.isLt; omega)
      rw [hj]
      exact Subst.update_self Subst.id 0 (ulSucc (.var 0))
    · have hk1 := (hnext k).2.2 hk
      left
      have hne20 : ([0, 0] : List ℕ) ≠ [] := by decide
      have hne21 : ([0, 0] : List ℕ) ≠ [0] := by decide
      have hne01 : ([] : List ℕ) ≠ [0] := by decide
      simp only [C, prog, hk, hk1, pre, hne20, hne21, hne01, ↓reduceIte, decide_false]
      exact ⟨trivial, trivial, ha0, rfl⟩
  · intro N
    have hmem := π.mem N
    simp only [pre, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact ⟨N, le_refl _, by simp [prog, h]⟩
    · have h1 := (hnext N).2.1 h
      have h2 := (hnext (N + 1)).2.2 h1
      exact ⟨N + 2, by omega, by simp [prog, h2]⟩
    · have h1 := (hnext N).2.2 h
      exact ⟨N + 1, by omega, by simp [prog, h1]⟩

/-- Syntactic `s`-nesting depth of a term in `ulPrimeSig`. -/
private def ulTermDepth : ulPrimeSig.funcLang.Term ℕ → ℕ
  | .var _ => 0
  | .func (l := 1) _ ts => ulTermDepth (ts 0) + 1
  | .func (l := 0) c _ => PEmpty.elim c
  | .func (l := _ + 2) c _ => PEmpty.elim c

private theorem ulTermDepth_ulSucc (t : ulPrimeSig.funcLang.Term ℕ) :
    ulTermDepth (ulSucc t) = ulTermDepth t + 1 := rfl

private def ulAtomDepth (a : IndAtom ulPrimeSig ℕ) : ℕ :=
  ulTermDepth (a.args (0 : Fin 1))

private theorem ulAtomDepth_ulSucc (t : ulPrimeSig.funcLang.Term ℕ) :
    ulAtomDepth (ulPAtom (ulSucc t)) = ulAtomDepth (ulPAtom t) + 1 := rfl

/-- **Section 4 (`main.tex:941-942`)**: Without `(Subst)`, the sequent `P(x) ⊢ ∅` is NOT provable
in `ulPrimeSystem`. Every reachable node in a `(Subst)`-free cyclic pre-proof of `P(x) ⊢ ∅` has
empty succedent, forcing every non-bud node to be `(UL')` or `(Wk)` (arity 1); along the resulting
infinite path, any infinitely progressing trace increases `ulAtomDepth` unboundedly, contradicting
finiteness of `Q.pre.nodes`. -/
private def ulFormDepth : Formula ulPrimeSig ℕ → ℕ
  | .indAtom () ts => ulTermDepth ((ts ⟨0, by decide⟩).relabel (Sum.elim id Fin.elim0))
  | _ => 0

private theorem ulFormDepth_ofIndAtom (a : IndAtom ulPrimeSig ℕ) :
    ulFormDepth (Formula.ofIndAtom a) = ulAtomDepth a := by
  rcases a with ⟨⟨⟩, args⟩
  change ulTermDepth ((args ⟨0, by decide⟩).relabel Sum.inl |>.relabel (Sum.elim id Fin.elim0)) =
    ulTermDepth (args ⟨0, by decide⟩)
  congr 1
  generalize args ⟨0, by decide⟩ = t
  induction t with
  | var x => rfl
  | func f ts ih =>
    simp only [Term.relabel]
    congr 1; funext i; exact ih i

theorem ulPrime_not_provable_without_subst :
    ¬ ∃ Q : CyclicProof ulPrimeSystem,
        Q.pre.conclusion = ulPrimeTarget ∧ Q.pre.IsSubstFree := by
  classical
  rintro ⟨Q, hconcl, hfree⟩
  -- For any node `p ∈ Q.pre.nodes` with `(Q.pre.seq p).suc = ∅`, stepping forward preserves
  -- `p ∈ Q.pre.nodes` and `suc = ∅`.
  have hstep_empty : ∀ p ∈ Q.pre.nodes, (Q.pre.seq p).suc = ∅ →
      ∃ q ∈ Q.pre.nodes, Q.pre.CyclicStep p q ∧ (Q.pre.seq q).suc = ∅ := by
    intro p hp hsuc
    cases hc : Q.pre.companion p with
    | some c =>
      rcases Q.pre.companion_spec p hp c hc with ⟨hc_mem, _, _, hseq⟩
      exact ⟨c, hc_mem, (CyclicPreProof.cyclicStep_iff ..).mpr (Or.inl hc), by rwa [← hseq]⟩
    | none =>
      have hval := Q.pre.rule_valid p hp hc
      have hns := (CyclicPreProof.isSubstFree_iff _).mp hfree p hp hc
      cases hr : Q.pre.rule p with
      | subst θ => simp [ulPrimeSystem, ULPrimeRule.asSubst, hr] at hns
      | ax =>
        rw [hr] at hval
        rcases hval with ⟨_, φ, _, hφ⟩
        rw [hsuc] at hφ; exact absurd hφ (Finset.notMem_empty φ)
      | ur Γ Δ t =>
        rw [hr] at hval
        rcases hval with ⟨_, heq, _⟩
        have hmem : ulPForm t ∈ (Q.pre.seq p).suc := by
          rw [heq]; exact Finset.mem_insert_self (ulPForm t) Δ
        rw [hsuc] at hmem; exact absurd hmem (Finset.notMem_empty _)
      | ulPrime Γ Δ t =>
        rw [hr] at hval
        rcases hval with ⟨har, heq, hprem⟩
        have hΔ : Δ = ∅ := by rw [heq] at hsuc; exact hsuc
        have hch : p ++ [0] ∈ Q.pre.nodes := (Q.pre.child_mem p hp 0).mpr ⟨hc, by omega⟩
        refine ⟨p ++ [0], hch, (CyclicPreProof.cyclicStep_iff ..).mpr
          (Or.inr ⟨hc, ⟨0, by omega⟩, rfl⟩), ?_⟩
        have h0 : (Q.pre.seq (p ++ [0]) : Sequent ulPrimeSig ℕ) =
            ⟨insert (ulPForm (ulSucc t)) Γ, Δ⟩ := hprem
        change (Q.pre.seq (p ++ [0]) : Sequent ulPrimeSig ℕ).suc = ∅
        rw [h0, hΔ]
      | wk =>
        rw [hr] at hval
        rcases hval with ⟨har, _, hsub⟩
        have hch : p ++ [0] ∈ Q.pre.nodes := (Q.pre.child_mem p hp 0).mpr ⟨hc, by omega⟩
        refine ⟨p ++ [0], hch, (CyclicPreProof.cyclicStep_iff ..).mpr
          (Or.inr ⟨hc, ⟨0, by omega⟩, rfl⟩), ?_⟩
        rw [hsuc] at hsub
        exact Finset.subset_empty.mp hsub
  -- Build an infinite path starting from `[]` staying in nodes with `suc = ∅`.
  let recPair : ℕ → { p : List ℕ // p ∈ Q.pre.nodes ∧ (Q.pre.seq p).suc = ∅ } :=
    Nat.rec ⟨[], Q.pre.root_mem, by rw [← CyclicPreProof.conclusion_eq, hconcl]; rfl⟩
      fun _ cur =>
        let hex := hstep_empty cur.val cur.property.1 cur.property.2
        ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.2⟩
  let π : CyclicPreProof.CyclicPath Q.pre :=
    { node := fun k => (recPair k).val
      mem := fun k => (recPair k).property.1
      step := fun k => (Classical.choose_spec
        (hstep_empty (recPair k).val (recPair k).property.1 (recPair k).property.2)).2.1 }
  rcases (CyclicPreProof.hasInfProgressingTrace_iff _ _).mp
      ((CyclicPreProof.globalTraceCondition_iff _).mp Q.gtc π) with
    ⟨j, C, prog, htrace, hinf⟩
  -- Along every step of `C`, `ulAtomDepth` is non-decreasing, and increases by 1 when `prog k`.
  have hdepth_step : ∀ k,
      ulAtomDepth (C k) ≤ ulAtomDepth (C (k + 1)) ∧
      (prog k = true → ulAtomDepth (C k) + 1 ≤ ulAtomDepth (C (k + 1))) := by
    intro k
    have hts := (CyclicPreProof.cyclicStepTrace_iff ..).mp (htrace k)
    rcases hts with ⟨_, hpf, _, heq⟩ | ⟨hcomp, ⟨i, _, hts'⟩⟩
    · rw [heq]; exact ⟨le_refl _, fun ht => by rw [ht] at hpf; cases hpf⟩
    · have hns := (CyclicPreProof.isSubstFree_iff _).mp hfree _ (π.mem (j + k)) hcomp
      cases hr : Q.pre.rule (π.node (j + k)) with
      | subst θ => simp [ulPrimeSystem, ULPrimeRule.asSubst, hr] at hns
      | ulPrime Γ Δ t =>
        rw [hr] at hts'
        rcases hts' with ⟨hpf, heq, _⟩ | ⟨_, heq1, heq2, _⟩
        · rw [heq]; exact ⟨le_refl _, fun ht => by rw [ht] at hpf; cases hpf⟩
        · rw [heq1, heq2, ulAtomDepth_ulSucc]; exact ⟨by omega, fun _ => le_refl _⟩
      | ur Γ Δ t =>
        rw [hr] at hts'; rcases hts' with ⟨hpf, heq, _⟩
        rw [heq]; exact ⟨le_refl _, fun ht => by rw [ht] at hpf; cases hpf⟩
      | ax =>
        rw [hr] at hts'; rcases hts' with ⟨hpf, heq, _⟩
        rw [heq]; exact ⟨le_refl _, fun ht => by rw [ht] at hpf; cases hpf⟩
      | wk =>
        rw [hr] at hts'; rcases hts' with ⟨hpf, heq, _⟩
        rw [heq]; exact ⟨le_refl _, fun ht => by rw [ht] at hpf; cases hpf⟩
  have hdepth_mono : ∀ {a b}, a ≤ b → ulAtomDepth (C a) ≤ ulAtomDepth (C b) := by
    intro a b hle
    induction hle with
    | refl => exact le_refl _
    | step _ ih => exact le_trans ih (hdepth_step _).1
  -- All trace formulas `Formula.ofIndAtom (C k)` lie in the finite set `allForms`.
  let allForms : Finset (Formula ulPrimeSig ℕ) :=
    Q.pre.nodes.biUnion fun u => (Q.pre.seq u).ant
  have hC_mem : ∀ k, Formula.ofIndAtom (C k) ∈ allForms := by
    intro k
    have hts := (CyclicPreProof.cyclicStepTrace_iff ..).mp (htrace k)
    have hmem_k : C k ∈ (Q.pre.seq (π.node (j + k))).antIndAtoms := by
      rcases hts with ⟨_, _, ha, _⟩ | ⟨_, ⟨_, _, hts'⟩⟩
      · exact ha
      · exact (ulPrimeSystem.traceStep_mem hts').1
    exact Finset.mem_biUnion.mpr
      ⟨π.node (j + k), π.mem (j + k), (Sequent.mem_antIndAtoms_iff _ _).mp hmem_k⟩
  let maxD : ℕ := allForms.sup ulFormDepth
  have hC_le : ∀ k, ulAtomDepth (C k) ≤ maxD := fun k => by
    rw [← ulFormDepth_ofIndAtom (C k)]
    exact Finset.le_sup (f := ulFormDepth) (hC_mem k)
  -- Yet infinitely many progressing steps push `ulAtomDepth (C k)` above `maxD`!
  have hex_ge : ∀ m : ℕ, ∃ k, ulAtomDepth (C 0) + m ≤ ulAtomDepth (C k) := by
    intro m
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      rcases ih with ⟨k, hk⟩
      rcases hinf k with ⟨k', hk'ge, hk'true⟩
      refine ⟨k' + 1, ?_⟩
      have h1 := hdepth_mono hk'ge
      have h2 := (hdepth_step k').2 hk'true
      omega
  rcases hex_ge (maxD + 1) with ⟨k, hk⟩
  have hle := hC_le k
  omega

/-- **Section 5 Conclusion contrast (`main.tex:974-993`)**: In standard cut-free `CLKID^ω` (with
standard `(UL)` instead of `(UL')`), the sequent `P(x) ⊢ ∅` for `P(x) := P(s(x))` *is* provable
without `(Subst)` and without `(Cut)`, via the 7-node cyclic derivation
`(UL) → (Wk) → (UL) → (Wk) → (UL) → (Wk) → bud` (`main.tex:980-991`). -/
theorem ulPrime_clkid_cutFree_substFree :
    ∃ P : CyclicProof (clkidSystem (Var := ℕ) ulPrimePhi),
      P.pre.conclusion = ulPrimeTarget ∧
      P.pre.IsSubstFree ∧
      CLKIDRuleKind.cut ∉ P.pre.usedRules := by
  classical
  let x : ℕ := 0
  let y : ℕ := 1
  let s0 : Sequent ulPrimeSig ℕ := ⟨{ulPForm (.var x)}, ∅⟩
  let s1 : Sequent ulPrimeSig ℕ := ⟨ulCaseAnt ∅ ulPrimeProd ![.var x] (fun _ => y), ∅⟩
  let s2 : Sequent ulPrimeSig ℕ := ⟨{ulPForm (ulSucc (.var y))}, ∅⟩
  let s3 : Sequent ulPrimeSig ℕ := ⟨ulCaseAnt ∅ ulPrimeProd ![ulSucc (.var y)] (fun _ => x), ∅⟩
  let s4 : Sequent ulPrimeSig ℕ := ⟨{ulPForm (ulSucc (.var x))}, ∅⟩
  let s5 : Sequent ulPrimeSig ℕ := ⟨ulCaseAnt ∅ ulPrimeProd ![ulSucc (.var x)] (fun _ => y), ∅⟩
  have hfv_ulP : ∀ (t : ulPrimeSig.funcLang.Term ℕ), (ulPForm t).fv = t.varFinset := by
    intro t; ext z
    rw [ulPForm, BoundedFormula.ofIndAtom_fv, IndAtom.mem_fv_iff]
    constructor
    · rintro ⟨i, hi⟩
      have hi0 : i = (0 : Fin 1) :=
        Fin.ext (show i.val = 0 by have hlt : i.val < 1 := i.isLt; omega)
      rw [hi0] at hi; exact hi
    · intro hz; exact ⟨(0 : Fin 1), hz⟩
  have hs0_fv : s0.fv = {x} := by
    ext z; rw [Sequent.mem_fv_iff]; dsimp only [s0]; simp [hfv_ulP, Term.varFinset]
  have hs2_fv : s2.fv = {y} := by
    ext z; rw [Sequent.mem_fv_iff]; dsimp only [s2]; simp [hfv_ulP, ulSucc, Term.varFinset]
  have hs4_fv : s4.fv = {x} := by
    ext z; rw [Sequent.mem_fv_iff]; dsimp only [s4]; simp [hfv_ulP, ulSucc, Term.varFinset]
  have hmem_ind : ∀ (t : ulPrimeSig.funcLang.Term ℕ) (w : ℕ),
      ulPAtom (ulSucc (.var w)) ∈
        ulPrimeProd.instIndPremsAtoms (fun _ => .var w) ∧
      ulPForm (ulSucc (.var w)) ∈ ulCaseAnt ∅ ulPrimeProd ![t] (fun _ => w) := by
    intro t w
    have h1 : ulPAtom (ulSucc (.var w)) ∈ ulPrimeProd.instIndPremsAtoms (fun _ => .var w) := by
      rw [Production.mem_instIndPremsAtoms_iff]
      refine ⟨⟨(), ![.func (l := 1) () ![.var (0 : Fin 1)]]⟩, List.mem_singleton_self _, ?_⟩
      unfold ulPAtom ulSucc
      congr 1; funext j
      have hj : j = (0 : Fin 1) := Fin.ext (by have hlt : j.val < 1 := j.isLt; omega)
      rw [hj]; simp only [Matrix.cons_val_zero, Term.subst]
      congr 1; funext k
      have hk : k = (0 : Fin 1) := Fin.ext (by have hlt : k.val < 1 := k.isLt; omega)
      rw [hk]; rfl
    refine ⟨h1, ?_⟩
    exact (mem_ulCaseAnt_iff (Γ := ∅) (ρ := ulPrimeProd) (u := ![t]) (ys := fun _ => w) _).mpr
      (Or.inr (Or.inr (Or.inr ((Production.mem_instIndPrems_iff ..).mpr ⟨_, h1, rfl⟩))))
  let pre : CyclicPreProof (clkidSystem (Var := ℕ) ulPrimePhi) :=
    { nodes := {[], [0], [0, 0], [0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]}
      root_mem := by simp
      parent_mem := fun p i hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with h | h | h | h | h | h | h
        · cases p <;> simp at h
        · have : p = [] := by
            cases p with | nil => rfl | cons _ t => cases t <;> simp at h
          simp [this]
        · have : p = [0] := by
            cases p with
            | nil => simp at h
            | cons a t =>
              cases t with
              | nil => simp at h; simp [h.1]
              | cons _ t' => cases t' <;> simp at h
          simp [this]
        · have : p = [0, 0] := by
            cases p with
            | nil => simp at h
            | cons a t => cases t with
              | nil => simp at h
              | cons b t' => cases t' with
                | nil => simp at h; simp [h.1, h.2.1]
                | cons _ t'' => cases t'' <;> simp at h
          simp [this]
        · have : p = [0, 0, 0] := by
            cases p with
            | nil => simp at h
            | cons a t => cases t with
              | nil => simp at h
              | cons b t' => cases t' with
                | nil => simp at h
                | cons c t'' => cases t'' with
                  | nil => simp at h; simp [h.1, h.2.1, h.2.2.1]
                  | cons _ t''' => cases t''' <;> simp at h
          simp [this]
        · have : p = [0, 0, 0, 0] := by
            cases p with
            | nil => simp at h
            | cons a t => cases t with
              | nil => simp at h
              | cons b t' => cases t' with
                | nil => simp at h
                | cons c t'' => cases t'' with
                  | nil => simp at h
                  | cons d t''' => cases t''' with
                    | nil => simp at h; simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
                    | cons _ t4 => cases t4 <;> simp at h
          simp [this]
        · have : p = [0, 0, 0, 0, 0] := by
            cases p with
            | nil => simp at h
            | cons a t => cases t with
              | nil => simp at h
              | cons b t' => cases t' with
                | nil => simp at h
                | cons c t'' => cases t'' with
                  | nil => simp at h
                  | cons d t''' => cases t''' with
                    | nil => simp at h
                    | cons e t4 => cases t4 with
                      | nil => simp at h; simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1]
                      | cons _ t5 => cases t5 <;> simp at h
          simp [this]
      seq := fun p =>
        match p.length with
        | 0 => s0
        | 1 => s1
        | 2 => s2
        | 3 => s3
        | 4 => s4
        | 5 => s5
        | _ => s2
      companion := fun p => if p.length = 6 then some [0, 0] else none
      rule := fun p =>
        match p.length with
        | 0 => .ul ∅ ∅ () ![.var x] [ulPrimeProd] (fun _ _ => y)
        | 1 => .wk
        | 2 => .ul ∅ ∅ () ![ulSucc (.var y)] [ulPrimeProd] (fun _ _ => x)
        | 3 => .wk
        | 4 => .ul ∅ ∅ () ![ulSucc (.var x)] [ulPrimeProd] (fun _ _ => y)
        | _ => .wk
      arity := fun p => if p.length = 6 then 0 else 1
      child_mem := fun p hp i => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [List.cons_append]
      companion_spec := fun p hp c hc => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp at hc
        · simp at hc
        · simp at hc
        · simp at hc
        · simp at hc
        · simp at hc
        · simp only [List.length_cons, List.length_nil, ↓reduceIte, Option.some.injEq] at hc
          subst hc
          exact ⟨by simp, by simp, by simp, rfl⟩
      rule_valid := fun p hp hcomp => by
        have hprods_eq : ∀ ρ : Production ulPrimeSig,
            ρ ∈ [ulPrimeProd] ↔ ρ ∈ ulPrimePhi ∧ ρ.headPred = () := fun ρ => by
          simp only [List.mem_singleton, ulPrimePhi, Finset.mem_singleton]
          exact ⟨fun h => ⟨h, h ▸ rfl⟩, fun h => h.1⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · refine ⟨rfl, ?_, by simp, hprods_eq, fun i => ?_⟩
          · change s0 = _; ext χ <;> simp [s0, ulPForm, ulPAtom]
          · have hi : i = ⟨0, by simp⟩ :=
              Fin.ext (by change i.val = 0; have hlt : i.val < 1 := i.isLt; omega)
            subst hi
            refine ⟨rfl, fun a b _ => Fin.ext (by
                have ha := a.isLt; have hb := b.isLt; simp [ulPrimeProd] at ha hb; omega),
              fun _ hx => by
                change y ∈ s0.fv at hx; rw [hs0_fv, Finset.mem_singleton] at hx; simp [x, y] at hx,
              rfl⟩
        · exact ⟨rfl, Finset.singleton_subset_iff.mpr (hmem_ind (.var x) y).2, Finset.Subset.refl _⟩
        · refine ⟨rfl, ?_, by simp, hprods_eq, fun i => ?_⟩
          · change s2 = _; ext χ <;> simp [s2, ulPForm, ulPAtom]
          · have hi : i = ⟨0, by simp⟩ :=
              Fin.ext (by change i.val = 0; have hlt : i.val < 1 := i.isLt; omega)
            subst hi
            refine ⟨rfl, fun a b _ => Fin.ext (by
                have ha := a.isLt; have hb := b.isLt; simp [ulPrimeProd] at ha hb; omega),
              fun _ hx => by
                change x ∈ s2.fv at hx; rw [hs2_fv, Finset.mem_singleton] at hx; simp [x, y] at hx,
              rfl⟩
        · exact ⟨rfl, Finset.singleton_subset_iff.mpr (hmem_ind (ulSucc (.var y)) x).2,
            Finset.Subset.refl _⟩
        · refine ⟨rfl, ?_, by simp, hprods_eq, fun i => ?_⟩
          · change s4 = _; ext χ <;> simp [s4, ulPForm, ulPAtom]
          · have hi : i = ⟨0, by simp⟩ :=
              Fin.ext (by change i.val = 0; have hlt : i.val < 1 := i.isLt; omega)
            subst hi
            refine ⟨rfl, fun a b _ => Fin.ext (by
                have ha := a.isLt; have hb := b.isLt; simp [ulPrimeProd] at ha hb; omega),
              fun _ hx => by
                change y ∈ s4.fv at hx; rw [hs4_fv, Finset.mem_singleton] at hx; simp [x, y] at hx,
              rfl⟩
        · exact ⟨rfl, Finset.singleton_subset_iff.mpr (hmem_ind (ulSucc (.var x)) y).2,
            Finset.Subset.refl _⟩
        · simp at hcomp }
  have hfree : pre.IsSubstFree := by
    rw [CyclicPreProof.isSubstFree_iff]
    intro p hp _
    simp only [pre, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hcut : CLKIDRuleKind.cut ∉ pre.usedRules := by
    intro h
    rcases (CyclicPreProof.mem_usedRules_iff _ _).mp h with ⟨p, hp, _, hkind⟩
    simp only [pre, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hkind
  refine ⟨⟨pre, ?_⟩, by rw [CyclicPreProof.conclusion_eq]; rfl, hfree, hcut⟩
  rw [CyclicPreProof.globalTraceCondition_iff]
  intro π
  -- Every node in `pre` has deterministic transition by length `0→1→2→3→4→5→6→2`.
  have hstep_len : ∀ k,
      (π.node k = [] → π.node (k + 1) = [0]) ∧
      (π.node k = [0] → π.node (k + 1) = [0, 0]) ∧
      (π.node k = [0, 0] → π.node (k + 1) = [0, 0, 0]) ∧
      (π.node k = [0, 0, 0] → π.node (k + 1) = [0, 0, 0, 0]) ∧
      (π.node k = [0, 0, 0, 0] → π.node (k + 1) = [0, 0, 0, 0, 0]) ∧
      (π.node k = [0, 0, 0, 0, 0] → π.node (k + 1) = [0, 0, 0, 0, 0, 0]) ∧
      (π.node k = [0, 0, 0, 0, 0, 0] → π.node (k + 1) = [0, 0]) := by
    intro k
    have hstep := (CyclicPreProof.cyclicStep_iff pre _ _).mp (π.step k)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; rw [h] at hstep; rcases hstep with hb | ⟨_, ⟨i, hi⟩⟩
      · simp [pre] at hb
      · have hi0 : i.val = 0 := by have hlt : i.val < 1 := i.isLt; omega
        simpa [hi0] using hi
    · intro h; rw [h] at hstep; rcases hstep with hb | ⟨_, ⟨i, hi⟩⟩
      · simp [pre] at hb
      · have hi0 : i.val = 0 := by have hlt : i.val < 1 := i.isLt; omega
        simpa [hi0] using hi
    · intro h; rw [h] at hstep; rcases hstep with hb | ⟨_, ⟨i, hi⟩⟩
      · simp [pre] at hb
      · have hi0 : i.val = 0 := by have hlt : i.val < 1 := i.isLt; omega
        simpa [hi0] using hi
    · intro h; rw [h] at hstep; rcases hstep with hb | ⟨_, ⟨i, hi⟩⟩
      · simp [pre] at hb
      · have hi0 : i.val = 0 := by have hlt : i.val < 1 := i.isLt; omega
        simpa [hi0] using hi
    · intro h; rw [h] at hstep; rcases hstep with hb | ⟨_, ⟨i, hi⟩⟩
      · simp [pre] at hb
      · have hi0 : i.val = 0 := by have hlt : i.val < 1 := i.isLt; omega
        simpa [hi0] using hi
    · intro h; rw [h] at hstep; rcases hstep with hb | ⟨_, ⟨i, hi⟩⟩
      · simp [pre] at hb
      · have hi0 : i.val = 0 := by have hlt : i.val < 1 := i.isLt; omega
        simpa [hi0] using hi
    · intro h; rw [h] at hstep; rcases hstep with hb | ⟨hb, _⟩
      · simpa [pre] using hb.symm
      · simp [pre] at hb
  let C : ℕ → (clkidSystem ulPrimePhi).IndAtom := fun k =>
    match (π.node k).length with
    | 0 => ulPAtom (.var x)
    | 1 => ulPAtom (ulSucc (.var y))
    | 2 => ulPAtom (ulSucc (.var y))
    | 3 => ulPAtom (ulSucc (.var x))
    | 4 => ulPAtom (ulSucc (.var x))
    | 5 => ulPAtom (ulSucc (.var y))
    | _ => ulPAtom (ulSucc (.var y))
  let prog : ℕ → Bool := fun k =>
    decide ((π.node k).length = 0 ∨ (π.node k).length = 2 ∨ (π.node k).length = 4)
  have ha0 : ulPAtom (.var x) ∈ s0.antIndAtoms :=
    (Sequent.mem_antIndAtoms_iff _ _).mpr (Finset.mem_singleton_self _)
  have ha1 : ulPAtom (ulSucc (.var y)) ∈ s1.antIndAtoms :=
    (Sequent.mem_antIndAtoms_iff _ _).mpr (hmem_ind (.var x) y).2
  have ha2 : ulPAtom (ulSucc (.var y)) ∈ s2.antIndAtoms :=
    (Sequent.mem_antIndAtoms_iff _ _).mpr (Finset.mem_singleton_self _)
  have ha3 : ulPAtom (ulSucc (.var x)) ∈ s3.antIndAtoms :=
    (Sequent.mem_antIndAtoms_iff _ _).mpr (hmem_ind (ulSucc (.var y)) x).2
  have ha4 : ulPAtom (ulSucc (.var x)) ∈ s4.antIndAtoms :=
    (Sequent.mem_antIndAtoms_iff _ _).mpr (Finset.mem_singleton_self _)
  have ha5 : ulPAtom (ulSucc (.var y)) ∈ s5.antIndAtoms :=
    (Sequent.mem_antIndAtoms_iff _ _).mpr (hmem_ind (ulSucc (.var x)) y).2
  rw [CyclicPreProof.hasInfProgressingTrace_iff]
  refine ⟨0, C, prog, ?_, ?_⟩
  · intro k
    simp only [Nat.zero_add]
    have hmem := π.mem k
    simp only [pre, Finset.mem_insert, Finset.mem_singleton] at hmem
    rw [CyclicPreProof.cyclicStepTrace_iff]
    rcases hmem with hk | hk | hk | hk | hk | hk | hk
    · have hk1 := (hstep_len k).1 hk
      right
      refine ⟨by simp [pre, hk], ⟨0, by simp [pre, hk]⟩, by simp [hk, hk1], ?_⟩
      rw [funext (CyclicPreProof.prems_apply pre (π.node k))]
      simp only [C, prog, hk, hk1, pre, List.length_nil, List.length_cons]
      exact Or.inr ⟨rfl, rfl, ha0, ha1, ⟨by simp, (hmem_ind (.var x) y).1⟩⟩
    · have hk1 := (hstep_len k).2.1 hk
      right
      refine ⟨by simp [pre, hk], ⟨0, by simp [pre, hk]⟩, by simp [hk, hk1], ?_⟩
      rw [funext (CyclicPreProof.prems_apply pre (π.node k))]
      simp only [C, prog, hk, hk1, pre, List.length_nil, List.length_cons]
      exact ⟨rfl, rfl, ha1, ha2⟩
    · have hk1 := (hstep_len k).2.2.1 hk
      right
      refine ⟨by simp [pre, hk], ⟨0, by simp [pre, hk]⟩, by simp [hk, hk1], ?_⟩
      rw [funext (CyclicPreProof.prems_apply pre (π.node k))]
      simp only [C, prog, hk, hk1, pre, List.length_nil, List.length_cons]
      exact Or.inr ⟨rfl, rfl, ha2, ha3, ⟨by simp, (hmem_ind (ulSucc (.var y)) x).1⟩⟩
    · have hk1 := (hstep_len k).2.2.2.1 hk
      right
      refine ⟨by simp [pre, hk], ⟨0, by simp [pre, hk]⟩, by simp [hk, hk1], ?_⟩
      rw [funext (CyclicPreProof.prems_apply pre (π.node k))]
      simp only [C, prog, hk, hk1, pre, List.length_nil, List.length_cons]
      exact ⟨rfl, rfl, ha3, ha4⟩
    · have hk1 := (hstep_len k).2.2.2.2.1 hk
      right
      refine ⟨by simp [pre, hk], ⟨0, by simp [pre, hk]⟩, by simp [hk, hk1], ?_⟩
      rw [funext (CyclicPreProof.prems_apply pre (π.node k))]
      simp only [C, prog, hk, hk1, pre, List.length_nil, List.length_cons]
      exact Or.inr ⟨rfl, rfl, ha4, ha5, ⟨by simp, (hmem_ind (ulSucc (.var x)) y).1⟩⟩
    · have hk1 := (hstep_len k).2.2.2.2.2.1 hk
      right
      refine ⟨by simp [pre, hk], ⟨0, by simp [pre, hk]⟩, by simp [hk, hk1], ?_⟩
      rw [funext (CyclicPreProof.prems_apply pre (π.node k))]
      simp only [C, prog, hk, hk1, pre, List.length_nil, List.length_cons]
      exact ⟨rfl, rfl, ha5, ha2⟩
    · have hk1 := (hstep_len k).2.2.2.2.2.2 hk
      left
      simp only [C, prog, hk, hk1, pre, List.length_nil, List.length_cons, ↓reduceIte]
      exact ⟨trivial, rfl, ha2, rfl⟩
  · intro N
    have hmem := π.mem N
    simp only [pre, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h | h
    · exact ⟨N, le_refl _, by simp [prog, h]⟩
    · exact ⟨N + 1, by omega, by simp [prog, (hstep_len N).2.1 h]⟩
    · exact ⟨N, le_refl _, by simp [prog, h]⟩
    · exact ⟨N + 1, by omega, by simp [prog, (hstep_len N).2.2.2.1 h]⟩
    · exact ⟨N, le_refl _, by simp [prog, h]⟩
    · have h1 := (hstep_len N).2.2.2.2.2.1 h
      have h2 := (hstep_len (N + 1)).2.2.2.2.2.2 h1
      exact ⟨N + 2, by omega, by simp [prog, h2]⟩
    · exact ⟨N + 1, by omega, by simp [prog, (hstep_len N).2.2.2.2.2.2 h]⟩

end ULPrimeCounterexample

end

end Papers.arxiv_2510_14749
