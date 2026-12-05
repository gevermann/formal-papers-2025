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

public import Papers.arxiv_2510_14749.CLKID
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import TauCeti.ModelTheory.Term.Substitution

/-!
# Substitution-Application Property for `CLKID^ω` and `LKID^ω` (Lemma 4)

This module formalizes Section 3.2 (`main.tex:639-695`) of Kenji Saotome and Koji Nakazawa,
*Admissibility of Substitution Rule in Cyclic-Proof Systems* (`arXiv:2510.14749`):

* **Lemma 4** (`clkid_satisfiesSubstApp`, `main.tex:641-682`): both `CLKID^ω` and `LKID^ω`
  (sharing `clkidSystem Φ`) satisfy the atomic substitution-application property over any infinite
  variable set `Var`.
* **Remark counterexample** (`composite_not_substApp`, `main.tex:685-695`): the substitution
  application property fails in general for composite substitutions, witnessed by the `(UL)` rule
  instance `O(x) ⊢ N(x)` with `θ = [f(x, y)/x]`.

## Main results

* `clkid_satisfiesSubstApp`: **Lemma 4** (`lemm: subst-app property`, `main.tex:641-682`).
* `composite_not_substApp`: Remark after Lemma 4 (`main.tex:685-695`).
-/

public section

namespace Papers.arxiv_2510_14749

open FirstOrder (Language)
open FirstOrder.Language (Term)

universe u v w z

/-! ### Auxiliary Helpers for Fresh Variables and Substitution Restriction -/

section Helpers

variable {S : FOLIDSignature.{u, v, w}} {Var : Type z} [DecidableEq Var]

/-- Restrict a substitution `θ` to a finite set `A` of variables (identity outside `A`). -/
private def restrictSubst (θ : Subst S.funcLang Var) (A : Finset Var) : Subst S.funcLang Var where
  toFun x := if x ∈ A then θ x else .var x
  finite_support := by
    refine A.finite_toSet.subset ?_
    intro x hx
    by_contra hA
    simp only [Set.mem_ofPred_eq, Finset.mem_coe] at hx hA
    simp [hA] at hx

private theorem restrictSubst_mem (θ : Subst S.funcLang Var) {A : Finset Var} {x : Var}
    (hx : x ∈ A) : restrictSubst θ A x = θ x := by
  change (if x ∈ A then θ x else .var x) = θ x
  simp [hx]

private theorem restrictSubst_not_mem (θ : Subst S.funcLang Var) {A : Finset Var} {x : Var}
    (hx : x ∉ A) : restrictSubst θ A x = .var x := by
  change (if x ∈ A then θ x else .var x) = .var x
  simp [hx]

omit [DecidableEq Var] in
/-- Pick `k` pairwise distinct fresh variables outside any finite set `avoid` when `Var` is
infinite. -/
theorem exists_fresh_fin [Infinite Var] (avoid : Finset Var) (k : ℕ) :
    ∃ f : Fin k → Var, Function.Injective f ∧ ∀ i, f i ∉ avoid := by
  classical
  induction k with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    rcases ih with ⟨f, hinj, hfresh⟩
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (avoid ∪ Finset.univ.image f)
    have hy_avoid : y ∉ avoid := fun h => hy (Finset.mem_union_left _ h)
    have hy_f : ∀ i : Fin k, y ≠ f i := fun i heq =>
      hy (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩))
    refine ⟨Fin.cons y f, ?_, ?_⟩
    · intro i j hij
      revert hij
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · intro _; rfl
      · intro j' hij; rw [Fin.cons_zero, Fin.cons_succ] at hij; exact absurd hij (hy_f j')
      · intro i' hij; rw [Fin.cons_succ, Fin.cons_zero] at hij; exact absurd hij.symm (hy_f i')
      · intro i' j' hij
        rw [Fin.cons_succ, Fin.cons_succ] at hij
        exact congrArg Fin.succ (hinj hij)
    · intro i
      refine Fin.cases hy_avoid hfresh i

/-- Uniform lifting lemma for all 16 non-fresh-variable rules: if applying a single substitution `σ`
simultaneously to `concl` and all `prems i` preserves rule validity and trace steps, then the full
atomic substitution-application property holds via `exists_atomic_id_on_extra`. -/
private theorem nonFresh_substApp_of_single {Φ : IndDefSet S}
    {r : CLKIDRule S Var} {concl : Sequent S Var} {n : ℕ} {prems : Fin n → Sequent S Var}
    {θ : Subst S.funcLang Var}
    (hsingle : ∀ (σ : Subst S.funcLang Var),
      ∃ r' : CLKIDRule S Var,
        r'.kind = r.kind ∧
        r'.asSubst = none ∧
        ValidCLKIDRule Φ r' (concl.subst σ) (fun i => (prems i).subst σ) ∧
        (∀ i a b prog, CLKIDTraceStep r concl prems i a b prog →
          CLKIDTraceStep r' (concl.subst σ) (fun j => (prems j).subst σ) i
            (a.subst σ) (b.subst σ) prog)) :
    ∃ (r' : CLKIDRule S Var) (θs : Fin n → Subst S.funcLang Var),
      r'.kind = r.kind ∧
      r'.asSubst = none ∧
      ValidCLKIDRule Φ r' (concl.subst θ) (fun i => (prems i).subst (θs i)) ∧
      (∀ i, PSClosure {θ} ((prems i).fv ∪ concl.fv) (θs i)) ∧
      (∀ i, ((prems i).subst (θs i)).fv ⊆ (concl.subst θ).fv ∪ (prems i).fv ∪ concl.fv) ∧
      (∀ i a b prog, CLKIDTraceStep r concl prems i a b prog →
        CLKIDTraceStep r' (concl.subst θ) (fun j => (prems j).subst (θs j)) i
          (a.subst θ) (b.subst (θs i)) prog) := by
  let σ : Subst S.funcLang Var := restrictSubst θ concl.fv
  have hconcl_σ : concl.subst σ = concl.subst θ :=
    Sequent.subst_congr concl fun x hx => restrictSubst_mem θ hx
  have hprem_pick : ∀ i : Fin n,
      ∃ θi : Subst S.funcLang Var,
        PSClosure {θ} ((prems i).fv ∪ concl.fv) θi ∧
        (∀ x ∈ concl.fv, θi x = θ x) ∧
        (∀ x ∈ (prems i).fv \ concl.fv, θi x = .var x) := by
    intro i
    have hunion : concl.fv ∪ ((prems i).fv \ concl.fv) = (prems i).fv ∪ concl.fv := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    rcases exists_atomic_id_on_extra θ concl.fv ((prems i).fv \ concl.fv)
        disjoint_sdiff_self_right with ⟨θi, hpsc, hA, hB⟩
    rw [hunion] at hpsc
    exact ⟨θi, hpsc, hA, hB⟩
  let θs : Fin n → Subst S.funcLang Var := fun i => Classical.choose (hprem_pick i)
  have hθs_spec : ∀ i, PSClosure {θ} ((prems i).fv ∪ concl.fv) (θs i) ∧
      (∀ x ∈ concl.fv, θs i x = θ x) ∧
      (∀ x ∈ (prems i).fv \ concl.fv, θs i x = .var x) :=
    fun i => Classical.choose_spec (hprem_pick i)
  have hθs_eq_σ : ∀ i x, x ∈ (prems i).fv → θs i x = σ x := by
    intro i x hx
    by_cases hc : x ∈ concl.fv
    · rw [(hθs_spec i).2.1 x hc, restrictSubst_mem θ hc]
    · rw [(hθs_spec i).2.2 x (Finset.mem_sdiff.mpr ⟨hx, hc⟩), restrictSubst_not_mem θ hc]
  have hprems_σ : (fun i => (prems i).subst σ) = fun i => (prems i).subst (θs i) := by
    funext i
    exact Sequent.subst_congr (prems i) fun x hx => (hθs_eq_σ i x hx).symm
  rcases hsingle σ with ⟨r', hkind, has, hval, htr⟩
  rw [hconcl_σ, hprems_σ] at hval htr
  refine ⟨r', θs, hkind, has, hval, fun i => (hθs_spec i).1, ?_, ?_⟩
  · intro i x hx
    rcases (Sequent.mem_fv_subst_iff (prems i) (θs i) x).mp hx with ⟨y, hy, hxy⟩
    by_cases hyc : y ∈ concl.fv
    · rw [(hθs_spec i).2.1 y hyc] at hxy
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        ((Sequent.mem_fv_subst_iff concl θ x).mpr ⟨y, hyc, hxy⟩))
    · rw [(hθs_spec i).2.2 y (Finset.mem_sdiff.mpr ⟨hy, hyc⟩)] at hxy
      simp only [Term.varFinset, Finset.mem_singleton] at hxy
      subst hxy
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hy)
  · intro i a b prog hstep
    have ⟨ha, hb⟩ := clkidTraceStep_mem hstep
    have ha_eq : a.subst σ = a.subst θ := by
      apply IndAtom.subst_congr
      intro x hx
      apply restrictSubst_mem θ
      rw [Sequent.mem_fv_iff]
      exact Or.inl ⟨Formula.ofIndAtom a, (Sequent.mem_antIndAtoms_iff _ _).mp ha,
        by rwa [BoundedFormula.ofIndAtom_fv]⟩
    have hb_eq : b.subst σ = b.subst (θs i) := by
      apply IndAtom.subst_congr
      intro x hx
      symm
      apply hθs_eq_σ i x
      rw [Sequent.mem_fv_iff]
      exact Or.inl ⟨Formula.ofIndAtom b, (Sequent.mem_antIndAtoms_iff _ _).mp hb,
        by rwa [BoundedFormula.ofIndAtom_fv]⟩
    have htr' := htr i a b prog hstep
    rwa [ha_eq, hb_eq] at htr'

/-- Uniform single-substitution preservation for all 16 non-fresh-variable rules of `CLKID^ω`. -/
private theorem nonFresh_single_subst [Infinite Var] {Φ : IndDefSet S}
    {r : CLKIDRule S Var} {concl : Sequent S Var} {n : ℕ} {prems : Fin n → Sequent S Var}
    (hval : ValidCLKIDRule Φ r concl prems)
    (hkind_nf : r.asSubst = none ∧ r.kind ≠ .allR ∧ r.kind ≠ .exL ∧ r.kind ≠ .ul)
    (σ : Subst S.funcLang Var) :
    ∃ r' : CLKIDRule S Var,
      r'.kind = r.kind ∧
      r'.asSubst = none ∧
      ValidCLKIDRule Φ r' (concl.subst σ) (fun i => (prems i).subst σ) ∧
      (∀ i a b prog, CLKIDTraceStep r concl prems i a b prog →
        CLKIDTraceStep r' (concl.subst σ) (fun j => (prems j).subst σ) i
          (a.subst σ) (b.subst σ) prog) := by
  classical
  have triv_tr : ∀ (r' : CLKIDRule S Var),
      (∀ (e : Sequent S Var) (m : ℕ) (ps : Fin m → Sequent S Var) (i : Fin m)
        (a b : IndAtom S Var) (prog : Bool),
        CLKIDTraceStep r' e ps i a b prog ↔
          prog = false ∧ a = b ∧ a ∈ e.antIndAtoms ∧ b ∈ (ps i).antIndAtoms) →
      (∀ (i : Fin n) (a b : IndAtom S Var) (prog : Bool),
        prog = false ∧ a = b ∧ a ∈ concl.antIndAtoms ∧ b ∈ (prems i).antIndAtoms →
        CLKIDTraceStep r' (concl.subst σ) (fun j => (prems j).subst σ) i
          (a.subst σ) (b.subst σ) prog) := by
    intro r' hiff i a b prog ⟨hp, rfl, ha, hb⟩
    rw [hiff]
    exact ⟨hp, rfl, Sequent.subst_antIndAtoms_mem ha σ, Sequent.subst_antIndAtoms_mem hb σ⟩
  cases r with
  | ax =>
    rcases hval with ⟨rfl, φ, hφa, hφs⟩
    refine ⟨.ax, rfl, rfl, ⟨rfl, φ.subst σ, ?_, ?_⟩, fun i => i.elim0⟩
    · rw [Sequent.subst_ant]; exact Finset.mem_image_of_mem _ hφa
    · rw [Sequent.subst_suc]; exact Finset.mem_image_of_mem _ hφs
  | wk =>
    rcases hval with ⟨rfl, hant, hsuc⟩
    refine ⟨.wk, rfl, rfl, ⟨rfl, ?_, ?_⟩, triv_tr .wk (fun _ _ _ _ _ _ _ => Iff.rfl)⟩
    · rw [Sequent.subst_ant, Sequent.subst_ant]; exact Finset.image_subset_image hant
    · rw [Sequent.subst_suc, Sequent.subst_suc]; exact Finset.image_subset_image hsuc
  | cut φ =>
    rcases hval with ⟨rfl, hp0, hp1⟩
    refine ⟨.cut (φ.subst σ), rfl, rfl, ⟨rfl, ?_, ?_⟩,
      triv_tr (.cut _) (fun _ _ _ _ _ _ _ => Iff.rfl)⟩
    · dsimp only; rw [hp0]; ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
    · dsimp only; rw [hp1]; ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
  | subst _ => simp at hkind_nf
  | notL Γ Δ φ =>
    rcases hval with ⟨rfl, rfl, hp0⟩
    refine ⟨.notL (Γ.image (·.subst σ)) (Δ.image (·.subst σ)) (φ.subst σ), rfl, rfl,
      ⟨rfl, ?_, ?_⟩, triv_tr (.notL ..) (fun _ _ _ _ _ _ _ => Iff.rfl)⟩
    · ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
    · dsimp only; rw [hp0]; ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
  | notR Γ Δ φ =>
    rcases hval with ⟨rfl, rfl, hp0⟩
    refine ⟨.notR (Γ.image (·.subst σ)) (Δ.image (·.subst σ)) (φ.subst σ), rfl, rfl,
      ⟨rfl, ?_, ?_⟩, triv_tr (.notR ..) (fun _ _ _ _ _ _ _ => Iff.rfl)⟩
    · ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
    · dsimp only; rw [hp0]; ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
  | orL Γ Δ φ ψ =>
    rcases hval with ⟨rfl, rfl, hp0, hp1⟩
    refine ⟨.orL (Γ.image (·.subst σ)) (Δ.image (·.subst σ)) (φ.subst σ) (ψ.subst σ), rfl, rfl,
      ⟨rfl, ?_, ?_, ?_⟩, triv_tr (.orL ..) (fun _ _ _ _ _ _ _ => Iff.rfl)⟩
    · ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
    · dsimp only; rw [hp0]; ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
    · dsimp only; rw [hp1]; ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
  | orR Γ Δ φ ψ =>
    rcases hval with ⟨rfl, rfl, hp0⟩
    refine ⟨.orR (Γ.image (·.subst σ)) (Δ.image (·.subst σ)) (φ.subst σ) (ψ.subst σ), rfl, rfl,
      ⟨rfl, ?_, ?_⟩, triv_tr (.orR ..) (fun _ _ _ _ _ _ _ => Iff.rfl)⟩
    · ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
    · dsimp only; rw [hp0]; ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
  | andL Γ Δ φ ψ =>
    rcases hval with ⟨rfl, rfl, hp0⟩
    refine ⟨.andL (Γ.image (·.subst σ)) (Δ.image (·.subst σ)) (φ.subst σ) (ψ.subst σ), rfl, rfl,
      ⟨rfl, ?_, ?_⟩, triv_tr (.andL ..) (fun _ _ _ _ _ _ _ => Iff.rfl)⟩
    · ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
    · dsimp only; rw [hp0]; ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
  | andR Γ Δ φ ψ =>
    rcases hval with ⟨rfl, rfl, hp0, hp1⟩
    refine ⟨.andR (Γ.image (·.subst σ)) (Δ.image (·.subst σ)) (φ.subst σ) (ψ.subst σ), rfl, rfl,
      ⟨rfl, ?_, ?_, ?_⟩, triv_tr (.andR ..) (fun _ _ _ _ _ _ _ => Iff.rfl)⟩
    · ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
    · dsimp only; rw [hp0]; ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
    · dsimp only; rw [hp1]; ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
  | impL Γ Δ φ ψ =>
    rcases hval with ⟨rfl, rfl, hp0, hp1⟩
    refine ⟨.impL (Γ.image (·.subst σ)) (Δ.image (·.subst σ)) (φ.subst σ) (ψ.subst σ), rfl, rfl,
      ⟨rfl, ?_, ?_, ?_⟩, triv_tr (.impL ..) (fun _ _ _ _ _ _ _ => Iff.rfl)⟩
    · ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
    · dsimp only; rw [hp0]; ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
    · dsimp only; rw [hp1]; ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
  | impR Γ Δ φ ψ =>
    rcases hval with ⟨rfl, rfl, hp0⟩
    refine ⟨.impR (Γ.image (·.subst σ)) (Δ.image (·.subst σ)) (φ.subst σ) (ψ.subst σ), rfl, rfl,
      ⟨rfl, ?_, ?_⟩, triv_tr (.impR ..) (fun _ _ _ _ _ _ _ => Iff.rfl)⟩
    · ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
    · dsimp only; rw [hp0]; ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
  | allL Γ Δ φ t =>
    rcases hval with ⟨rfl, rfl, hp0⟩
    refine ⟨.allL (Γ.image (·.subst σ)) (Δ.image (·.subst σ)) (φ.subst σ) (t.subst σ), rfl, rfl,
      ⟨rfl, ?_, ?_⟩, triv_tr (.allL ..) (fun _ _ _ _ _ _ _ => Iff.rfl)⟩
    · ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
    · dsimp only; rw [hp0]; ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc,
        BoundedFormula.instantiate_subst]
  | allR _ _ _ _ => exact absurd rfl hkind_nf.2.1
  | exL _ _ _ _ => exact absurd rfl hkind_nf.2.2.1
  | exR Γ Δ φ t =>
    rcases hval with ⟨rfl, rfl, hp0⟩
    refine ⟨.exR (Γ.image (·.subst σ)) (Δ.image (·.subst σ)) (φ.subst σ) (t.subst σ), rfl, rfl,
      ⟨rfl, ?_, ?_⟩, triv_tr (.exR ..) (fun _ _ _ _ _ _ _ => Iff.rfl)⟩
    · ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
    · dsimp only; rw [hp0]; ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc,
        BoundedFormula.instantiate_subst]
  | eqL Γ Δ x y t u =>
    rcases hval with ⟨rfl, hxy, rfl, hp0⟩
    let fvGD : Finset Var := (Γ.biUnion BoundedFormula.fv) ∪ (Δ.biUnion BoundedFormula.fv)
    let avoid : Finset Var :=
      fvGD ∪ {x, y} ∪ fvGD.biUnion (fun z => (σ z).varFinset)
    rcases exists_fresh_fin avoid 2 with ⟨fr, hfr_inj, hfr_fresh⟩
    let x' : Var := fr 0
    let y' : Var := fr 1
    have hx'y' : x' ≠ y' := fun h => by have := hfr_inj h; simp at this
    let η : Subst S.funcLang Var := (σ.update x (.var x')).update y (.var y')
    have hη_comp_tu : ∀ z ∈ fvGD,
        (η.comp (swapSubst x' y' (t.subst σ) (u.subst σ))) z =
          ((swapSubst x y t u).comp σ) z := by
      intro z hz
      simp only [Subst.comp_apply]
      by_cases hzy : z = y
      · rw [hzy]
        have hηy : η y = .var y' := Subst.update_self _ _ _
        rw [hηy, Term.subst, swapSubst_apply_y, swapSubst_apply_y]
      · by_cases hzx : z = x
        · rw [hzx]
          have hηx : η x = .var x' := by
            unfold η; rw [Subst.update_of_ne _ hxy, Subst.update_self]
          rw [hηx, Term.subst, swapSubst_apply_x hx'y', swapSubst_apply_x hxy]
        · have hηz : η z = σ z := by
            unfold η; rw [Subst.update_of_ne _ hzy, Subst.update_of_ne _ hzx]
          rw [hηz, swapSubst_apply_other hzx hzy, Term.subst]
          have hid : (σ z).subst (swapSubst x' y' (t.subst σ) (u.subst σ)) =
              (σ z).subst Term.var := by
            apply subst_congr_varFinset
            intro w hw
            have hmem_av : w ∈ avoid := Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨z, hz, hw⟩)
            have hwx' : w ≠ x' := fun h => by rw [h] at hmem_av; exact hfr_fresh 0 hmem_av
            have hwy' : w ≠ y' := fun h => by rw [h] at hmem_av; exact hfr_fresh 1 hmem_av
            exact swapSubst_apply_other hwx' hwy' _ _
          rw [hid, Term.subst_var]
    have hη_comp_ut : ∀ z ∈ fvGD,
        (η.comp (swapSubst x' y' (u.subst σ) (t.subst σ))) z =
          ((swapSubst x y u t).comp σ) z := by
      intro z hz
      simp only [Subst.comp_apply]
      by_cases hzy : z = y
      · rw [hzy]
        have hηy : η y = .var y' := Subst.update_self _ _ _
        rw [hηy, Term.subst, swapSubst_apply_y, swapSubst_apply_y]
      · by_cases hzx : z = x
        · rw [hzx]
          have hηx : η x = .var x' := by
            unfold η; rw [Subst.update_of_ne _ hxy, Subst.update_self]
          rw [hηx, Term.subst, swapSubst_apply_x hx'y', swapSubst_apply_x hxy]
        · have hηz : η z = σ z := by
            unfold η; rw [Subst.update_of_ne _ hzy, Subst.update_of_ne _ hzx]
          rw [hηz, swapSubst_apply_other hzx hzy, Term.subst]
          have hid : (σ z).subst (swapSubst x' y' (u.subst σ) (t.subst σ)) =
              (σ z).subst Term.var := by
            apply subst_congr_varFinset
            intro w hw
            have hmem_av : w ∈ avoid := Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨z, hz, hw⟩)
            have hwx' : w ≠ x' := fun h => by rw [h] at hmem_av; exact hfr_fresh 0 hmem_av
            have hwy' : w ≠ y' := fun h => by rw [h] at hmem_av; exact hfr_fresh 1 hmem_av
            exact swapSubst_apply_other hwx' hwy' _ _
          rw [hid, Term.subst_var]
    let Γ' := Γ.image (·.subst η)
    let Δ' := Δ.image (·.subst η)
    refine ⟨.eqL Γ' Δ' x' y' (t.subst σ) (u.subst σ), rfl, rfl, ⟨rfl, hx'y', ?_, ?_⟩, ?_⟩
    · ext χ
      · simp only [Sequent.subst_ant, Finset.image_insert, BoundedFormula.eqTerm_subst,
          Finset.mem_insert, Finset.mem_image, Γ']
        constructor
        · rintro (rfl | ⟨_, ⟨φ₀, hφ₀, rfl⟩, rfl⟩)
          · exact Or.inl rfl
          · refine Or.inr ⟨φ₀.subst η, ⟨φ₀, hφ₀, rfl⟩, ?_⟩
            rw [BoundedFormula.subst_comp, BoundedFormula.subst_comp]
            exact BoundedFormula.subst_congr φ₀ fun z hz =>
              hη_comp_tu z (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨φ₀, hφ₀, hz⟩))
        · rintro (rfl | ⟨_, ⟨φ₀, hφ₀, rfl⟩, rfl⟩)
          · exact Or.inl rfl
          · refine Or.inr ⟨φ₀.subst (swapSubst x y t u), ⟨φ₀, hφ₀, rfl⟩, ?_⟩
            rw [BoundedFormula.subst_comp, BoundedFormula.subst_comp]
            exact BoundedFormula.subst_congr φ₀ fun z hz =>
              (hη_comp_tu z (Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨φ₀, hφ₀, hz⟩))).symm
      · simp only [Sequent.subst_suc, Finset.mem_image, Δ']
        constructor
        · rintro ⟨_, ⟨φ₀, hφ₀, rfl⟩, rfl⟩
          refine ⟨φ₀.subst η, ⟨φ₀, hφ₀, rfl⟩, ?_⟩
          rw [BoundedFormula.subst_comp, BoundedFormula.subst_comp]
          exact BoundedFormula.subst_congr φ₀ fun z hz =>
            hη_comp_tu z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨φ₀, hφ₀, hz⟩))
        · rintro ⟨_, ⟨φ₀, hφ₀, rfl⟩, rfl⟩
          refine ⟨φ₀.subst (swapSubst x y t u), ⟨φ₀, hφ₀, rfl⟩, ?_⟩
          rw [BoundedFormula.subst_comp, BoundedFormula.subst_comp]
          exact BoundedFormula.subst_congr φ₀ fun z hz =>
            (hη_comp_tu z (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨φ₀, hφ₀, hz⟩))).symm
    · dsimp only
      rw [hp0]
      ext χ
      · simp only [Sequent.subst_ant, Finset.mem_image, Γ']
        constructor
        · rintro ⟨_, ⟨φ₀, hφ₀, rfl⟩, rfl⟩
          refine ⟨φ₀.subst η, ⟨φ₀, hφ₀, rfl⟩, ?_⟩
          rw [BoundedFormula.subst_comp, BoundedFormula.subst_comp]
          exact BoundedFormula.subst_congr φ₀ fun z hz =>
            hη_comp_ut z (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨φ₀, hφ₀, hz⟩))
        · rintro ⟨_, ⟨φ₀, hφ₀, rfl⟩, rfl⟩
          refine ⟨φ₀.subst (swapSubst x y u t), ⟨φ₀, hφ₀, rfl⟩, ?_⟩
          rw [BoundedFormula.subst_comp, BoundedFormula.subst_comp]
          exact BoundedFormula.subst_congr φ₀ fun z hz =>
            (hη_comp_ut z (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨φ₀, hφ₀, hz⟩))).symm
      · simp only [Sequent.subst_suc, Finset.mem_image, Δ']
        constructor
        · rintro ⟨_, ⟨φ₀, hφ₀, rfl⟩, rfl⟩
          refine ⟨φ₀.subst η, ⟨φ₀, hφ₀, rfl⟩, ?_⟩
          rw [BoundedFormula.subst_comp, BoundedFormula.subst_comp]
          exact BoundedFormula.subst_congr φ₀ fun z hz =>
            hη_comp_ut z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨φ₀, hφ₀, hz⟩))
        · rintro ⟨_, ⟨φ₀, hφ₀, rfl⟩, rfl⟩
          refine ⟨φ₀.subst (swapSubst x y u t), ⟨φ₀, hφ₀, rfl⟩, ?_⟩
          rw [BoundedFormula.subst_comp, BoundedFormula.subst_comp]
          exact BoundedFormula.subst_congr φ₀ fun z hz =>
            (hη_comp_ut z (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨φ₀, hφ₀, hz⟩))).symm
    · rintro i a b prog ⟨hp, a₀, ha₀Γ, ha_eq, hb_eq, ha, hb⟩
      subst ha_eq; subst hb_eq
      refine ⟨hp, a₀.subst η, ?_, ?_, ?_, Sequent.subst_antIndAtoms_mem ha σ,
        Sequent.subst_antIndAtoms_mem hb σ⟩
      · rw [← BoundedFormula.ofIndAtom_subst]
        exact Finset.mem_image_of_mem _ ha₀Γ
      · rw [IndAtom.subst_comp, IndAtom.subst_comp]
        exact IndAtom.subst_congr a₀ fun z hz =>
          (hη_comp_tu z (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨Formula.ofIndAtom a₀, ha₀Γ,
              by rwa [BoundedFormula.ofIndAtom_fv]⟩))).symm
      · rw [IndAtom.subst_comp, IndAtom.subst_comp]
        exact IndAtom.subst_congr a₀ fun z hz =>
          (hη_comp_ut z (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨Formula.ofIndAtom a₀, ha₀Γ,
              by rwa [BoundedFormula.ofIndAtom_fv]⟩))).symm
  | eqR t =>
    rcases hval with ⟨rfl, heq⟩
    refine ⟨.eqR (t.subst σ), rfl, rfl, ⟨rfl, ?_⟩, fun i => i.elim0⟩
    rw [Sequent.subst_suc, ← BoundedFormula.eqTerm_subst]
    exact Finset.mem_image_of_mem _ heq
  | ul _ _ _ _ _ _ => exact absurd rfl hkind_nf.2.2.2
  | ur Γ Δ ρ us =>
    rcases hval with ⟨rfl, hρΦ, rfl, hprems⟩
    refine ⟨.ur (Γ.image (·.subst σ)) (Δ.image (·.subst σ)) ρ (fun k => (us k).subst σ),
      rfl, rfl, ⟨rfl, hρΦ, ?_, ?_⟩, triv_tr (.ur ..) (fun _ _ _ _ _ _ _ => Iff.rfl)⟩
    · ext χ
      · simp [Sequent.subst_ant]
      · simp only [Sequent.subst_suc, Finset.image_insert, BoundedFormula.ofIndAtom_subst]
        have hhead : (⟨ρ.headPred, ρ.instHeadArgs us⟩ : IndAtom S Var).subst σ =
            ⟨ρ.headPred, ρ.instHeadArgs fun k => (us k).subst σ⟩ := by
          rw [IndAtom.subst_mk]
          congr 1; funext j; exact Production.instHeadArgs_subst ρ us σ j
        rw [hhead]
    · intro i
      dsimp only
      rw [hprems i]
      ext χ
      · simp [Sequent.subst_ant]
      · simp [Sequent.subst_suc, urPremFormula_subst]

end Helpers

/-! ### Lemma 4: Substitution-Application Property for `CLKID^ω` / `LKID^ω` (`main.tex:641-682`) -/

section Lemma4

variable {S : FOLIDSignature.{u, v, w}} {Var : Type z} [DecidableEq Var] [Infinite Var]

/-- Concrete form of **Lemma 4** stated directly on `ValidCLKIDRule` / `CLKIDTraceStep`. -/
private theorem clkid_substApp_aux (Φ : IndDefSet S) :
    ∀ {r : CLKIDRule S Var} {concl : Sequent S Var} {n : ℕ} {prems : Fin n → Sequent S Var},
      r.asSubst = none → ValidCLKIDRule Φ r concl prems →
      ∀ {θ : Subst S.funcLang Var}, θ.IsAtomic →
        ∃ (r' : CLKIDRule S Var) (θs : Fin n → Subst S.funcLang Var),
          r'.kind = r.kind ∧ r'.asSubst = none ∧
          ValidCLKIDRule Φ r' (concl.subst θ) (fun i => (prems i).subst (θs i)) ∧
          (∀ i, PSClosure {θ} ((prems i).fv ∪ concl.fv) (θs i)) ∧
          (∀ i, ((prems i).subst (θs i)).fv ⊆ (concl.subst θ).fv ∪ (prems i).fv ∪ concl.fv) ∧
          (∀ (i : Fin n) (a b : IndAtom S Var) (prog : Bool),
            CLKIDTraceStep r concl prems i a b prog →
            CLKIDTraceStep r' (concl.subst θ) (fun j => (prems j).subst (θs j)) i
              (a.subst θ) (b.subst (θs i)) prog) := by
  classical
  intro r concl n prems has hval θ hθ
  -- Handle the 3 fresh-variable rules (`allR`, `exL`, `ul`) directly, and dispatch all 16
  -- remaining rules via `nonFresh_substApp_of_single` + `nonFresh_single_subst`.
  by_cases hnf : r.kind ≠ .allR ∧ r.kind ≠ .exL ∧ r.kind ≠ .ul
  · exact nonFresh_substApp_of_single (nonFresh_single_subst hval ⟨has, hnf⟩)
  cases r with
  | allR Γ Δ φ y =>
    rcases hval with ⟨rfl, rfl, hy, hp0⟩
    let concl₀ : Sequent S Var := ⟨Γ, insert (.all φ) Δ⟩
    have hprem_fv_sub : (prems ⟨0, by omega⟩).fv ⊆ concl₀.fv ∪ {y} := by
      intro x hx
      rw [hp0, Sequent.mem_fv_iff] at hx
      rcases hx with ⟨χ, hχ, hxχ⟩ | ⟨χ, hχ, hxχ⟩
      · exact Finset.mem_union_left _ ((Sequent.mem_fv_iff _ _).mpr (Or.inl ⟨χ, hχ, hxχ⟩))
      · rcases Finset.mem_insert.mp hχ with rfl | hχ'
        · rcases Finset.mem_union.mp (BoundedFormula.fv_instantiate_subset φ (.var y) hxχ) with
            h1 | h2
          · exact Finset.mem_union_left _ ((Sequent.mem_fv_iff _ _).mpr
              (Or.inr ⟨.all φ, Finset.mem_insert_self _ _, h1⟩))
          · simpa [Term.varFinset] using Finset.mem_union_right concl₀.fv h2
        · exact Finset.mem_union_left _ ((Sequent.mem_fv_iff _ _).mpr
            (Or.inr ⟨χ, Finset.mem_insert_of_mem hχ', hxχ⟩))
    by_cases hy_prem : y ∈ (prems ⟨0, by omega⟩).fv
    · have hunion : concl₀.fv ∪ {y} = (prems ⟨0, by omega⟩).fv ∪ concl₀.fv := by
        ext x; simp only [Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro (h | rfl)
          · exact Or.inr h
          · exact Or.inl hy_prem
        · rintro (h | h)
          · simpa using Finset.mem_union.mp (hprem_fv_sub h)
          · exact Or.inl h
      have hdisj : Disjoint concl₀.fv {y} := Finset.disjoint_singleton_right.mpr hy
      rcases exists_atomic_fresh_rename hθ concl₀.fv {y} hdisj with
        ⟨θ', hpsc, hA, f, hf_eq, hf_mem, _⟩
      let y' : Var := f y
      have hθ'y : θ' y = .var y' := hf_eq y (Finset.mem_singleton_self y)
      have hy'_mem : y' ∈ (concl₀.fv ∪ {y}) \ concl₀.fv.biUnion (fun a => (θ a).varFinset) :=
        hf_mem y (Finset.mem_singleton_self y)
      have hy'_fresh : y' ∉ (concl₀.subst θ).fv := by
        intro hmem
        rcases (Sequent.mem_fv_subst_iff concl₀ θ y').mp hmem with ⟨a, ha, hya⟩
        exact (Finset.mem_sdiff.mp hy'_mem).2 (Finset.mem_biUnion.mpr ⟨a, ha, hya⟩)
      have hΓ_eq : Γ.image (·.subst θ') = Γ.image (·.subst θ) := by
        ext χ; simp only [Finset.mem_image]
        constructor <;> rintro ⟨χ₀, hχ₀, rfl⟩ <;> refine ⟨χ₀, hχ₀, ?_⟩
        · exact (BoundedFormula.subst_congr χ₀ fun x hx =>
            hA x ((Sequent.mem_fv_iff _ _).mpr (Or.inl ⟨χ₀, hχ₀, hx⟩))).symm
        · exact BoundedFormula.subst_congr χ₀ fun x hx =>
            hA x ((Sequent.mem_fv_iff _ _).mpr (Or.inl ⟨χ₀, hχ₀, hx⟩))
      have hΔ_eq : Δ.image (·.subst θ') = Δ.image (·.subst θ) := by
        ext χ; simp only [Finset.mem_image]
        constructor <;> rintro ⟨χ₀, hχ₀, rfl⟩ <;> refine ⟨χ₀, hχ₀, ?_⟩
        · exact (BoundedFormula.subst_congr χ₀ fun x hx =>
            hA x ((Sequent.mem_fv_iff _ _).mpr
              (Or.inr ⟨χ₀, Finset.mem_insert_of_mem hχ₀, hx⟩))).symm
        · exact BoundedFormula.subst_congr χ₀ fun x hx =>
            hA x ((Sequent.mem_fv_iff _ _).mpr
              (Or.inr ⟨χ₀, Finset.mem_insert_of_mem hχ₀, hx⟩))
      have hφ_eq : φ.subst θ' = φ.subst θ :=
        BoundedFormula.subst_congr φ fun x hx =>
          hA x ((Sequent.mem_fv_iff _ _).mpr (Or.inr ⟨.all φ, Finset.mem_insert_self _ _, hx⟩))
      refine ⟨.allR (Γ.image (·.subst θ)) (Δ.image (·.subst θ)) (φ.subst θ) y',
        fun _ => θ', rfl, rfl, ⟨rfl, ?_, hy'_fresh, ?_⟩, ?_, ?_, ?_⟩
      · ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
      · dsimp only
        rw [hp0]
        ext χ
        · simp [Sequent.subst_ant, hΓ_eq]
        · simp [Sequent.subst_suc, hΔ_eq, BoundedFormula.instantiate_subst, hφ_eq, hθ'y]
      · intro i
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hi; rwa [← hunion]
      · intro i x hx
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hi
        rcases (Sequent.mem_fv_subst_iff (prems ⟨0, by omega⟩) θ' x).mp hx with ⟨a, ha, hxa⟩
        rcases Finset.mem_union.mp (hprem_fv_sub ha) with haC | hay
        · rw [hA a haC] at hxa
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            ((Sequent.mem_fv_subst_iff concl₀ θ x).mpr ⟨a, haC, hxa⟩))
        · rw [Finset.mem_singleton.mp hay, hθ'y] at hxa
          simp only [Term.varFinset, Finset.mem_singleton] at hxa
          subst hxa
          have hy'u := (Finset.mem_sdiff.mp hy'_mem).1
          rw [hunion] at hy'u
          rcases Finset.mem_union.mp hy'u with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
          · exact Finset.mem_union_right _ h2
      · intro i a b prog ⟨hp, rfl, ha, hb⟩
        have ha_eq : a.subst θ' = a.subst θ :=
          IndAtom.subst_congr a fun x hx =>
            hA x ((Sequent.mem_fv_iff _ _).mpr
              (Or.inl ⟨Formula.ofIndAtom a, (Sequent.mem_antIndAtoms_iff _ _).mp ha,
                by rwa [BoundedFormula.ofIndAtom_fv]⟩))
        exact ⟨hp, ha_eq.symm, Sequent.subst_antIndAtoms_mem ha θ,
          Sequent.subst_antIndAtoms_mem hb θ'⟩
    · -- Dummy bound variable: `y ∉ (prems 0).fv`, so `θ` itself works and we pick any fresh `y'`.
      have hprem_sub_concl : (prems ⟨0, by omega⟩).fv ⊆ concl₀.fv := by
        intro x hx
        rcases Finset.mem_union.mp (hprem_fv_sub hx) with hc | hxy
        · exact hc
        · exact absurd (Finset.mem_singleton.mp hxy ▸ hx) hy_prem
      have hy_inst : y ∉ (φ.instantiate (.var y)).fv := by
        intro hm
        apply hy_prem
        rw [hp0, Sequent.mem_fv_iff]
        exact Or.inr ⟨φ.instantiate (.var y), Finset.mem_insert_self _ _, hm⟩
      obtain ⟨y', hy'_fresh⟩ := Infinite.exists_notMem_finset (concl₀.subst θ).fv
      refine ⟨.allR (Γ.image (·.subst θ)) (Δ.image (·.subst θ)) (φ.subst θ) y',
        fun _ => θ, rfl, rfl, ⟨rfl, ?_, hy'_fresh, ?_⟩, ?_, ?_, ?_⟩
      · ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
      · dsimp only
        rw [hp0]
        ext χ
        · simp [Sequent.subst_ant]
        · simp only [Sequent.subst_suc, Finset.image_insert, BoundedFormula.instantiate_subst]
          have hindep : (φ.subst θ).instantiate ((Term.var y).subst θ) =
              (φ.subst θ).instantiate (.var y') :=
            BoundedFormula.instantiate_subst_indep φ hy_inst θ _ _
          rw [hindep]
      · intro i; exact .base rfl
      · intro i x hx
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hi
        rcases (Sequent.mem_fv_subst_iff (prems ⟨0, by omega⟩) θ x).mp hx with ⟨a, ha, hxa⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          ((Sequent.mem_fv_subst_iff concl₀ θ x).mpr ⟨a, hprem_sub_concl ha, hxa⟩))
      · intro i a b prog ⟨hp, rfl, ha, hb⟩
        exact ⟨hp, rfl, Sequent.subst_antIndAtoms_mem ha θ, Sequent.subst_antIndAtoms_mem hb θ⟩
  | exL Γ Δ φ y =>
    rcases hval with ⟨rfl, rfl, hy, hp0⟩
    let concl₀ : Sequent S Var := ⟨insert (.ex φ) Γ, Δ⟩
    have hprem_fv_sub : (prems ⟨0, by omega⟩).fv ⊆ concl₀.fv ∪ {y} := by
      intro x hx
      rw [hp0, Sequent.mem_fv_iff] at hx
      rcases hx with ⟨χ, hχ, hxχ⟩ | ⟨χ, hχ, hxχ⟩
      · rcases Finset.mem_insert.mp hχ with rfl | hχ'
        · rcases Finset.mem_union.mp (BoundedFormula.fv_instantiate_subset φ (.var y) hxχ) with
            h1 | h2
          · exact Finset.mem_union_left _ ((Sequent.mem_fv_iff _ _).mpr
              (Or.inl ⟨.ex φ, Finset.mem_insert_self _ _, h1⟩))
          · simpa [Term.varFinset] using Finset.mem_union_right concl₀.fv h2
        · exact Finset.mem_union_left _ ((Sequent.mem_fv_iff _ _).mpr
            (Or.inl ⟨χ, Finset.mem_insert_of_mem hχ', hxχ⟩))
      · exact Finset.mem_union_left _ ((Sequent.mem_fv_iff _ _).mpr (Or.inr ⟨χ, hχ, hxχ⟩))
    by_cases hy_prem : y ∈ (prems ⟨0, by omega⟩).fv
    · have hunion : concl₀.fv ∪ {y} = (prems ⟨0, by omega⟩).fv ∪ concl₀.fv := by
        ext x; simp only [Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro (h | rfl)
          · exact Or.inr h
          · exact Or.inl hy_prem
        · rintro (h | h)
          · simpa using Finset.mem_union.mp (hprem_fv_sub h)
          · exact Or.inl h
      have hdisj : Disjoint concl₀.fv {y} := Finset.disjoint_singleton_right.mpr hy
      rcases exists_atomic_fresh_rename hθ concl₀.fv {y} hdisj with
        ⟨θ', hpsc, hA, f, hf_eq, hf_mem, _⟩
      let y' : Var := f y
      have hθ'y : θ' y = .var y' := hf_eq y (Finset.mem_singleton_self y)
      have hy'_mem : y' ∈ (concl₀.fv ∪ {y}) \ concl₀.fv.biUnion (fun a => (θ a).varFinset) :=
        hf_mem y (Finset.mem_singleton_self y)
      have hy'_fresh : y' ∉ (concl₀.subst θ).fv := by
        intro hmem
        rcases (Sequent.mem_fv_subst_iff concl₀ θ y').mp hmem with ⟨a, ha, hya⟩
        exact (Finset.mem_sdiff.mp hy'_mem).2 (Finset.mem_biUnion.mpr ⟨a, ha, hya⟩)
      have hΓ_eq : Γ.image (·.subst θ') = Γ.image (·.subst θ) := by
        ext χ; simp only [Finset.mem_image]
        constructor <;> rintro ⟨χ₀, hχ₀, rfl⟩ <;> refine ⟨χ₀, hχ₀, ?_⟩
        · exact (BoundedFormula.subst_congr χ₀ fun x hx =>
            hA x ((Sequent.mem_fv_iff _ _).mpr
              (Or.inl ⟨χ₀, Finset.mem_insert_of_mem hχ₀, hx⟩))).symm
        · exact BoundedFormula.subst_congr χ₀ fun x hx =>
            hA x ((Sequent.mem_fv_iff _ _).mpr
              (Or.inl ⟨χ₀, Finset.mem_insert_of_mem hχ₀, hx⟩))
      have hΔ_eq : Δ.image (·.subst θ') = Δ.image (·.subst θ) := by
        ext χ; simp only [Finset.mem_image]
        constructor <;> rintro ⟨χ₀, hχ₀, rfl⟩ <;> refine ⟨χ₀, hχ₀, ?_⟩
        · exact (BoundedFormula.subst_congr χ₀ fun x hx =>
            hA x ((Sequent.mem_fv_iff _ _).mpr (Or.inr ⟨χ₀, hχ₀, hx⟩))).symm
        · exact BoundedFormula.subst_congr χ₀ fun x hx =>
            hA x ((Sequent.mem_fv_iff _ _).mpr (Or.inr ⟨χ₀, hχ₀, hx⟩))
      have hφ_eq : φ.subst θ' = φ.subst θ :=
        BoundedFormula.subst_congr φ fun x hx =>
          hA x ((Sequent.mem_fv_iff _ _).mpr (Or.inl ⟨.ex φ, Finset.mem_insert_self _ _, hx⟩))
      refine ⟨.exL (Γ.image (·.subst θ)) (Δ.image (·.subst θ)) (φ.subst θ) y',
        fun _ => θ', rfl, rfl, ⟨rfl, ?_, hy'_fresh, ?_⟩, ?_, ?_, ?_⟩
      · ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
      · dsimp only
        rw [hp0]
        ext χ
        · simp [Sequent.subst_ant, hΓ_eq, BoundedFormula.instantiate_subst, hφ_eq, hθ'y]
        · simp [Sequent.subst_suc, hΔ_eq]
      · intro i
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hi; rwa [← hunion]
      · intro i x hx
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hi
        rcases (Sequent.mem_fv_subst_iff (prems ⟨0, by omega⟩) θ' x).mp hx with ⟨a, ha, hxa⟩
        rcases Finset.mem_union.mp (hprem_fv_sub ha) with haC | hay
        · rw [hA a haC] at hxa
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            ((Sequent.mem_fv_subst_iff concl₀ θ x).mpr ⟨a, haC, hxa⟩))
        · rw [Finset.mem_singleton.mp hay, hθ'y] at hxa
          simp only [Term.varFinset, Finset.mem_singleton] at hxa
          subst hxa
          have hy'u := (Finset.mem_sdiff.mp hy'_mem).1
          rw [hunion] at hy'u
          rcases Finset.mem_union.mp hy'u with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
          · exact Finset.mem_union_right _ h2
      · intro i a b prog ⟨hp, rfl, ha, hb⟩
        have ha_eq : a.subst θ' = a.subst θ :=
          IndAtom.subst_congr a fun x hx =>
            hA x ((Sequent.mem_fv_iff _ _).mpr
              (Or.inl ⟨Formula.ofIndAtom a, (Sequent.mem_antIndAtoms_iff _ _).mp ha,
                by rwa [BoundedFormula.ofIndAtom_fv]⟩))
        exact ⟨hp, ha_eq.symm, Sequent.subst_antIndAtoms_mem ha θ,
          Sequent.subst_antIndAtoms_mem hb θ'⟩
    · have hprem_sub_concl : (prems ⟨0, by omega⟩).fv ⊆ concl₀.fv := by
        intro x hx
        rcases Finset.mem_union.mp (hprem_fv_sub hx) with hc | hxy
        · exact hc
        · exact absurd (Finset.mem_singleton.mp hxy ▸ hx) hy_prem
      have hy_inst : y ∉ (φ.instantiate (.var y)).fv := by
        intro hm
        apply hy_prem
        rw [hp0, Sequent.mem_fv_iff]
        exact Or.inl ⟨φ.instantiate (.var y), Finset.mem_insert_self _ _, hm⟩
      obtain ⟨y', hy'_fresh⟩ := Infinite.exists_notMem_finset (concl₀.subst θ).fv
      refine ⟨.exL (Γ.image (·.subst θ)) (Δ.image (·.subst θ)) (φ.subst θ) y',
        fun _ => θ, rfl, rfl, ⟨rfl, ?_, hy'_fresh, ?_⟩, ?_, ?_, ?_⟩
      · ext χ <;> simp [Sequent.subst_ant, Sequent.subst_suc]
      · dsimp only
        rw [hp0]
        ext χ
        · simp only [Sequent.subst_ant, Finset.image_insert, BoundedFormula.instantiate_subst]
          have hindep : (φ.subst θ).instantiate ((Term.var y).subst θ) =
              (φ.subst θ).instantiate (.var y') :=
            BoundedFormula.instantiate_subst_indep φ hy_inst θ _ _
          rw [hindep]
        · simp [Sequent.subst_suc]
      · intro i; exact .base rfl
      · intro i x hx
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hi
        rcases (Sequent.mem_fv_subst_iff (prems ⟨0, by omega⟩) θ x).mp hx with ⟨a, ha, hxa⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          ((Sequent.mem_fv_subst_iff concl₀ θ x).mpr ⟨a, hprem_sub_concl ha, hxa⟩))
      · intro i a b prog ⟨hp, rfl, ha, hb⟩
        exact ⟨hp, rfl, Sequent.subst_antIndAtoms_mem ha θ, Sequent.subst_antIndAtoms_mem hb θ⟩
  | ul Γ Δ P u prods ys =>
    rcases hval with ⟨rfl, rfl, hnodup, hprods, hcases⟩
    let concl₀ : Sequent S Var := ⟨insert (Formula.ofIndAtom ⟨P, u⟩) Γ, Δ⟩
    -- Build `(θ_i, ys'_i)` independently for each case distinction `i : Fin prods.length`.
    have hcase_build : ∀ i : Fin prods.length,
        ∃ (θi : Subst S.funcLang Var) (ysi' : Fin (prods[i.val]).numVars → Var),
          PSClosure {θ} ((prems i).fv ∪ concl₀.fv) θi ∧
          (∀ x ∈ concl₀.fv, θi x = θ x) ∧
          (((prems i).subst θi).fv ⊆ (concl₀.subst θ).fv ∪ (prems i).fv ∪ concl₀.fv) ∧
          Function.Injective ysi' ∧
          (∀ k, ysi' k ∉ (concl₀.subst θ).fv) ∧
          (∃ hP : (prods[i.val]).headPred = P,
            (prems i).subst θi =
              ⟨ulCaseAnt (Γ.image (·.subst θ)) (prods[i.val])
                (fun j => (u (hP ▸ j)).subst θ) ysi',
              Δ.image (·.subst θ)⟩) ∧
          (∀ b, b ∈ (prods[i.val]).instIndPremsAtoms (fun k => .var (ys i k)) →
            b.subst θi ∈ (prods[i.val]).instIndPremsAtoms (fun k => .var (ysi' k))) := by
      intro i
      rcases hcases i with ⟨hPi, hinj, hfresh, hprem⟩
      let ρ := prods[i.val]
      let B : Finset Var := (Finset.univ.image (ys i)).filter (· ∈ (prems i).fv)
      have hdisj : Disjoint concl₀.fv B := by
        rw [Finset.disjoint_left]
        intro x hxC hxB
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hxB).1 with ⟨k, _, rfl⟩
        exact hfresh k hxC
      have hprem_fv_sub : (prems i).fv ⊆ concl₀.fv ∪ B := by
        intro x hx
        by_cases hC : x ∈ concl₀.fv
        · exact Finset.mem_union_left _ hC
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hx⟩)
          rw [hprem, Sequent.mem_fv_iff] at hx
          rcases hx with ⟨χ, hχ, hxχ⟩ | ⟨χ, hχ, hxχ⟩
          · rw [mem_ulCaseAnt_iff] at hχ
            rcases hχ with hΓ | heqs | hords | hinds
            · exact absurd ((Sequent.mem_fv_iff _ _).mpr
                (Or.inl ⟨χ, Finset.mem_insert_of_mem hΓ, hxχ⟩)) hC
            · rcases (Production.mem_ulEqFormulas_iff ..).mp heqs with ⟨j, rfl⟩
              rw [BoundedFormula.eqTerm_fv, Finset.mem_union] at hxχ
              rcases hxχ with hxu | hxt
              · exfalso; apply hC; rw [Sequent.mem_fv_iff]
                refine Or.inl ⟨Formula.ofIndAtom ⟨P, u⟩, Finset.mem_insert_self _ _, ?_⟩
                rw [BoundedFormula.ofIndAtom_fv, IndAtom.mem_fv_iff]
                dsimp only
                exact ⟨hPi ▸ j, hxu⟩
              · rw [Production.instHeadArgs_apply, varFinset_subst_eq, Finset.mem_biUnion] at hxt
                rcases hxt with ⟨k, _, hxk⟩
                simp only [Term.varFinset, Finset.mem_singleton] at hxk
                subst hxk
                exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
            · rcases (Production.mem_instOrdPrems_iff ..).mp hords with ⟨q, _, rfl⟩
              rw [BoundedFormula.ofOrdAtom_fv] at hxχ
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, varFinset_subst_eq] at hxχ
              rcases hxχ with ⟨_, k, _, hxk⟩
              simp only [Term.varFinset, Finset.mem_singleton] at hxk
              subst hxk
              exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
            · rcases (Production.mem_instIndPrems_iff ..).mp hinds with ⟨a, ha, rfl⟩
              rcases (Production.mem_instIndPremsAtoms_iff ..).mp ha with ⟨p, _, rfl⟩
              rw [BoundedFormula.ofIndAtom_fv, IndAtom.mem_fv_iff] at hxχ
              simp only [varFinset_subst_eq, Finset.mem_biUnion] at hxχ
              rcases hxχ with ⟨_, k, _, hxk⟩
              simp only [Term.varFinset, Finset.mem_singleton] at hxk
              subst hxk
              exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
          · exact absurd ((Sequent.mem_fv_iff concl₀ x).mpr (Or.inr ⟨χ, hχ, hxχ⟩)) hC
      have hunion : concl₀.fv ∪ B = (prems i).fv ∪ concl₀.fv := by
        ext x; simp only [Finset.mem_union]
        constructor
        · rintro (h | h)
          · exact Or.inr h
          · exact Or.inl (Finset.mem_filter.mp h).2
        · rintro (h | h)
          · exact Finset.mem_union.mp (hprem_fv_sub h)
          · exact Or.inl h
      rcases exists_atomic_fresh_rename hθ concl₀.fv B hdisj with
        ⟨θi, hpsc, hA, f, hf_eq, hf_mem, hf_inj⟩
      -- Pick fresh distinct variables for dummy indices `k` where `ys i k ∉ B`.
      let avoidDummy : Finset Var := (concl₀.subst θ).fv ∪ B.image f
      rcases exists_fresh_fin avoidDummy ρ.numVars with ⟨dfr, hdfr_inj, hdfr_fresh⟩
      let ysi' : Fin ρ.numVars → Var := fun k =>
        if ys i k ∈ B then f (ys i k) else dfr k
      have hysi'_inj : Function.Injective ysi' := by
        intro k₁ k₂ heq
        dsimp only [ysi'] at heq
        by_cases h1 : ys i k₁ ∈ B <;> by_cases h2 : ys i k₂ ∈ B
        · simp only [h1, h2, ↓reduceIte] at heq
          exact hinj (hf_inj h1 h2 heq)
        · simp only [h1, h2, ↓reduceIte] at heq
          exfalso
          exact hdfr_fresh k₂ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨ys i k₁, h1, heq⟩))
        · simp only [h1, h2, ↓reduceIte] at heq
          exfalso
          exact hdfr_fresh k₁ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨ys i k₂, h2, heq.symm⟩))
        · simp only [h1, h2, ↓reduceIte] at heq
          exact hdfr_inj heq
      have hysi'_fresh : ∀ k, ysi' k ∉ (concl₀.subst θ).fv := by
        intro k
        dsimp only [ysi']
        split_ifs with hk
        · intro hmem
          rcases (Sequent.mem_fv_subst_iff concl₀ θ (f (ys i k))).mp hmem with ⟨a, ha, hfa⟩
          exact (Finset.mem_sdiff.mp (hf_mem (ys i k) hk)).2
            (Finset.mem_biUnion.mpr ⟨a, ha, hfa⟩)
        · exact fun hmem => hdfr_fresh k (Finset.mem_union_left _ hmem)
      have hterm_ys : ∀ (t : S.funcLang.Term (Fin ρ.numVars)),
          (∀ k ∈ t.varFinset, ys i k ∈ (prems i).fv) →
          (t.subst fun k => .var (ys i k)).subst θi = t.subst fun k => .var (ysi' k) := by
        intro t ht
        rw [Term.subst_subst]
        apply subst_congr_varFinset
        intro k hk
        have hkB : ys i k ∈ B :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), ht k hk⟩
        simp only [Term.subst, ysi', hkB, ↓reduceIte]
        exact hf_eq (ys i k) hkB
      have hΓ_eq : Γ.image (·.subst θi) = Γ.image (·.subst θ) := by
        ext χ; simp only [Finset.mem_image]
        constructor <;> rintro ⟨χ₀, hχ₀, rfl⟩ <;> refine ⟨χ₀, hχ₀, ?_⟩
        · exact (BoundedFormula.subst_congr χ₀ fun x hx =>
            hA x ((Sequent.mem_fv_iff _ _).mpr
              (Or.inl ⟨χ₀, Finset.mem_insert_of_mem hχ₀, hx⟩))).symm
        · exact BoundedFormula.subst_congr χ₀ fun x hx =>
            hA x ((Sequent.mem_fv_iff _ _).mpr
              (Or.inl ⟨χ₀, Finset.mem_insert_of_mem hχ₀, hx⟩))
      have hΔ_eq : Δ.image (·.subst θi) = Δ.image (·.subst θ) := by
        ext χ; simp only [Finset.mem_image]
        constructor <;> rintro ⟨χ₀, hχ₀, rfl⟩ <;> refine ⟨χ₀, hχ₀, ?_⟩
        · exact (BoundedFormula.subst_congr χ₀ fun x hx =>
            hA x ((Sequent.mem_fv_iff _ _).mpr (Or.inr ⟨χ₀, hχ₀, hx⟩))).symm
        · exact BoundedFormula.subst_congr χ₀ fun x hx =>
            hA x ((Sequent.mem_fv_iff _ _).mpr (Or.inr ⟨χ₀, hχ₀, hx⟩))
      have hu_eq : ∀ j : Fin (S.indArity ρ.headPred),
          (u (hPi ▸ j)).subst θi = (u (hPi ▸ j)).subst θ := by
        intro j
        apply subst_congr_varFinset
        intro x hx
        apply hA x
        rw [Sequent.mem_fv_iff]
        refine Or.inl ⟨Formula.ofIndAtom ⟨P, u⟩, Finset.mem_insert_self _ _, ?_⟩
        rw [BoundedFormula.ofIndAtom_fv, IndAtom.mem_fv_iff]
        dsimp only
        exact ⟨hPi ▸ j, hx⟩
      have hhead_ys : ∀ j : Fin (S.indArity ρ.headPred),
          (ρ.instHeadArgs (fun k => .var (ys i k)) j).subst θi =
            ρ.instHeadArgs (fun k => .var (ysi' k)) j := by
        intro j
        rw [Production.instHeadArgs_apply, Production.instHeadArgs_apply]
        apply hterm_ys
        intro k hk
        rw [hprem, Sequent.mem_fv_iff]
        refine Or.inl ⟨Formula.eqTerm (u (hPi ▸ j)) (ρ.instHeadArgs (fun m => .var (ys i m)) j),
          ?_, ?_⟩
        · rw [mem_ulCaseAnt_iff]
          exact Or.inr (Or.inl ((Production.mem_ulEqFormulas_iff ..).mpr ⟨j, rfl⟩))
        · rw [BoundedFormula.eqTerm_fv]
          refine Finset.mem_union_right _ ?_
          rw [Production.instHeadArgs_apply, varFinset_subst_eq]
          exact Finset.mem_biUnion.mpr ⟨k, hk, by simp [Term.varFinset]⟩
      have hord_ys : ∀ q ∈ ρ.ordPrems,
          (Formula.ofOrdAtom ⟨q.pred, fun j => (q.args j).subst fun k => .var (ys i k)⟩).subst θi =
            Formula.ofOrdAtom ⟨q.pred, fun j => (q.args j).subst fun k => .var (ysi' k)⟩ := by
        intro q hq
        rw [BoundedFormula.ofOrdAtom_subst]
        congr 1; congr 1
        funext j
        apply hterm_ys
        intro k hk
        rw [hprem, Sequent.mem_fv_iff]
        refine Or.inl ⟨Formula.ofOrdAtom ⟨q.pred, fun j' =>
            (q.args j').subst fun m => .var (ys i m)⟩, ?_, ?_⟩
        · rw [mem_ulCaseAnt_iff]
          exact Or.inr (Or.inr (Or.inl ((Production.mem_instOrdPrems_iff ..).mpr ⟨q, hq, rfl⟩)))
        · rw [BoundedFormula.ofOrdAtom_fv]
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, varFinset_subst_eq]
          exact ⟨j, k, hk, by simp [Term.varFinset]⟩
      have hind_atom_ys : ∀ p ∈ ρ.indPrems,
          (⟨p.pred, fun j => (p.args j).subst fun k => .var (ys i k)⟩ : IndAtom S Var).subst θi =
            ⟨p.pred, fun j => (p.args j).subst fun k => .var (ysi' k)⟩ := by
        intro p hp
        rw [IndAtom.subst_mk]
        congr 1; funext j
        apply hterm_ys
        intro k hk
        rw [hprem, Sequent.mem_fv_iff]
        refine Or.inl ⟨Formula.ofIndAtom ⟨p.pred, fun j' =>
            (p.args j').subst fun m => .var (ys i m)⟩, ?_, ?_⟩
        · rw [mem_ulCaseAnt_iff]
          exact Or.inr (Or.inr (Or.inr ((Production.mem_instIndPrems_iff ..).mpr
            ⟨_, (Production.mem_instIndPremsAtoms_iff ..).mpr ⟨p, hp, rfl⟩, rfl⟩)))
        · rw [BoundedFormula.ofIndAtom_fv, IndAtom.mem_fv_iff]
          simp only [varFinset_subst_eq, Finset.mem_biUnion]
          exact ⟨j, k, hk, by simp [Term.varFinset]⟩
      refine ⟨θi, ysi', by rwa [← hunion], hA, ?_, hysi'_inj, hysi'_fresh, ⟨hPi, ?_⟩, ?_⟩
      · intro x hx
        rcases (Sequent.mem_fv_subst_iff (prems i) θi x).mp hx with ⟨a, ha, hxa⟩
        rcases Finset.mem_union.mp (hprem_fv_sub ha) with haC | haB
        · rw [hA a haC] at hxa
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            ((Sequent.mem_fv_subst_iff concl₀ θ x).mpr ⟨a, haC, hxa⟩))
        · rw [hf_eq a haB] at hxa
          simp only [Term.varFinset, Finset.mem_singleton] at hxa
          subst hxa
          have hfa_u := (Finset.mem_sdiff.mp (hf_mem a haB)).1
          rw [hunion] at hfa_u
          rcases Finset.mem_union.mp hfa_u with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
          · exact Finset.mem_union_right _ h2
      · ext χ
        · simp only [Sequent.subst_ant, hprem, Finset.mem_image, mem_ulCaseAnt_iff]
          have hΓ_mem : (∃ a ∈ Γ, a.subst θi = χ) ↔ ∃ a ∈ Γ, a.subst θ = χ := by
            rw [← Finset.mem_image, hΓ_eq, Finset.mem_image]
          have heq_img :
              (∃ a, a ∈ ρ.ulEqFormulas (fun j => u (hPi ▸ j)) (ys i) ∧ a.subst θi = χ) ↔
                χ ∈ ρ.ulEqFormulas (fun j => (u (hPi ▸ j)).subst θ) ysi' := by
            simp only [Production.mem_ulEqFormulas_iff]
            constructor
            · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
              exact ⟨j, by rw [BoundedFormula.eqTerm_subst, hu_eq j, hhead_ys j]⟩
            · rintro ⟨j, rfl⟩
              exact ⟨Formula.eqTerm (u (hPi ▸ j)) (ρ.instHeadArgs (fun k => .var (ys i k)) j),
                ⟨j, rfl⟩, by rw [BoundedFormula.eqTerm_subst, hu_eq j, hhead_ys j]⟩
          have hord_img :
              (∃ a, a ∈ ρ.instOrdPrems (fun k => .var (ys i k)) ∧ a.subst θi = χ) ↔
                χ ∈ ρ.instOrdPrems (fun k => .var (ysi' k)) := by
            simp only [Production.mem_instOrdPrems_iff]
            constructor
            · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
              exact ⟨q, hq, hord_ys q hq⟩
            · rintro ⟨q, hq, rfl⟩
              exact ⟨_, ⟨q, hq, rfl⟩, hord_ys q hq⟩
          have hind_img :
              (∃ a, a ∈ ρ.instIndPrems (fun k => .var (ys i k)) ∧ a.subst θi = χ) ↔
                χ ∈ ρ.instIndPrems (fun k => .var (ysi' k)) := by
            simp only [Production.mem_instIndPrems_iff, Production.mem_instIndPremsAtoms_iff]
            constructor
            · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
              exact ⟨_, ⟨p, hp, rfl⟩, by rw [BoundedFormula.ofIndAtom_subst, hind_atom_ys p hp]⟩
            · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
              exact ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩,
                by rw [BoundedFormula.ofIndAtom_subst, hind_atom_ys p hp]⟩
          rw [← hΓ_mem, ← heq_img, ← hord_img, ← hind_img]
          constructor
          · rintro ⟨a, h | h | h | h, rfl⟩
            · exact Or.inl ⟨a, h, rfl⟩
            · exact Or.inr (Or.inl ⟨a, h, rfl⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨a, h, rfl⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨a, h, rfl⟩))
          · rintro (⟨a, h, rfl⟩ | ⟨a, h, rfl⟩ | ⟨a, h, rfl⟩ | ⟨a, h, rfl⟩)
            · exact ⟨a, Or.inl h, rfl⟩
            · exact ⟨a, Or.inr (Or.inl h), rfl⟩
            · exact ⟨a, Or.inr (Or.inr (Or.inl h)), rfl⟩
            · exact ⟨a, Or.inr (Or.inr (Or.inr h)), rfl⟩
        · simp only [Sequent.subst_suc, hprem, hΔ_eq]
      · intro b hb
        rcases (Production.mem_instIndPremsAtoms_iff ..).mp hb with ⟨p, hp, rfl⟩
        rw [hind_atom_ys p hp]
        exact (Production.mem_instIndPremsAtoms_iff ..).mpr ⟨p, hp, rfl⟩
    let θs : Fin prods.length → Subst S.funcLang Var := fun i => Classical.choose (hcase_build i)
    let ys' : (i : Fin prods.length) → Fin (prods[i.val]).numVars → Var :=
      fun i => Classical.choose (Classical.choose_spec (hcase_build i))
    have hspec : ∀ i,
        PSClosure {θ} ((prems i).fv ∪ concl₀.fv) (θs i) ∧
        (∀ x ∈ concl₀.fv, θs i x = θ x) ∧
        (((prems i).subst (θs i)).fv ⊆ (concl₀.subst θ).fv ∪ (prems i).fv ∪ concl₀.fv) ∧
        Function.Injective (ys' i) ∧
        (∀ k, ys' i k ∉ (concl₀.subst θ).fv) ∧
        (∃ hP : (prods[i.val]).headPred = P,
          (prems i).subst (θs i) =
            ⟨ulCaseAnt (Γ.image (·.subst θ)) (prods[i.val])
              (fun j => (u (hP ▸ j)).subst θ) (ys' i),
            Δ.image (·.subst θ)⟩) ∧
        (∀ b, b ∈ (prods[i.val]).instIndPremsAtoms (fun k => .var (ys i k)) →
          b.subst (θs i) ∈ (prods[i.val]).instIndPremsAtoms (fun k => .var (ys' i k))) :=
      fun i => Classical.choose_spec (Classical.choose_spec (hcase_build i))
    refine ⟨.ul (Γ.image (·.subst θ)) (Δ.image (·.subst θ)) P (fun j => (u j).subst θ) prods ys',
      θs, rfl, rfl, ⟨rfl, ?_, hnodup, hprods, ?_⟩,
      fun i => (hspec i).1, fun i => (hspec i).2.2.1, ?_⟩
    · ext χ
      · simp only [Sequent.subst_ant, Finset.image_insert, BoundedFormula.ofIndAtom_subst,
          IndAtom.subst_mk]
      · simp [Sequent.subst_suc]
    · intro i
      rcases (hspec i).2.2.2.2.2.1 with ⟨hP, hprem_eq⟩
      exact ⟨hP, (hspec i).2.2.2.1, (hspec i).2.2.2.2.1, hprem_eq⟩
    · intro i a b prog htr
      rcases htr with ⟨hp, rfl, haΓ, ha, hb⟩ | ⟨hp, ha_eq, ha, hb, _, hb_mem⟩
      · left
        have ha_eq : a.subst (θs i) = a.subst θ :=
          IndAtom.subst_congr a fun x hx =>
            (hspec i).2.1 x ((Sequent.mem_fv_iff _ _).mpr
              (Or.inl ⟨Formula.ofIndAtom a, Finset.mem_insert_of_mem haΓ,
                by rwa [BoundedFormula.ofIndAtom_fv]⟩))
        refine ⟨hp, ha_eq.symm, ?_, Sequent.subst_antIndAtoms_mem ha θ,
          Sequent.subst_antIndAtoms_mem hb (θs i)⟩
        rw [← BoundedFormula.ofIndAtom_subst]
        exact Finset.mem_image_of_mem _ haΓ
      · subst ha_eq
        right
        exact ⟨hp, rfl, Sequent.subst_antIndAtoms_mem ha θ,
          Sequent.subst_antIndAtoms_mem hb (θs i), i.isLt,
          (hspec i).2.2.2.2.2.2 b hb_mem⟩
  | _ =>
    exfalso
    exact hnf ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩

/-- **Lemma 4** (`lemm: subst-app property`, `main.tex:641-682`):
The proof systems `CLKID^ω` and `LKID^ω` (`clkidSystem Φ`) satisfy the atomic
substitution-application property. -/
theorem clkid_satisfiesSubstApp (Φ : IndDefSet S) :
    (clkidSystem (Var := Var) Φ).SatisfiesSubstApp := by
  rw [CyclicSystem.satisfiesSubstApp_iff]
  intro r concl n prems has hval θ hθ
  exact clkid_substApp_aux Φ has hval hθ

end Lemma4

/-! ### Remark Counterexample: Failure for Composite Substitutions (`main.tex:685-695`) -/

section CompositeRemark

/-- Inductive predicate symbols `N`, `E`, `O` for the Remark after Lemma 4 (`main.tex:685-695`). -/
inductive RemarkPred where
  | N
  | E
  | O
  deriving DecidableEq

/-- Signature for the Remark after Lemma 4 (`main.tex:685-695`): nullary `0`, unary `s`, binary `f`,
and three unary inductive predicates `N`, `E`, `O`. -/
@[expose]
def remarkSig : FOLIDSignature.{0, 0, 0} where
  Func
    | 0 => Unit
    | 1 => Unit
    | 2 => Unit
    | _ => PEmpty
  OrdPred := PEmpty
  ordArity := PEmpty.elim
  IndPred := RemarkPred
  indArity _ := 1

private def remarkZero : remarkSig.funcLang.Term ℕ := .func (l := 0) () Fin.elim0
private def remarkSucc (t : remarkSig.funcLang.Term ℕ) : remarkSig.funcLang.Term ℕ :=
  .func (l := 1) () ![t]
private def remarkBin (t u : remarkSig.funcLang.Term ℕ) : remarkSig.funcLang.Term ℕ :=
  .func (l := 2) () ![t, u]

/-- Production `O(s(x)) ← E(x)` used in the Remark after Lemma 4 (`main.tex:685-695`). -/
@[expose]
def remarkProdO : Production remarkSig where
  numVars := 1
  headPred := RemarkPred.O
  headArgs := ![.func (l := 1) () ![.var 0]]
  ordPrems := []
  indPrems := [⟨RemarkPred.E, ![.var 0]⟩]

/-- Inductive definition set `{O(s(x)) ← E(x)}` for the Remark after Lemma 4
(`main.tex:685-695`). -/
@[expose]
def remarkPhi : IndDefSet remarkSig := {remarkProdO}

/-- **Remark after Lemma 4** (`main.tex:685-695`):
The substitution-application property does NOT hold in general for composite substitutions.
Specifically, for the `(UL)` instance `O(x) ⊢ N(x)` with premise `x = s(y), E(y) ⊢ N(x)` and
composite substitution `θ = [f(x, y)/x]`, there is no `(UL)` instance deriving
`O(f(x, y)) ⊢ N(f(x, y))` from `(x = s(y), E(y) ⊢ N(x))[θ₀]` with
`θ₀ ∈ PSClosure {θ} (FV(prem) ∪ FV(concl))`. -/
theorem composite_not_substApp :
    ∃ (r : CLKIDRule remarkSig ℕ) (concl : Sequent remarkSig ℕ)
      (prems : Fin 1 → Sequent remarkSig ℕ) (θ : Subst remarkSig.funcLang ℕ),
      r.asSubst = none ∧
      ValidCLKIDRule remarkPhi r concl prems ∧
      ¬ θ.IsAtomic ∧
      ¬ ∃ (r' : CLKIDRule remarkSig ℕ) (θs : Fin 1 → Subst remarkSig.funcLang ℕ),
          r'.kind = r.kind ∧
          ValidCLKIDRule remarkPhi r' (concl.subst θ) (fun i => (prems i).subst (θs i)) ∧
          (∀ i, PSClosure {θ} ((prems i).fv ∪ concl.fv) (θs i)) := by
  classical
  let x : ℕ := 0
  let y : ℕ := 1
  let concl : Sequent remarkSig ℕ :=
    ⟨{Formula.ofIndAtom ⟨RemarkPred.O, ![.var x]⟩},
      {Formula.ofIndAtom ⟨RemarkPred.N, ![.var x]⟩}⟩
  let prem0 : Sequent remarkSig ℕ :=
    ⟨ulCaseAnt ∅ remarkProdO ![.var x] (fun _ => y),
      {Formula.ofIndAtom ⟨RemarkPred.N, ![.var x]⟩}⟩
  let r : CLKIDRule remarkSig ℕ :=
    .ul ∅ {Formula.ofIndAtom ⟨RemarkPred.N, ![.var x]⟩} RemarkPred.O ![.var x]
      [remarkProdO] (fun _ _ => y)
  let θ : Subst remarkSig.funcLang ℕ := Subst.single x (remarkBin (.var x) (.var y))
  have hconcl_fv : concl.fv = {x} := by
    ext z
    rw [Sequent.mem_fv_iff, Finset.mem_singleton]
    dsimp only [concl]
    constructor
    · rintro (⟨φ, hφ, hz⟩ | ⟨ψ, hψ, hz⟩)
      · rw [Finset.mem_singleton.mp hφ, BoundedFormula.ofIndAtom_fv, IndAtom.mem_fv_iff] at hz
        rcases hz with ⟨i, hi⟩
        have hlt : i.val < 1 := i.isLt
        have : i = (0 : Fin 1) := Fin.ext (show i.val = 0 by omega)
        rw [this] at hi; simpa [Term.varFinset] using hi
      · rw [Finset.mem_singleton.mp hψ, BoundedFormula.ofIndAtom_fv, IndAtom.mem_fv_iff] at hz
        rcases hz with ⟨i, hi⟩
        have hlt : i.val < 1 := i.isLt
        have : i = (0 : Fin 1) := Fin.ext (show i.val = 0 by omega)
        rw [this] at hi; simpa [Term.varFinset] using hi
    · rintro rfl
      refine Or.inl ⟨Formula.ofIndAtom ⟨RemarkPred.O, ![.var x]⟩, Finset.mem_singleton_self _, ?_⟩
      rw [BoundedFormula.ofIndAtom_fv, IndAtom.mem_fv_iff]
      exact ⟨(0 : Fin 1), by simp [Term.varFinset]⟩
  have hprem0_fv : prem0.fv = {x, y} := by
    ext z
    simp only [prem0, Sequent.mem_fv_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨φ, hφ, hz⟩ | ⟨ψ, hψ, hz⟩)
      · rcases (mem_ulCaseAnt_iff (Γ := ∅) (ρ := remarkProdO) (u := ![.var x])
            (ys := fun _ => y) φ).mp hφ with hEmpty | heqs | hords | hinds
        · exact False.elim (Finset.notMem_empty _ hEmpty)
        · rcases (Production.mem_ulEqFormulas_iff ..).mp heqs with ⟨j, rfl⟩
          have hj : j = (0 : Fin 1) := by
            apply Fin.ext
            change j.val = 0
            have hlt : j.val < 1 := j.isLt
            omega
          rw [BoundedFormula.eqTerm_fv, Production.instHeadArgs_apply, hj] at hz
          simpa [remarkProdO, Term.subst, Term.varFinset, x, y] using hz
        · rcases (Production.mem_instOrdPrems_iff ..).mp hords with ⟨q, hq, _⟩
          exact False.elim (List.not_mem_nil hq)
        · rcases (Production.mem_instIndPrems_iff ..).mp hinds with ⟨a, ha, rfl⟩
          rcases (Production.mem_instIndPremsAtoms_iff ..).mp ha with ⟨p, hp, rfl⟩
          have hpeq : p = ⟨RemarkPred.E, ![.var (0 : Fin 1)]⟩ := List.mem_singleton.mp hp
          subst hpeq
          rw [BoundedFormula.ofIndAtom_fv, IndAtom.mem_fv_iff] at hz
          simp only [remarkSig, Fin.exists_fin_one, Matrix.cons_val_zero, Term.subst,
            Term.varFinset, Finset.mem_singleton, y] at hz
          exact Or.inr hz
      · rw [hψ, BoundedFormula.ofIndAtom_fv, IndAtom.mem_fv_iff] at hz
        simp only [remarkSig, Fin.exists_fin_one, Matrix.cons_val_zero, Term.varFinset,
          Finset.mem_singleton, x] at hz
        exact Or.inl hz
    · rintro (rfl | rfl)
      · refine Or.inr ⟨Formula.ofIndAtom ⟨RemarkPred.N, ![.var x]⟩, rfl, ?_⟩
        rw [BoundedFormula.ofIndAtom_fv, IndAtom.mem_fv_iff]
        exact ⟨(0 : Fin 1), by simp [Term.varFinset]⟩
      · refine Or.inl ⟨Formula.ofIndAtom ⟨RemarkPred.E, ![.var y]⟩, ?_, ?_⟩
        · refine (mem_ulCaseAnt_iff (Γ := ∅) (ρ := remarkProdO) (u := ![.var x])
              (ys := fun _ => y) _).mpr (Or.inr (Or.inr (Or.inr ?_)))
          rw [Production.mem_instIndPrems_iff]
          refine ⟨⟨RemarkPred.E, ![.var y]⟩, ?_, rfl⟩
          rw [Production.mem_instIndPremsAtoms_iff]
          refine ⟨⟨RemarkPred.E, ![.var (0 : Fin 1)]⟩, List.mem_singleton_self _, ?_⟩
          congr 1
          funext j
          have hj : j = (0 : Fin 1) := Fin.ext (by omega)
          rw [hj]; rfl
        · rw [BoundedFormula.ofIndAtom_fv, IndAtom.mem_fv_iff]
          exact ⟨(0 : Fin 1), by simp [Term.varFinset]⟩
  have hr_val : ValidCLKIDRule remarkPhi r concl (fun (_ : Fin 1) => prem0) := by
    refine ⟨rfl, ?_, by simp, ?_, ?_⟩
    · ext χ <;> simp [concl]
    · intro ρ
      simp only [remarkPhi, List.mem_singleton, Finset.mem_singleton]
      exact ⟨fun h => ⟨h, h ▸ rfl⟩, fun h => h.1⟩
    · intro i
      have hi : i = ⟨0, by simp⟩ := Fin.ext (by
        change i.val = 0
        have hlt : i.val < 1 := i.isLt
        omega)
      subst hi
      refine ⟨rfl, fun a b _ => Fin.ext (by
        have ha := a.isLt; have hb := b.isLt; simp [remarkProdO] at ha hb; omega), ?_, rfl⟩
      intro _ hx
      rw [hconcl_fv, Finset.mem_singleton] at hx
      simp [x, y] at hx
  have hθ_comp : ¬ θ.IsAtomic := by
    intro hat
    have h0 := (Subst.isAtomic_iff_dom.mp hat) x (by
      rw [Subst.mem_dom, Subst.update_self]
      intro h; cases h)
    have hθx : θ x = remarkBin (.var x) (.var y) := Subst.update_self _ _ _
    rw [hθx] at h0
    rcases termIsAtomic_iff.mp h0 with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  refine ⟨r, concl, fun _ => prem0, θ, rfl, hr_val, hθ_comp, ?_⟩
  rintro ⟨r', θs, hkind, hval', hpsc⟩
  cases r' with
  | ul Γ' Δ' P' u' prods' ys' =>
    rcases hval' with ⟨h1, hconcl_eq, hnodup', hprods', hcases'⟩
    have hP'_eq : P' = RemarkPred.O := by
      have hmem : Formula.ofIndAtom ⟨P', u'⟩ ∈ (concl.subst θ).ant := by
        rw [hconcl_eq]; exact Finset.mem_insert_self _ _
      rw [Sequent.subst_ant] at hmem
      simp only [concl, Finset.image_singleton, Finset.mem_singleton,
        BoundedFormula.ofIndAtom_subst] at hmem
      have hinj := Formula.ofIndAtom_injective hmem
      exact congrArg IndAtom.pred hinj
    subst hP'_eq
    have hprods'_len : prods'.length = 1 := h1.symm
    have hprod_mem : remarkProdO ∈ prods' :=
      (hprods' remarkProdO).mpr ⟨Finset.mem_singleton_self _, rfl⟩
    have hprods'_0 : prods'[0]'(by omega) = remarkProdO := by
      rcases List.mem_iff_getElem.mp hprod_mem with ⟨idx, hidx, hget⟩
      have hidx0 : idx = 0 := by omega
      subst hidx0; exact hget
    rcases hcases' ⟨0, by omega⟩ with ⟨hP0, _, hfresh0, hprem0_eq⟩
    let w : ℕ := ys' ⟨0, by omega⟩ (hprods'_0.symm ▸ (⟨0, by decide⟩ : Fin remarkProdO.numVars))
    have hw_not_concl : w ∉ (concl.subst θ).fv := hfresh0 _
    -- Yet `(concl.subst θ).fv = {x, y}`:
    have hconcl_θ_fv : (concl.subst θ).fv = {x, y} := by
      ext z
      rw [Sequent.mem_fv_subst_iff, hconcl_fv]
      simp only [Finset.mem_singleton, exists_eq_left, Finset.mem_insert]
      have hθx : θ x = remarkBin (.var x) (.var y) := Subst.update_self _ _ _
      rw [hθx]
      simp [remarkBin, Term.varFinset, x, y]
    -- Meanwhile `w` occurs in `prem0.subst (θs 0)`:
    have hw_in_prem : w ∈ (prem0.subst (θs 0)).fv := by
      have h0 : prem0.subst (θs 0) =
          ⟨ulCaseAnt Γ' prods'[0] (fun j => u' (hP0 ▸ j)) (ys' ⟨0, by omega⟩), Δ'⟩ :=
        hprem0_eq
      rw [h0, Sequent.mem_fv_iff]
      have hmem_ind : Formula.ofIndAtom ⟨RemarkPred.E, ![.var w]⟩ ∈
          (prods'[0]'(by omega)).instIndPrems (fun k => .var (ys' ⟨0, by omega⟩ k)) := by
        have hstep : ∀ (ρ' : Production remarkSig) (hEq : ρ' = remarkProdO)
            (ys0 : Fin ρ'.numVars → ℕ),
            Formula.ofIndAtom ⟨RemarkPred.E,
                ![.var (ys0 (hEq.symm ▸ (⟨0, by decide⟩ : Fin remarkProdO.numVars)))]⟩ ∈
              ρ'.instIndPrems (fun k => .var (ys0 k)) := by
          rintro _ rfl ys0
          rw [Production.mem_instIndPrems_iff]
          refine ⟨⟨RemarkPred.E, ![.var (ys0 ⟨0, by decide⟩)]⟩, ?_, rfl⟩
          rw [Production.mem_instIndPremsAtoms_iff]
          refine ⟨⟨RemarkPred.E, ![.var (0 : Fin 1)]⟩, List.mem_singleton_self _, ?_⟩
          congr 1
          funext j
          have hj : j = (0 : Fin 1) := Fin.ext (by omega)
          rw [hj]; rfl
        exact hstep (prods'[0]'(by omega)) hprods'_0 (ys' ⟨0, by omega⟩)
      refine Or.inl ⟨Formula.ofIndAtom ⟨RemarkPred.E, ![.var w]⟩, ?_, ?_⟩
      · rw [mem_ulCaseAnt_iff]; exact Or.inr (Or.inr (Or.inr hmem_ind))
      · rw [BoundedFormula.ofIndAtom_fv, IndAtom.mem_fv_iff]
        exact ⟨(0 : Fin 1), by simp [Term.varFinset]⟩
    -- Every `σ ∈ PSClosure {θ} {x, y}` maps `{x, y}` into terms with variables in `{x, y}`:
    have hpsc_closed : ∀ (σ : Subst remarkSig.funcLang ℕ),
        PSClosure {θ} ({x, y} : Finset ℕ) σ →
        ∀ a ∈ ({x, y} : Finset ℕ), (σ a).varFinset ⊆ ({x, y} : Finset ℕ) := by
      intro σ hσ
      induction hσ with
      | base hbase =>
        rw [Set.mem_singleton_iff.mp hbase]
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · have hθx : θ x = remarkBin (.var x) (.var y) := Subst.update_self _ _ _
          rw [hθx]; intro z hz; simpa [remarkBin, Term.varFinset, x, y] using hz
        · have hθy : θ y = .var y := by
            dsimp only [θ]
            rw [Subst.update_of_ne _ (by decide : y ≠ x), Subst.id_apply]
          rw [hθy]; intro z hz
          have hzy : z = y := by simpa [Term.varFinset] using hz
          simp [hzy]
      | update _ haX hbX ih =>
        intro a ha
        rename_i u v _
        by_cases hax : a = u
        · subst hax
          rw [Subst.update_self]
          intro z hz
          have hzv : z = v := by simpa [Term.varFinset] using hz
          subst hzv; exact hbX
        · rw [Subst.update_of_ne _ hax]
          exact ih a ha
      | comp _ _ ih₁ ih₂ =>
        intro a ha z hz
        rw [Subst.comp_apply, varFinset_subst_eq, Finset.mem_biUnion] at hz
        rcases hz with ⟨b, hb, hzb⟩
        exact ih₂ b (ih₁ a ha hb) hzb
    have hpsc0 : PSClosure {θ} ({x, y} : Finset ℕ) (θs 0) := by
      have h0 := hpsc 0
      have hunion : prem0.fv ∪ concl.fv = {x, y} := by
        rw [hprem0_fv, hconcl_fv]; ext z; simp
      rwa [hunion] at h0
    rcases (Sequent.mem_fv_subst_iff prem0 (θs 0) w).mp hw_in_prem with ⟨a, ha, hwa⟩
    rw [hprem0_fv] at ha
    have hw_xy : w ∈ ({x, y} : Finset ℕ) := hpsc_closed (θs 0) hpsc0 a ha hwa
    rw [hconcl_θ_fv] at hw_not_concl
    exact hw_not_concl hw_xy
  | _ => cases hkind

end CompositeRemark

end Papers.arxiv_2510_14749
