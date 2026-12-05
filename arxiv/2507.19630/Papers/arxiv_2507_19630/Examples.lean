module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Ayala-Rincón, Thaynara Arielly de
   Lima, Georg Ehling, Temur Kutsia, "Graded Quantitative Narrowing", arXiv:2507.19630,
   https://arxiv.org/abs/2507.19630. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19630.Completeness

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Examples and the Cubic Completeness Counterexample

This module provides a 1-step quantitative diamond confluence criterion together with the Peano
quantitative narrowing example (`main.tex:643-681`) and the cubic completeness counterexample
(`ex:counterexample:cubic`, `main.tex:912-943`) from *Graded Quantitative Narrowing*
(`arXiv:2507.19630`).

## Main definitions

* `peanoSig`, `peanoTRS`: Peano quantitative TRS over `LawvereQuantale` (`main.tex:643-681`).
* `cubicSig`, `cubicTRS`: cubic completeness counterexample (`ex:counterexample:cubic`).

## Main results

* `isConfluent_of_diamond`, `isConfluent_of_const_rules`: 1-step quantitative diamond implies
  confluence on integral quantales.
* `peano_solution_zero`, `peano_solution_one`: approximate solutions `{x ↦ Z}` and `{x ↦ S(Z)}` at
  degree `1` (`main.tex:643-681`).
* `cubicTRS_isConfluent`, `cubicTRS_isRightGround`, `cubic_solution_c_deg3`,
  `cubic_bqNarrow_d_deg4`, `cubic_bqNarrow_no_deg3`: full verification of
  `ex:counterexample:cubic`, including a proof that no `BQNarrow` derivation attains degree `3`.
-/

public section

namespace Papers.arxiv_2507_19630

open FirstOrder FirstOrder.Language

universe u v w u'

/-! ### Quantitative Diamond Property Implies Confluence -/

section DiamondConfluence

variable {Ω : Type u} [CommMonoid Ω] [CompleteLattice Ω] [IsQuantale Ω]
variable {V : Type u'}

/-- Parallel positions commute under `replaceAt`. -/
private theorem replaceAt_comm_of_parallel {L : FirstOrder.Language.{v, w}}
    {t u v : L.Term V} {p q : Position} (hpq : ¬ p <+: q) (hqp : ¬ q <+: p) :
    replaceAt (replaceAt t p u) q v = replaceAt (replaceAt t q v) p u := by
  induction t generalizing p q with
  | var x =>
    cases p with
    | nil => exact absurd List.nil_prefix hpq
    | cons _ _ =>
      cases q with
      | nil => exact absurd List.nil_prefix hqp
      | cons _ _ => simp only [replaceAt_var_cons]
  | @func n f ts ih =>
    cases p with
    | nil => exact absurd List.nil_prefix hpq
    | cons i p' =>
      cases q with
      | nil => exact absurd List.nil_prefix hqp
      | cons j q' =>
        rw [replaceAt_func_cons, replaceAt_func_cons, replaceAt_func_cons, replaceAt_func_cons]
        congr 1; funext k
        by_cases hki : k.val = i
        · by_cases hkj : k.val = j
          · have hij : i = j := hki.symm.trans hkj
            subst hij
            simp only [hki, ↓reduceIte]
            exact ih k (fun h ↦ hpq (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
              (fun h ↦ hqp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          · have hij : i ≠ j := fun h ↦ hkj (hki.trans h)
            simp only [hki, hij, ↓reduceIte]
        · by_cases hkj : k.val = j
          · have hji : j ≠ i := fun h ↦ hki (hkj.trans h)
            simp only [hkj, hji, ↓reduceIte]
          · simp only [hki, hkj, ↓reduceIte]

/-- Replacing at a parallel position does not alter `posGrade` at `q`. -/
private theorem posGrade_replaceAt_of_parallel (S : GradedSignature.{u, v, w} Ω)
    {t u : S.lang.Term V} {p q : Position} (hpq : ¬ p <+: q) (hqp : ¬ q <+: p) :
    posGrade S q (replaceAt t p u) = posGrade S q t := by
  induction t generalizing p q with
  | var x =>
    cases p with
    | nil => exact absurd List.nil_prefix hpq
    | cons _ _ => rw [replaceAt_var_cons]
  | @func n f ts ih =>
    cases p with
    | nil => exact absurd List.nil_prefix hpq
    | cons i p' =>
      cases q with
      | nil => exact absurd List.nil_prefix hqp
      | cons j q' =>
        rw [replaceAt_func_cons, posGrade_func_cons, posGrade_func_cons]
        by_cases hj : j < n
        · simp only [hj, ↓reduceDIte]
          by_cases hji : j = i
          · subst hji
            change (S.sensitivity f ⟨j, hj⟩).comp
                (posGrade S q' (if j = j then replaceAt (ts ⟨j, hj⟩) p' u else ts ⟨j, hj⟩)) = _
            simp only [↓reduceIte]
            rw [ih ⟨j, hj⟩ (fun h ↦ hpq (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
              (fun h ↦ hqp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))]
          · change (S.sensitivity f ⟨j, hj⟩).comp
                (posGrade S q' (if j = i then replaceAt (ts ⟨j, hj⟩) p' u else ts ⟨j, hj⟩)) = _
            simp only [hji, ↓reduceIte]
        · simp only [hj, ↓reduceDIte]

/-- A 1-step quantitative diamond property implies confluence on any quantale. -/
theorem isConfluent_of_diamond [DecidableEq V]
    {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    (hdiam : ∀ t s₁ s₂ ε₁ ε₂, RewriteStep S R t ε₁ s₁ → RewriteStep S R t ε₂ s₂ →
      ∃ δ₁ δ₂ u,
        ((s₁ = u ∧ δ₁ = 1) ∨ RewriteStep S R s₁ δ₁ u) ∧
        ((s₂ = u ∧ δ₂ = 1) ∨ RewriteStep S R s₂ δ₂ u) ∧
        ε₁ * ε₂ ≤ δ₁ * δ₂) :
    IsConfluent S R := by
  have hstrip : ∀ (m : ℕ) (t s₁ s₂ : S.lang.Term V) (ε₁ ε₂ : Ω),
      RewriteStep S R t ε₁ s₁ → QRel.pow (RewriteStep S R) m t ε₂ s₂ →
      ∃ δ₁ δ₂ u, RewriteStar S R s₁ δ₁ u ∧ RewriteStar S R s₂ δ₂ u ∧ ε₁ * ε₂ ≤ δ₁ * δ₂ := by
    intro m
    induction m with
    | zero =>
      intro t s₁ s₂ ε₁ ε₂ h1 h0
      rcases QRel.pow_zero_iff.mp h0 with ⟨rfl, rfl⟩
      exact ⟨1, ε₁, s₁, rewriteStar_refl s₁, rewriteStar_single h1, by rw [mul_one, one_mul]⟩
    | succ k ih =>
      intro t s₁ s₂ ε₁ ε₂ h1 hk
      rcases QRel.pow_succ_iff.mp hk with ⟨t', α, β, hstep, hrest, rfl⟩
      rcases hdiam t s₁ t' ε₁ α h1 hstep with ⟨γ₁, γ₂, w, hγ₁, hγ₂, hle₁⟩
      have hstar₁ : RewriteStar S R s₁ γ₁ w := hγ₁.elim
        (fun ⟨heq, h1'⟩ ↦ heq ▸ h1' ▸ rewriteStar_refl s₁) rewriteStar_single
      rcases hγ₂ with ⟨rfl, rfl⟩ | hstep₂
      · refine ⟨γ₁ * β, 1, s₂, rewriteStar_trans hstar₁ (rewriteStar_iff.mpr ⟨k, hrest⟩),
          rewriteStar_refl s₂, ?_⟩
        rw [mul_one] at hle₁ ⊢
        calc ε₁ * (α * β) = (ε₁ * α) * β := (mul_assoc _ _ _).symm
          _ ≤ γ₁ * β := quantale_mul_le_mul_right hle₁ β
      · rcases ih t' w s₂ γ₂ β hstep₂ hrest with ⟨η₁, η₂, u, hw, hs₂, hle₂⟩
        refine ⟨γ₁ * η₁, η₂, u, rewriteStar_trans hstar₁ hw, hs₂, ?_⟩
        calc ε₁ * (α * β) = (ε₁ * α) * β := (mul_assoc _ _ _).symm
          _ ≤ (γ₁ * γ₂) * β := quantale_mul_le_mul_right hle₁ β
          _ = γ₁ * (γ₂ * β) := mul_assoc _ _ _
          _ ≤ γ₁ * (η₁ * η₂) := quantale_mul_le_mul_left γ₁ hle₂
          _ = (γ₁ * η₁) * η₂ := (mul_assoc _ _ _).symm
  rw [isConfluent_iff]
  intro t s₁ s₂ ε₁ ε₂ h1 h2
  rcases rewriteStar_iff.mp h1 with ⟨n, hn⟩
  clear h1
  induction n generalizing t ε₁ ε₂ s₂ with
  | zero =>
    rcases QRel.pow_zero_iff.mp hn with ⟨rfl, rfl⟩
    exact ⟨ε₂, by rw [one_mul], joinable_iff.mpr ⟨ε₂, 1, s₂, h2, rewriteStar_refl s₂, mul_one _⟩⟩
  | succ k ih =>
    rcases QRel.pow_succ_iff.mp hn with ⟨t', α, β, hstep, hrest, rfl⟩
    rcases rewriteStar_iff.mp h2 with ⟨m, hm⟩
    rcases hstrip m t t' s₂ α ε₂ hstep hm with ⟨γ₁, γ₂, w, ht'w, hs₂w, hle₁⟩
    rcases ih t' w β γ₁ ht'w hrest with ⟨δ', hle₂, hjoin⟩
    rcases joinable_iff.mp hjoin with ⟨η₁, η₂, u, hs₁u, hwu, rfl⟩
    refine ⟨η₁ * (γ₂ * η₂), ?_, joinable_iff.mpr
      ⟨η₁, γ₂ * η₂, u, hs₁u, rewriteStar_trans hs₂w hwu, rfl⟩⟩
    calc (α * β) * ε₂ = β * (α * ε₂) := by rw [mul_comm α β, mul_assoc]
      _ ≤ β * (γ₁ * γ₂) := quantale_mul_le_mul_left β hle₁
      _ = (β * γ₁) * γ₂ := (mul_assoc _ _ _).symm
      _ ≤ (η₁ * η₂) * γ₂ := quantale_mul_le_mul_right hle₂ γ₂
      _ = η₁ * (γ₂ * η₂) := by rw [mul_assoc, mul_comm η₂ γ₂]

/-- Ground constant rules with no two distinct rules sharing a LHS satisfy the 1-step diamond
property, hence are confluent. -/
theorem isConfluent_of_const_rules [IsIntegralQuantale Ω] [DecidableEq V]
    {S : GradedSignature.{u, v, w} Ω} {R : GradedTRS S V}
    (hconst : ∀ l ε r, R.rules l ε r → ∃ c : S.lang.Functions 0, l = .func c Fin.elim0)
    (hdet : ∀ l ε₁ r₁ ε₂ r₂, R.rules l ε₁ r₁ → R.rules l ε₂ r₂ → r₁ = r₂) :
    IsConfluent S R := by
  refine isConfluent_of_diamond fun t s₁ s₂ ε₁ ε₂ h1 h2 ↦ ?_
  rcases rewriteStep_iff.mp h1 with ⟨l₁, r₁, p₁, ζ₁, σ₁, hsub₁, hrule₁, rfl, rfl⟩
  rcases rewriteStep_iff.mp h2 with ⟨l₂, r₂, p₂, ζ₂, σ₂, hsub₂, hrule₂, rfl, rfl⟩
  rcases hconst l₁ ζ₁ r₁ hrule₁ with ⟨c₁, rfl⟩
  rcases hconst l₂ ζ₂ r₂ hrule₂ with ⟨c₂, rfl⟩
  have hl₁_s : (Term.func c₁ Fin.elim0 : S.lang.Term V).subst σ₁ = .func c₁ Fin.elim0 := by
    simp only [Term.subst]; congr 1; funext i; exact i.elim0
  have hl₂_s : (Term.func c₂ Fin.elim0 : S.lang.Term V).subst σ₂ = .func c₂ Fin.elim0 := by
    simp only [Term.subst]; congr 1; funext i; exact i.elim0
  rw [hl₁_s] at hsub₁
  rw [hl₂_s] at hsub₂
  have hr₁_g : r₁.varFinset = ∅ :=
    Finset.subset_empty.mp ((R.vars_rhs_subset _ _ _ hrule₁).trans (by simp [Term.varFinset]))
  have hr₂_g : r₂.varFinset = ∅ :=
    Finset.subset_empty.mp ((R.vars_rhs_subset _ _ _ hrule₂).trans (by simp [Term.varFinset]))
  have hr₁_s : r₁.subst σ₁ = r₁ :=
    (subst_congr fun x hx ↦ absurd (hr₁_g ▸ hx) (Finset.notMem_empty x)).trans (Subst.subst_id r₁)
  have hr₂_s : r₂.subst σ₂ = r₂ :=
    (subst_congr fun x hx ↦ absurd (hr₂_g ▸ hx) (Finset.notMem_empty x)).trans (Subst.subst_id r₂)
  rw [hr₁_s, hr₂_s]
  by_cases hp : p₁ = p₂
  · subst hp
    rw [hsub₁, Option.some.injEq] at hsub₂
    injection hsub₂ with _ hc _
    subst hc
    have hr : r₁ = r₂ := hdet _ _ _ _ _ hrule₁ hrule₂
    subst hr
    exact ⟨1, 1, replaceAt t p₁ r₁, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩,
      by rw [mul_one]; exact le_one_of_integral _⟩
  · have hp12 : ¬ p₁ <+: p₂ := by
      rintro ⟨q, rfl⟩
      cases q with
      | nil => exact hp (List.append_nil p₁).symm
      | cons j q' =>
        have hbad := subtermAt_append hsub₁ (q := j :: q')
        rw [hsub₂, subtermAt_func_cons] at hbad
        simp only [Nat.not_lt_zero, ↓reduceDIte, reduceCtorEq] at hbad
    have hp21 : ¬ p₂ <+: p₁ := by
      rintro ⟨q, rfl⟩
      cases q with
      | nil => exact hp (List.append_nil p₂)
      | cons j q' =>
        have hbad := subtermAt_append hsub₂ (q := j :: q')
        rw [hsub₁, subtermAt_func_cons] at hbad
        simp only [Nat.not_lt_zero, ↓reduceDIte, reduceCtorEq] at hbad
    have hsub₂' : subtermAt (replaceAt t p₁ r₁) p₂ = some ((Term.func c₂ Fin.elim0).subst σ₂) := by
      rw [hl₂_s, subtermAt_replaceAt_of_not_prefix hp12 hp21, hsub₂]
    have hsub₁' : subtermAt (replaceAt t p₂ r₂) p₁ = some ((Term.func c₁ Fin.elim0).subst σ₁) := by
      rw [hl₁_s, subtermAt_replaceAt_of_not_prefix hp21 hp12, hsub₁]
    have hstep₁ : RewriteStep S R (replaceAt t p₁ r₁) (posGrade S p₂ t ζ₂)
        (replaceAt (replaceAt t p₁ r₁) p₂ r₂) := by
      have h := RewriteStep.mk (S := S) (R := R) σ₂ hsub₂' hrule₂
      rw [hr₂_s, posGrade_replaceAt_of_parallel S hp12 hp21] at h
      exact h
    have hstep₂ : RewriteStep S R (replaceAt t p₂ r₂) (posGrade S p₁ t ζ₁)
        (replaceAt (replaceAt t p₁ r₁) p₂ r₂) := by
      have h := RewriteStep.mk (S := S) (R := R) σ₁ hsub₁' hrule₁
      rw [hr₁_s, posGrade_replaceAt_of_parallel S hp21 hp12,
        replaceAt_comm_of_parallel hp21 hp12] at h
      exact h
    exact ⟨posGrade S p₂ t ζ₂, posGrade S p₁ t ζ₁, replaceAt (replaceAt t p₁ r₁) p₂ r₂,
      Or.inr hstep₁, Or.inr hstep₂, by rw [mul_comm]⟩

end DiamondConfluence

/-! ### Helper Lemmas for Singleton-Variable Ground Unifiers -/

section GroundMGUHelpers

/-- `{x ↦ g}` is a pair MGU of `(.var x)` and a ground term `g`. -/
theorem isPairMGU_var_ground {L : FirstOrder.Language.{v, w}} {V : Type u'} [DecidableEq V]
    (x : V) {g : L.Term V} (hg : IsGround g) :
    IsPairMGU (.var x) g (Subst.single x g) := by
  have hg_sub : ∀ τ : Subst L V, g.subst τ = g := fun τ ↦
    (subst_congr fun y hy ↦ absurd (isGround_iff.mp hg ▸ hy) (Finset.notMem_empty y)).trans
      (Subst.subst_id g)
  rw [isPairMGU_iff]
  refine ⟨by rw [Term.subst, Subst.single_apply_self, hg_sub], fun τ hτ ↦ ?_⟩
  refine Subst.le_iff.mpr ⟨τ, ?_⟩
  ext y
  change (Subst.single x g).comp τ y = τ y
  rw [Subst.comp_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [Subst.single_apply_self, hg_sub]
    rw [Term.subst, hg_sub] at hτ
    exact hτ.symm
  · rw [Subst.single_apply_ne _ hyx, Term.subst]

/-- `Subst.id` is an MGU of any list of syntactically identical pairs. -/
theorem isMGU_id_of_eq {L : FirstOrder.Language.{v, w}} {V : Type u'}
    {C : List (L.Term V × L.Term V)} (h : ∀ p ∈ C, p.1 = p.2) :
    IsMGU C Subst.id := by
  rw [isMGU_iff]
  refine ⟨unifies_iff.mpr fun p hp ↦ by rw [Subst.subst_id, Subst.subst_id, h p hp],
    fun τ _ ↦ Subst.le_iff.mpr ⟨τ, Subst.id_comp τ⟩⟩

/-- `{x ↦ g}` is an MGU of `C` whenever `g` is ground, `{x ↦ g}` unifies `C`, and every unifier
of `C` sends `x` to `g`. -/
theorem isMGU_single_of_ground {L : FirstOrder.Language.{v, w}} {V : Type u'}
    [DecidableEq V] {x : V} {g : L.Term V} (hg : IsGround g)
    {C : List (L.Term V × L.Term V)}
    (hunif : Unifies C (Subst.single x g))
    (hforce : ∀ τ : Subst L V, Unifies C τ → τ x = g) :
    IsMGU C (Subst.single x g) := by
  have hg_sub : ∀ τ : Subst L V, g.subst τ = g := fun τ ↦
    (subst_congr fun y hy ↦ absurd (isGround_iff.mp hg ▸ hy) (Finset.notMem_empty y)).trans
      (Subst.subst_id g)
  rw [isMGU_iff]
  refine ⟨hunif, fun τ hτ ↦ Subst.le_iff.mpr ⟨τ, ?_⟩⟩
  ext y
  change (Subst.single x g).comp τ y = τ y
  rw [Subst.comp_apply]
  by_cases hyx : y = x
  · subst hyx; rw [Subst.single_apply_self, hg_sub, hforce τ hτ]
  · rw [Subst.single_apply_ne _ hyx, Term.subst]

end GroundMGUHelpers

/-! ### Example 2: Peano Quantitative Narrowing (`main.tex:643-681`) -/

section PeanoExample

/-- Signature `{Z : (), S : (id), + : (id, id)}` (`main.tex:644`). -/
abbrev peanoLang : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => Unit
    | 1 => Unit
    | 2 => Unit
    | _ + 3 => PEmpty
  Relations _ := PEmpty

/-- Graded Peano signature over `LawvereQuantale` with identity sensitivities (`main.tex:644`). -/
noncomputable abbrev peanoSig : GradedSignature.{0, 0, 0} LawvereQuantale where
  lang := peanoLang
  sensitivity _ _ := CBE.id LawvereQuantale

/-- Peano zero constant `Z`. -/
abbrev peanoZ : peanoLang.Term ℕ := .func (l := 0) () Fin.elim0

/-- Peano successor constructor `S(t)`. -/
abbrev peanoS (t : peanoLang.Term ℕ) : peanoLang.Term ℕ := .func (l := 1) () ![t]

/-- Peano addition constructor `t + s`. -/
abbrev peanoAdd (t s : peanoLang.Term ℕ) : peanoLang.Term ℕ := .func (l := 2) () ![t, s]

private theorem peanoZ_subst (σ : Subst peanoLang ℕ) : peanoZ.subst σ = peanoZ := by
  simp only [Term.subst]; congr 1; funext i; exact i.elim0

private theorem peanoS_subst (t : peanoLang.Term ℕ) (σ : Subst peanoLang ℕ) :
    (peanoS t).subst σ = peanoS (t.subst σ) := by
  simp only [Term.subst]; congr 1; funext i; fin_cases i; rfl

private theorem peanoAdd_subst (t s : peanoLang.Term ℕ) (σ : Subst peanoLang ℕ) :
    (peanoAdd t s).subst σ = peanoAdd (t.subst σ) (s.subst σ) := by
  simp only [Term.subst]; congr 1; funext i; fin_cases i <;> rfl

/-- Rules `{0 ⊢ x + Z ↦ x, 0 ⊢ x + S(y) ↦ S(x + y), 1 ⊢ S(x) ↦ x}` (`main.tex:646`). -/
inductive peanoRules : QRel LawvereQuantale (peanoLang.Term ℕ) (peanoLang.Term ℕ) where
  | addZ : peanoRules (peanoAdd (.var 0) peanoZ) 1 (.var 0)
  | addS : peanoRules (peanoAdd (.var 0) (peanoS (.var 1))) 1
      (peanoS (peanoAdd (.var 0) (.var 1)))
  | dropS : peanoRules (peanoS (.var 0)) (LawvereQuantale.ofENNReal 1) (.var 0)

/-- The Peano quantitative TRS (`main.tex:644-647`). -/
noncomputable abbrev peanoTRS : GradedTRS peanoSig ℕ where
  rules := peanoRules
  lhs_not_var := by intro l ε r hr; cases hr <;> rfl
  vars_rhs_subset := by
    intro l ε r hr
    cases hr with
    | addZ =>
      intro z hz
      simp only [Term.varFinset, Finset.mem_singleton] at hz ⊢
      subst hz
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨0, by simp [Term.varFinset]⟩
    | addS =>
      intro z hz
      simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hz ⊢
      rcases hz with ⟨i, hi⟩
      fin_cases i
      change z ∈ (peanoAdd (.var 0) (.var 1)).varFinset at hi
      simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hi
      rcases hi with ⟨j, hj⟩
      fin_cases j
      · exact ⟨0, by simpa [Term.varFinset] using hj⟩
      · exact ⟨1, by
          change z ∈ (peanoS (.var 1)).varFinset
          simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨0, by simpa [Term.varFinset] using hj⟩⟩
    | dropS =>
      intro z hz
      simp only [Term.varFinset, Finset.mem_singleton] at hz ⊢
      subst hz
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨0, by simp [Term.varFinset]⟩

/-- Approximate solution `{x ↦ Z}` at degree `1` for `x + S(Z) =? (x + x) + x`
(`main.tex:652-665`). -/
theorem peano_solution_zero :
    IsEUnifier peanoSig peanoTRS.rules (LawvereQuantale.ofENNReal 1)
      (peanoAdd (.var 0) (peanoS peanoZ))
      (peanoAdd (peanoAdd (.var 0) (.var 0)) (.var 0))
      (Subst.single 0 peanoZ) := by
  rw [isEUnifier_iff, peanoAdd_subst, peanoAdd_subst, peanoAdd_subst, peanoS_subst, peanoZ_subst]
  simp only [Term.subst, Subst.single_apply_self]
  have h1 : GradedEq peanoSig peanoTRS.rules 1
      (peanoAdd peanoZ (peanoS peanoZ)) (peanoS (peanoAdd peanoZ peanoZ)) := by
    have h := GradedEq.subst ((Subst.single 0 peanoZ).update 1 peanoZ)
      (GradedEq.ax (S := peanoSig) peanoRules.addS)
    rw [peanoAdd_subst, peanoS_subst, peanoS_subst, peanoAdd_subst] at h
    simpa only [Term.subst, Subst.update_apply_ne _ _ (by decide : (0 : ℕ) ≠ 1),
      Subst.single_apply_self, Subst.update_apply_self] using h
  have h2 : GradedEq peanoSig peanoTRS.rules 1 (peanoAdd peanoZ peanoZ) peanoZ := by
    have h := GradedEq.subst (Subst.single 0 peanoZ)
      (GradedEq.ax (S := peanoSig) peanoRules.addZ)
    rw [peanoAdd_subst, peanoZ_subst] at h
    simpa only [Term.subst, Subst.single_apply_self] using h
  have h3 : GradedEq peanoSig peanoTRS.rules 1
      (peanoS (peanoAdd peanoZ peanoZ)) (peanoS peanoZ) := by
    have h := GradedEq.ampl (S := peanoSig) (E := peanoTRS.rules) (n := 1) ()
      (εs := fun _ ↦ 1) (ts := ![peanoAdd peanoZ peanoZ]) (ss := ![peanoZ])
      (fun i ↦ by fin_cases i; exact h2)
    simpa [CBE.id_apply] using h
  have h4 : GradedEq peanoSig peanoTRS.rules (LawvereQuantale.ofENNReal 1)
      (peanoS peanoZ) peanoZ := by
    have h := GradedEq.subst (Subst.single 0 peanoZ)
      (GradedEq.ax (S := peanoSig) peanoRules.dropS)
    rw [peanoS_subst] at h
    simpa only [Term.subst, Subst.single_apply_self] using h
  have h5 : GradedEq peanoSig peanoTRS.rules 1
      (peanoAdd (peanoAdd peanoZ peanoZ) peanoZ) (peanoAdd peanoZ peanoZ) := by
    have h := GradedEq.subst (Subst.single 0 (peanoAdd peanoZ peanoZ))
      (GradedEq.ax (S := peanoSig) peanoRules.addZ)
    rw [peanoAdd_subst, peanoZ_subst] at h
    simpa only [Term.subst, Subst.single_apply_self] using h
  have hall := ((h1.trans h3).trans h4).trans (h2.sym.trans h5.sym)
  simpa only [one_mul, mul_one] using hall

/-- Approximate solution `{x ↦ S(Z)}` at degree `1` for `x + S(Z) =? (x + x) + x`
(`main.tex:668-680`). -/
theorem peano_solution_one :
    IsEUnifier peanoSig peanoTRS.rules (LawvereQuantale.ofENNReal 1)
      (peanoAdd (.var 0) (peanoS peanoZ))
      (peanoAdd (peanoAdd (.var 0) (.var 0)) (.var 0))
      (Subst.single 0 (peanoS peanoZ)) := by
  rw [isEUnifier_iff, peanoAdd_subst, peanoAdd_subst, peanoAdd_subst, peanoS_subst, peanoZ_subst]
  simp only [Term.subst, Subst.single_apply_self]
  let one := peanoS peanoZ
  have haddZ : ∀ t : peanoLang.Term ℕ,
      GradedEq peanoSig peanoTRS.rules 1 (peanoAdd t peanoZ) t := fun t ↦ by
    have h := GradedEq.subst (Subst.single 0 t) (GradedEq.ax (S := peanoSig) peanoRules.addZ)
    rw [peanoAdd_subst, peanoZ_subst] at h
    simpa only [Term.subst, Subst.single_apply_self] using h
  have haddS : ∀ t u : peanoLang.Term ℕ,
      GradedEq peanoSig peanoTRS.rules 1 (peanoAdd t (peanoS u)) (peanoS (peanoAdd t u)) :=
    fun t u ↦ by
      have h := GradedEq.subst ((Subst.single 0 t).update 1 u)
        (GradedEq.ax (S := peanoSig) peanoRules.addS)
      rw [peanoAdd_subst, peanoS_subst, peanoS_subst, peanoAdd_subst] at h
      simpa only [Term.subst, Subst.update_apply_ne _ _ (by decide : (0 : ℕ) ≠ 1),
        Subst.single_apply_self, Subst.update_apply_self] using h
  have hdropS : ∀ t : peanoLang.Term ℕ,
      GradedEq peanoSig peanoTRS.rules (LawvereQuantale.ofENNReal 1) (peanoS t) t := fun t ↦ by
    have h := GradedEq.subst (Subst.single 0 t) (GradedEq.ax (S := peanoSig) peanoRules.dropS)
    rw [peanoS_subst] at h
    simpa only [Term.subst, Subst.single_apply_self] using h
  have hS : ∀ {ε} {t u}, GradedEq peanoSig peanoTRS.rules ε t u →
      GradedEq peanoSig peanoTRS.rules ε (peanoS t) (peanoS u) := fun h ↦ by
    have h' := GradedEq.ampl (S := peanoSig) (E := peanoTRS.rules) (n := 1) ()
      (εs := fun _ ↦ _) (ts := ![_]) (ss := ![_]) (fun i ↦ by fin_cases i; exact h)
    simpa [CBE.id_apply] using h'
  have h_lhs : GradedEq peanoSig peanoTRS.rules 1 (peanoAdd one one) (peanoS one) := by
    have h := (haddS one peanoZ).trans (hS (haddZ one))
    simpa only [one_mul] using h
  have h_rhs1 : GradedEq peanoSig peanoTRS.rules 1
      (peanoAdd (peanoAdd one one) one) (peanoS (peanoAdd one one)) := by
    have h := (haddS (peanoAdd one one) peanoZ).trans (hS (haddZ (peanoAdd one one)))
    simpa only [one_mul] using h
  have h_rhs2 : GradedEq peanoSig peanoTRS.rules 1
      (peanoS (peanoAdd one one)) (peanoS (peanoS one)) := hS h_lhs
  have h_drop : GradedEq peanoSig peanoTRS.rules (LawvereQuantale.ofENNReal 1)
      (peanoS (peanoS one)) (peanoS one) := hdropS (peanoS one)
  have hall := h_lhs.trans (h_drop.sym.trans (h_rhs2.sym.trans h_rhs1.sym))
  simpa only [one_mul, mul_one] using hall

end PeanoExample

/-! ### Example 3: Cubic Completeness Counterexample (`ex:counterexample:cubic`) -/

section CubicCounterexample

/-- Four constants `a, b, c, d` (`main.tex:913`). -/
inductive CubicConst : Type where
  | a | b | c | d
  deriving DecidableEq

/-- Signature `{a, b, c, d : (), f : (id, id, id)}` (`main.tex:913-914`). -/
abbrev cubicLang : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => CubicConst
    | 3 => Unit
    | 1 | 2 | _ + 4 => PEmpty
  Relations _ := PEmpty

/-- Graded signature for `ex:counterexample:cubic` over `LawvereQuantale`. -/
noncomputable abbrev cubicSig : GradedSignature.{0, 0, 0} LawvereQuantale where
  lang := cubicLang
  sensitivity _ _ := CBE.id LawvereQuantale

/-- Nullary constant term in `cubicLang`. -/
abbrev cubicConst (k : CubicConst) : cubicLang.Term ℕ := .func (l := 0) k Fin.elim0

/-- Constant `a` in `ex:counterexample:cubic`. -/
abbrev cubicA : cubicLang.Term ℕ := cubicConst .a

/-- Constant `b` in `ex:counterexample:cubic`. -/
abbrev cubicB : cubicLang.Term ℕ := cubicConst .b

/-- Constant `c` in `ex:counterexample:cubic`. -/
abbrev cubicC : cubicLang.Term ℕ := cubicConst .c

/-- Constant `d` in `ex:counterexample:cubic`. -/
abbrev cubicD : cubicLang.Term ℕ := cubicConst .d

/-- Ternary constructor `f(t₁, t₂, t₃)` in `ex:counterexample:cubic`. -/
abbrev cubicF (t₁ t₂ t₃ : cubicLang.Term ℕ) : cubicLang.Term ℕ :=
  .func (l := 3) () ![t₁, t₂, t₃]

/-- Rules `{1 ⊢ a ↦ c, 1 ⊢ b ↦ c, 1 ⊢ c ↦ d}` (`main.tex:913`). -/
inductive cubicRules : QRel LawvereQuantale (cubicLang.Term ℕ) (cubicLang.Term ℕ) where
  | ac : cubicRules cubicA (LawvereQuantale.ofENNReal 1) cubicC
  | bc : cubicRules cubicB (LawvereQuantale.ofENNReal 1) cubicC
  | cd : cubicRules cubicC (LawvereQuantale.ofENNReal 1) cubicD

/-- The cubic counterexample TRS (`main.tex:913-914`). -/
noncomputable abbrev cubicTRS : GradedTRS cubicSig ℕ where
  rules := cubicRules
  lhs_not_var := by intro l ε r hr; cases hr <;> rfl
  vars_rhs_subset := by
    intro l ε r hr
    cases hr <;> simp [Term.varFinset]

theorem cubicTRS_isRightGround : IsRightGround cubicTRS := by
  rw [isRightGround_iff]
  intro l ε r hr
  cases hr <;> exact isGround_iff.mpr (by simp [Term.varFinset])

theorem cubicTRS_isConfluent : IsConfluent cubicSig cubicTRS := by
  refine isConfluent_of_const_rules (fun l ε r hr ↦ ?_) (fun l ε₁ r₁ ε₂ r₂ h1 h2 ↦ ?_)
  · cases hr with
    | ac => exact ⟨.a, rfl⟩
    | bc => exact ⟨.b, rfl⟩
    | cd => exact ⟨.c, rfl⟩
  · cases h1 <;> cases h2 <;> rfl

/-- Optimal solution `{x ↦ c}` at degree `3` for `f(x, x, x) =? f(a, b, d)`
(`main.tex:930`). -/
theorem cubic_solution_c_deg3 :
    IsEUnifier cubicSig cubicTRS.rules (LawvereQuantale.ofENNReal 3)
      (cubicF (.var 0) (.var 0) (.var 0)) (cubicF cubicA cubicB cubicD)
      (Subst.single 0 cubicC) := by
  rw [isEUnifier_iff]
  have hL : (cubicF (.var 0) (.var 0) (.var 0)).subst (Subst.single 0 cubicC) =
      cubicF cubicC cubicC cubicC := by
    simp only [Term.subst]
    congr 1; funext i; fin_cases i <;> exact Subst.single_apply_self 0 cubicC
  have hR : (cubicF cubicA cubicB cubicD).subst (Subst.single 0 cubicC) =
      cubicF cubicA cubicB cubicD := by
    simp only [Term.subst]
    congr 1; funext i
    fin_cases i <;>
      (change (cubicConst _).subst _ = _; simp only [Term.subst]; congr 1; funext j; exact j.elim0)
  rw [hL, hR]
  have hamp := GradedEq.ampl (S := cubicSig) (E := cubicTRS.rules) (n := 3) ()
    (εs := fun _ ↦ LawvereQuantale.ofENNReal 1)
    (ts := ![cubicC, cubicC, cubicC]) (ss := ![cubicA, cubicB, cubicD])
    (fun i ↦ by
      fin_cases i
      · exact (GradedEq.ax (S := cubicSig) cubicRules.ac).sym
      · exact (GradedEq.ax (S := cubicSig) cubicRules.bc).sym
      · exact GradedEq.ax (S := cubicSig) cubicRules.cd)
  have hdeg : (∏ i : Fin 3, cubicSig.sensitivity () i (LawvereQuantale.ofENNReal 1)) =
      LawvereQuantale.ofENNReal 3 := by
    apply LawvereQuantale.ext
    simp only [Fin.prod_univ_three, CBE.id_apply, LawvereQuantale.mul_val,
      LawvereQuantale.ofENNReal_val]
    norm_num
  rwa [hdeg] at hamp

/-- Explicit `BQNarrow` derivation (`main.tex:933-940`) computing `{x ↦ d}` at degree `4`. -/
theorem cubic_bqNarrow_d_deg4 :
    BQNarrowStar cubicSig cubicTRS
      (.state (eqTerm (embedTerm (cubicF (.var 0) (.var 0) (.var 0)))
        (embedTerm (cubicF cubicA cubicB cubicD))) [] Subst.id 1)
      (LawvereQuantale.ofENNReal 4)
      (.state trueTerm [] (Subst.single 0 (embedTerm cubicD)) (LawvereQuantale.ofENNReal 4)) := by
  let fx : cubicLang.Term ℕ := cubicF (.var 0) (.var 0) (.var 0)
  let t0 : cubicLang.Term ℕ := cubicF cubicA cubicB cubicD
  let t1 : cubicLang.Term ℕ := cubicF cubicC cubicB cubicD
  let t2 : cubicLang.Term ℕ := cubicF cubicC cubicC cubicD
  let t3 : cubicLang.Term ℕ := cubicF cubicD cubicC cubicD
  let t4 : cubicLang.Term ℕ := cubicF cubicD cubicD cubicD
  have hconst_sub0 : ∀ (k : CubicConst) (σ : Subst cubicLang ℕ),
      (cubicConst k).subst σ = cubicConst k := fun k σ ↦ by
    simp only [cubicConst, Term.subst]; congr 1; funext j; exact j.elim0
  have hconst_emb_sub : ∀ (k : CubicConst) (σ : Subst (extLang cubicLang) ℕ),
      (embedTerm (cubicConst k)).subst σ = embedTerm (cubicConst k) := fun k σ ↦
    (subst_congr fun z hz ↦ by
      rw [embedTerm_varFinset] at hz
      simp [Term.varFinset] at hz).trans (Subst.subst_id _)
  have hren : (Subst.id : Subst cubicLang ℕ).IsRenaming := Subst.isRenaming_id
  have hfresh : ∀ (e : (extLang cubicLang).Term ℕ)
      (C : List ((extLang cubicLang).Term ℕ × (extLang cubicLang).Term ℕ))
      (σ : Subst (extLang cubicLang) ℕ) (k : CubicConst),
      Disjoint (e.varFinset ∪ eqListVars C ∪ σ.supportVars)
        (embedTerm ((cubicConst k).subst Subst.id)).varFinset := fun e C σ k ↦ by
    rw [Subst.subst_id, embedTerm_varFinset]
    simp [Term.varFinset]
  have hnv : ∀ (a₁ b₁ c₁ : cubicLang.Term ℕ) (i : Fin 3) (k : CubicConst),
      (![a₁, b₁, c₁] i = cubicConst k) →
      [1, i.val] ∈ nvposFinset (eqTerm (embedTerm fx) (embedTerm (cubicF a₁ b₁ c₁))) := by
    intro a₁ b₁ c₁ i k hi
    rw [mem_nvposFinset_iff]
    refine ⟨0, (embedLHom cubicLang).onFunction k, Fin.elim0, ?_⟩
    rw [subtermAt_eqTerm_right, embedTerm_subtermAt, cubicF, subtermAt_func_cons]
    simp only [i.isLt, ↓reduceDIte, subtermAt_nil, hi, Option.map_some, cubicConst, embedTerm_func]
    congr 2; funext j; exact j.elim0
  have hsub_at : ∀ (a₁ b₁ c₁ : cubicLang.Term ℕ) (i : Fin 3) (k : CubicConst),
      (![a₁, b₁, c₁] i = cubicConst k) →
      subtermAt (eqTerm (embedTerm fx) (embedTerm (cubicF a₁ b₁ c₁))) [1, i.val] =
        some (embedTerm (cubicConst k)) := by
    intro a₁ b₁ c₁ i k hi
    rw [subtermAt_eqTerm_right, embedTerm_subtermAt, cubicF, subtermAt_func_cons]
    simp only [i.isLt, ↓reduceDIte, subtermAt_nil, hi, Option.map_some]
  have hgrade : ∀ (a₁ b₁ c₁ : cubicLang.Term ℕ) (i : ℕ) (hi : i < 3) (ζ : LawvereQuantale),
      posGrade (extSig cubicSig) [1, i]
        (eqTerm (embedTerm fx) (embedTerm (cubicF a₁ b₁ c₁))) ζ = ζ := by
    intro a₁ b₁ c₁ i hi ζ
    rw [posGrade_eqTerm_right, posGrade_embedTerm, posGrade_func_cons]
    simp only [hi, ↓reduceDIte, posGrade_nil, CBE.comp_apply, CBE.id_apply]
  have hrep0 : ∀ (a₁ b₁ c₁ u : cubicLang.Term ℕ),
      replaceAt (eqTerm (embedTerm fx) (embedTerm (cubicF a₁ b₁ c₁))) [1, 0] (embedTerm u) =
        eqTerm (embedTerm fx) (embedTerm (cubicF u b₁ c₁)) := by
    intro a₁ b₁ c₁ u
    rw [replaceAt_eqTerm_right, ← embedTerm_replaceAt]
    congr 2; rw [replaceAt_func_cons]; congr 1; funext j; fin_cases j <;> simp [replaceAt_nil]
  have hrep1 : ∀ (a₁ b₁ c₁ u : cubicLang.Term ℕ),
      replaceAt (eqTerm (embedTerm fx) (embedTerm (cubicF a₁ b₁ c₁))) [1, 1] (embedTerm u) =
        eqTerm (embedTerm fx) (embedTerm (cubicF a₁ u c₁)) := by
    intro a₁ b₁ c₁ u
    rw [replaceAt_eqTerm_right, ← embedTerm_replaceAt]
    congr 2; rw [replaceAt_func_cons]; congr 1; funext j; fin_cases j <;> simp [replaceAt_nil]
  have hs1 : BQNarrowStep cubicSig cubicTRS
      (.state (eqTerm (embedTerm fx) (embedTerm t0)) [] Subst.id 1)
      (LawvereQuantale.ofENNReal 1)
      (.state (eqTerm (embedTerm fx) (embedTerm t1))
        [(embedTerm cubicA, embedTerm cubicA)] Subst.id (LawvereQuantale.ofENNReal 1)) := by
    have h := BQNarrowStep.lp (S := cubicSig) (R := cubicTRS) (C := []) (σ := Subst.id) (δ := 1)
      (p := [1, 0]) (t := embedTerm cubicA) Subst.id (eqTerm_ne_trueTerm _ _)
      (hnv cubicA cubicB cubicD 0 .a rfl) (hsub_at cubicA cubicB cubicD 0 .a rfl)
      cubicRules.ac hren (hfresh _ _ _ .a)
    rw [hgrade cubicA cubicB cubicD 0 (by omega), one_mul, hconst_sub0, hconst_sub0,
      hconst_emb_sub, hrep0] at h
    exact h
  have hs2 : BQNarrowStep cubicSig cubicTRS
      (.state (eqTerm (embedTerm fx) (embedTerm t1))
        [(embedTerm cubicA, embedTerm cubicA)] Subst.id (LawvereQuantale.ofENNReal 1))
      (LawvereQuantale.ofENNReal 1)
      (.state (eqTerm (embedTerm fx) (embedTerm t2))
        [(embedTerm cubicB, embedTerm cubicB), (embedTerm cubicA, embedTerm cubicA)]
        Subst.id (LawvereQuantale.ofENNReal 2)) := by
    have h := BQNarrowStep.lp (S := cubicSig) (R := cubicTRS)
      (C := [(embedTerm cubicA, embedTerm cubicA)]) (σ := Subst.id)
      (δ := LawvereQuantale.ofENNReal 1) (p := [1, 1]) (t := embedTerm cubicB) Subst.id
      (eqTerm_ne_trueTerm _ _)
      (hnv cubicC cubicB cubicD 1 .b rfl) (hsub_at cubicC cubicB cubicD 1 .b rfl)
      cubicRules.bc hren (hfresh _ _ _ .b)
    have h11 : LawvereQuantale.ofENNReal 1 * LawvereQuantale.ofENNReal 1 =
        LawvereQuantale.ofENNReal 2 := by
      apply LawvereQuantale.ext; simp only [LawvereQuantale.mul_val, LawvereQuantale.ofENNReal_val]
      norm_num
    rw [hgrade cubicC cubicB cubicD 1 (by omega), h11, hconst_sub0, hconst_sub0,
      hconst_emb_sub, hrep1] at h
    exact h
  have hs3 : BQNarrowStep cubicSig cubicTRS
      (.state (eqTerm (embedTerm fx) (embedTerm t2))
        [(embedTerm cubicB, embedTerm cubicB), (embedTerm cubicA, embedTerm cubicA)]
        Subst.id (LawvereQuantale.ofENNReal 2))
      (LawvereQuantale.ofENNReal 1)
      (.state (eqTerm (embedTerm fx) (embedTerm t3))
        [(embedTerm cubicC, embedTerm cubicC), (embedTerm cubicB, embedTerm cubicB),
          (embedTerm cubicA, embedTerm cubicA)]
        Subst.id (LawvereQuantale.ofENNReal 3)) := by
    have h := BQNarrowStep.lp (S := cubicSig) (R := cubicTRS)
      (C := [(embedTerm cubicB, embedTerm cubicB), (embedTerm cubicA, embedTerm cubicA)])
      (σ := Subst.id) (δ := LawvereQuantale.ofENNReal 2) (p := [1, 0]) (t := embedTerm cubicC)
      Subst.id (eqTerm_ne_trueTerm _ _) (hnv cubicC cubicC cubicD 0 .c rfl)
      (hsub_at cubicC cubicC cubicD 0 .c rfl) cubicRules.cd hren (hfresh _ _ _ .c)
    have h21 : LawvereQuantale.ofENNReal 2 * LawvereQuantale.ofENNReal 1 =
        LawvereQuantale.ofENNReal 3 := by
      apply LawvereQuantale.ext; simp only [LawvereQuantale.mul_val, LawvereQuantale.ofENNReal_val]
      norm_num
    rw [hgrade cubicC cubicC cubicD 0 (by omega), h21, hconst_sub0, hconst_sub0,
      hconst_emb_sub, hrep0] at h
    exact h
  have hs4 : BQNarrowStep cubicSig cubicTRS
      (.state (eqTerm (embedTerm fx) (embedTerm t3))
        [(embedTerm cubicC, embedTerm cubicC), (embedTerm cubicB, embedTerm cubicB),
          (embedTerm cubicA, embedTerm cubicA)]
        Subst.id (LawvereQuantale.ofENNReal 3))
      (LawvereQuantale.ofENNReal 1)
      (.state (eqTerm (embedTerm fx) (embedTerm t4))
        [(embedTerm cubicC, embedTerm cubicC), (embedTerm cubicC, embedTerm cubicC),
          (embedTerm cubicB, embedTerm cubicB), (embedTerm cubicA, embedTerm cubicA)]
        Subst.id (LawvereQuantale.ofENNReal 4)) := by
    have h := BQNarrowStep.lp (S := cubicSig) (R := cubicTRS)
      (C := [(embedTerm cubicC, embedTerm cubicC), (embedTerm cubicB, embedTerm cubicB),
        (embedTerm cubicA, embedTerm cubicA)])
      (σ := Subst.id) (δ := LawvereQuantale.ofENNReal 3) (p := [1, 1]) (t := embedTerm cubicC)
      Subst.id (eqTerm_ne_trueTerm _ _) (hnv cubicD cubicC cubicD 1 .c rfl)
      (hsub_at cubicD cubicC cubicD 1 .c rfl) cubicRules.cd hren (hfresh _ _ _ .c)
    have h31 : LawvereQuantale.ofENNReal 3 * LawvereQuantale.ofENNReal 1 =
        LawvereQuantale.ofENNReal 4 := by
      apply LawvereQuantale.ext; simp only [LawvereQuantale.mul_val, LawvereQuantale.ofENNReal_val]
      norm_num
    rw [hgrade cubicD cubicC cubicD 1 (by omega), h31, hconst_sub0, hconst_sub0,
      hconst_emb_sub, hrep1] at h
    exact h
  let C4 := [(embedTerm cubicC, embedTerm cubicC), (embedTerm cubicC, embedTerm cubicC),
    (embedTerm cubicB, embedTerm cubicB), (embedTerm cubicA, embedTerm cubicA)]
  have hs5 : BQNarrowStep cubicSig cubicTRS
      (.state (eqTerm (embedTerm fx) (embedTerm t4)) C4 Subst.id (LawvereQuantale.ofENNReal 4))
      1
      (.state trueTerm ((embedTerm fx, embedTerm t4) :: C4) Subst.id
        (LawvereQuantale.ofENNReal 4)) := by
    have h := BQNarrowStep.con (S := cubicSig) (R := cubicTRS) (a := embedTerm fx)
      (b := embedTerm t4) (C := C4) (σ := Subst.id) (δ := LawvereQuantale.ofENNReal 4)
    rwa [Subst.subst_id, Subst.subst_id] at h
  have hgD : IsGround (embedTerm cubicD) :=
    (isGround_embedTerm cubicD).mpr
      (isGround_iff.mpr (by simp [Term.varFinset]))
  have hmgu : IsMGU ((embedTerm fx, embedTerm t4) :: C4) (Subst.single 0 (embedTerm cubicD)) := by
    refine isMGU_single_of_ground hgD ?_ ?_
    · rw [unifies_iff]
      intro pair hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · dsimp only [fx, t4]
        rw [embedTerm_func (L := cubicLang) (n := 3) (),
          embedTerm_func (L := cubicLang) (n := 3) ()]
        simp only [Term.subst]
        congr 1; funext i
        fin_cases i <;>
          (change (embedTerm (.var 0)).subst (Subst.single 0 (embedTerm cubicD)) =
              (embedTerm (cubicConst .d)).subst (Subst.single 0 (embedTerm cubicD))
           rw [embedTerm_var, Term.subst, Subst.single_apply_self, hconst_emb_sub])
      · simp only [C4, List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl | rfl | rfl <;> rfl
    · intro τ hτ
      have h1 := unifies_iff.mp hτ _ List.mem_cons_self
      simp only [fx, t4, embedTerm_func, Term.subst] at h1
      injection h1 with _ _ hts
      have h0 := congrFun hts 0
      simpa [Matrix.cons_val_zero, embedTerm_var, hconst_emb_sub] using h0
  have hs6 : BQNarrowStep cubicSig cubicTRS
      (.state trueTerm ((embedTerm fx, embedTerm t4) :: C4) Subst.id (LawvereQuantale.ofENNReal 4))
      1
      (.state trueTerm [] (Subst.single 0 (embedTerm cubicD)) (LawvereQuantale.ofENNReal 4)) := by
    have h := BQNarrowStep.su (S := cubicSig) (R := cubicTRS) (e := trueTerm)
      (C := (embedTerm fx, embedTerm t4) :: C4) (σ := Subst.id)
      (ρ := Subst.single 0 (embedTerm cubicD)) (δ := LawvereQuantale.ofENNReal 4)
      (List.cons_ne_nil _ _) hmgu
    rwa [Subst.id_comp] at h
  have h14 := bqNarrowStar_trans (bqNarrowStar_trans (bqNarrowStar_single hs1)
    (bqNarrowStar_single hs2))
    (bqNarrowStar_trans (bqNarrowStar_single hs3) (bqNarrowStar_single hs4))
  have h56 := bqNarrowStar_trans (bqNarrowStar_single hs5) (bqNarrowStar_single hs6)
  have hall := bqNarrowStar_trans h14 h56
  have hdeg4 : (LawvereQuantale.ofENNReal 1 * LawvereQuantale.ofENNReal 1) *
      (LawvereQuantale.ofENNReal 1 * LawvereQuantale.ofENNReal 1) * (1 * 1) =
      LawvereQuantale.ofENNReal 4 := by
    apply LawvereQuantale.ext
    simp only [LawvereQuantale.mul_val, LawvereQuantale.one_val, LawvereQuantale.ofENNReal_val]
    norm_num
  rwa [hdeg4] at hall

/-- Minimum rewrite distance to `d` in `cubicTRS`. -/
private def cubicCost : CubicConst → ENNReal
  | .a => 2
  | .b => 2
  | .c => 1
  | .d => 0

/-- Full negative completeness counterexample (`ex:counterexample:cubic`, `main.tex:912-940`):
no `BQNarrow` derivation for `f(x, x, x) =? f(a, b, d)` reaches `true` with degree `≥ 3` in
`LawvereQuantale` (i.e. cost `≤ 3`); every successful derivation has cost `≥ 4`. -/
theorem cubic_bqNarrow_no_deg3 {σ : Subst (extLang cubicLang) ℕ} {δ : LawvereQuantale}
    (h : BQNarrowStar cubicSig cubicTRS
      (.state (eqTerm (embedTerm (cubicF (.var 0) (.var 0) (.var 0)))
        (embedTerm (cubicF cubicA cubicB cubicD))) [] Subst.id 1)
      δ (.state trueTerm [] σ δ)) :
    ¬ (LawvereQuantale.ofENNReal 3 ≤ δ) := by
  let fx : cubicLang.Term ℕ := cubicF (.var 0) (.var 0) (.var 0)
  have hconst_sub0 : ∀ (k : CubicConst) (τ : Subst cubicLang ℕ),
      (cubicConst k).subst τ = cubicConst k := fun k τ ↦ by
    simp only [cubicConst, Term.subst]; congr 1; funext j; exact j.elim0
  have hconst_sub : ∀ (k : CubicConst) (τ : Subst (extLang cubicLang) ℕ),
      (embedTerm (cubicConst k)).subst τ = embedTerm (cubicConst k) := fun k τ ↦
    (subst_congr fun z hz ↦ by
      rw [embedTerm_varFinset] at hz; simp [Term.varFinset] at hz).trans
      (Subst.subst_id _)
  have hwalk : ∀ (n : ℕ) (e : (extLang cubicLang).Term ℕ)
      (C : List ((extLang cubicLang).Term ℕ × (extLang cubicLang).Term ℕ))
      (τ : Subst (extLang cubicLang) ℕ) (γ ε : LawvereQuantale),
      ((∃ k₁ k₂ : CubicConst,
          e = eqTerm (embedTerm fx)
            (embedTerm (cubicF (cubicConst k₁) (cubicConst k₂) cubicD)) ∧
          4 ≤ γ.val + cubicCost k₁ + cubicCost k₂) ∨
        (e = trueTerm ∧ 4 ≤ γ.val)) →
      QRel.pow (BQNarrowStep cubicSig cubicTRS) n (.state e C τ γ) ε
        (.state trueTerm [] σ δ) →
      4 ≤ δ.val := by
    intro n
    induction n with
    | zero =>
      intro e C τ γ ε hinv h0
      rcases QRel.pow_zero_iff.mp h0 with ⟨heq, _⟩
      injection heq with he _ _ hγ
      rcases hinv with ⟨k₁, k₂, he', _⟩ | ⟨_, h4⟩
      · exact absurd (he'.symm.trans he) (eqTerm_ne_trueTerm _ _)
      · rwa [← hγ]
    | succ k ih =>
      intro e C τ γ ε hinv hk
      rcases QRel.pow_succ_iff.mp hk with ⟨mid, ε₁, ε₂, hstep, hrest, _⟩
      have hmid_star : BQNarrowStar cubicSig cubicTRS mid ε₂ (.state trueTerm [] σ δ) :=
        bqNarrowStar_iff.mpr ⟨k, hrest⟩
      cases hstep with
      | @lp _ u _ _ _ p l r ζ ρ hne hp hsub hrule _ _ =>
        rcases hinv with ⟨k₁, k₂, rfl, h4⟩ | ⟨rfl, _⟩
        · rcases bqNarrow_unifSetEquations_factor hmid_star with ⟨θ, _, hθ⟩
          have hpair : ((embedTerm (l.subst ρ)).subst τ).subst θ = (u.subst τ).subst θ :=
            unifies_iff.mp hθ _ List.mem_cons_self
          have hl_const : ∃ kl : CubicConst, l = cubicConst kl ∧
              ((kl = .a ∧ r = cubicC) ∨ (kl = .b ∧ r = cubicC) ∨ (kl = .c ∧ r = cubicD)) ∧
              ζ = LawvereQuantale.ofENNReal 1 := by
            cases hrule with
            | ac => exact ⟨.a, rfl, Or.inl ⟨rfl, rfl⟩, rfl⟩
            | bc => exact ⟨.b, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩
            | cd => exact ⟨.c, rfl, Or.inr (Or.inr ⟨rfl, rfl⟩), rfl⟩
          rcases hl_const with ⟨kl, rfl, hkr, rfl⟩
          rw [hconst_sub0, hconst_sub, hconst_sub] at hpair
          cases p with
          | nil =>
            rw [subtermAt_nil, Option.some.injEq] at hsub; subst hsub
            rw [eqTerm_subst, eqTerm_subst] at hpair
            exact absurd hpair (eqTerm_ne_embedTerm _ _ _).symm
          | cons i p' =>
            cases i with
            | zero =>
              cases p' with
              | nil =>
                rw [subtermAt_eqTerm_left, subtermAt_nil, Option.some.injEq] at hsub
                subst hsub
                dsimp only [fx] at hpair
                rw [embedTerm_func, embedTerm_func, Term.subst, Term.subst] at hpair
                cases hpair
              | cons j p'' =>
                rw [subtermAt_eqTerm_left, embedTerm_subtermAt] at hsub
                dsimp only [fx] at hsub
                rw [subtermAt_func_cons] at hsub
                split_ifs at hsub with hj
                · cases p'' with
                  | nil =>
                    rw [mem_nvposFinset_iff] at hp
                    rcases hp with ⟨m, f', ts', hfn⟩
                    rw [subtermAt_eqTerm_left, embedTerm_subtermAt] at hfn
                    dsimp only [fx] at hfn
                    rw [subtermAt_func_cons] at hfn
                    simp only [hj, ↓reduceDIte, subtermAt_nil] at hfn
                    have hvar : (![Term.var 0, Term.var 0, Term.var 0] :
                        Fin 3 → cubicLang.Term ℕ) ⟨j, hj⟩ = .var 0 := by
                      have : (⟨j, hj⟩ : Fin 3) = 0 ∨ (⟨j, hj⟩ : Fin 3) = 1 ∨
                          (⟨j, hj⟩ : Fin 3) = 2 := by omega
                      rcases this with h | h | h <;> simp [h]
                    rw [hvar, Option.map_some, embedTerm_var, Option.some.injEq] at hfn
                    cases hfn
                  | cons _ _ =>
                    have hvar : (![Term.var 0, Term.var 0, Term.var 0] :
                        Fin 3 → cubicLang.Term ℕ) ⟨j, hj⟩ = .var 0 := by
                      have : (⟨j, hj⟩ : Fin 3) = 0 ∨ (⟨j, hj⟩ : Fin 3) = 1 ∨
                          (⟨j, hj⟩ : Fin 3) = 2 := by omega
                      rcases this with h | h | h <;> simp [h]
                    rw [hvar, subtermAt_var_cons, Option.map_none] at hsub; cases hsub
                · rw [Option.map_none] at hsub; cases hsub
            | succ i' =>
              cases i' with
              | zero =>
                cases p' with
                | nil =>
                  rw [subtermAt_eqTerm_right, subtermAt_nil, Option.some.injEq] at hsub
                  subst hsub
                  rw [embedTerm_func, embedTerm_func, Term.subst, Term.subst] at hpair
                  cases hpair
                | cons j p'' =>
                  cases p'' with
                  | nil =>
                    have hlt3 : j < 3 := by
                      rw [subtermAt_eqTerm_right, embedTerm_subtermAt,
                        subtermAt_func_cons] at hsub
                      split_ifs at hsub with hj
                      · exact hj
                      · rw [Option.map_none] at hsub; cases hsub
                    have hgrade1 : posGrade (extSig cubicSig) [1, j]
                        (eqTerm (embedTerm fx) (embedTerm (cubicF (cubicConst k₁) (cubicConst k₂)
                          cubicD))) (LawvereQuantale.ofENNReal 1) =
                        LawvereQuantale.ofENNReal 1 := by
                      rw [posGrade_eqTerm_right, posGrade_embedTerm, posGrade_func_cons]
                      simp only [hlt3, ↓reduceDIte, posGrade_nil, CBE.comp_apply, CBE.id_apply]
                    have hr_c : ∃ kr : CubicConst, r = cubicConst kr ∧
                        cubicCost kl = cubicCost kr + 1 := by
                      rcases hkr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact ⟨.c, rfl, by simp [cubicCost]; norm_num⟩
                      · exact ⟨.c, rfl, by simp [cubicCost]; norm_num⟩
                      · exact ⟨.d, rfl, by simp [cubicCost]⟩
                    rcases hr_c with ⟨kr, rfl, hcost_step⟩
                    have hsub_idx : j = 0 ∨ j = 1 ∨ j = 2 := by omega
                    rcases hsub_idx with rfl | rfl | rfl
                    · rw [subtermAt_eqTerm_right, embedTerm_subtermAt,
                        subtermAt_func_cons] at hsub
                      simp only [Nat.zero_lt_succ, ↓reduceDIte, subtermAt_nil,
                        Option.map_some, Option.some.injEq] at hsub
                      change embedTerm (cubicConst k₁) = u at hsub
                      subst hsub
                      rw [hconst_sub, hconst_sub] at hpair
                      have hkl : kl = k₁ := by
                        have := embedTerm_injective hpair
                        injection this with _ hf _
                      subst hkl
                      refine ih _ _ _ _ _ (Or.inl ⟨kr, k₂, ?_, ?_⟩) hrest
                      · rw [hconst_sub0, replaceAt_eqTerm_right, ← embedTerm_replaceAt]
                        congr 2; rw [replaceAt_func_cons]
                        congr 1; funext m; fin_cases m <;> simp [replaceAt_nil]
                      · rw [hgrade1, LawvereQuantale.mul_val, LawvereQuantale.ofENNReal_val]
                        rw [hcost_step] at h4
                        calc (4 : ENNReal) ≤ γ.val + (cubicCost kr + 1) + cubicCost k₂ := h4
                          _ = γ.val + 1 + cubicCost kr + cubicCost k₂ := by ring
                    · rw [subtermAt_eqTerm_right, embedTerm_subtermAt,
                        subtermAt_func_cons] at hsub
                      simp only [show (1 : ℕ) < 3 by omega, ↓reduceDIte, subtermAt_nil,
                        Option.map_some, Option.some.injEq] at hsub
                      change embedTerm (cubicConst k₂) = u at hsub
                      subst hsub
                      rw [hconst_sub, hconst_sub] at hpair
                      have hkl : kl = k₂ := by
                        have := embedTerm_injective hpair
                        injection this with _ hf _
                      subst hkl
                      refine ih _ _ _ _ _ (Or.inl ⟨k₁, kr, ?_, ?_⟩) hrest
                      · rw [hconst_sub0, replaceAt_eqTerm_right, ← embedTerm_replaceAt]
                        congr 2; rw [replaceAt_func_cons]
                        congr 1; funext m; fin_cases m <;> simp [replaceAt_nil]
                      · rw [hgrade1, LawvereQuantale.mul_val, LawvereQuantale.ofENNReal_val]
                        rw [hcost_step] at h4
                        calc (4 : ENNReal) ≤ γ.val + cubicCost k₁ + (cubicCost kr + 1) := h4
                          _ = γ.val + 1 + cubicCost k₁ + cubicCost kr := by ring
                    · rw [subtermAt_eqTerm_right, embedTerm_subtermAt,
                        subtermAt_func_cons] at hsub
                      simp only [show (2 : ℕ) < 3 by omega, ↓reduceDIte, subtermAt_nil,
                        Option.map_some, Option.some.injEq] at hsub
                      change embedTerm cubicD = u at hsub
                      subst hsub
                      rw [hconst_sub, hconst_sub] at hpair
                      have hkl : kl = .d := by
                        have := embedTerm_injective hpair
                        injection this with _ hf _
                      rcases hkr with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                        exact absurd (h1.symm.trans hkl) (by decide)
                  | cons m p''' =>
                    rw [subtermAt_eqTerm_right, embedTerm_subtermAt,
                      subtermAt_func_cons] at hsub
                    split_ifs at hsub with hj
                    · have h0 : ∀ idx : Fin 3,
                          subtermAt ((![cubicConst k₁, cubicConst k₂, cubicD] :
                            Fin 3 → cubicLang.Term ℕ) idx) (m :: p''') = none := fun idx ↦ by
                        fin_cases idx <;>
                          simp [subtermAt_func_cons]
                      rw [h0 ⟨j, hj⟩, Option.map_none] at hsub; cases hsub
                    · rw [Option.map_none] at hsub; cases hsub
              | succ m =>
                rw [subtermAt_eqTerm_ge_two _ _ (Nat.le_add_left 2 m)] at hsub; cases hsub
        · exact absurd rfl hne
      | su _ _ => exact ih _ _ _ _ _ hinv hrest
      | cla _ =>
        cases k with
        | zero => rcases QRel.pow_zero_iff.mp hrest with ⟨hbad, _⟩; cases hbad
        | succ m => rcases QRel.pow_succ_iff.mp hrest with ⟨_, _, _, hbad, _, _⟩; cases hbad
      | con =>
        rcases hinv with ⟨k₁, k₂, heq, h4⟩ | ⟨hbad, _⟩
        · rcases eqTerm_inj heq with ⟨rfl, rfl⟩
          rcases bqNarrow_unifSetEquations_factor hmid_star with ⟨θ, _, hθ⟩
          have hpair := unifies_iff.mp hθ _ List.mem_cons_self
          dsimp only [fx] at hpair
          rw [embedTerm_func, embedTerm_func, Term.subst, Term.subst,
            Term.subst, Term.subst] at hpair
          injection hpair with _ _ hts
          have h0 := congrFun hts 0
          have h1 := congrFun hts 1
          have h2 := congrFun hts 2
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            embedTerm_var, hconst_sub] at h0 h1 h2
          have hk1 : k₁ = .d := by
            have := embedTerm_injective (h0.symm.trans h2)
            injection this with _ hf _
          have hk2 : k₂ = .d := by
            have := embedTerm_injective (h1.symm.trans h2)
            injection this with _ hf _
          subst hk1; subst hk2
          simp only [cubicCost, add_zero] at h4
          exact ih _ _ _ _ _ (Or.inr ⟨rfl, h4⟩) hrest
        · exact absurd hbad (eqTerm_ne_trueTerm _ _)
  rcases bqNarrowStar_iff.mp h with ⟨n, hn⟩
  have h4 : (4 : ENNReal) ≤ δ.val := hwalk n _ [] Subst.id 1 δ
    (Or.inl ⟨.a, .b, rfl, by simp [cubicCost]; norm_num⟩) hn
  intro hle
  rw [LawvereQuantale.le_iff, LawvereQuantale.ofENNReal_val] at hle
  have h43 : (4 : ENNReal) ≤ 3 := h4.trans hle
  norm_num at h43

end CubicCounterexample

end Papers.arxiv_2507_19630
