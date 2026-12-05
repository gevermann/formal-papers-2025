module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuno Barros e Sá, "Improper currents in
   theories with local invariance", arXiv:2508.10540 (v1), https://arxiv.org/abs/2508.10540.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10540.CoefficientSystem
public import Papers.arxiv_2508_10540.CurrentJetExpansion
public import Papers.arxiv_2508_10540.JetCalculus
public import Papers.arxiv_2508_10540.NoetherTheorems
public import Papers.arxiv_2508_10540.VariationalCalculus
public import Papers.arxiv_2508_10540.VariationalJet

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Section 3 (Part III): Backward Recursion Solution and Consistency Check

Solves the rewritten symmetric/remainder coefficient recurrence backward from top order `P` down
to `i = 0` (`\eqref{b1}`–`\eqref{b3}`), verifies the consistency check (`\eqref{177}`), and
recovers Noether's Second Theorem (`\eqref{bquatro}`) from the improperness coefficients in
Section 3 of Nuno Barros e Sá, *"Improper currents in theories with local invariance"*
(`arXiv:2508.10540v1`), under standard Lean axioms.

## Main Definitions and Theorems

* `currentSymPart_closed_form`, `currentSymPart_eq_low`, `currentSymPart_eq_high`: backward
  recursion closed forms for `j_a^{(μ_i … μ_0)}` (`\eqref{159}`–`\eqref{161}`).
* `jCoeff_closed_form`, `jCoeff_eq_low`, `jCoeff_eq_high`: full closed forms for `j_a^{μ_i … μ_0}`
  (`\eqref{b1}`, `\eqref{b2}`).
* `jCoeff_zero_eq`, `spacetimeDiv_jCoeff_zero_eq`, `noether_second_from_improper_consistency`:
  lowest-order current formula `\eqref{b3}`, off-shell remainder annihilation in `∂_{μ_0} j_a^{μ_0}`
  (`main.tex:177`), and algebraic recovery of Noether's Second Theorem (`\eqref{bquatro}`).

Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2508_10540

open MeasureTheory Topology Filter
open scoped ContDiff

private def eCons {D k : ℕ} : (Fin D × (Fin k → Fin D)) ≃ (Fin (k + 1) → Fin D) :=
  ⟨fun p ↦ Fin.cons p.1 p.2, fun γ ↦ (γ 0, Fin.tail γ),
   fun _ ↦ Prod.ext (by simp) (by simp), Fin.cons_self_tail⟩

private theorem partialDeriv_univ {D : ℕ} {ι : Type*} [Fintype ι] (ν : Fin D)
    {F : ι → EuclideanSpace ℝ (Fin D) → ℝ} (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv ν (fun y ↦ ∑ i, F i y) x = ∑ i, partialDeriv ν (F i) x :=
  partialDeriv_sum ν Finset.univ fun i _ ↦ (hF i).differentiable (by simp) x

private theorem sum_fin_sub_eq_zero {a b : ℕ} (h : a ≤ b) (F : Fin (a - b) → ℝ) :
    (∑ l : Fin (a - b), F l) = 0 :=
  Finset.sum_eq_zero fun l _ ↦ False.elim (by have hl := l.2; omega)

private theorem sum_fin_succ_cast {a b : ℕ} (h : a = b + 1) (f : Fin a → ℝ) :
    (∑ j : Fin a, f j) = f ⟨0, by omega⟩ + ∑ j : Fin b, f ⟨j.1 + 1, by omega⟩ := by
  subst h; exact Fin.sum_univ_succ f

/-! ### 1. Backward Recursion Solution -/

private theorem sum_partialDeriv_append_step {D : ℕ}
    (G : (k : ℕ) → (Fin (k + 1) → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (hG : ∀ k γ, ContDiff ℝ ∞ (G k γ))
    (hG_congr : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) {γ₁ : Fin (k₁ + 1) → Fin D}
      {γ₂ : Fin (k₂ + 1) → Fin D}, γ₁ = γ₂ ∘ finCongr (by omega) → ∀ z, G k₁ γ₁ z = G k₂ γ₂ z)
    (i s shift : ℕ) (sgn : ℕ → ℝ) (hsgn : ∀ l, -sgn l = sgn (l + 1))
    (μ : Fin (i + 1) → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    -∑ ν₀ : Fin D, partialDeriv ν₀ (fun y ↦ ∑ l : Fin s, sgn l.1 *
        ∑ ν : Fin (l.1 + shift) → Fin D, iteratedPartial ν (fun z ↦
          G ((i + 1) + (l.1 + shift)) (appendAfterCurrentIdx (Fin.snoc μ ν₀) ν) z) y) x =
      ∑ l : Fin s, sgn (l.1 + 1) * ∑ ν : Fin (l.1 + 1 + shift) → Fin D,
        iteratedPartial ν (fun z ↦ G (i + (l.1 + 1 + shift))
          (appendAfterCurrentIdx μ ν) z) x := by
  have hpd : ∀ ν₀ : Fin D, partialDeriv ν₀ (fun y ↦ ∑ l : Fin s, sgn l.1 *
        ∑ ν : Fin (l.1 + shift) → Fin D, iteratedPartial ν (fun z ↦
          G ((i + 1) + (l.1 + shift)) (appendAfterCurrentIdx (Fin.snoc μ ν₀) ν) z) y) x =
      ∑ l : Fin s, sgn l.1 * ∑ ν : Fin (l.1 + shift) → Fin D,
        iteratedPartial (Fin.cons ν₀ ν) (fun z ↦
          G (i + (l.1 + shift + 1)) (appendAfterCurrentIdx μ (Fin.cons ν₀ ν)) z) x := by
    intro ν₀
    rw [partialDeriv_univ ν₀ fun l ↦ contDiff_const.mul <| ContDiff.sum fun ν _ ↦
      contDiff_top_iteratedPartial ν (hG _ _)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [partialDeriv_const_mul, partialDeriv_univ ν₀ fun ν ↦
      contDiff_top_iteratedPartial ν (hG _ _)]
    congr 1; refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← iteratedPartial_cons]; congr 1; ext z
    exact hG_congr (by omega) (appendAfterCurrentIdx_snoc_eq_cons μ ν₀ ν) z
  simp_rw [hpd]
  have hneg : -∑ ν₀ : Fin D, ∑ l : Fin s, sgn l.1 * ∑ ν : Fin (l.1 + shift) → Fin D,
      iteratedPartial (Fin.cons ν₀ ν) (fun z ↦
        G (i + (l.1 + shift + 1)) (appendAfterCurrentIdx μ (Fin.cons ν₀ ν)) z) x =
    ∑ l : Fin s, -∑ ν₀ : Fin D, sgn l.1 * ∑ ν : Fin (l.1 + shift) → Fin D,
      iteratedPartial (Fin.cons ν₀ ν) (fun z ↦
        G (i + (l.1 + shift + 1)) (appendAfterCurrentIdx μ (Fin.cons ν₀ ν)) z) x := by
    rw [Finset.sum_comm, Finset.sum_neg_distrib]
  rw [hneg]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.mul_sum, ← neg_mul, hsgn l.1]; congr 1
  rw [← Fintype.sum_prod_type']
  let e : (Fin D × (Fin (l.1 + shift) → Fin D)) ≃ (Fin (l.1 + 1 + shift) → Fin D) :=
    eCons.trans (Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl (Fin D)))
  refine Fintype.sum_equiv e _ _ fun p ↦ ?_
  have he : e p = Fin.cons p.1 p.2 ∘ finCongr (by omega : l.1 + 1 + shift = l.1 + shift + 1) := rfl
  have h1 : appendAfterCurrentIdx μ (e p) = appendAfterCurrentIdx μ (Fin.cons p.1 p.2) ∘
      finCongr (by omega : i + (l.1 + 1 + shift) + 1 = i + (l.1 + shift + 1) + 1) := by
    funext ⟨k, hk⟩; dsimp only [Function.comp_apply, finCongr_apply]
    rw [appendAfterCurrentIdx_apply, appendAfterCurrentIdx_apply]
    by_cases hk1 : k < i + 1
    · simp [hk1]
    · simp only [hk1, ↓reduceDIte, Fin.val_cast, he, Function.comp_apply, finCongr_apply]
      congr 1
  have h2 : (fun z ↦ G (i + (l.1 + 1 + shift)) (appendAfterCurrentIdx μ (e p)) z) =
      fun z ↦ G (i + (l.1 + shift + 1)) (appendAfterCurrentIdx μ (Fin.cons p.1 p.2)) z := by
    ext z; exact hG_congr (by omega) h1 z
  rw [h2, he]; exact (iteratedPartial_finCongr (by omega) (Fin.cons p.1 p.2) _ x).symm

/-- Unified backward-recursion closed form for `currentSymPart` for all `i : Fin (P + 1)`
(combining Eqs. (159)–(161)). -/
theorem currentSymPart_closed_form {D N A m n P : ℕ} (hmP : m ≤ P)
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    {f : SymCoeff D N A m} (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x))
    {jCoeff : CurrentCoeff D A P} (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hj_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (expandedCurrent jCoeff ε) x = 0)
    (a : Fin A) (i : Fin (P + 1)) (μ : Fin (i.1 + 1) → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    currentSymPart jCoeff a i μ x =
      (∑ j : Fin (P - i.1), (-1 : ℝ) ^ (j.1 + 1) * ∑ ν : Fin (j.1 + 1) → Fin D,
        iteratedPartial ν (fun y ↦ currentRemPart jCoeff a ⟨i.1 + (j.1 + 1), by omega⟩
          (appendAfterCurrentIdx μ ν) y) x) +
      (∑ l : Fin (m - i.1), (-1 : ℝ) ^ l.1 * ∑ ν : Fin l.1 → Fin D,
        iteratedPartial ν (fun y ↦ ∑ I : Fin N, eulerLagrangeExpr L φ I y *
          f I a ⟨i.1 + l.1 + 1, by omega⟩ (appendAfterCurrentIdx μ ν) y) x) := by
  let GRem : (k : ℕ) → (Fin (k + 1) → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ :=
    fun k γ z ↦ if hk : k < P + 1 then currentRemPart jCoeff a ⟨k, hk⟩ γ z else 0
  let GEom : (k : ℕ) → (Fin (k + 1) → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ :=
    fun k γ z ↦ if hk : k < m then
      ∑ I : Fin N, eulerLagrangeExpr L φ I z * f I a ⟨k + 1, Nat.succ_lt_succ hk⟩ γ z else 0
  have hGRem_cd : ∀ k γ, ContDiff ℝ ∞ (GRem k γ) := fun k γ ↦ by
    by_cases hk : k < P + 1
    · simp only [GRem, hk, ↓reduceDIte]; exact contDiff_top_currentRemPart hj a ⟨k, hk⟩ γ
    · simp only [GRem, hk, ↓reduceDIte]; exact contDiff_const
  have hGEom_cd : ∀ k γ, ContDiff ℝ ∞ (GEom k γ) := fun k γ ↦ by
    by_cases hk : k < m
    · simp only [GEom, hk, ↓reduceDIte]
      exact ContDiff.sum fun I _ ↦ (contDiff_top_eulerLagrangeExpr hL hφ I).mul
        (hf I a ⟨k + 1, Nat.succ_lt_succ hk⟩ γ)
    · simp only [GEom, hk, ↓reduceDIte]; exact contDiff_const
  have hGRem_c : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) {γ₁ : Fin (k₁ + 1) → Fin D}
      {γ₂ : Fin (k₂ + 1) → Fin D}, γ₁ = γ₂ ∘ finCongr (by omega) → ∀ z,
      GRem k₁ γ₁ z = GRem k₂ γ₂ z := by
    intro k₁ k₂ hk γ₁ γ₂ hγ z; subst hk; dsimp only [GRem]
    split_ifs <;> [exact congrArg (currentRemPart jCoeff a _ · z) (by simpa using hγ); rfl]
  have hGEom_c : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) {γ₁ : Fin (k₁ + 1) → Fin D}
      {γ₂ : Fin (k₂ + 1) → Fin D}, γ₁ = γ₂ ∘ finCongr (by omega) → ∀ z,
      GEom k₁ γ₁ z = GEom k₂ γ₂ z := by
    intro k₁ k₂ hk γ₁ γ₂ hγ z; subst hk; dsimp only [GEom]
    split_ifs <;> [exact Finset.sum_congr rfl fun I _ ↦
      congrArg _ (congrArg (f I a _ · z) (by simpa using hγ)); rfl]
  suffices h : ∀ d : ℕ, ∀ j : ℕ, (hjP : j ≤ P) → d = P - j →
      ∀ (μ : Fin (j + 1) → Fin D) (x : EuclideanSpace ℝ (Fin D)),
        currentSymPart jCoeff a ⟨j, Nat.lt_succ_of_le hjP⟩ μ x =
          (∑ k : Fin (P - j), (-1 : ℝ) ^ (k.1 + 1) * ∑ ν : Fin (k.1 + 1) → Fin D,
            iteratedPartial ν (fun y ↦ GRem (j + (k.1 + 1)) (appendAfterCurrentIdx μ ν) y) x) +
          (∑ l : Fin (m - j), (-1 : ℝ) ^ l.1 * ∑ ν : Fin l.1 → Fin D,
            iteratedPartial ν (fun y ↦ GEom (j + l.1) (appendAfterCurrentIdx μ ν) y) x) by
    have hres := h (P - i.1) i.1 (Nat.lt_succ_iff.mp i.2) rfl μ x
    refine hres.trans ?_; congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ congrArg _ (Finset.sum_congr rfl fun ν _ ↦ ?_)
      congr 1; ext y; simp only [GRem, show i.1 + (k.1 + 1) < P + 1 by omega, ↓reduceDIte]
    · refine Finset.sum_congr rfl fun k _ ↦ congrArg _ (Finset.sum_congr rfl fun ν _ ↦ ?_)
      congr 1; ext y; simp only [GEom, show i.1 + k.1 < m by omega, ↓reduceDIte]
  intro d; induction d with
  | zero =>
    intro j hjP hd μ x
    have hj_eq : j = P := by omega
    subst j
    rw [Finset.sum_eq_zero fun k _ ↦ False.elim (by have := k.2; omega),
      Finset.sum_eq_zero fun l _ ↦ False.elim (by have := l.2; omega), zero_add]
    exact rewritten_jet_coeff_sym_top hmP hj hinv a μ x
  | succ d ih =>
    intro i hi hd μ x
    have hi_lt : i < P := by omega
    rw [rewritten_jet_coeff_sym_nat hmP hf_sym hj hj_pref hinv a i hi_lt μ x]
    have hih : ∀ ν₀ : Fin D, (fun y ↦
          currentSymPart jCoeff a ⟨i + 1, by omega⟩ (Fin.snoc μ ν₀) y) =
        fun y ↦ (∑ j : Fin (P - (i + 1)), (-1 : ℝ) ^ (j.1 + 1) *
            ∑ ν : Fin (j.1 + 1) → Fin D, iteratedPartial ν (fun z ↦
              GRem ((i + 1) + (j.1 + 1)) (appendAfterCurrentIdx (Fin.snoc μ ν₀) ν) z) y) +
          (∑ l : Fin (m - (i + 1)), (-1 : ℝ) ^ l.1 *
            ∑ ν : Fin l.1 → Fin D, iteratedPartial ν (fun z ↦
              GEom ((i + 1) + (l.1 + 0)) (appendAfterCurrentIdx (Fin.snoc μ ν₀) ν) z) y) :=
      fun ν₀ ↦ funext fun y ↦ ih (i + 1) (by omega) (by omega) (Fin.snoc μ ν₀) y
    have hpd_split : -∑ ν₀ : Fin D, partialDeriv ν₀ (fun y ↦
          currentSymPart jCoeff a ⟨i + 1, by omega⟩ (Fin.snoc μ ν₀) y) x =
        (-∑ ν₀ : Fin D, partialDeriv ν₀ (fun y ↦ ∑ j : Fin (P - (i + 1)), (-1 : ℝ) ^ (j.1 + 1) *
          ∑ ν : Fin (j.1 + 1) → Fin D, iteratedPartial ν (fun z ↦
            GRem ((i + 1) + (j.1 + 1)) (appendAfterCurrentIdx (Fin.snoc μ ν₀) ν) z) y) x) +
        (-∑ ν₀ : Fin D, partialDeriv ν₀ (fun y ↦ ∑ l : Fin (m - (i + 1)), (-1 : ℝ) ^ l.1 *
          ∑ ν : Fin (l.1 + 0) → Fin D, iteratedPartial ν (fun z ↦
            GEom ((i + 1) + (l.1 + 0)) (appendAfterCurrentIdx (Fin.snoc μ ν₀) ν) z) y) x) := by
      simp_rw [hih]; rw [← neg_add]; congr 1
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ν₀ _ ↦ ?_
      exact partialDeriv_add ν₀
        ((ContDiff.sum fun _ _ ↦ contDiff_const.mul <| ContDiff.sum fun ν _ ↦
          contDiff_top_iteratedPartial ν (hGRem_cd _ _)).differentiable (by simp) x)
        ((ContDiff.sum fun _ _ ↦ contDiff_const.mul <| ContDiff.sum fun ν _ ↦
          contDiff_top_iteratedPartial ν (hGEom_cd _ _)).differentiable (by simp) x)
    have hrem_step := sum_partialDeriv_append_step GRem hGRem_cd hGRem_c i (P - (i + 1)) 1
      (fun l ↦ (-1 : ℝ) ^ (l + 1)) (fun l ↦ by rw [pow_succ]; ring) μ x
    have heom_step := sum_partialDeriv_append_step GEom hGEom_cd hGEom_c i (m - (i + 1)) 0
      (fun l ↦ (-1 : ℝ) ^ l) (fun l ↦ by rw [pow_succ]; ring) μ x
    have hrem_head : -∑ ν₀ : Fin D, partialDeriv ν₀ (fun y ↦
          currentRemPart jCoeff a ⟨i + 1, by omega⟩ (Fin.snoc μ ν₀) y) x =
        (-1 : ℝ) ^ (0 + 1) * ∑ ν : Fin (0 + 1) → Fin D,
          iteratedPartial ν (fun y ↦ GRem (i + (0 + 1)) (appendAfterCurrentIdx μ ν) y) x := by
      rw [pow_one, neg_one_mul]; congr 1
      rw [← Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin D)).symm _
        (fun ν : Fin 1 → Fin D ↦ iteratedPartial ν
          (fun y ↦ GRem (i + (0 + 1)) (appendAfterCurrentIdx μ ν) y) x) ?_]
      intro ν₀; have h1 : Fin.snoc μ ν₀ = appendAfterCurrentIdx μ (fun _ : Fin 1 ↦ ν₀) :=
        (appendAfterCurrentIdx_one μ ν₀).symm
      simp only [Equiv.funUnique_symm_apply, iteratedPartial_one, GRem,
        show i + (0 + 1) < P + 1 by omega, ↓reduceDIte, h1]; rfl
    have hrem_full : (∑ j : Fin (P - i), (-1 : ℝ) ^ (j.1 + 1) * ∑ ν : Fin (j.1 + 1) → Fin D,
          iteratedPartial ν (fun y ↦ GRem (i + (j.1 + 1)) (appendAfterCurrentIdx μ ν) y) x) =
        (-1 : ℝ) ^ (0 + 1) * ∑ ν : Fin (0 + 1) → Fin D,
          iteratedPartial ν (fun y ↦ GRem (i + (0 + 1)) (appendAfterCurrentIdx μ ν) y) x +
        ∑ l : Fin (P - (i + 1)), (-1 : ℝ) ^ (l.1 + 1 + 1) *
          ∑ ν : Fin (l.1 + 1 + 1) → Fin D, iteratedPartial ν (fun y ↦
            GRem (i + (l.1 + 1 + 1)) (appendAfterCurrentIdx μ ν) y) x := by
      have hsp : P - i = (P - (i + 1)) + 1 := by omega
      let F : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ (k + 1) * ∑ ν : Fin (k + 1) → Fin D,
        iteratedPartial ν (fun y ↦ GRem (i + (k + 1)) (appendAfterCurrentIdx μ ν) y) x
      change (∑ j : Fin (P - i), F j.1) = F 0 + ∑ l : Fin (P - (i + 1)), F (l.1 + 1)
      rw [Fin.sum_univ_eq_sum_range, hsp, Fin.sum_univ_eq_sum_range (fun k ↦ F (k + 1)),
        Finset.sum_range_succ']
      ring
    have heom_full : (∑ l : Fin (m - i), (-1 : ℝ) ^ l.1 * ∑ ν : Fin l.1 → Fin D,
          iteratedPartial ν (fun y ↦ GEom (i + l.1) (appendAfterCurrentIdx μ ν) y) x) =
        (if hi_m : i < m then
          ∑ I : Fin N, eulerLagrangeExpr L φ I x * f I a ⟨i + 1, by omega⟩ μ x else 0) +
        ∑ l : Fin (m - (i + 1)), (-1 : ℝ) ^ (l.1 + 1) * ∑ ν : Fin (l.1 + 1 + 0) → Fin D,
          iteratedPartial ν (fun y ↦ GEom (i + (l.1 + 1 + 0)) (appendAfterCurrentIdx μ ν) y) x := by
      by_cases hi_m : i < m
      · have hsp : m - i = (m - (i + 1)) + 1 := by omega
        let F : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * ∑ ν : Fin k → Fin D,
          iteratedPartial ν (fun y ↦ GEom (i + k) (appendAfterCurrentIdx μ ν) y) x
        change (∑ l : Fin (m - i), F l.1) =
          (if hi_m : i < m then _ else 0) + ∑ l : Fin (m - (i + 1)), F (l.1 + 1)
        rw [Fin.sum_univ_eq_sum_range, hsp, Fin.sum_univ_eq_sum_range (fun k ↦ F (k + 1)),
          Finset.sum_range_succ']
        have hF0 : F 0 = ∑ I : Fin N, eulerLagrangeExpr L φ I x * f I a ⟨i + 1, by omega⟩ μ x := by
          simp only [F, pow_zero, one_mul, GEom, hi_m, ↓reduceDIte, add_zero, Fintype.sum_unique,
            iteratedPartial_zero_order, appendAfterCurrentIdx_zero]
        simp only [hi_m, ↓reduceDIte, hF0, add_comm]
      · simp [hi_m, show m - i = 0 by omega, show m - (i + 1) = 0 by omega]
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, hpd_split, hrem_full, heom_full,
      ← hrem_head, ← hrem_step, ← heom_step]
    ring

/-- First-regime closed form for `currentSymPart` (`0 ≤ i < m`, Eqs. (159)–(160)). -/
theorem currentSymPart_eq_low {D N A m n P : ℕ} (hmP : m ≤ P)
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    {f : SymCoeff D N A m} (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x))
    {jCoeff : CurrentCoeff D A P} (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hj_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (expandedCurrent jCoeff ε) x = 0)
    (a : Fin A) (i : Fin m) (μ : Fin (i.1 + 1) → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    currentSymPart jCoeff a ⟨i.1, by omega⟩ μ x =
      (∑ j : Fin (P - i.1), (-1 : ℝ) ^ (j.1 + 1) * ∑ ν : Fin (j.1 + 1) → Fin D,
        iteratedPartial ν (fun y ↦ currentRemPart jCoeff a ⟨i.1 + (j.1 + 1), by omega⟩
          (appendAfterCurrentIdx μ ν) y) x) -
      ∑ j : Fin (m - i.1), (-1 : ℝ) ^ (j.1 + 1) * ∑ ν : Fin j.1 → Fin D,
        iteratedPartial ν (fun y ↦ ∑ I : Fin N, eulerLagrangeExpr L φ I y *
          f I a ⟨i.1 + j.1 + 1, by omega⟩ (appendAfterCurrentIdx μ ν) y) x := by
  rw [currentSymPart_closed_form hmP hL hφ hf hf_sym hj hj_pref hinv a ⟨i.1, by omega⟩ μ x,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← neg_mul, show -(-1 : ℝ) ^ (l.1 + 1) = (-1 : ℝ) ^ l.1 from by rw [pow_succ]; ring]

/-- High-regime closed form for `currentSymPart` (`m ≤ i ≤ P`, Eq. (161)). -/
theorem currentSymPart_eq_high {D N A m n P : ℕ} (hmP : m ≤ P)
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    {f : SymCoeff D N A m} (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x))
    {jCoeff : CurrentCoeff D A P} (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hj_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (expandedCurrent jCoeff ε) x = 0)
    (a : Fin A) (i : Fin (P + 1 - m)) (μ : Fin (m + i.1 + 1) → Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    currentSymPart jCoeff a ⟨m + i.1, by omega⟩ μ x =
      ∑ j : Fin (P - (m + i.1)), (-1 : ℝ) ^ (j.1 + 1) * ∑ ν : Fin (j.1 + 1) → Fin D,
        iteratedPartial ν (fun y ↦ currentRemPart jCoeff a ⟨m + i.1 + (j.1 + 1), by omega⟩
          (appendAfterCurrentIdx μ ν) y) x := by
  rw [currentSymPart_closed_form hmP hL hφ hf hf_sym hj hj_pref hinv a ⟨m + i.1, by omega⟩ μ x,
    sum_fin_sub_eq_zero (Nat.le_add_right m i.1), add_zero]

/-- Unified closed form for `jCoeff` combining Eqs. `\eqref{b1}`–`\eqref{b2}` for all `i`. -/
theorem jCoeff_closed_form {D N A m n P : ℕ} (hmP : m ≤ P)
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    {f : SymCoeff D N A m} (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x))
    {jCoeff : CurrentCoeff D A P} (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hj_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (expandedCurrent jCoeff ε) x = 0)
    (a : Fin A) (i : Fin (P + 1)) (μ : Fin (i.1 + 1) → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    jCoeff a i μ x =
      (∑ j : Fin (P + 1 - i.1), (-1 : ℝ) ^ j.1 * ∑ ν : Fin j.1 → Fin D,
        iteratedPartial ν (fun y ↦ currentRemPart jCoeff a ⟨i.1 + j.1, by omega⟩
          (appendAfterCurrentIdx μ ν) y) x) +
      (∑ l : Fin (m - i.1), (-1 : ℝ) ^ l.1 * ∑ ν : Fin l.1 → Fin D,
        iteratedPartial ν (fun y ↦ ∑ I : Fin N, eulerLagrangeExpr L φ I y *
          f I a ⟨i.1 + l.1 + 1, by omega⟩ (appendAfterCurrentIdx μ ν) y) x) := by
  rw [← currentSymPart_add_currentRemPart jCoeff a i μ x,
    currentSymPart_closed_form hmP hL hφ hf hf_sym hj hj_pref hinv a i μ x]
  have hmerge : (∑ j : Fin (P - i.1), (-1 : ℝ) ^ (j.1 + 1) * ∑ ν : Fin (j.1 + 1) → Fin D,
        iteratedPartial ν (fun y ↦ currentRemPart jCoeff a ⟨i.1 + (j.1 + 1), by omega⟩
          (appendAfterCurrentIdx μ ν) y) x) + currentRemPart jCoeff a i μ x =
      ∑ j : Fin (P + 1 - i.1), (-1 : ℝ) ^ j.1 * ∑ ν : Fin j.1 → Fin D,
        iteratedPartial ν (fun y ↦ currentRemPart jCoeff a ⟨i.1 + j.1, by omega⟩
          (appendAfterCurrentIdx μ ν) y) x := by
    rw [sum_fin_succ_cast (by omega : P + 1 - i.1 = (P - i.1) + 1)]
    simp only [Nat.add_zero, pow_zero, one_mul, Fintype.sum_unique, iteratedPartial_zero_order,
      appendAfterCurrentIdx_zero, Fin.eta]
    ring
  rw [← hmerge]; ring

/-- Closed form `\eqref{b1}` for `jCoeff` in the first regime `0 ≤ i < m`. -/
theorem jCoeff_eq_low {D N A m n P : ℕ} (hmP : m ≤ P)
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    {f : SymCoeff D N A m} (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x))
    {jCoeff : CurrentCoeff D A P} (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hj_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (expandedCurrent jCoeff ε) x = 0)
    (a : Fin A) (i : Fin m) (μ : Fin (i.1 + 1) → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    jCoeff a ⟨i.1, by omega⟩ μ x =
      (∑ j : Fin (P + 1 - i.1), (-1 : ℝ) ^ j.1 * ∑ ν : Fin j.1 → Fin D,
        iteratedPartial ν (fun y ↦ currentRemPart jCoeff a ⟨i.1 + j.1, by omega⟩
          (appendAfterCurrentIdx μ ν) y) x) -
      ∑ j : Fin (m - i.1), (-1 : ℝ) ^ (j.1 + 1) * ∑ ν : Fin j.1 → Fin D,
        iteratedPartial ν (fun y ↦ ∑ I : Fin N, eulerLagrangeExpr L φ I y *
          f I a ⟨i.1 + j.1 + 1, by omega⟩ (appendAfterCurrentIdx μ ν) y) x := by
  rw [jCoeff_closed_form hmP hL hφ hf hf_sym hj hj_pref hinv a ⟨i.1, by omega⟩ μ x,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← neg_mul, show -(-1 : ℝ) ^ (l.1 + 1) = (-1 : ℝ) ^ l.1 from by rw [pow_succ]; ring]

/-- Closed form `\eqref{b2}` for `jCoeff` in the higher regime `m ≤ i ≤ P`. -/
theorem jCoeff_eq_high {D N A m n P : ℕ} (hmP : m ≤ P)
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    {f : SymCoeff D N A m} (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x))
    {jCoeff : CurrentCoeff D A P} (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hj_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (expandedCurrent jCoeff ε) x = 0)
    (a : Fin A) (i : Fin (P + 1 - m)) (μ : Fin (m + i.1 + 1) → Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    jCoeff a ⟨m + i.1, by omega⟩ μ x =
      ∑ j : Fin (P + 1 - (m + i.1)), (-1 : ℝ) ^ j.1 * ∑ ν : Fin j.1 → Fin D,
        iteratedPartial ν (fun y ↦ currentRemPart jCoeff a ⟨m + i.1 + j.1, by omega⟩
          (appendAfterCurrentIdx μ ν) y) x := by
  rw [jCoeff_closed_form hmP hL hφ hf hf_sym hj hj_pref hinv a ⟨m + i.1, by omega⟩ μ x,
    sum_fin_sub_eq_zero (Nat.le_add_right m i.1), add_zero]

/-! ### 2. Consistency Check and Recovery of Noether's Second Theorem -/

private theorem symCoeff_congr {D N A m : ℕ} (f : SymCoeff D N A m) (I : Fin N) (a : Fin A)
    {k₁ k₂ : Fin (m + 1)} (hk : k₁.1 = k₂.1) {μ₁ : Fin k₁.1 → Fin D} {μ₂ : Fin k₂.1 → Fin D}
    (hμ : μ₁ = μ₂ ∘ finCongr hk) (x : EuclideanSpace ℝ (Fin D)) :
    f I a k₁ μ₁ x = f I a k₂ μ₂ x := by
  have hk' : k₁ = k₂ := Fin.ext hk; subst hk'; exact congrArg (f I a k₁ · x) hμ

/-- Lowest-order current coefficient formula `\eqref{b3}` (`i = 0` specialization). -/
theorem jCoeff_zero_eq {D N A m n P : ℕ} (hmP : m ≤ P)
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    {f : SymCoeff D N A m} (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x))
    {jCoeff : CurrentCoeff D A P} (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hj_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (expandedCurrent jCoeff ε) x = 0)
    (a : Fin A) (μ₀ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    jCoeff a 0 (fun _ ↦ μ₀) x =
      (∑ j : Fin (P + 1), (-1 : ℝ) ^ j.1 * ∑ ν : Fin j.1 → Fin D,
        iteratedPartial ν (fun y ↦ currentRemPart jCoeff a j (Fin.cons μ₀ ν) y) x) +
      (∑ l : Fin m, (-1 : ℝ) ^ l.1 * ∑ ν : Fin l.1 → Fin D,
        iteratedPartial ν (fun y ↦ ∑ I : Fin N, eulerLagrangeExpr L φ I y *
          f I a l.succ (Fin.cons μ₀ ν) y) x) := by
  have h := jCoeff_closed_form hmP hL hφ hf hf_sym hj hj_pref hinv a
    ⟨0, Nat.zero_lt_succ P⟩ (fun _ ↦ μ₀) x
  refine h.trans ?_; congr 1
  · refine Fintype.sum_equiv (finCongr (Nat.sub_zero (P + 1))) _ _ fun j ↦ ?_
    simp only [finCongr_apply, Fin.val_cast]
    congr 1; refine Finset.sum_congr rfl fun ν _ ↦ ?_
    refine congrArg (iteratedPartial ν · x) <| funext fun y ↦
      currentCoeff_congr (currentRemPart jCoeff) a (Nat.zero_add j.1) (by
        rw [show appendAfterCurrentIdx (fun _ : Fin (0 + 1) ↦ μ₀) ν =
            appendAfterCurrentIdx (fun _ : Fin 1 ↦ μ₀) ν from rfl,
          appendAfterCurrentIdx_single_eq_cons]
        ext k; rfl) y
  · refine Fintype.sum_equiv (finCongr (Nat.sub_zero m)) _ _ fun l ↦ ?_
    simp only [finCongr_apply, Fin.val_cast]
    congr 1; refine Finset.sum_congr rfl fun ν _ ↦ ?_
    refine congrArg (iteratedPartial ν · x) <| funext fun y ↦
      Finset.sum_congr rfl fun I _ ↦ congrArg _ <|
        symCoeff_congr f I a (by simp) (by
          rw [show appendAfterCurrentIdx (fun _ : Fin (0 + 1) ↦ μ₀) ν =
              appendAfterCurrentIdx (fun _ : Fin 1 ↦ μ₀) ν from rfl,
            appendAfterCurrentIdx_single_eq_cons]
          ext k; rfl) y

/-- Consistency identity (`main.tex:177`): taking `∂_{μ_0} j_a^{μ_0}` annihilates every remainder
term off-shell via total symmetrization, leaving only the `k ≥ 1` Euler–Lagrange derivatives. -/
theorem spacetimeDiv_jCoeff_zero_eq {D N A m n P : ℕ} (hmP : m ≤ P)
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    {f : SymCoeff D N A m} (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x))
    {jCoeff : CurrentCoeff D A P} (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hj_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (expandedCurrent jCoeff ε) x = 0)
    (a : Fin A) (x : EuclideanSpace ℝ (Fin D)) :
    spacetimeDiv (fun μ₀ y ↦ jCoeff a 0 (fun _ ↦ μ₀) y) x =
      -∑ j : Fin m, (-1 : ℝ) ^ (j.1 + 1) * ∑ γ : Fin (j.1 + 1) → Fin D,
        iteratedPartial γ (fun y ↦ ∑ I : Fin N, eulerLagrangeExpr L φ I y *
          f I a j.succ γ y) x := by
  have hfun : ∀ μ₀ : Fin D, (fun y ↦ jCoeff a 0 (fun _ ↦ μ₀) y) = fun y ↦
      (∑ j : Fin (P + 1), (-1 : ℝ) ^ j.1 * ∑ ν : Fin j.1 → Fin D,
        iteratedPartial ν (fun z ↦ currentRemPart jCoeff a j (Fin.cons μ₀ ν) z) y) +
      (∑ l : Fin m, (-1 : ℝ) ^ l.1 * ∑ ν : Fin l.1 → Fin D,
        iteratedPartial ν (fun z ↦ ∑ I : Fin N, eulerLagrangeExpr L φ I z *
          f I a l.succ (Fin.cons μ₀ ν) z) y) :=
    fun μ₀ ↦ funext fun y ↦ jCoeff_zero_eq hmP hL hφ hf hf_sym hj hj_pref hinv a μ₀ y
  rw [spacetimeDiv_apply]
  have hpd : ∀ μ₀ : Fin D, partialDeriv μ₀ (fun y ↦ jCoeff a 0 (fun _ ↦ μ₀) y) x =
      (∑ j : Fin (P + 1), (-1 : ℝ) ^ j.1 * ∑ ν : Fin j.1 → Fin D,
        iteratedPartial (Fin.cons μ₀ ν)
          (fun z ↦ currentRemPart jCoeff a j (Fin.cons μ₀ ν) z) x) +
      (∑ l : Fin m, (-1 : ℝ) ^ l.1 * ∑ ν : Fin l.1 → Fin D,
        iteratedPartial (Fin.cons μ₀ ν) (fun z ↦ ∑ I : Fin N, eulerLagrangeExpr L φ I z *
          f I a l.succ (Fin.cons μ₀ ν) z) x) := fun μ₀ ↦ by
    rw [hfun μ₀, partialDeriv_add μ₀
      ((ContDiff.sum fun j _ ↦ contDiff_const.mul <| ContDiff.sum fun ν _ ↦
        contDiff_top_iteratedPartial ν (contDiff_top_currentRemPart hj a j _)).differentiable
          (by simp) x)
      ((ContDiff.sum fun l _ ↦ contDiff_const.mul <| ContDiff.sum fun ν _ ↦
        contDiff_top_iteratedPartial ν (ContDiff.sum fun I _ ↦
          (contDiff_top_eulerLagrangeExpr hL hφ I).mul (hf I a _ _))).differentiable
          (by simp) x)]
    congr 1
    · rw [partialDeriv_univ μ₀ fun j ↦ contDiff_const.mul <| ContDiff.sum fun ν _ ↦
        contDiff_top_iteratedPartial ν (contDiff_top_currentRemPart hj a j _)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [partialDeriv_const_mul, partialDeriv_univ μ₀ fun ν ↦
        contDiff_top_iteratedPartial ν (contDiff_top_currentRemPart hj a j _)]
      rfl
    · rw [partialDeriv_univ μ₀ fun l ↦ contDiff_const.mul <| ContDiff.sum fun ν _ ↦
        contDiff_top_iteratedPartial ν (ContDiff.sum fun I _ ↦
          (contDiff_top_eulerLagrangeExpr hL hφ I).mul (hf I a _ _))]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [partialDeriv_const_mul, partialDeriv_univ μ₀ fun ν ↦
        contDiff_top_iteratedPartial ν (ContDiff.sum fun I _ ↦
          (contDiff_top_eulerLagrangeExpr hL hφ I).mul (hf I a _ _))]
      rfl
  simp_rw [hpd, Finset.sum_add_distrib]
  have hrem0 : ∑ μ₀ : Fin D, ∑ j : Fin (P + 1), (-1 : ℝ) ^ j.1 * ∑ ν : Fin j.1 → Fin D,
      iteratedPartial (Fin.cons μ₀ ν)
        (fun z ↦ currentRemPart jCoeff a j (Fin.cons μ₀ ν) z) x = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.mul_sum]; refine mul_eq_zero_of_right _ ?_
    let e : (Fin D × (Fin j.1 → Fin D)) ≃ (Fin (j.1 + 1) → Fin D) :=
      eCons.trans (Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl (Fin D)))
    have hrew : (∑ p : Fin D × (Fin j.1 → Fin D), iteratedPartial (Fin.cons p.1 p.2)
          (fun z ↦ currentRemPart jCoeff a j (Fin.cons p.1 p.2) z) x) =
        ∑ γ : Fin (j.1 + 1) → Fin D,
          iteratedPartial γ (fun z ↦ currentRemPart jCoeff a j γ z) x :=
      Fintype.sum_equiv e _ _ fun p ↦ by
        have he : e p = Fin.cons p.1 p.2 := rfl
        rw [he]
    rw [← Fintype.sum_prod_type', hrew]
    exact sum_iteratedPartial_eq_zero_of_symmetrizeTensor_eq_zero
      (T := fun γ z ↦ currentRemPart jCoeff a j γ z)
      (fun γ ↦ contDiff_top_currentRemPart hj a j γ)
      (fun y γ ↦ symmetrizeTensor_currentRemPart jCoeff a j γ y) x
  rw [hrem0, zero_add, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, show -((-1 : ℝ) ^ (j.1 + 1) * ∑ γ : Fin (j.1 + 1) → Fin D,
      iteratedPartial γ (fun y ↦ ∑ I : Fin N, eulerLagrangeExpr L φ I y *
        f I a j.succ γ y) x) =
      (-1 : ℝ) ^ j.1 * ∑ γ : Fin (j.1 + 1) → Fin D,
        iteratedPartial γ (fun y ↦ ∑ I : Fin N, eulerLagrangeExpr L φ I y *
          f I a j.succ γ y) x from by rw [pow_succ]; ring]
  congr 1; rw [← Fintype.sum_prod_type']
  let e : (Fin D × (Fin j.1 → Fin D)) ≃ (Fin (j.1 + 1) → Fin D) :=
    eCons.trans (Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl (Fin D)))
  refine Fintype.sum_equiv e _ _ fun p ↦ ?_
  have he : e p = Fin.cons p.1 p.2 := rfl
  rw [he]

/-- Algebraic recovery of Noether's Second Theorem `\eqref{bquatro}` from `\eqref{a1}` and
Eq. (177). -/
theorem noether_second_from_improper_consistency {D N A m n P : ℕ} (hmP : m ≤ P)
    {L : JetFiber D N n → ℝ} (hL : ContDiff ℝ ∞ L)
    {φ : Fin N → EuclideanSpace ℝ (Fin D) → ℝ} (hφ : ∀ I, ContDiff ℝ ∞ (φ I))
    {f : SymCoeff D N A m} (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x))
    {jCoeff : CurrentCoeff D A P} (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hj_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, ∑ I : Fin N, eulerLagrangeExpr L φ I x * localSymmetryVariation f ε I x -
        spacetimeDiv (expandedCurrent jCoeff ε) x = 0)
    (a : Fin A) (x : EuclideanSpace ℝ (Fin D)) :
    ∑ I : Fin N, ∑ k : Fin (m + 1), (-1 : ℝ) ^ k.1 * ∑ μ : Fin k.1 → Fin D,
      iteratedPartial μ (fun y ↦ eulerLagrangeExpr L φ I y * f I a k μ y) x = 0 := by
  have ha1 := jet_coeff_eq_zero_of_local_invariance hmP hj hinv a x
  have h177 := spacetimeDiv_jCoeff_zero_eq hmP hL hφ hf hf_sym hj hj_pref hinv a x
  have hdiv_eq : spacetimeDiv (fun ν y ↦ jCoeff a 0 (fun _ ↦ ν) y) x =
      ∑ I : Fin N, eulerLagrangeExpr L φ I x * f I a 0 Fin.elim0 x := by linarith
  have hsum_push : ∑ j : Fin m, (-1 : ℝ) ^ (j.1 + 1) * ∑ γ : Fin (j.1 + 1) → Fin D,
        iteratedPartial γ (fun y ↦ ∑ I : Fin N, eulerLagrangeExpr L φ I y *
          f I a j.succ γ y) x =
      ∑ j : Fin m, ∑ I : Fin N, (-1 : ℝ) ^ (j.1 + 1) * ∑ γ : Fin (j.1 + 1) → Fin D,
        iteratedPartial γ (fun y ↦ eulerLagrangeExpr L φ I y * f I a j.succ γ y) x := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hit : ∀ γ : Fin (j.1 + 1) → Fin D,
        iteratedPartial γ (fun y ↦ ∑ I : Fin N, eulerLagrangeExpr L φ I y *
          f I a j.succ γ y) x =
        ∑ I : Fin N, iteratedPartial γ (fun y ↦ eulerLagrangeExpr L φ I y *
          f I a j.succ γ y) x := fun γ ↦
      iteratedPartial_sum γ Finset.univ (fun I _ ↦
        (contDiff_top_eulerLagrangeExpr hL hφ I).mul (hf I a _ _)) x
    simp_rw [hit]; rw [Finset.sum_comm, Finset.mul_sum]
  rw [hdiv_eq, hsum_push] at h177
  have h0_el : ∑ I : Fin N, eulerLagrangeExpr L φ I x * f I a 0 Fin.elim0 x =
      ∑ I : Fin N, (-1 : ℝ) ^ (0 : ℕ) * ∑ μ : Fin 0 → Fin D,
        iteratedPartial μ (fun y ↦ eulerLagrangeExpr L φ I y * f I a 0 μ y) x := by
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [pow_zero, one_mul, Fintype.sum_unique]; rfl
  rw [h0_el] at h177
  have htot : (∑ I : Fin N, ∑ k : Fin (m + 1), (-1 : ℝ) ^ k.1 * ∑ μ : Fin k.1 → Fin D,
      iteratedPartial μ (fun y ↦ eulerLagrangeExpr L φ I y * f I a k μ y) x) =
      (∑ I : Fin N, (-1 : ℝ) ^ (0 : ℕ) * ∑ μ : Fin 0 → Fin D,
        iteratedPartial μ (fun y ↦ eulerLagrangeExpr L φ I y * f I a 0 μ y) x) +
      ∑ j : Fin m, ∑ I : Fin N, (-1 : ℝ) ^ (j.1 + 1) * ∑ γ : Fin (j.1 + 1) → Fin D,
        iteratedPartial γ (fun y ↦ eulerLagrangeExpr L φ I y * f I a j.succ γ y) x := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ Fin.sum_univ_succ _
  linarith

end Papers.arxiv_2508_10540
