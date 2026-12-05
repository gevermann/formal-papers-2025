module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizaveta Streltsova, Uli Wagner, "Linear
   relations between face numbers of levels in arrangements", arXiv:2504.07752v1,
   https://arxiv.org/abs/2504.07752v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07752.EulerDehnSommerville

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Open-Cone Euler Relation and Polynomial Duality between $f_V$ and $f^*_V$

Formalization of the algebraic/topological relation between the $f$-polynomial $f_V(x, y)$ and the
$f^*$-polynomial $f^*_V(x, y)$ of a vector configuration in general position from Streltsova–Wagner
(`arXiv:2504.07752v1`), proved under standard Lean axioms.

## Main declarations

- `sum_euler_dissection_ge`: Euler-characteristic identity for open spherical cones
  $\sum_{G \in \mathcal{F}(V), G \ge F} (-1)^{|G_0|} = 1 + (-1)^{r-1}$ (for $F = 0$) or $1$
  (for $F \neq 0$) whenever $F \notin \mathcal{F}^*(V)$.
- `sum_superfaces`: trivariate generating identity over superfaces `F ≤ G` (`eq:superfaces`).
- `sum_not_mem_dependencyPatterns`: generating function of non-dependency patterns
  $F \notin \mathcal{F}^*(V)$ via $p_V(x+z, y+z, -z)$ (`eq:fpointedcone`).
- `pStarPoly_eq_pPoly`, `pPoly_eq_pStarPoly`: trivariate homogeneous duality identities relating
  `pStarPoly V` and `pPoly V` (`thm:f-fstar`).
- `fStarPoly_eq_eval_pPoly`, `fPoly_eq_eval_pStarPoly`, `fStarPoly_eq_fPoly_sum`,
  `fPoly_eq_fStarPoly_sum`, `fStarPoly_eval_eq_fPoly`, `fPoly_eval_eq_fStarPoly`: bivariate cleared
  `MvPolynomial (Fin 2) ℤ` identities and `[Field K]` rational substitutions (`eq:fstar-f`,
  `eq:f-fstar`).

## Source correspondence

Compiled source `socg25-DS_arxiv.tex` (`arXiv:2504.07752v1`):

- Section 2 (`thm:f-fstar`, `eq:fstar-f`, `eq:f-fstar`, `eq:fpointedcone`, `eq:superfaces`,
  L477–550): all public declarations in this module.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2504_07752

open scoped BigOperators Matrix

/-! ### 1. Open-Cone Euler Identity for Non-Dependency Sign Patterns -/

section OpenConeEuler

private lemma zeroCount_zero_sign (n : ℕ) :
    zeroCount (0 : Fin n → SignType) = n := by
  rw [zeroCount_def]; simp

private lemma posCount_zero_sign (n : ℕ) :
    posCount (0 : Fin n → SignType) = 0 := by
  rw [posCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _; rw [Pi.zero_apply]; decide

private lemma negCount_zero_sign (n : ℕ) :
    negCount (0 : Fin n → SignType) = 0 := by
  rw [negCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _; rw [Pi.zero_apply]; decide

private lemma zero_not_mem_dependencyPatterns {n r : ℕ} (V : Fin n → Fin r → ℝ) :
    (0 : Fin n → SignType) ∉ dependencyPatterns V := by
  intro hmem
  obtain ⟨c, hc0, _, h0⟩ := (mem_dependencyPatterns_iff V 0).mp hmem
  apply hc0
  ext i
  exact sign_eq_zero_iff.mp (h0 i).symm

private lemma sum_univ_signLe_euler : ∀ (k : ℕ) (F : Fin k → SignType),
    ∑ G ∈ Finset.univ.filter (fun G ↦ ∀ i : Fin k, F i ≠ 0 → G i = F i),
      (-1 : ℤ) ^ zeroCount G = 1
  | 0, F => by
    have huniv : (Finset.univ.filter
        (fun G : Fin 0 → SignType ↦ ∀ i : Fin 0, F i ≠ 0 → G i = F i)) = {F} := by
      ext G
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim G F, fun h i _ ↦ by rw [h]⟩
    have hz : zeroCount F = 0 := by rw [zeroCount_def]; simp
    rw [huniv, Finset.sum_singleton, hz, pow_zero]
  | k + 1, F => by
    rw [Finset.sum_filter]
    let e := Fin.consEquiv (fun _ : Fin (k + 1) ↦ SignType)
    have heqv := Fintype.sum_equiv e
      (fun p ↦ if ∀ i : Fin (k + 1), F i ≠ 0 → e p i = F i then (-1 : ℤ) ^ zeroCount (e p) else 0)
      (fun G ↦ if ∀ i : Fin (k + 1), F i ≠ 0 → G i = F i then (-1 : ℤ) ^ zeroCount G else 0)
      (fun _ ↦ rfl)
    rw [← heqv, Fintype.sum_prod_type]
    have hsplit : ∀ (c : SignType) (G' : Fin k → SignType),
        (if ∀ i : Fin (k + 1), F i ≠ 0 → e (c, G') i = F i then
          (-1 : ℤ) ^ zeroCount (e (c, G')) else 0) =
          (if (F 0 ≠ 0 → c = F 0) then (-1 : ℤ) ^ (if c = 0 then 1 else 0) else 0) *
            (if ∀ i : Fin k, (F ∘ Fin.succ) i ≠ 0 → G' i = (F ∘ Fin.succ) i then
              (-1 : ℤ) ^ zeroCount G' else 0) := by
      intro c G'
      have hsign : (∀ i : Fin (k + 1), F i ≠ 0 → e (c, G') i = F i) ↔
          (F 0 ≠ 0 → c = F 0) ∧ ∀ i : Fin k, (F ∘ Fin.succ) i ≠ 0 → G' i = (F ∘ Fin.succ) i := by
        constructor
        · intro h
          refine ⟨fun h0 ↦ ?_, fun j hj ↦ ?_⟩
          · simpa [e] using h 0 h0
          · simpa [e] using h j.succ hj
        · rintro ⟨hc, hG'⟩ j hj
          refine Fin.cases ?_ (fun m ↦ ?_) j hj
          · intro h0; simpa [e] using hc h0
          · intro hm; simpa [e] using hG' m hm
      have hzc : zeroCount (e (c, G')) = (if c = 0 then 1 else 0) + zeroCount G' := by
        simpa [e] using zeroCount_insertNth 0 c G'
      simp only [hsign, hzc, pow_add]
      by_cases h1 : (F 0 ≠ 0 → c = F 0) <;>
        by_cases h2 : (∀ i : Fin k, (F ∘ Fin.succ) i ≠ 0 → G' i = (F ∘ Fin.succ) i)
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2]
      · rw [ite_eq_right (fun h ↦ h2 h.2), ite_eq_right h2, mul_zero]
      · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right h1, zero_mul]
      · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right h1, zero_mul]
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
    have hih := sum_univ_signLe_euler k (F ∘ Fin.succ)
    rw [Finset.sum_filter] at hih
    rw [hih, mul_one]
    have huniv : (Finset.univ : Finset SignType) = {0, 1, -1} := by decide
    rw [huniv]
    simp only [Finset.sum_insert (by decide : (0 : SignType) ∉ ({1, -1} : Finset SignType)),
      Finset.sum_insert (by decide : (1 : SignType) ∉ ({-1} : Finset SignType)),
      Finset.sum_singleton]
    cases hF0 : F 0 <;> decide

private lemma sum_euler_dissection_ge_ne_zero :
    ∀ (n r : ℕ), 1 ≤ r → r ≤ n → ∀ (V : Fin n → Fin r → ℝ),
      TauCeti.InGeneralPosition V → ∀ (F : Fin n → SignType),
      F ≠ 0 → F ∉ dependencyPatterns V →
      ∑ G ∈ (dissectionFinset V).filter (fun G ↦ ∀ i : Fin n, F i ≠ 0 → G i = F i),
        (-1 : ℤ) ^ zeroCount G = 1
  | 0, _, hr, hrn, _, _, _, _, _ => by omega
  | m + 1, r, hr, hrn, V, hV, F, hFne, hFnot => by
    by_cases hall : ∀ i : Fin (m + 1), F i ≠ 0
    · obtain ⟨G₀, hG₀M, hFG₀⟩ :=
        (not_mem_dependencyPatterns_iff_exists_dissection hr hrn hV F).mp hFnot
      have hFGeq : G₀ = F := funext fun i ↦ (signLe_def F G₀).mp hFG₀ i (hall i)
      have hFM : F ∈ dissectionPatterns V := hFGeq ▸ hG₀M
      have hfilt : (dissectionFinset V).filter
          (fun G ↦ ∀ i : Fin (m + 1), F i ≠ 0 → G i = F i) = {F} := by
        ext G
        simp only [Finset.mem_filter, mem_dissectionFinset_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hFG⟩
          exact funext fun i ↦ hFG i (hall i)
        · intro h
          rw [h]
          exact ⟨hFM, fun _ _ ↦ rfl⟩
      have hzF : zeroCount F = 0 := by
        rw [zeroCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun i _ ↦ hall i
      rw [hfilt, Finset.sum_singleton, hzF, pow_zero]
    · push Not at hall
      obtain ⟨i, hFi⟩ := hall
      rcases eq_or_lt_of_le hrn with hreq | hrlt
      · subst hreq
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hFne
        have hfilt : (dissectionFinset V).filter
              (fun G ↦ ∀ i : Fin (m + 1), F i ≠ 0 → G i = F i) =
            Finset.univ.filter (fun G ↦ ∀ i : Fin (m + 1), F i ≠ 0 → G i = F i) := by
          ext G
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_dissectionFinset_iff,
            mem_dissectionPatterns_of_card_eq hV]
          refine ⟨fun ⟨_, h⟩ ↦ h, fun hFG ↦ ⟨fun hG0 ↦ ?_, hFG⟩⟩
          have hi₀' : G i₀ = F i₀ := hFG i₀ hi₀
          rw [hG0, Pi.zero_apply] at hi₀'
          exact hi₀ hi₀'.symm
        rw [hfilt]
        exact sum_univ_signLe_euler (m + 1) F
      · have hrm : r ≤ m := by omega
        let V' := deleteConfig V i
        let F' := F ∘ i.succAbove
        have hV' : TauCeti.InGeneralPosition V' := inGeneralPosition_deleteConfig hV i
        have hF'ne : F' ≠ 0 := by
          obtain ⟨j, hj⟩ := Function.ne_iff.mp hFne
          have hji : j ≠ i := fun h ↦ hj (h ▸ hFi)
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          exact fun h0 ↦ hj (congrFun h0 k)
        have hF'not : F' ∉ dependencyPatterns V' := by
          intro hdep
          obtain ⟨c', hc'0, hsum', hF'c⟩ := (mem_dependencyPatterns_iff V' F').mp hdep
          let c : Fin (m + 1) → ℝ := Fin.insertNth i 0 c'
          apply hFnot
          refine (mem_dependencyPatterns_iff V F).mpr ⟨c, fun hc ↦ hc'0 ?_, ?_, fun j ↦ ?_⟩
          · ext k
            have hk := congrFun hc (i.succAbove k)
            simpa [c] using hk
          · rw [Fin.sum_univ_succAbove _ i]
            have h0 : c i • V i = 0 := by simp [c]
            have hrest : (∑ k : Fin m, c (i.succAbove k) • V (i.succAbove k)) = 0 := by
              simpa [c, V', deleteConfig_apply] using hsum'
            rw [h0, zero_add, hrest]
          · rcases eq_or_ne j i with rfl | hne
            · simp [c, hFi]
            · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
              simpa [c, F'] using hF'c k
        let B : Finset (Fin m → SignType) :=
          (dissectionFinset V').filter (fun G' ↦ ∀ k : Fin m, F' k ≠ 0 → G' k = F' k)
        let Fib : (Fin m → SignType) → Finset (Fin (m + 1) → SignType) := fun G' ↦
          (Finset.univ.filter fun c : SignType ↦
            Fin.insertNth (α := fun _ ↦ SignType) i c G' ∈ dissectionFinset V).image
            (fun c ↦ Fin.insertNth (α := fun _ ↦ SignType) i c G')
        have hpart : (dissectionFinset V).filter
            (fun G ↦ ∀ i : Fin (m + 1), F i ≠ 0 → G i = F i) = B.biUnion Fib := by
          ext G
          simp only [Finset.mem_filter, mem_dissectionFinset_iff, Finset.mem_biUnion, B, Fib]
          constructor
          · rintro ⟨hGM, hFG⟩
            have hGins : Fin.insertNth (α := fun _ ↦ SignType) i (G i) (G ∘ i.succAbove) = G :=
              insertNth_self_comp_succAbove i G
            have hle' : ∀ k : Fin m, F' k ≠ 0 → (G ∘ i.succAbove) k = F' k := fun k hk ↦
              hFG (i.succAbove k) hk
            refine ⟨G ∘ i.succAbove, ⟨comp_succAbove_mem_dissectionPatterns i hGM, hle'⟩, ?_⟩
            rw [Finset.mem_image]
            exact ⟨G i, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (mem_dissectionFinset_iff _ _).mpr (hGins.symm ▸ hGM)⟩, hGins⟩
          · rintro ⟨G', ⟨_, hle'⟩, hmem⟩
            rw [Finset.mem_image] at hmem
            obtain ⟨c, hc, rfl⟩ := hmem
            have hcM : Fin.insertNth (α := fun _ ↦ SignType) i c G' ∈ dissectionPatterns V :=
              (mem_dissectionFinset_iff _ _).mp (Finset.mem_filter.mp hc).2
            refine ⟨hcM, fun j hj ↦ ?_⟩
            have hji : j ≠ i := fun h ↦ hj (h ▸ hFi)
            obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
            simpa [F'] using hle' k hj
        have hdisj : (B : Set (Fin m → SignType)).PairwiseDisjoint Fib := by
          intro G₁ _ G₂ _ hne
          refine Finset.disjoint_left.mpr fun G h₁ h₂ ↦ hne ?_
          dsimp only [Fib] at h₁ h₂
          obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp h₁
          obtain ⟨c₂, _, hEq⟩ := Finset.mem_image.mp h₂
          ext k
          simpa using (congrFun hEq (i.succAbove k)).symm
        have hfib_sum : ∀ G' ∈ B,
            ∑ G ∈ Fib G', (-1 : ℤ) ^ zeroCount G = (-1 : ℤ) ^ zeroCount G' := fun G' hG'B ↦ by
          have hG'M := (mem_dissectionFinset_iff _ _).mp (Finset.mem_filter.mp hG'B).1
          have hinj : Function.Injective (fun c : SignType ↦
              Fin.insertNth (α := fun _ ↦ SignType) i c G') :=
            fun _ _ h ↦ by simpa using congrFun h i
          dsimp only [Fib]
          rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
          have hterm : ∀ c : SignType,
              (-1 : ℤ) ^ zeroCount (Fin.insertNth (α := fun _ ↦ SignType) i c G') =
                (-1 : ℤ) ^ (if c = 0 then 1 else 0) * (-1 : ℤ) ^ zeroCount G' := fun c ↦ by
            rw [zeroCount_insertNth, pow_add]
          simp_rw [hterm, ← Finset.sum_mul]
          have hdich := lifts_dichotomy hrm hV i hG'M
          simp only [← mem_dissectionFinset_iff] at hdich
          have hcoeff : ∑ c ∈ Finset.univ.filter (fun c : SignType ↦
              Fin.insertNth (α := fun _ ↦ SignType) i c G' ∈ dissectionFinset V),
              (-1 : ℤ) ^ (if c = 0 then 1 else 0) = 1 := by
            rw [Finset.sum_filter]
            have huniv : (Finset.univ : Finset SignType) = {0, 1, -1} := by decide
            rw [huniv]
            simp only [Finset.sum_insert (by decide : (0 : SignType) ∉ ({1, -1} : Finset SignType)),
              Finset.sum_insert (by decide : (1 : SignType) ∉ ({-1} : Finset SignType)),
              Finset.sum_singleton]
            rcases hdich with ⟨hp, hnm, hn0⟩ | ⟨hnp, hm, hn0⟩ | ⟨hp, hm, h0⟩
            · simp [hp, hnm, hn0]
            · simp [hnp, hm, hn0]
            · simp [hp, hm, h0]
          rw [hcoeff, one_mul]
        rw [hpart, Finset.sum_biUnion hdisj, Finset.sum_congr rfl hfib_sum]
        exact sum_euler_dissection_ge_ne_zero m r hr hrm V' hV' F' hF'ne hF'not

/-- Euler-characteristic identity for open spherical cones associated with `F ∉ ℱ^*(V)`:
for `1 ≤ r ≤ n` and `V` in general position,
`∑_{G ∈ ℱ(V), G ≥ F} (-1)^{|G_0|} = 1 + (-1)^{r-1}` if `F = 0`, and `1` if `F ≠ 0`. -/
theorem sum_euler_dissection_ge {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V)
    {F : Fin n → SignType} (hF : F ∉ dependencyPatterns V) :
    ∑ G ∈ (dissectionFinset V).filter (fun G ↦ ∀ i : Fin n, F i ≠ 0 → G i = F i),
        (-1 : ℤ) ^ zeroCount G =
      if F = 0 then 1 + (-1 : ℤ) ^ (r - 1) else 1 := by
  by_cases hF0 : F = 0
  · subst hF0
    simp only [↓reduceIte]
    have hfilt : (dissectionFinset V).filter
          (fun G : Fin n → SignType ↦
            ∀ i : Fin n, (0 : Fin n → SignType) i ≠ 0 → G i = (0 : Fin n → SignType) i) =
        dissectionFinset V := by
      ext G
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro _ i hi
      exact (hi rfl).elim
    rw [hfilt]
    have hev := fPoly_eval_neg_one_one hr hrn hV
    rw [fPoly_def, map_sum] at hev
    simpa using hev
  · simp only [hF0, ↓reduceIte]
    exact sum_euler_dissection_ge_ne_zero n r hr hrn V hV F hF0 hF

end OpenConeEuler

/-! ### 2. Superface Generating Identity (`eq:superfaces`) and Non-Dependency Sum -/

section SuperfacesAndNonDependency

/-- Trivariate generating identity over superfaces `F ≤ G` (`eq:superfaces`):
`∑_{F ≤ G} x^{|F_+|} y^{|F_-|} z^{|F_0|} = (x + z)^{|G_+|} (y + z)^{|G_-|} z^{|G_0|}`. -/
theorem sum_superfaces : ∀ {n : ℕ} (G : Fin n → SignType),
    ∑ F ∈ Finset.univ.filter (fun F ↦ ∀ i : Fin n, F i ≠ 0 → G i = F i),
      (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ posCount F *
        MvPolynomial.X 1 ^ negCount F * MvPolynomial.X 2 ^ zeroCount F =
      (MvPolynomial.X 0 + MvPolynomial.X 2) ^ posCount G *
        (MvPolynomial.X 1 + MvPolynomial.X 2) ^ negCount G *
        MvPolynomial.X 2 ^ zeroCount G
  | 0, G => by
    have hfilt : (Finset.univ.filter
        (fun F : Fin 0 → SignType ↦ ∀ i : Fin 0, F i ≠ 0 → G i = F i)) = {G} := by
      ext F
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim F G, fun h i _ ↦ by rw [h]⟩
    have h0 : ∀ F : Fin 0 → SignType, posCount F = 0 ∧ negCount F = 0 ∧ zeroCount F = 0 :=
      fun F ↦ ⟨by rw [posCount_def]; simp, by rw [negCount_def]; simp,
        by rw [zeroCount_def]; simp⟩
    obtain ⟨hp, hn, hz⟩ := h0 G
    rw [hfilt, Finset.sum_singleton, hp, hn, hz]
    simp
  | m + 1, G => by
    rw [Finset.sum_filter]
    let e := Fin.consEquiv (fun _ : Fin (m + 1) ↦ SignType)
    have heqv := Fintype.sum_equiv e
      (fun p ↦ if ∀ i : Fin (m + 1), e p i ≠ 0 → G i = e p i then
        (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ posCount (e p) *
          MvPolynomial.X 1 ^ negCount (e p) * MvPolynomial.X 2 ^ zeroCount (e p)
        else 0)
      (fun F ↦ if ∀ i : Fin (m + 1), F i ≠ 0 → G i = F i then
        (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ posCount F *
          MvPolynomial.X 1 ^ negCount F * MvPolynomial.X 2 ^ zeroCount F
        else 0)
      (fun _ ↦ rfl)
    rw [← heqv, Fintype.sum_prod_type]
    let G' : Fin m → SignType := G ∘ (0 : Fin (m + 1)).succAbove
    have hGins : Fin.insertNth (α := fun _ ↦ SignType) 0 (G 0) G' = G :=
      insertNth_self_comp_succAbove 0 G
    have hsplit : ∀ (c : SignType) (F' : Fin m → SignType),
        (if ∀ i : Fin (m + 1), e (c, F') i ≠ 0 → G i = e (c, F') i then
          (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ posCount (e (c, F')) *
            MvPolynomial.X 1 ^ negCount (e (c, F')) * MvPolynomial.X 2 ^ zeroCount (e (c, F'))
          else 0) =
          (if (c ≠ 0 → G 0 = c) then
            (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ (if c = 1 then 1 else 0) *
              MvPolynomial.X 1 ^ (if c = -1 then 1 else 0) *
              MvPolynomial.X 2 ^ (if c = 0 then 1 else 0)
            else 0) *
            (if ∀ i : Fin m, F' i ≠ 0 → G' i = F' i then
              (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ posCount F' *
                MvPolynomial.X 1 ^ negCount F' * MvPolynomial.X 2 ^ zeroCount F'
              else 0) := by
      intro c F'
      have hsign : (∀ i : Fin (m + 1), e (c, F') i ≠ 0 → G i = e (c, F') i) ↔
          (c ≠ 0 → G 0 = c) ∧ (∀ i : Fin m, F' i ≠ 0 → G' i = F' i) := by
        constructor
        · intro h
          refine ⟨fun hc0 ↦ ?_, fun k hk ↦ ?_⟩
          · simpa [e] using h 0 (by simpa [e] using hc0)
          · simpa [e, G'] using h k.succ (by simpa [e] using hk)
        · rintro ⟨hc, hF'⟩ j hj
          refine Fin.cases ?_ (fun k ↦ ?_) j hj
          · intro hc0; simpa [e] using hc (by simpa [e] using hc0)
          · intro hk; simpa [e, G'] using hF' k (by simpa [e] using hk)
      have hp : posCount (e (c, F')) = (if c = 1 then 1 else 0) + posCount F' := by
        simpa [e] using posCount_insertNth 0 c F'
      have hn : negCount (e (c, F')) = (if c = -1 then 1 else 0) + negCount F' := by
        simpa [e] using negCount_insertNth 0 c F'
      have hz : zeroCount (e (c, F')) = (if c = 0 then 1 else 0) + zeroCount F' := by
        simpa [e] using zeroCount_insertNth 0 c F'
      simp only [hsign, hp, hn, hz]
      by_cases h1 : (c ≠ 0 → G 0 = c) <;>
        by_cases h2 : (∀ i : Fin m, F' i ≠ 0 → G' i = F' i)
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2]; ring
      · rw [ite_eq_right (fun h ↦ h2 h.2), ite_eq_right h2, mul_zero]
      · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right h1, zero_mul]
      · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right h1, zero_mul]
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
    have hih := sum_superfaces G'
    rw [Finset.sum_filter] at hih
    rw [hih]
    have hpG : posCount G = (if G 0 = 1 then 1 else 0) + posCount G' := by
      simpa [hGins] using posCount_insertNth 0 (G 0) G'
    have hnG : negCount G = (if G 0 = -1 then 1 else 0) + negCount G' := by
      simpa [hGins] using negCount_insertNth 0 (G 0) G'
    have hzG : zeroCount G = (if G 0 = 0 then 1 else 0) + zeroCount G' := by
      simpa [hGins] using zeroCount_insertNth 0 (G 0) G'
    rw [hpG, hnG, hzG]
    have huniv : (Finset.univ : Finset SignType) = {0, 1, -1} := by decide
    rw [huniv]
    simp only [Finset.sum_insert (by decide : (0 : SignType) ∉ ({1, -1} : Finset SignType)),
      Finset.sum_insert (by decide : (1 : SignType) ∉ ({-1} : Finset SignType)),
      Finset.sum_singleton]
    have h01 : ((0 : SignType) = 1) ↔ False := by decide
    have h0m : ((0 : SignType) = -1) ↔ False := by decide
    have h10 : ((1 : SignType) = 0) ↔ False := by decide
    have h1m : ((1 : SignType) = -1) ↔ False := by decide
    have hm0 : ((-1 : SignType) = 0) ↔ False := by decide
    have hm1 : ((-1 : SignType) = 1) ↔ False := by decide
    have hG0_cases : G 0 = 0 ∨ G 0 = 1 ∨ G 0 = -1 := by cases G 0 <;> simp
    rcases hG0_cases with hG0 | hG0 | hG0
    · rw [hG0]
      simp [h01, h0m, h10, hm0, pow_add]; ring
    · rw [hG0]
      simp [h01, h10, h1m, pow_add]; ring
    · rw [hG0]
      simp [h0m, hm0, hm1, pow_add]; ring

private lemma sum_univ_trivariate : ∀ n : ℕ,
    ∑ F : Fin n → SignType,
      (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ posCount F *
        MvPolynomial.X 1 ^ negCount F * MvPolynomial.X 2 ^ zeroCount F =
      (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ n
  | 0 => by
    have h0 : ∀ F : Fin 0 → SignType, posCount F = 0 ∧ negCount F = 0 ∧ zeroCount F = 0 :=
      fun F ↦ ⟨by rw [posCount_def]; simp, by rw [negCount_def]; simp,
        by rw [zeroCount_def]; simp⟩
    simp [h0]
  | m + 1 => by
    let e := Fin.consEquiv (fun _ : Fin (m + 1) ↦ SignType)
    have heqv := Fintype.sum_equiv e
      (fun p ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ posCount (e p) *
        MvPolynomial.X 1 ^ negCount (e p) * MvPolynomial.X 2 ^ zeroCount (e p))
      (fun F ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ posCount F *
        MvPolynomial.X 1 ^ negCount F * MvPolynomial.X 2 ^ zeroCount F)
      (fun _ ↦ rfl)
    rw [← heqv, Fintype.sum_prod_type]
    have hsplit : ∀ (c : SignType) (F' : Fin m → SignType),
        (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ posCount (e (c, F')) *
          MvPolynomial.X 1 ^ negCount (e (c, F')) * MvPolynomial.X 2 ^ zeroCount (e (c, F')) =
          ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ (if c = 1 then 1 else 0) *
            MvPolynomial.X 1 ^ (if c = -1 then 1 else 0) *
            MvPolynomial.X 2 ^ (if c = 0 then 1 else 0)) *
            ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ posCount F' *
              MvPolynomial.X 1 ^ negCount F' * MvPolynomial.X 2 ^ zeroCount F') := by
      intro c F'
      have hp : posCount (e (c, F')) = (if c = 1 then 1 else 0) + posCount F' := by
        simpa [e] using posCount_insertNth 0 c F'
      have hn : negCount (e (c, F')) = (if c = -1 then 1 else 0) + negCount F' := by
        simpa [e] using negCount_insertNth 0 c F'
      have hz : zeroCount (e (c, F')) = (if c = 0 then 1 else 0) + zeroCount F' := by
        simpa [e] using zeroCount_insertNth 0 c F'
      rw [hp, hn, hz, pow_add, pow_add, pow_add]
      ring
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, sum_univ_trivariate m]
    have h3 : ∑ c : SignType,
        (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ (if c = 1 then 1 else 0) *
          MvPolynomial.X 1 ^ (if c = -1 then 1 else 0) *
          MvPolynomial.X 2 ^ (if c = 0 then 1 else 0) =
        MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 := by
      have huniv : (Finset.univ : Finset SignType) = {0, 1, -1} := by decide
      rw [huniv]
      simp only [Finset.sum_insert (by decide : (0 : SignType) ∉ ({1, -1} : Finset SignType)),
        Finset.sum_insert (by decide : (1 : SignType) ∉ ({-1} : Finset SignType)),
        Finset.sum_singleton]
      have h01 : ((0 : SignType) = 1) ↔ False := by decide
      have h0m : ((0 : SignType) = -1) ↔ False := by decide
      have h10 : ((1 : SignType) = 0) ↔ False := by decide
      have h1m : ((1 : SignType) = -1) ↔ False := by decide
      have hm0 : ((-1 : SignType) = 0) ↔ False := by decide
      have hm1 : ((-1 : SignType) = 1) ↔ False := by decide
      simp only [h01, h0m, h10, h1m, hm0, hm1, ↓reduceIte, pow_zero, pow_one, mul_one, one_mul]
      ring
    rw [h3, pow_succ']

/-- Generating identity for non-dependency patterns (`eq:fpointedcone`):
for `1 ≤ r ≤ n` and `V` in general position,
`∑_{F ∉ ℱ^*(V)} x^{|F_+|} y^{|F_-|} z^{|F_0|} = p_V(x + z, y + z, -z) - (-1)^{r - 1} z^n`. -/
theorem sum_not_mem_dependencyPatterns {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) :
    ∑ F ∈ Finset.univ.filter (· ∉ dependencyFinset V),
      (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ posCount F *
        MvPolynomial.X 1 ^ negCount F * MvPolynomial.X 2 ^ zeroCount F =
      MvPolynomial.eval₂ MvPolynomial.C
        ![MvPolynomial.X 0 + MvPolynomial.X 2, MvPolynomial.X 1 + MvPolynomial.X 2,
          -MvPolynomial.X 2]
        (pPoly V) -
        MvPolynomial.C ((-1 : ℤ) ^ (r - 1)) * MvPolynomial.X 2 ^ n := by
  let S : Finset (Fin n → SignType) := Finset.univ.filter (· ∉ dependencyFinset V)
  let M : (Fin n → SignType) → MvPolynomial (Fin 3) ℤ := fun F ↦
    MvPolynomial.X 0 ^ posCount F * MvPolynomial.X 1 ^ negCount F * MvPolynomial.X 2 ^ zeroCount F
  have h0S : (0 : Fin n → SignType) ∈ S :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ 0, mt (mem_dependencyFinset_iff V 0).mp (zero_not_mem_dependencyPatterns V)⟩
  have hlhs : ∑ F ∈ S, M F * MvPolynomial.C
      (∑ G ∈ (dissectionFinset V).filter (fun G ↦ ∀ i : Fin n, F i ≠ 0 → G i = F i),
        (-1 : ℤ) ^ zeroCount G) =
      (∑ F ∈ S, M F) + MvPolynomial.C ((-1 : ℤ) ^ (r - 1)) * MvPolynomial.X 2 ^ n := by
    have hterm : ∀ F ∈ S, M F * MvPolynomial.C
        (∑ G ∈ (dissectionFinset V).filter (fun G ↦ ∀ i : Fin n, F i ≠ 0 → G i = F i),
          (-1 : ℤ) ^ zeroCount G) =
        M F + if F = 0 then MvPolynomial.C ((-1 : ℤ) ^ (r - 1)) * MvPolynomial.X 2 ^ n else 0 := by
      intro F hFS
      have hFnot : F ∉ dependencyPatterns V :=
        mt (mem_dependencyFinset_iff V F).mpr (Finset.mem_filter.mp hFS).2
      rw [sum_euler_dissection_ge hr hrn hV hFnot]
      split_ifs with hF0
      · subst hF0
        have hM0 : M 0 = MvPolynomial.X 2 ^ n := by
          simp [M, posCount_zero_sign, negCount_zero_sign, zeroCount_zero_sign]
        rw [map_add, map_one, hM0, mul_add, mul_one, mul_comm]
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [h0S, ↓reduceIte]
  have hrhs : ∑ F ∈ S, M F * MvPolynomial.C
      (∑ G ∈ (dissectionFinset V).filter (fun G ↦ ∀ i : Fin n, F i ≠ 0 → G i = F i),
        (-1 : ℤ) ^ zeroCount G) =
      MvPolynomial.eval₂ MvPolynomial.C
        ![MvPolynomial.X 0 + MvPolynomial.X 2, MvPolynomial.X 1 + MvPolynomial.X 2,
          -MvPolynomial.X 2]
        (pPoly V) := by
    have hpush : ∑ F ∈ S, M F * MvPolynomial.C
        (∑ G ∈ (dissectionFinset V).filter (fun G ↦ ∀ i : Fin n, F i ≠ 0 → G i = F i),
          (-1 : ℤ) ^ zeroCount G) =
        ∑ F ∈ S, ∑ G ∈ (dissectionFinset V).filter (fun G ↦ ∀ i : Fin n, F i ≠ 0 → G i = F i),
          M F * MvPolynomial.C ((-1 : ℤ) ^ zeroCount G) := by
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      rw [map_sum, Finset.mul_sum]
    rw [hpush]
    have hswap : (∑ F ∈ S,
        ∑ G ∈ (dissectionFinset V).filter (fun G ↦ ∀ i : Fin n, F i ≠ 0 → G i = F i),
          M F * MvPolynomial.C ((-1 : ℤ) ^ zeroCount G)) =
        ∑ G ∈ dissectionFinset V,
          ∑ F ∈ Finset.univ.filter (fun F ↦ ∀ i : Fin n, F i ≠ 0 → G i = F i),
            M F * MvPolynomial.C ((-1 : ℤ) ^ zeroCount G) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun G hG ↦ ?_
      have hsub : S ⊆ Finset.univ := Finset.subset_univ S
      refine Finset.sum_subset hsub fun F _ hFS ↦ ?_
      have hnot_le : ¬ (∀ i : Fin n, F i ≠ 0 → G i = F i) := fun hle ↦ by
        apply hFS
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ F, mt (mem_dependencyFinset_iff V F).mp ?_⟩
        exact (not_mem_dependencyPatterns_iff_exists_dissection hr hrn hV F).mpr
          ⟨G, (mem_dissectionFinset_iff V G).mp hG, (signLe_def F G).mpr hle⟩
      simp [hnot_le]
    rw [hswap, pPoly_def, ← MvPolynomial.coe_eval₂Hom, map_sum]
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    rw [← Finset.sum_mul, sum_superfaces G]
    simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hz : MvPolynomial.X 2 ^ zeroCount G *
        (MvPolynomial.C (-1 : ℤ) : MvPolynomial (Fin 3) ℤ) ^ zeroCount G =
        (-MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) ^ zeroCount G := by
      rw [← mul_pow]
      congr 1
      simp
    rw [mul_assoc, hz]
  exact eq_sub_of_add_eq (hlhs.symm.trans hrhs)

end SuperfacesAndNonDependency

/-! ### 3. Trivariate and Bivariate $f_V$–$f^*_V$ Duality (`thm:f-fstar`, `eq:fstar-f`) -/

section PolynomialDuality

/-- Trivariate homogeneous duality expressing `pStarPoly V` in terms of `pPoly V` (`thm:f-fstar`):
`p^*_V(x, y, z) = (x + y + z)^n - (-1)^r z^n - p_V(x + z, y + z, -z)`. -/
theorem pStarPoly_eq_pPoly {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) :
    pStarPoly V =
      (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ n -
        MvPolynomial.C ((-1 : ℤ) ^ r) * MvPolynomial.X 2 ^ n -
        MvPolynomial.eval₂ MvPolynomial.C
          ![MvPolynomial.X 0 + MvPolynomial.X 2, MvPolynomial.X 1 + MvPolynomial.X 2,
            -MvPolynomial.X 2]
          (pPoly V) := by
  have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → SignType))
    (· ∈ dependencyFinset V)
    (fun F ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ posCount F *
      MvPolynomial.X 1 ^ negCount F * MvPolynomial.X 2 ^ zeroCount F)
  rw [sum_univ_trivariate n] at hsum
  have hdep : (Finset.univ.filter (· ∈ dependencyFinset V)) = dependencyFinset V := by
    ext F; simp
  rw [hdep, ← pStarPoly_def, sum_not_mem_dependencyPatterns hr hrn hV] at hsum
  have hrpow : (-1 : ℤ) ^ r = -(-1 : ℤ) ^ (r - 1) := by
    have h1 : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
    conv_lhs => rw [h1, pow_succ]
    ring
  have hC : MvPolynomial.C ((-1 : ℤ) ^ r) =
      (-MvPolynomial.C ((-1 : ℤ) ^ (r - 1)) : MvPolynomial (Fin 3) ℤ) := by
    rw [hrpow, map_neg]
  rw [hC]
  linear_combination hsum

private lemma eval₂_step_involutive (q : MvPolynomial (Fin 3) ℤ) :
    MvPolynomial.eval₂ MvPolynomial.C
      ![MvPolynomial.X 0 + MvPolynomial.X 2, MvPolynomial.X 1 + MvPolynomial.X 2,
        -MvPolynomial.X 2]
      (MvPolynomial.eval₂ MvPolynomial.C
        ![MvPolynomial.X 0 + MvPolynomial.X 2, MvPolynomial.X 1 + MvPolynomial.X 2,
          -MvPolynomial.X 2] q) = q := by
  let φ : MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 3) ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      ![MvPolynomial.X 0 + MvPolynomial.X 2, MvPolynomial.X 1 + MvPolynomial.X 2,
        -MvPolynomial.X 2]
  have hcomp : φ.comp φ = RingHom.id (MvPolynomial (Fin 3) ℤ) := by
    refine MvPolynomial.ringHom_ext (fun a ↦ by simp [φ]) fun i ↦ ?_
    fin_cases i <;> simp [φ]
  exact RingHom.congr_fun hcomp q

/-- Symmetric trivariate homogeneous duality expressing `pPoly V` in terms of `pStarPoly V`
(`thm:f-fstar`):
`p_V(x, y, z) = (x + y + z)^n - (-1)^{n - r} z^n - p^*_V(x + z, y + z, -z)`. -/
theorem pPoly_eq_pStarPoly {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) :
    pPoly V =
      (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ n -
        MvPolynomial.C ((-1 : ℤ) ^ (n - r)) * MvPolynomial.X 2 ^ n -
        MvPolynomial.eval₂ MvPolynomial.C
          ![MvPolynomial.X 0 + MvPolynomial.X 2, MvPolynomial.X 1 + MvPolynomial.X 2,
            -MvPolynomial.X 2]
          (pStarPoly V) := by
  let φ : MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 3) ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      ![MvPolynomial.X 0 + MvPolynomial.X 2, MvPolynomial.X 1 + MvPolynomial.X 2,
        -MvPolynomial.X 2]
  have h := congrArg φ (pStarPoly_eq_pPoly hr hrn hV)
  dsimp only [φ] at h
  simp only [map_sub, map_pow, map_add, map_mul,
    MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h
  rw [MvPolynomial.coe_eval₂Hom] at h
  have hsum : (MvPolynomial.X 0 + MvPolynomial.X 2 + (MvPolynomial.X 1 + MvPolynomial.X 2) +
      -MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) =
      MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 := by ring
  have hsign : (-1 : ℤ) ^ r * (-1 : ℤ) ^ n = (-1 : ℤ) ^ (n - r) := by
    have hexp : r + n = 2 * r + (n - r) := by omega
    rw [← pow_add, hexp, pow_add, pow_mul]
    norm_num
  have hpow : (MvPolynomial.C (-1 : ℤ) : MvPolynomial (Fin 3) ℤ) ^ r *
      (-MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) ^ n =
      MvPolynomial.C ((-1 : ℤ) ^ (n - r)) * MvPolynomial.X 2 ^ n := by
    have hneg : (-MvPolynomial.X 2 : MvPolynomial (Fin 3) ℤ) ^ n =
        (MvPolynomial.C (-1 : ℤ)) ^ n * MvPolynomial.X 2 ^ n := by
      rw [← mul_pow]; congr 1; simp
    rw [← map_pow, hneg, ← map_pow, ← mul_assoc, ← map_mul, hsign]
  rw [hsum, hpow, eval₂_step_involutive] at h
  linear_combination h

private lemma eval₂_one_step_pPoly_eq (q : MvPolynomial (Fin 3) ℤ) :
    MvPolynomial.eval₂ MvPolynomial.C
      ![(1 : MvPolynomial (Fin 2) ℤ), MvPolynomial.X 1, MvPolynomial.X 0]
      (MvPolynomial.eval₂ MvPolynomial.C
        ![MvPolynomial.X 0 + MvPolynomial.X 2, MvPolynomial.X 1 + MvPolynomial.X 2,
          -MvPolynomial.X 2] q) =
      (MvPolynomial.eval₂ MvPolynomial.C
        ![MvPolynomial.X 0 + 1, MvPolynomial.X 0 + MvPolynomial.X 1, -MvPolynomial.X 0] q :
        MvPolynomial (Fin 2) ℤ) := by
  let ψ : MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C ![1, MvPolynomial.X 1, MvPolynomial.X 0]
  let φ : MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 3) ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      ![MvPolynomial.X 0 + MvPolynomial.X 2, MvPolynomial.X 1 + MvPolynomial.X 2,
        -MvPolynomial.X 2]
  let χ : MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      ![MvPolynomial.X 0 + 1, MvPolynomial.X 0 + MvPolynomial.X 1, -MvPolynomial.X 0]
  have hcomp : ψ.comp φ = χ := by
    refine MvPolynomial.ringHom_ext (fun a ↦ by simp [ψ, φ, χ]) fun i ↦ ?_
    fin_cases i <;> simp [ψ, φ, χ, add_comm]
  simpa only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, ψ, φ, χ] using
    RingHom.congr_fun hcomp q

/-- Bivariate cleared polynomial form of `eq:fstar-f` in `MvPolynomial (Fin 2) ℤ` via `pPoly`:
`f^*_V(x, y) = (x + y + 1)^n - (-1)^r x^n - p_V(x + 1, x + y, -x)`. -/
theorem fStarPoly_eq_eval_pPoly {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) :
    fStarPoly V =
      (MvPolynomial.X 0 + MvPolynomial.X 1 + 1) ^ n -
        MvPolynomial.C ((-1 : ℤ) ^ r) * MvPolynomial.X 0 ^ n -
        MvPolynomial.eval₂ MvPolynomial.C
          ![MvPolynomial.X 0 + 1, MvPolynomial.X 0 + MvPolynomial.X 1, -MvPolynomial.X 0]
          (pPoly V) := by
  let ψ : MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C ![1, MvPolynomial.X 1, MvPolynomial.X 0]
  have h := congrArg ψ (pStarPoly_eq_pPoly hr hrn hV)
  dsimp only [ψ] at h
  rw [pStarPoly_eval_one_eq_fStarPoly] at h
  simp only [map_sub, map_pow, map_add, map_mul,
    MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h
  rw [MvPolynomial.coe_eval₂Hom, eval₂_one_step_pPoly_eq,
    ← RingHom.map_pow MvPolynomial.C (-1 : ℤ) r] at h
  have hsum : (1 + MvPolynomial.X 1 + MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.X 0 + MvPolynomial.X 1 + 1 := by ring
  rwa [hsum] at h

/-- Bivariate cleared polynomial form of `eq:f-fstar` in `MvPolynomial (Fin 2) ℤ` via `pStarPoly`:
`f_V(x, y) = (x + y + 1)^n - (-1)^{n - r} x^n - p^*_V(x + 1, x + y, -x)`. -/
theorem fPoly_eq_eval_pStarPoly {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) :
    fPoly V =
      (MvPolynomial.X 0 + MvPolynomial.X 1 + 1) ^ n -
        MvPolynomial.C ((-1 : ℤ) ^ (n - r)) * MvPolynomial.X 0 ^ n -
        MvPolynomial.eval₂ MvPolynomial.C
          ![MvPolynomial.X 0 + 1, MvPolynomial.X 0 + MvPolynomial.X 1, -MvPolynomial.X 0]
          (pStarPoly V) := by
  let ψ : MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C ![1, MvPolynomial.X 1, MvPolynomial.X 0]
  have h := congrArg ψ (pPoly_eq_pStarPoly hr hrn hV)
  dsimp only [ψ] at h
  rw [pPoly_eval_one_eq_fPoly] at h
  simp only [map_sub, map_pow, map_add, map_mul,
    MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h
  rw [MvPolynomial.coe_eval₂Hom, eval₂_one_step_pPoly_eq,
    ← RingHom.map_pow MvPolynomial.C (-1 : ℤ) (n - r)] at h
  have hsum : (1 + MvPolynomial.X 1 + MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.X 0 + MvPolynomial.X 1 + 1 := by ring
  rwa [hsum] at h

/-- Bivariate cleared polynomial identity `eq:fstar-f` in `MvPolynomial (Fin 2) ℤ` expanded by
face counts `fCount V s t`. -/
theorem fStarPoly_eq_fPoly_sum {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) :
    fStarPoly V =
      (MvPolynomial.X 0 + MvPolynomial.X 1 + 1) ^ n -
        MvPolynomial.C ((-1 : ℤ) ^ r) * MvPolynomial.X 0 ^ n -
        ∑ s ∈ Finset.range r, ∑ t ∈ Finset.range (n + 1),
          MvPolynomial.C (fCount V s t : ℤ) * (-MvPolynomial.X 0) ^ s *
            (MvPolynomial.X 0 + MvPolynomial.X 1) ^ t *
            (MvPolynomial.X 0 + 1) ^ (n - s - t) := by
  rw [fStarPoly_eq_eval_pPoly hr hrn hV]
  congr 1
  rw [pPoly_def, ← MvPolynomial.coe_eval₂Hom, map_sum]
  have hpart : dissectionFinset V = (Finset.range r).biUnion fun s ↦
      (Finset.range (n + 1)).biUnion fun t ↦
        (dissectionFinset V).filter fun F ↦ zeroCount F = s ∧ negCount F = t := by
    ext F
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hF
      refine ⟨zeroCount F, ?_, negCount F, Nat.lt_succ_of_le (negCount_le F), hF, rfl, rfl⟩
      by_contra hge; push Not at hge
      have hz := fCount_eq_zero_of_not_bounds hV (s := zeroCount F) (t := negCount F)
        (fun h ↦ not_lt_of_ge hge h.1)
      rw [fCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
      exact hz hF ⟨rfl, rfl⟩
    · rintro ⟨_, _, _, _, hF, _⟩; exact hF
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hterm : ∑ F ∈ (dissectionFinset V).filter (fun F ↦ zeroCount F = s ∧ negCount F = t),
          (MvPolynomial.eval₂Hom MvPolynomial.C
            ![MvPolynomial.X 0 + 1, MvPolynomial.X 0 + MvPolynomial.X 1, -MvPolynomial.X 0])
            (MvPolynomial.X 0 ^ posCount F * MvPolynomial.X 1 ^ negCount F *
              MvPolynomial.X 2 ^ zeroCount F) =
          ∑ _F ∈ (dissectionFinset V).filter (fun F ↦ zeroCount F = s ∧ negCount F = t),
            (-MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ s *
              (MvPolynomial.X 0 + MvPolynomial.X 1) ^ t * (MvPolynomial.X 0 + 1) ^ (n - s - t) := by
        refine Finset.sum_congr rfl fun F hF ↦ ?_
        obtain ⟨hs', ht'⟩ := (Finset.mem_filter.mp hF).2
        have hpos : posCount F = n - s - t := by
          have := zeroCount_add_negCount_add_posCount F; omega
        simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, hs', ht', hpos]
        ring
      rw [hterm, Finset.sum_const, ← fCount_def, nsmul_eq_mul]
      simp [mul_assoc]
    · intro t₁ _ t₂ _ hne
      exact Finset.disjoint_filter.mpr fun F _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2)
  · intro s₁ _ s₂ _ hne
    refine Finset.disjoint_left.mpr fun F h1 h2 ↦ ?_
    simp only [Finset.mem_biUnion, Finset.mem_filter] at h1 h2
    obtain ⟨_, _, _, h1s, _⟩ := h1
    obtain ⟨_, _, _, h2s, _⟩ := h2
    exact hne (h1s.symm.trans h2s)

/-- Bivariate cleared polynomial identity `eq:f-fstar` in `MvPolynomial (Fin 2) ℤ` expanded by
dependency counts `fStarCount V s t`. -/
theorem fPoly_eq_fStarPoly_sum {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) :
    fPoly V =
      (MvPolynomial.X 0 + MvPolynomial.X 1 + 1) ^ n -
        MvPolynomial.C ((-1 : ℤ) ^ (n - r)) * MvPolynomial.X 0 ^ n -
        ∑ s ∈ Finset.range (n + 1), ∑ t ∈ Finset.range (n + 1),
          MvPolynomial.C (fStarCount V s t : ℤ) * (-MvPolynomial.X 0) ^ (n - s) *
            (MvPolynomial.X 0 + MvPolynomial.X 1) ^ t *
            (MvPolynomial.X 0 + 1) ^ (s - t) := by
  rw [fPoly_eq_eval_pStarPoly hr hrn hV]
  congr 1
  rw [pStarPoly_def, ← MvPolynomial.coe_eval₂Hom, map_sum]
  have hpart : dependencyFinset V = (Finset.range (n + 1)).biUnion fun s ↦
      (Finset.range (n + 1)).biUnion fun t ↦
        (dependencyFinset V).filter fun F ↦ posCount F + negCount F = s ∧ negCount F = t := by
    ext F
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hF
      have := zeroCount_add_negCount_add_posCount F
      exact ⟨posCount F + negCount F, by omega, negCount F, by omega, hF, rfl, rfl⟩
    · rintro ⟨_, _, _, _, hF, _⟩; exact hF
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hterm : ∑ F ∈ (dependencyFinset V).filter
            (fun F ↦ posCount F + negCount F = s ∧ negCount F = t),
          (MvPolynomial.eval₂Hom MvPolynomial.C
            ![MvPolynomial.X 0 + 1, MvPolynomial.X 0 + MvPolynomial.X 1, -MvPolynomial.X 0])
            (MvPolynomial.X 0 ^ posCount F * MvPolynomial.X 1 ^ negCount F *
              MvPolynomial.X 2 ^ zeroCount F) =
          ∑ _F ∈ (dependencyFinset V).filter
              (fun F ↦ posCount F + negCount F = s ∧ negCount F = t),
            (-MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ (n - s) *
              (MvPolynomial.X 0 + MvPolynomial.X 1) ^ t * (MvPolynomial.X 0 + 1) ^ (s - t) := by
        refine Finset.sum_congr rfl fun F hF ↦ ?_
        obtain ⟨hs', ht'⟩ := (Finset.mem_filter.mp hF).2
        have hzero : zeroCount F = n - s := by
          have := zeroCount_add_negCount_add_posCount F; omega
        have hpos : posCount F = s - t := by omega
        simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, hzero, ht', hpos]
        ring
      rw [hterm, Finset.sum_const, ← fStarCount_def, nsmul_eq_mul]
      simp [mul_assoc]
    · intro t₁ _ t₂ _ hne
      exact Finset.disjoint_filter.mpr fun F _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2)
  · intro s₁ _ s₂ _ hne
    refine Finset.disjoint_left.mpr fun F h1 h2 ↦ ?_
    simp only [Finset.mem_biUnion, Finset.mem_filter] at h1 h2
    obtain ⟨_, _, _, h1s, _⟩ := h1
    obtain ⟨_, _, _, h2s, _⟩ := h2
    exact hne (h1s.symm.trans h2s)

private lemma eval₂_field_cleared_term {K : Type*} [Field K] {n : ℕ}
    (F : Fin n → SignType) {x y : K} (hx : x + 1 ≠ 0) :
    (x + 1) ^ posCount F * (x + y) ^ negCount F * (-x) ^ zeroCount F =
      (x + 1) ^ n * ((-x / (x + 1)) ^ zeroCount F * ((x + y) / (x + 1)) ^ negCount F) := by
  have hsum := zeroCount_add_negCount_add_posCount F
  have hpow : (x + 1) ^ n =
      (x + 1) ^ zeroCount F * (x + 1) ^ negCount F * (x + 1) ^ posCount F := by
    rw [← pow_add, ← pow_add, hsum]
  have hx0 : (x + 1) ^ zeroCount F ≠ 0 := pow_ne_zero _ hx
  have hx1 : (x + 1) ^ negCount F ≠ 0 := pow_ne_zero _ hx
  rw [hpow, div_pow, div_pow]
  field_simp

/-- Field rational duality `eq:fstar-f` (`thm:f-fstar`): for any field `K` and `x, y : K` with
`x + 1 ≠ 0`,
`f^*_V(x, y) = (x + y + 1)^n - (-1)^r x^n - (x + 1)^n f_V(-x / (x + 1), (x + y) / (x + 1))`. -/
theorem fStarPoly_eval_eq_fPoly {K : Type*} [Field K] {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) (x y : K) (hx : x + 1 ≠ 0) :
    MvPolynomial.eval₂ (Int.castRingHom K) ![x, y] (fStarPoly V) =
      (x + y + 1) ^ n - (-1 : K) ^ r * x ^ n -
        (x + 1) ^ n *
          MvPolynomial.eval₂ (Int.castRingHom K) ![-x / (x + 1), (x + y) / (x + 1)] (fPoly V) := by
  let ev : MvPolynomial (Fin 2) ℤ →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) ![x, y]
  have h := congrArg ev (fStarPoly_eq_eval_pPoly hr hrn hV)
  dsimp only [ev] at h
  simp only [map_sub, map_pow, map_add, map_mul, map_neg, map_one, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [MvPolynomial.coe_eval₂Hom] at h
  have hp : MvPolynomial.eval₂ (Int.castRingHom K) ![x, y]
      (MvPolynomial.eval₂ MvPolynomial.C
        ![MvPolynomial.X 0 + 1, MvPolynomial.X 0 + MvPolynomial.X 1, -MvPolynomial.X 0]
        (pPoly V)) =
      (x + 1) ^ n *
        MvPolynomial.eval₂ (Int.castRingHom K) ![-x / (x + 1), (x + y) / (x + 1)] (fPoly V) := by
    rw [pPoly_def, fPoly_def, ← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom,
      ← MvPolynomial.coe_eval₂Hom, map_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    simp only [map_mul, map_pow, map_add, map_neg, map_one, MvPolynomial.eval₂Hom_X',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact eval₂_field_cleared_term F hx
  rwa [hp] at h

/-- Field rational duality `eq:f-fstar` (`thm:f-fstar`): for any field `K` and `x, y : K` with
`x + 1 ≠ 0`,
`f_V(x, y) = (x + y + 1)^n - (-1)^{n - r} x^n -`
`(x + 1)^n f^*_V(-x / (x + 1), (x + y) / (x + 1))`. -/
theorem fPoly_eval_eq_fStarPoly {K : Type*} [Field K] {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) (x y : K) (hx : x + 1 ≠ 0) :
    MvPolynomial.eval₂ (Int.castRingHom K) ![x, y] (fPoly V) =
      (x + y + 1) ^ n - (-1 : K) ^ (n - r) * x ^ n -
        (x + 1) ^ n *
          MvPolynomial.eval₂ (Int.castRingHom K) ![-x / (x + 1), (x + y) / (x + 1)]
            (fStarPoly V) := by
  let ev : MvPolynomial (Fin 2) ℤ →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) ![x, y]
  have h := congrArg ev (fPoly_eq_eval_pStarPoly hr hrn hV)
  dsimp only [ev] at h
  simp only [map_sub, map_pow, map_add, map_mul, map_neg, map_one, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [MvPolynomial.coe_eval₂Hom] at h
  have hp : MvPolynomial.eval₂ (Int.castRingHom K) ![x, y]
      (MvPolynomial.eval₂ MvPolynomial.C
        ![MvPolynomial.X 0 + 1, MvPolynomial.X 0 + MvPolynomial.X 1, -MvPolynomial.X 0]
        (pStarPoly V)) =
      (x + 1) ^ n *
        MvPolynomial.eval₂ (Int.castRingHom K) ![-x / (x + 1), (x + y) / (x + 1)]
          (fStarPoly V) := by
    rw [pStarPoly_def, fStarPoly_def, ← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom,
      ← MvPolynomial.coe_eval₂Hom, map_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    simp only [map_mul, map_pow, map_add, map_neg, map_one, MvPolynomial.eval₂Hom_X',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact eval₂_field_cleared_term F hx
  rwa [hp] at h

end PolynomialDuality

end Papers.arxiv_2504_07752
