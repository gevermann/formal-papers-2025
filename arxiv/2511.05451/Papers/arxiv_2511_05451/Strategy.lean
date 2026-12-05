module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liz Blum, Lily Brustkern, Rosetta Hawkins,
   Neil R. Nicholson, Ranjan Rohatgi, "Sign games on graphs", arXiv:2511.05451,
   https://arxiv.org/abs/2511.05451. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2511_05451.Game

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SG-Equivalence, Strategy Combinators, and Section 1 Examples

Formalizes SG-equivalence (Section 1.2) and general Sign Game strategy tools used throughout
`arXiv:2511.05451`: score identities under disjoint sums/unions, graph isomorphisms, global sign
duality, bipartite sign-twisting, score-shifted completion bijections, involution pairing, and
even/odd disjoint-union lifting, together with the Section 1 examples (Figures 1 and 2).

## Main declarations

- `Papers.arxiv_2511_05451.totalScore_sum`,
  `Papers.arxiv_2511_05451.totalScore_disjointUnion`,
  `Papers.arxiv_2511_05451.totalScore_iso`,
  `Papers.arxiv_2511_05451.totalScore_twist`,
  `Papers.arxiv_2511_05451.totalScore_flip`:
  score identities under graph operations and sign symmetries.
- `Papers.arxiv_2511_05451.SGEquivalent`,
  `Papers.arxiv_2511_05451.CanForce.of_completionShift`,
  `Papers.arxiv_2511_05451.sgEquivalent_of_completionEquiv`:
  SG-equivalence and completion-bijection reduction.
- `Papers.arxiv_2511_05451.CanForce.of_graphIso`,
  `Papers.arxiv_2511_05451.CanForce.of_globalFlip`,
  `Papers.arxiv_2511_05451.CanForce.of_involution`,
  `Papers.arxiv_2511_05451.CanForce.of_twist`,
  `Papers.arxiv_2511_05451.CanForce.disjointUnion_even`,
  `Papers.arxiv_2511_05451.CanForce.disjointSum_even`,
  `Papers.arxiv_2511_05451.CanForce.disjointSum_even_odd_first`:
  reusable Sign Game strategy combinators.
- `Papers.arxiv_2511_05451.fig1Bowtie`,
  `Papers.arxiv_2511_05451.fig1_bowtie_score`,
  `Papers.arxiv_2511_05451.fig1_and_empty_nonvacuous`,
  `Papers.arxiv_2511_05451.fig2_star4_sgEquiv`:
  Section 1 examples (Figures 1 and 2) and non-vacuity witnesses.

## Source correspondence

- `Sign_games_on_graphs_Nicholson_et_al.tex` lines 87-172 (`arXiv:2511.05451`):
  Figure 1, SG-equivalence, Figure 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_05451

/-! ### 1. Score Identities Under Graph Operations and Sign Symmetries -/

section ScoreIdentities

theorem totalScore_sum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (val : V₁ ⊕ V₂ → Sign) :
    totalScore (G₁ ⊕g G₂) val =
      totalScore G₁ (val ∘ Sum.inl) + totalScore G₂ (val ∘ Sum.inr) := by
  classical
  have h : 2 * totalScore (G₁ ⊕g G₂) val =
      2 * (totalScore G₁ (val ∘ Sum.inl) + totalScore G₂ (val ∘ Sum.inr)) := by
    rw [two_mul_totalScore, mul_add, two_mul_totalScore, two_mul_totalScore]
    simp [Fintype.sum_sum_type, Finset.sum_add_distrib]
  linarith

theorem totalScore_disjointUnion {ι : Type*} [Fintype ι]
    {W : ι → Type*} [∀ i, Fintype (W i)]
    (G : ∀ i, SimpleGraph (W i)) (val : (Σ i, W i) → Sign) :
    totalScore (SimpleGraph.disjointUnion G) val =
      ∑ i : ι, totalScore (G i) (fun w ↦ val ⟨i, w⟩) := by
  classical
  have h : 2 * totalScore (SimpleGraph.disjointUnion G) val =
      2 * ∑ i : ι, totalScore (G i) (fun w ↦ val ⟨i, w⟩) := by
    rw [two_mul_totalScore, Finset.mul_sum]
    simp_rw [two_mul_totalScore, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      refine Finset.sum_eq_zero fun v _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
      exact absurd h (SimpleGraph.not_disjointUnion_adj_of_ne G hji.symm)
    · intro hi; exact absurd (Finset.mem_univ i) hi
  linarith

theorem totalScore_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (val : V₂ → Sign) :
    totalScore G₂ val = totalScore G₁ (val ∘ e) := by
  classical
  have h : 2 * totalScore G₂ val = 2 * totalScore G₁ (val ∘ e) := by
    rw [two_mul_totalScore, two_mul_totalScore, ← Equiv.sum_comp e.toEquiv]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Equiv.sum_comp e.toEquiv]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [e.map_adj_iff]
  linarith

theorem totalScore_twist {V : Type*} [Fintype V] (G : SimpleGraph V) (ε : V → Sign)
    (hε : ∀ u v, G.Adj u v → ε u ≠ ε v) (val : V → Sign) :
    totalScore G (fun v ↦ if ε v = .pos then val v else (val v).flip) =
      - totalScore G val := by
  classical
  have h : 2 * totalScore G (fun v ↦ if ε v = .pos then val v else (val v).flip) =
      2 * (- totalScore G val) := by
    rw [two_mul_totalScore, mul_neg, two_mul_totalScore, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hadj : G.Adj u v
    · have hne := hε u v hadj
      cases hu : ε u <;> cases hv : ε v <;> simp_all
    · simp [hadj]
  linarith

theorem totalScore_flip {V : Type*} [Fintype V] (G : SimpleGraph V) (val : V → Sign) :
    totalScore G (fun v ↦ (val v).flip) = totalScore G val := by
  classical
  have h : 2 * totalScore G (fun v ↦ (val v).flip) = 2 * totalScore G val := by
    rw [two_mul_totalScore, two_mul_totalScore]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp
  linarith

end ScoreIdentities

/-! ### 2. SG-Equivalence and Score-Shifted Completion Bijections -/

section SGEquivalence

/-- Two partially assigned graphs `(G₁, pos₁)` and `(G₂, pos₂)` are **SG-equivalent** when
playing the Sign Game to completion from either yields the exact same forced score predicates
under optimal play (preserving which of `P` or `N` is to move). -/
def SGEquivalent {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (pos₁ : V₁ → Option Sign)
    (G₂ : SimpleGraph V₂) (pos₂ : V₂ → Option Sign) : Prop :=
  ∀ turn (R : ℤ → Prop), CanForce G₁ R .P turn pos₁ ↔ CanForce G₂ R .P turn pos₂

theorem sgEquivalent_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (pos₁ : V₁ → Option Sign)
    (G₂ : SimpleGraph V₂) (pos₂ : V₂ → Option Sign) :
    SGEquivalent G₁ pos₁ G₂ pos₂ ↔
      ∀ turn (R : ℤ → Prop), CanForce G₁ R .P turn pos₁ ↔ CanForce G₂ R .P turn pos₂ :=
  Iff.rfl

theorem SGEquivalent.canForce_N_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {pos₁ : V₁ → Option Sign}
    {G₂ : SimpleGraph V₂} {pos₂ : V₂ → Option Sign}
    (h : SGEquivalent G₁ pos₁ G₂ pos₂) (turn : SignPlayer) (R : ℤ → Prop) :
    CanForce G₁ R .N turn pos₁ ↔ CanForce G₂ R .N turn pos₂ := by
  constructor <;> intro hN
  · rcases canForce_or_opp_canForce (G := G₂) (fun z ↦ ¬ R z) .P turn pos₂ with hP2 | hN2
    · exact False.elim (not_canForce_and_opp (fun z ⟨h1, h2⟩ ↦ h1 h2)
        ⟨(h turn (fun z ↦ ¬ R z)).mpr hP2, hN⟩)
    · exact hN2.mono fun z hz ↦ by simpa using hz
  · rcases canForce_or_opp_canForce (G := G₁) (fun z ↦ ¬ R z) .P turn pos₁ with hP1 | hN1
    · exact False.elim (not_canForce_and_opp (fun z ⟨h1, h2⟩ ↦ h1 h2)
        ⟨(h turn (fun z ↦ ¬ R z)).mp hP1, hN⟩)
    · exact hN1.mono fun z hz ↦ by simpa using hz

private lemma canForce_of_completionShift_aux {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    ∀ n : ℕ, ∀ (c : ℤ) (R : ℤ → Prop) (p turn : SignPlayer)
      (pos₁ : V₁ → Option Sign) (pos₂ : V₂ → Option Sign),
      (unassignedFinset pos₁).card = n →
      ∀ e : {v : V₁ // pos₁ v = none} ≃ {w : V₂ // pos₂ w = none},
      (∀ (val₁ : V₁ → Sign) (val₂ : V₂ → Sign),
        (∀ v s, pos₁ v = some s → val₁ v = s) →
        (∀ w s, pos₂ w = some s → val₂ w = s) →
        (∀ u : {v : V₁ // pos₁ v = none}, val₁ u.1 = val₂ (e u).1) →
        totalScore G₁ val₁ = totalScore G₂ val₂ + c) →
      CanForce G₂ R p turn pos₂ →
      CanForce G₁ (fun z ↦ ∃ z', R z' ∧ z = z' + c) p turn pos₁ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c R p turn pos₁ pos₂ hn e hScore h2
    by_cases hne₁ : ∃ v, pos₁ v = none
    · obtain ⟨v₀, hv₀⟩ := hne₁
      have hne₂ : ∃ w, pos₂ w = none := ⟨(e ⟨v₀, hv₀⟩).1, (e ⟨v₀, hv₀⟩).2⟩
      have hlt : ∀ {v : V₁} (hv : pos₁ v = none) (s : Sign),
          (unassignedFinset (updatePos pos₁ v s)).card < n := by
        intro v hv s; have := card_unassignedFinset_updatePos hv s; omega
      have hLift : ∀ (v : V₁) (hv : pos₁ v = none) (s : Sign),
          ∃ e' : {x : V₁ // updatePos pos₁ v s x = none} ≃
              {y : V₂ // updatePos pos₂ (e ⟨v, hv⟩).1 s y = none},
            ∀ (val₁ : V₁ → Sign) (val₂ : V₂ → Sign),
              (∀ x t, updatePos pos₁ v s x = some t → val₁ x = t) →
              (∀ y t, updatePos pos₂ (e ⟨v, hv⟩).1 s y = some t → val₂ y = t) →
              (∀ u : {x : V₁ // updatePos pos₁ v s x = none}, val₁ u.1 = val₂ (e' u).1) →
              totalScore G₁ val₁ = totalScore G₂ val₂ + c := by
        intro v hv s
        let w := (e ⟨v, hv⟩).1
        have hw : pos₂ w = none := (e ⟨v, hv⟩).2
        let f : {x : V₁ // updatePos pos₁ v s x = none} →
            {y : V₂ // updatePos pos₂ w s y = none} := fun ⟨x, hx⟩ ↦ by
          have hxv : x ≠ v := fun h ↦ by subst h; simp at hx
          have hx1 : pos₁ x = none := by simpa [updatePos_of_ne pos₁ hxv] using hx
          have hyw : (e ⟨x, hx1⟩).1 ≠ w := fun h ↦
            hxv (Subtype.ext_iff.mp (e.injective (Subtype.ext h)))
          exact ⟨(e ⟨x, hx1⟩).1, by rw [updatePos_of_ne pos₂ hyw]; exact (e ⟨x, hx1⟩).2⟩
        let g : {y : V₂ // updatePos pos₂ w s y = none} →
            {x : V₁ // updatePos pos₁ v s x = none} := fun ⟨y, hy⟩ ↦ by
          have hyw : y ≠ w := fun h ↦ by subst h; simp at hy
          have hy2 : pos₂ y = none := by simpa [updatePos_of_ne pos₂ hyw] using hy
          have hxv : (e.symm ⟨y, hy2⟩).1 ≠ v := fun h ↦ by
            have heq : e.symm ⟨y, hy2⟩ = ⟨v, hv⟩ := Subtype.ext h
            have heq' := congrArg e heq
            simp only [Equiv.apply_symm_apply] at heq'
            exact hyw (congrArg Subtype.val heq')
          exact ⟨(e.symm ⟨y, hy2⟩).1, by
            rw [updatePos_of_ne pos₁ hxv]; exact (e.symm ⟨y, hy2⟩).2⟩
        refine ⟨⟨f, g, ?_, ?_⟩, ?_⟩
        · intro ⟨x, hx⟩
          apply Subtype.ext
          change (e.symm ⟨(e ⟨x, _⟩).1, _⟩).1 = x
          rw [show (⟨(e ⟨x, _⟩).1, _⟩ : {w // pos₂ w = none}) = e ⟨x, _⟩ from Subtype.ext rfl,
            e.symm_apply_apply]
        · intro ⟨y, hy⟩
          apply Subtype.ext
          change (e ⟨(e.symm ⟨y, _⟩).1, _⟩).1 = y
          rw [show (⟨(e.symm ⟨y, _⟩).1, _⟩ : {v // pos₁ v = none}) = e.symm ⟨y, _⟩ from
            Subtype.ext rfl, e.apply_symm_apply]
        · intro val₁ val₂ hExt₁ hExt₂ hAgree
          refine hScore val₁ val₂ ?_ ?_ ?_
          · intro x t hxt
            have hxv : x ≠ v := fun h ↦ by subst h; simp [hv] at hxt
            exact hExt₁ x t (by rw [updatePos_of_ne pos₁ hxv]; exact hxt)
          · intro y t hyt
            have hyw : y ≠ w := fun h ↦ by subst h; simp [hw] at hyt
            exact hExt₂ y t (by rw [updatePos_of_ne pos₂ hyw]; exact hyt)
          · intro ⟨x, hx⟩
            by_cases hxv : x = v
            · subst hxv
              have h1 : val₁ x = s := hExt₁ x s (updatePos_self pos₁ x s)
              have h2v : val₂ (e ⟨x, hx⟩).1 = s := hExt₂ w s (updatePos_self pos₂ w s)
              exact h1.trans h2v.symm
            · have hx' : updatePos pos₁ v s x = none := by rw [updatePos_of_ne pos₁ hxv]; exact hx
              exact hAgree ⟨x, hx'⟩
      by_cases hturn : p = turn
      · rcases hturn with rfl
        obtain ⟨w, hw, s, hNext2⟩ := (canForce_myTurn_iff hne₂).mp h2
        let v := (e.symm ⟨w, hw⟩).1
        have hv : pos₁ v = none := (e.symm ⟨w, hw⟩).2
        have hvw : (e ⟨v, hv⟩).1 = w := by simp [v]
        obtain ⟨e', hScore'⟩ := hLift v hv s
        have hNext2' : CanForce G₂ R p p.other (updatePos pos₂ (e ⟨v, hv⟩).1 s) := by
          simpa [hvw] using hNext2
        exact CanForce.myTurn v hv s (ih _ (hlt hv s) c R p p.other _ _ rfl e' hScore' hNext2')
      · have hturn' : p.other = turn := by
          cases p <;> cases turn <;> first | rfl | exact False.elim (hturn rfl)
        rcases hturn' with rfl
        have hNext2 := (canForce_oppTurn_iff hne₂).mp h2
        refine CanForce.oppTurn ⟨v₀, hv₀⟩ fun v hv s ↦ ?_
        obtain ⟨e', hScore'⟩ := hLift v hv s
        exact ih _ (hlt hv s) c R p p _ _ rfl e' hScore'
          (hNext2 (e ⟨v, hv⟩).1 (e ⟨v, hv⟩).2 s)
    · have hFull₁ : ∀ v, ∃ s, pos₁ v = some s := by
        intro v
        cases hpv : pos₁ v with
        | none => exact False.elim (hne₁ ⟨v, hpv⟩)
        | some s => exact ⟨s, rfl⟩
      have hFull₂ : ∀ w, ∃ s, pos₂ w = some s := by
        intro w
        cases hpw : pos₂ w with
        | none => exact False.elim (hne₁ ⟨(e.symm ⟨w, hpw⟩).1, (e.symm ⟨w, hpw⟩).2⟩)
        | some s => exact ⟨s, rfl⟩
      have hR₂ := (canForce_done_iff hFull₂).mp h2
      refine CanForce.done hFull₁ ⟨totalScore G₂ (completeVal pos₂), hR₂, ?_⟩
      refine hScore (completeVal pos₁) (completeVal pos₂) ?_ ?_ ?_
      · intro v s hvs; exact completeVal_some pos₁ hvs
      · intro w s hws; exact completeVal_some pos₂ hws
      · intro ⟨v, hv⟩; obtain ⟨s, hs⟩ := hFull₁ v; simp [hs] at hv

/-- Score-shifted completion bijection transfer for `CanForce`: if a bijection between unassigned
vertices preserves final scores up to additive shift `+ c`, any forced predicate `R` on `G₂`
transfers to `fun z ↦ ∃ z', R z' ∧ z = z' + c` on `G₁`. -/
theorem CanForce.of_completionShift {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {pos₁ : V₁ → Option Sign}
    {G₂ : SimpleGraph V₂} {pos₂ : V₂ → Option Sign}
    (c : ℤ) (R : ℤ → Prop) (p turn : SignPlayer)
    (e : {v : V₁ // pos₁ v = none} ≃ {w : V₂ // pos₂ w = none})
    (hScore : ∀ (val₁ : V₁ → Sign) (val₂ : V₂ → Sign),
      (∀ v s, pos₁ v = some s → val₁ v = s) →
      (∀ w s, pos₂ w = some s → val₂ w = s) →
      (∀ u : {v : V₁ // pos₁ v = none}, val₁ u.1 = val₂ (e u).1) →
      totalScore G₁ val₁ = totalScore G₂ val₂ + c)
    (h2 : CanForce G₂ R p turn pos₂) :
    CanForce G₁ (fun z ↦ ∃ z', R z' ∧ z = z' + c) p turn pos₁ :=
  canForce_of_completionShift_aux (unassignedFinset pos₁).card c R p turn pos₁ pos₂ rfl e hScore h2

/-- Convenient variant of `CanForce.of_completionShift` with explicit target predicate `R₁`. -/
theorem CanForce.of_completionShift' {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {pos₁ : V₁ → Option Sign}
    {G₂ : SimpleGraph V₂} {pos₂ : V₂ → Option Sign}
    (c : ℤ) {R₁ R₂ : ℤ → Prop} (hShift : ∀ z', R₂ z' → R₁ (z' + c)) (p turn : SignPlayer)
    (e : {v : V₁ // pos₁ v = none} ≃ {w : V₂ // pos₂ w = none})
    (hScore : ∀ (val₁ : V₁ → Sign) (val₂ : V₂ → Sign),
      (∀ v s, pos₁ v = some s → val₁ v = s) →
      (∀ w s, pos₂ w = some s → val₂ w = s) →
      (∀ u : {v : V₁ // pos₁ v = none}, val₁ u.1 = val₂ (e u).1) →
      totalScore G₁ val₁ = totalScore G₂ val₂ + c)
    (h2 : CanForce G₂ R₂ p turn pos₂) : CanForce G₁ R₁ p turn pos₁ :=
  (CanForce.of_completionShift c R₂ p turn e hScore h2).mono
    fun _ ⟨z', hz', hEq⟩ ↦ hEq ▸ hShift z' hz'

/-- Any bijection between unassigned vertices preserving completed scores identically (`c = 0`)
establishes `SGEquivalent`. -/
theorem sgEquivalent_of_completionEquiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {pos₁ : V₁ → Option Sign}
    {G₂ : SimpleGraph V₂} {pos₂ : V₂ → Option Sign}
    (e : {v : V₁ // pos₁ v = none} ≃ {w : V₂ // pos₂ w = none})
    (hScore : ∀ (val₁ : V₁ → Sign) (val₂ : V₂ → Sign),
      (∀ v s, pos₁ v = some s → val₁ v = s) →
      (∀ w s, pos₂ w = some s → val₂ w = s) →
      (∀ u : {v : V₁ // pos₁ v = none}, val₁ u.1 = val₂ (e u).1) →
      totalScore G₁ val₁ = totalScore G₂ val₂) :
    SGEquivalent G₁ pos₁ G₂ pos₂ := by
  intro turn R
  constructor
  · intro h1
    refine CanForce.of_completionShift' 0 (fun z' hz' ↦ by simpa using hz') .P turn e.symm ?_ h1
    intro val₂ val₁ h2 h1ext hAgree
    have hAgree' : ∀ u : {v : V₁ // pos₁ v = none}, val₁ u.1 = val₂ (e u).1 := fun u ↦
      ((hAgree (e u)).trans (congrArg (fun x : {v : V₁ // pos₁ v = none} ↦ val₁ x.1)
        (e.symm_apply_apply u))).symm
    simpa using (hScore val₁ val₂ h1ext h2 hAgree').symm
  · intro h2
    refine CanForce.of_completionShift' 0 (fun z' hz' ↦ by simpa using hz') .P turn e ?_ h2
    intro val₁ val₂ h1ext h2ext hAgree
    simpa using hScore val₁ val₂ h1ext h2ext hAgree

end SGEquivalence

/-! ### 3. Graph Isomorphism, Global Flip, Involution, Twist, and Disjoint-Union Combinators -/

section Combinators

theorem CanForce.of_graphIso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    {R : ℤ → Prop} {p turn : SignPlayer} :
    CanForce G₂ R p turn (emptyPos V₂) → CanForce G₁ R p turn (emptyPos V₁) := by
  intro h2
  let eqv : {v : V₁ // emptyPos V₁ v = none} ≃ {w : V₂ // emptyPos V₂ w = none} :=
    { toFun := fun ⟨v, _⟩ ↦ ⟨e v, emptyPos_apply (e v)⟩
      invFun := fun ⟨w, _⟩ ↦ ⟨e.symm w, emptyPos_apply (e.symm w)⟩
      left_inv := fun ⟨v, _⟩ ↦ by simp
      right_inv := fun ⟨w, _⟩ ↦ by simp }
  refine CanForce.of_completionShift' 0 (fun z' hz' ↦ by simpa using hz') p turn eqv ?_ h2
  intro val₁ val₂ _ _ hAgree
  rw [totalScore_iso e val₂, add_zero]
  exact totalScore_congr G₁ fun v ↦ hAgree ⟨v, emptyPos_apply v⟩

theorem playerPWins_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (fp : SignPlayer)
    (h : PlayerPWins G₂ fp) : PlayerPWins G₁ fp := by
  rw [playerPWins_def] at h ⊢; exact CanForce.of_graphIso e h

theorem playerNWins_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (fp : SignPlayer)
    (h : PlayerNWins G₂ fp) : PlayerNWins G₁ fp := by
  rw [playerNWins_def] at h ⊢; exact CanForce.of_graphIso e h

theorem isDraw_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (fp : SignPlayer)
    (h : IsDraw G₂ fp) : IsDraw G₁ fp := by
  rw [isDraw_def] at h ⊢
  exact ⟨CanForce.of_graphIso e h.1, CanForce.of_graphIso e h.2⟩

theorem player1Wins_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (fp : SignPlayer)
    (h : Player1Wins G₂ fp) : Player1Wins G₁ fp := by
  cases fp with
  | P => simp only [player1Wins_P] at h ⊢; exact playerPWins_of_iso e .P h
  | N => simp only [player1Wins_N] at h ⊢; exact playerNWins_of_iso e .N h

theorem player2Wins_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (fp : SignPlayer)
    (h : Player2Wins G₂ fp) : Player2Wins G₁ fp := by
  cases fp with
  | P => simp only [player2Wins_P] at h ⊢; exact playerNWins_of_iso e .P h
  | N => simp only [player2Wins_N] at h ⊢; exact playerPWins_of_iso e .N h

private lemma canForce_globalFlip_aux {V : Type*} [Fintype V] {G : SimpleGraph V} :
    ∀ n : ℕ, ∀ (R : ℤ → Prop) (p turn : SignPlayer) (pos : V → Option Sign),
      (unassignedFinset pos).card = n →
      CanForce G R p turn pos →
      CanForce G R p turn (fun v ↦ (pos v).map Sign.flip) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R p turn pos hn h
    have hMapUpdate : ∀ (q : V → Option Sign) (v : V) (s : Sign),
        (fun w ↦ (updatePos q v s w).map Sign.flip) =
          updatePos (fun w ↦ (q w).map Sign.flip) v s.flip := by
      intro q v s; ext w
      by_cases hw : w = v
      · subst hw; simp
      · simp [updatePos_of_ne _ hw]
    cases h with
    | done hFull hR =>
      have hFull' : ∀ v, ∃ s, (pos v).map Sign.flip = some s := fun v ↦
        let ⟨s, hs⟩ := hFull v; ⟨s.flip, by simp [hs]⟩
      refine CanForce.done hFull' ?_
      have hVal : completeVal (fun v ↦ (pos v).map Sign.flip) =
          fun v ↦ (completeVal pos v).flip := by
        ext v; obtain ⟨s, hs⟩ := hFull v; simp [hs]
      rw [hVal, totalScore_flip]
      exact hR
    | myTurn v hv s hNext =>
      have hlt : (unassignedFinset (updatePos pos v s)).card < n := by
        have := card_unassignedFinset_updatePos hv s; omega
      have ih' := ih _ hlt R p p.other (updatePos pos v s) rfl hNext
      rw [hMapUpdate] at ih'
      exact CanForce.myTurn v (by simp [hv]) s.flip ih'
    | oppTurn hne hNext =>
      obtain ⟨v₀, hv₀⟩ := hne
      refine CanForce.oppTurn ⟨v₀, by simp [hv₀]⟩ fun v hv' s' ↦ ?_
      have hv : pos v = none := by cases hpv : pos v <;> simp [hpv] at hv'; rfl
      have hlt : (unassignedFinset (updatePos pos v s'.flip)).card < n := by
        have := card_unassignedFinset_updatePos hv s'.flip; omega
      have ih' := ih _ hlt R p p (updatePos pos v s'.flip) rfl (hNext v hv s'.flip)
      rw [hMapUpdate, Sign.flip_flip] at ih'
      exact ih'

/-- **Global sign-flip duality**: flipping all already-placed signs preserves `CanForce`. -/
theorem CanForce.of_globalFlip {V : Type*} [Fintype V] {G : SimpleGraph V}
    {R : ℤ → Prop} {p turn : SignPlayer} {pos : V → Option Sign}
    (h : CanForce G R p turn pos) :
    CanForce G R p turn (fun v ↦ (pos v).map Sign.flip) :=
  canForce_globalFlip_aux (unassignedFinset pos).card R p turn pos rfl h

/-- Flipping a single-vertex opening move from `.pos` to `.neg` preserves `CanForce`. -/
theorem CanForce.of_globalFlip_single {V : Type*} [Fintype V] {G : SimpleGraph V}
    {R : ℤ → Prop} {p turn : SignPlayer} {v : V}
    (h : CanForce G R p turn (updatePos (emptyPos V) v .pos)) :
    CanForce G R p turn (updatePos (emptyPos V) v .neg) := by
  have hEq : (fun w ↦ (updatePos (emptyPos V) v .pos w).map Sign.flip) =
      updatePos (emptyPos V) v .neg := by
    ext w
    by_cases hw : w = v
    · subst hw; simp
    · simp [updatePos_of_ne _ hw]
  simpa [hEq] using CanForce.of_globalFlip h

private lemma canForce_of_involution_aux {V : Type*} [Fintype V]
    {G : SimpleGraph V} {R : ℤ → Prop} {p : SignPlayer}
    (τ : V → V) (ρ : V → Sign → Sign)
    (hττ : ∀ v, τ (τ v) = v) (hρρ : ∀ v s, ρ (τ v) (ρ v s) = s) :
    ∀ n : ℕ, ∀ pos : V → Option Sign, (unassignedFinset pos).card = n →
      (∀ v, pos v = none → pos (τ v) = none ∧ τ v ≠ v) →
      (∀ val : V → Sign, (∀ v s, pos v = some s → val v = s) →
        (∀ v, pos v = none → val (τ v) = ρ v (val v)) → R (totalScore G val)) →
      CanForce G R p p.other pos := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro pos hn hInv hWin
    by_cases hne : ∃ v, pos v = none
    · refine CanForce.oppTurn hne fun v hv s ↦ ?_
      have ⟨hτv, hne_v⟩ := hInv v hv
      have hτv' : updatePos pos v s (τ v) = none := by
        rw [updatePos_of_ne pos hne_v]; exact hτv
      refine CanForce.myTurn (τ v) hτv' (ρ v s) ?_
      let pos' := updatePos (updatePos pos v s) (τ v) (ρ v s)
      have hc1 := card_unassignedFinset_updatePos hv s
      have hc2 := card_unassignedFinset_updatePos hτv' (ρ v s)
      have hlt : (unassignedFinset pos').card < n := by
        change (unassignedFinset (updatePos (updatePos pos v s) (τ v) (ρ v s))).card < n
        omega
      refine ih (unassignedFinset pos').card hlt pos' rfl ?_ ?_
      · intro u hu
        have hu1 : u ≠ τ v := fun h ↦ by subst h; simp [pos'] at hu
        have hu2 : u ≠ v := fun h ↦ by subst h; simp [pos', hne_v.symm] at hu
        have hup : pos u = none := by
          simpa [pos', updatePos_of_ne _ hu1, updatePos_of_ne _ hu2] using hu
        have ⟨hτu, hne_u⟩ := hInv u hup
        have hτu1 : τ u ≠ τ v := fun h ↦ hu2 (by simpa [hττ] using congrArg τ h)
        have hτu2 : τ u ≠ v := fun h ↦ hu1 (by simpa [hττ] using congrArg τ h)
        exact ⟨by simp [pos', updatePos_of_ne _ hτu1, updatePos_of_ne _ hτu2, hτu], hne_u⟩
      · intro val hExt' hPair'
        refine hWin val ?_ ?_
        · intro x tx hx
          have hxv : x ≠ v := fun h ↦ by subst h; simp [hv] at hx
          have hxτ : x ≠ τ v := fun h ↦ by subst h; simp [hτv] at hx
          exact hExt' x tx (by simp [pos', updatePos_of_ne _ hxτ, updatePos_of_ne _ hxv, hx])
        · intro x hx
          by_cases hxv : x = v
          · subst hxv
            have h1 : val x = s := hExt' x s (by simp [pos', updatePos_of_ne _ hne_v.symm])
            have h2 : val (τ x) = ρ x s := hExt' (τ x) (ρ x s) (by simp [pos'])
            rw [h1, h2]
          · by_cases hxτ : x = τ v
            · subst hxτ
              have h1 : val (τ v) = ρ v s := hExt' (τ v) (ρ v s) (by simp [pos'])
              have h2 : val v = s := hExt' v s (by simp [pos', updatePos_of_ne _ hne_v.symm])
              rw [hττ, h2, h1, hρρ]
            · have hx' : pos' x = none := by
                simp [pos', updatePos_of_ne _ hxτ, updatePos_of_ne _ hxv, hx]
              exact hPair' x hx'
    · have hFull : ∀ v, ∃ s, pos v = some s := by
        intro v
        cases hpv : pos v with
        | none => exact False.elim (hne ⟨v, hpv⟩)
        | some s => exact ⟨s, rfl⟩
      refine CanForce.done hFull (hWin (completeVal pos) (fun v s hvs ↦ completeVal_some pos hvs)
        fun v hv ↦ ?_)
      obtain ⟨s, hs⟩ := hFull v
      simp [hs] at hv

/-- **Involution pairing criterion**: if `(τ, ρ)` is a fixed-point-free involution on the
unassigned vertices of `pos` (with `ρ (τ v) (ρ v s) = s`) such that every compatible completion
satisfies `R (totalScore G val)`, then player `p` forces `R` when the opponent moves next. -/
theorem CanForce.of_involution {V : Type*} [Fintype V]
    {G : SimpleGraph V} {R : ℤ → Prop} {p : SignPlayer}
    {pos : V → Option Sign} (τ : V → V) (ρ : V → Sign → Sign)
    (hττ : ∀ v, τ (τ v) = v) (hρρ : ∀ v s, ρ (τ v) (ρ v s) = s)
    (hInv : ∀ v, pos v = none → pos (τ v) = none ∧ τ v ≠ v)
    (hWin : ∀ val : V → Sign, (∀ v s, pos v = some s → val v = s) →
      (∀ v, pos v = none → val (τ v) = ρ v (val v)) → R (totalScore G val)) :
    CanForce G R p p.other pos :=
  canForce_of_involution_aux τ ρ hττ hρρ (unassignedFinset pos).card pos rfl hInv hWin

private def twistSign {V : Type*} (ε : V → Sign) (v : V) (s : Sign) : Sign :=
  if ε v = .pos then s else s.flip

private def twistPos {V : Type*} (ε : V → Sign) (pos : V → Option Sign) (v : V) : Option Sign :=
  (pos v).map (twistSign ε v)

private lemma twistSign_idem {V : Type*} (ε : V → Sign) (v : V) (s : Sign) :
    twistSign ε v (twistSign ε v s) = s := by
  by_cases hv : ε v = .pos <;> simp [twistSign, hv]

private lemma twistPos_update {V : Type*} (ε : V → Sign) (q : V → Option Sign) (v : V) (s : Sign) :
    twistPos ε (updatePos q v s) = updatePos (twistPos ε q) v (twistSign ε v s) := by
  ext w
  by_cases hw : w = v
  · subst hw; simp [twistPos]
  · simp [twistPos, updatePos_of_ne _ hw]

private lemma canForce_twist_aux {V : Type*} [Fintype V]
    {G : SimpleGraph V} (ε : V → Sign) (hε : ∀ u v, G.Adj u v → ε u ≠ ε v) :
    ∀ n : ℕ, ∀ (R : ℤ → Prop) (p turn : SignPlayer) (pos : V → Option Sign),
      (unassignedFinset pos).card = n →
      CanForce G R p turn pos →
      CanForce G (fun z ↦ R (-z)) p.other turn.other (twistPos ε pos) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R p turn pos hn h
    cases h with
    | done hFull hR =>
      have hFull' : ∀ v, ∃ s, twistPos ε pos v = some s := fun v ↦
        let ⟨s, hs⟩ := hFull v; ⟨twistSign ε v s, by simp [twistPos, hs]⟩
      refine CanForce.done hFull' ?_
      have hVal : completeVal (twistPos ε pos) =
          fun v ↦ if ε v = .pos then completeVal pos v else (completeVal pos v).flip := by
        ext v; obtain ⟨s, hs⟩ := hFull v; simp [twistPos, twistSign, hs]
      rw [hVal, totalScore_twist G ε hε (completeVal pos)]
      simpa using hR
    | myTurn v hv s hNext =>
      have hv' : twistPos ε pos v = none := by simp [twistPos, hv]
      have hlt : (unassignedFinset (updatePos pos v s)).card < n := by
        have := card_unassignedFinset_updatePos hv s; omega
      have ih' := ih _ hlt R p p.other (updatePos pos v s) rfl hNext
      rw [twistPos_update] at ih'
      simpa [SignPlayer.other_other] using
        CanForce.myTurn (p := p.other) v hv' (twistSign ε v s) ih'
    | oppTurn hne hNext =>
      obtain ⟨v₀, hv₀⟩ := hne
      have hne' : ∃ v, twistPos ε pos v = none := ⟨v₀, by simp [twistPos, hv₀]⟩
      refine CanForce.oppTurn (p := p.other) hne' fun v hv' s' ↦ ?_
      have hv : pos v = none := by cases hpv : pos v <;> simp [twistPos, hpv] at hv'; rfl
      have hlt : (unassignedFinset (updatePos pos v (twistSign ε v s'))).card < n := by
        have := card_unassignedFinset_updatePos hv (twistSign ε v s'); omega
      have ih' := ih _ hlt R p p (updatePos pos v (twistSign ε v s')) rfl
        (hNext v hv (twistSign ε v s'))
      rw [twistPos_update, twistSign_idem] at ih'
      exact ih'

/-- **Bipartite sign-twist duality**: on any graph admitting a proper 2-coloring `ε : V → Sign`,
forcing `R z` as player `p` is equivalent to forcing `R (-z)` as `p.other` on the twisted
board. -/
theorem CanForce.of_twist {V : Type*} [Fintype V]
    {G : SimpleGraph V} (ε : V → Sign) (hε : ∀ u v, G.Adj u v → ε u ≠ ε v)
    {R : ℤ → Prop} {p turn : SignPlayer} {pos : V → Option Sign}
    (h : CanForce G R p turn pos) :
    CanForce G (fun z ↦ R (-z)) p.other turn.other
      (fun v ↦ (pos v).map fun s ↦ if ε v = .pos then s else s.flip) := by
  exact canForce_twist_aux ε hε (unassignedFinset pos).card R p turn pos rfl h

/-- Bipartite sign-twist duality from empty board (`emptyPos V`). -/
theorem CanForce.of_twist_empty {V : Type*} [Fintype V]
    {G : SimpleGraph V} (ε : V → Sign) (hε : ∀ u v, G.Adj u v → ε u ≠ ε v)
    {R : ℤ → Prop} {p turn : SignPlayer}
    (h : CanForce G R p turn (emptyPos V)) :
    CanForce G (fun z ↦ R (-z)) p.other turn.other (emptyPos V) := by
  have hMap : (fun v ↦ (emptyPos V v).map fun s ↦ if ε v = .pos then s else s.flip) =
      emptyPos V := by ext v; simp [emptyPos_apply]
  exact hMap ▸ CanForce.of_twist ε hε h

private lemma canForce_disjointUnion_even_aux {ι : Type*} [Fintype ι]
    {W : ι → Type*} [∀ i, Fintype (W i)]
    (G : ∀ i, SimpleGraph (W i))
    (R : ι → ℤ → Prop) (Rtot : ℤ → Prop) (p : SignPlayer)
    (hSum : ∀ f : ι → ℤ, (∀ i, R i (f i)) → Rtot (∑ i : ι, f i)) :
    ∀ n : ℕ, ∀ pos : ∀ i, W i → Option Sign,
      (∑ i : ι, (unassignedFinset (pos i)).card) = n →
      (∀ i, Even (unassignedFinset (pos i)).card) →
      (∀ i, CanForce (G i) (R i) p p.other (pos i)) →
      CanForce (SimpleGraph.disjointUnion G) Rtot p p.other (fun x ↦ pos x.1 x.2) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro pos hn hEven hCF
    by_cases hne : ∃ x : Σ i, W i, pos x.1 x.2 = none
    · refine CanForce.oppTurn hne fun x hu s ↦ ?_
      rcases x with ⟨i, u⟩
      have hu' : pos i u = none := hu
      have hne_i : ∃ v, pos i v = none := ⟨u, hu'⟩
      have hNext_i := (canForce_oppTurn_iff hne_i).mp (hCF i) u hu' s
      have hc1 := card_unassignedFinset_updatePos hu' s
      have hne_i' : ∃ v, updatePos (pos i) u s v = none := by
        obtain ⟨k, hk⟩ := hEven i
        have hpos : 0 < (unassignedFinset (updatePos (pos i) u s)).card := by omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        exact ⟨v, (mem_unassignedFinset _ _).mp hv⟩
      obtain ⟨v, hv, sv, hCF_i'⟩ := (canForce_myTurn_iff hne_i').mp hNext_i
      have hne_pair : u ≠ v := fun h ↦ by subst h; simp at hv
      let pos_i' := updatePos (updatePos (pos i) u s) v sv
      have hc2 := card_unassignedFinset_updatePos hv sv
      have hc_i' : (unassignedFinset pos_i').card + 2 = (unassignedFinset (pos i)).card := by
        change (unassignedFinset (updatePos (updatePos (pos i) u s) v sv)).card + 2 = _
        omega
      let pos' : ∀ j, W j → Option Sign := Function.update pos i pos_i'
      have hpos' : (fun x : Σ j, W j ↦ pos' x.1 x.2) =
          updatePos (updatePos (fun x ↦ pos x.1 x.2) ⟨i, u⟩ s) ⟨i, v⟩ sv := by
        ext ⟨j, w⟩
        by_cases hj : j = i
        · subst hj
          by_cases hwv : w = v
          · subst hwv; simp [pos', pos_i']
          · by_cases hwu : w = u
            · subst hwu
              have hne_sig : (⟨j, w⟩ : Σ k, W k) ≠ ⟨j, v⟩ := fun h ↦ hne_pair (by cases h; rfl)
              simp [pos', pos_i', updatePos_of_ne _ hne_pair, updatePos_of_ne _ hne_sig]
            · have h1 : (⟨j, w⟩ : Σ k, W k) ≠ ⟨j, v⟩ := fun h ↦ hwv (by cases h; rfl)
              have h2 : (⟨j, w⟩ : Σ k, W k) ≠ ⟨j, u⟩ := fun h ↦ hwu (by cases h; rfl)
              simp [pos', pos_i', updatePos_of_ne _ h1, updatePos_of_ne _ h2,
                updatePos_of_ne _ hwv, updatePos_of_ne _ hwu]
        · have h1 : (⟨j, w⟩ : Σ k, W k) ≠ ⟨i, v⟩ := fun h ↦ hj (congrArg Sigma.fst h)
          have h2 : (⟨j, w⟩ : Σ k, W k) ≠ ⟨i, u⟩ := fun h ↦ hj (congrArg Sigma.fst h)
          simp [pos', h1, h2, Function.update_of_ne hj]
      have hv_total : updatePos (fun x : Σ j, W j ↦ pos x.1 x.2) ⟨i, u⟩ s ⟨i, v⟩ = none := by
        have hne_sig : (⟨i, v⟩ : Σ k, W k) ≠ ⟨i, u⟩ := fun h ↦ hne_pair (by cases h; rfl)
        rw [updatePos_of_ne _ hne_sig]
        simpa [updatePos_of_ne _ hne_pair.symm] using hv
      refine CanForce.myTurn ⟨i, v⟩ hv_total sv ?_
      rw [← hpos']
      have hlt : (∑ j : ι, (unassignedFinset (pos' j)).card) < n := by
        rw [← hn]
        refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
        · by_cases hj : j = i
          · subst hj; simp only [pos', Function.update_self]; omega
          · simp [pos', Function.update_of_ne hj]
        · simp only [pos', Function.update_self]; omega
      refine ih _ hlt pos' rfl ?_ ?_
      · intro j
        by_cases hj : j = i
        · subst hj
          simp only [pos', Function.update_self]
          obtain ⟨k, hk⟩ := hEven j
          exact ⟨k - 1, by omega⟩
        · simpa [pos', Function.update_of_ne hj] using hEven j
      · intro j
        by_cases hj : j = i
        · subst hj; simpa [pos'] using hCF_i'
        · simpa [pos', Function.update_of_ne hj] using hCF j
    · have hFull : ∀ x : Σ i, W i, ∃ s, pos x.1 x.2 = some s := by
        intro x
        cases hx : pos x.1 x.2 with
        | none => exact False.elim (hne ⟨x, hx⟩)
        | some s => exact ⟨s, rfl⟩
      refine CanForce.done hFull ?_
      have hFull_i : ∀ i, ∀ w, ∃ s, pos i w = some s := fun i w ↦ hFull ⟨i, w⟩
      have hRi : ∀ i, R i (totalScore (G i) (completeVal (pos i))) := fun i ↦
        (canForce_done_iff (hFull_i i)).mp (hCF i)
      have hEq : totalScore (SimpleGraph.disjointUnion G) (completeVal fun x ↦ pos x.1 x.2) =
          ∑ i : ι, totalScore (G i) (completeVal (pos i)) := by
        rw [totalScore_disjointUnion]
        refine Finset.sum_congr rfl fun i _ ↦ totalScore_congr (G i) fun w ↦ ?_
        obtain ⟨s, hs⟩ := hFull_i i w
        rw [completeVal_some _ hs]
        exact completeVal_some (fun x : Σ j, W j ↦ pos x.1 x.2) (v := ⟨i, w⟩) hs
      rw [hEq]
      exact hSum (fun i ↦ totalScore (G i) (completeVal (pos i))) hRi

/-- **Even-component disjoint-union lifting**: if every component `(G i, pos i)` has an even
number of unassigned vertices and player `p` forces `R i` on each component when moving second,
then `p` forces `Rtot` on `SimpleGraph.disjointUnion G` when moving second. -/
theorem CanForce.disjointUnion_even {ι : Type*} [Fintype ι]
    {W : ι → Type*} [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i))
    (R : ι → ℤ → Prop) (Rtot : ℤ → Prop) (p : SignPlayer)
    (hSum : ∀ f : ι → ℤ, (∀ i, R i (f i)) → Rtot (∑ i : ι, f i))
    (pos : ∀ i, W i → Option Sign)
    (hEven : ∀ i, Even (unassignedFinset (pos i)).card)
    (hCF : ∀ i, CanForce (G i) (R i) p p.other (pos i)) :
    CanForce (SimpleGraph.disjointUnion G) Rtot p p.other (fun x ↦ pos x.1 x.2) := by
  exact canForce_disjointUnion_even_aux G R Rtot p hSum _ pos rfl hEven hCF

private lemma canForce_disjointSum_even_aux {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (R₁ R₂ Rtot : ℤ → Prop) (p : SignPlayer)
    (hSum : ∀ z₁ z₂, R₁ z₁ → R₂ z₂ → Rtot (z₁ + z₂)) :
    ∀ n : ℕ, ∀ (pos₁ : V₁ → Option Sign) (pos₂ : V₂ → Option Sign),
      (unassignedFinset pos₁).card + (unassignedFinset pos₂).card = n →
      Even (unassignedFinset pos₁).card → Even (unassignedFinset pos₂).card →
      CanForce G₁ R₁ p p.other pos₁ → CanForce G₂ R₂ p p.other pos₂ →
      CanForce (G₁ ⊕g G₂) Rtot p p.other (Sum.elim pos₁ pos₂) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro pos₁ pos₂ hn hE₁ hE₂ h₁ h₂
    by_cases hne : ∃ x : V₁ ⊕ V₂, Sum.elim pos₁ pos₂ x = none
    · refine CanForce.oppTurn hne fun x hx s ↦ ?_
      cases x with
      | inl u =>
        have hu : pos₁ u = none := hx
        have hNext := (canForce_oppTurn_iff ⟨u, hu⟩).mp h₁ u hu s
        have hc1 := card_unassignedFinset_updatePos hu s
        have hne' : ∃ v, updatePos pos₁ u s v = none := by
          obtain ⟨k, hk⟩ := hE₁
          have hpos : 0 < (unassignedFinset (updatePos pos₁ u s)).card := by omega
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
          exact ⟨v, (mem_unassignedFinset _ _).mp hv⟩
        obtain ⟨v, hv, sv, h₁'⟩ := (canForce_myTurn_iff hne').mp hNext
        have huv : u ≠ v := fun h ↦ by subst h; simp at hv
        let pos₁' := updatePos (updatePos pos₁ u s) v sv
        have hc2 := card_unassignedFinset_updatePos hv sv
        have hc₁' : (unassignedFinset pos₁').card + 2 = (unassignedFinset pos₁).card := by
          change (unassignedFinset (updatePos (updatePos pos₁ u s) v sv)).card + 2 = _
          omega
        have hEq : Sum.elim pos₁' pos₂ =
            updatePos (updatePos (Sum.elim pos₁ pos₂) (.inl u) s) (.inl v) sv := by
          ext (w | w)
          · by_cases hwv : w = v
            · subst hwv; simp [pos₁']
            · by_cases hwu : w = u
              · subst hwu
                dsimp [pos₁']
                rw [updatePos_of_ne _ huv, updatePos_self,
                  updatePos_of_ne _ (by simp [huv]), updatePos_self]
              · simp [pos₁', hwv, hwu]
          · simp
        have hvTot : updatePos (Sum.elim pos₁ pos₂) (.inl u) s (.inl v) = none := by
          rw [updatePos_of_ne _ (by simp [huv.symm])]
          simpa [updatePos_of_ne _ huv.symm] using hv
        refine CanForce.myTurn (.inl v) hvTot sv ?_
        rw [← hEq]
        refine ih _ (by omega) pos₁' pos₂ rfl ?_ hE₂ h₁' h₂
        obtain ⟨k, hk⟩ := hE₁
        exact ⟨k - 1, by omega⟩
      | inr u =>
        have hu : pos₂ u = none := hx
        have hNext := (canForce_oppTurn_iff ⟨u, hu⟩).mp h₂ u hu s
        have hc1 := card_unassignedFinset_updatePos hu s
        have hne' : ∃ v, updatePos pos₂ u s v = none := by
          obtain ⟨k, hk⟩ := hE₂
          have hpos : 0 < (unassignedFinset (updatePos pos₂ u s)).card := by omega
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
          exact ⟨v, (mem_unassignedFinset _ _).mp hv⟩
        obtain ⟨v, hv, sv, h₂'⟩ := (canForce_myTurn_iff hne').mp hNext
        have huv : u ≠ v := fun h ↦ by subst h; simp at hv
        let pos₂' := updatePos (updatePos pos₂ u s) v sv
        have hc2 := card_unassignedFinset_updatePos hv sv
        have hc₂' : (unassignedFinset pos₂').card + 2 = (unassignedFinset pos₂).card := by
          change (unassignedFinset (updatePos (updatePos pos₂ u s) v sv)).card + 2 = _
          omega
        have hEq : Sum.elim pos₁ pos₂' =
            updatePos (updatePos (Sum.elim pos₁ pos₂) (.inr u) s) (.inr v) sv := by
          ext (w | w)
          · simp
          · by_cases hwv : w = v
            · subst hwv; simp [pos₂']
            · by_cases hwu : w = u
              · subst hwu
                dsimp [pos₂']
                rw [updatePos_of_ne _ huv, updatePos_self,
                  updatePos_of_ne _ (by simp [huv]), updatePos_self]
              · simp [pos₂', hwv, hwu]
        have hvTot : updatePos (Sum.elim pos₁ pos₂) (.inr u) s (.inr v) = none := by
          rw [updatePos_of_ne _ (by simp [huv.symm])]
          simpa [updatePos_of_ne _ huv.symm] using hv
        refine CanForce.myTurn (.inr v) hvTot sv ?_
        rw [← hEq]
        refine ih _ (by omega) pos₁ pos₂' rfl hE₁ ?_ h₁ h₂'
        obtain ⟨k, hk⟩ := hE₂
        exact ⟨k - 1, by omega⟩
    · have hFull : ∀ x : V₁ ⊕ V₂, ∃ s, Sum.elim pos₁ pos₂ x = some s := fun x ↦ by
        cases hx : Sum.elim pos₁ pos₂ x with
        | none => exact False.elim (hne ⟨x, hx⟩)
        | some s => exact ⟨s, rfl⟩
      have hFull₁ : ∀ v, ∃ s, pos₁ v = some s := fun v ↦ hFull (.inl v)
      have hFull₂ : ∀ w, ∃ s, pos₂ w = some s := fun w ↦ hFull (.inr w)
      have hR₁ := (canForce_done_iff hFull₁).mp h₁
      have hR₂ := (canForce_done_iff hFull₂).mp h₂
      refine CanForce.done hFull ?_
      rw [totalScore_sum]
      have hEq1 : totalScore G₁ (completeVal (Sum.elim pos₁ pos₂) ∘ Sum.inl) =
          totalScore G₁ (completeVal pos₁) := totalScore_congr G₁ fun v ↦ by
        obtain ⟨s, hs⟩ := hFull₁ v
        rw [Function.comp_apply,
          completeVal_some _ (show Sum.elim pos₁ pos₂ (.inl v) = some s from hs),
          completeVal_some _ hs]
      have hEq2 : totalScore G₂ (completeVal (Sum.elim pos₁ pos₂) ∘ Sum.inr) =
          totalScore G₂ (completeVal pos₂) := totalScore_congr G₂ fun w ↦ by
        obtain ⟨s, hs⟩ := hFull₂ w
        rw [Function.comp_apply,
          completeVal_some _ (show Sum.elim pos₁ pos₂ (.inr w) = some s from hs),
          completeVal_some _ hs]
      rw [hEq1, hEq2]
      exact hSum _ _ hR₁ hR₂

/-- Binary disjoint-sum lifting when both components have evenly many unassigned vertices. -/
theorem CanForce.disjointSum_even {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (R₁ R₂ Rtot : ℤ → Prop) (p : SignPlayer)
    (hSum : ∀ z₁ z₂, R₁ z₁ → R₂ z₂ → Rtot (z₁ + z₂))
    {pos₁ : V₁ → Option Sign} {pos₂ : V₂ → Option Sign}
    (hE₁ : Even (unassignedFinset pos₁).card) (hE₂ : Even (unassignedFinset pos₂).card)
    (h₁ : CanForce G₁ R₁ p p.other pos₁) (h₂ : CanForce G₂ R₂ p p.other pos₂) :
    CanForce (G₁ ⊕g G₂) Rtot p p.other (Sum.elim pos₁ pos₂) :=
  canForce_disjointSum_even_aux R₁ R₂ Rtot p hSum _ pos₁ pos₂ rfl hE₁ hE₂ h₁ h₂

/-- Binary disjoint-sum lifting when component 1 is even (2nd-player win) and component 2 is
odd (1st-player win). -/
theorem CanForce.disjointSum_even_odd_first {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (R₁ R₂ Rtot : ℤ → Prop) (p : SignPlayer)
    (hSum : ∀ z₁ z₂, R₁ z₁ → R₂ z₂ → Rtot (z₁ + z₂))
    {pos₁ : V₁ → Option Sign} {pos₂ : V₂ → Option Sign}
    (hE₁ : Even (unassignedFinset pos₁).card) (hO₂ : Odd (unassignedFinset pos₂).card)
    (h₁ : CanForce G₁ R₁ p p.other pos₁) (h₂ : CanForce G₂ R₂ p p pos₂) :
    CanForce (G₁ ⊕g G₂) Rtot p p (Sum.elim pos₁ pos₂) := by
  have hne₂ : ∃ v, pos₂ v = none := by
    obtain ⟨k, hk⟩ := hO₂
    have hpos : 0 < (unassignedFinset pos₂).card := by omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, (mem_unassignedFinset _ _).mp hv⟩
  obtain ⟨v, hv, s, h₂'⟩ := (canForce_myTurn_iff hne₂).mp h₂
  have hE₂' : Even (unassignedFinset (updatePos pos₂ v s)).card := by
    have hc := card_unassignedFinset_updatePos hv s
    obtain ⟨k, hk⟩ := hO₂
    exact ⟨k, by omega⟩
  have hEq : Sum.elim pos₁ (updatePos pos₂ v s) = updatePos (Sum.elim pos₁ pos₂) (.inr v) s := by
    classical
    ext (w | w) <;> simp [updatePos_apply]
  refine CanForce.myTurn (.inr v) hv s ?_
  rw [← hEq]
  exact CanForce.disjointSum_even R₁ R₂ Rtot p hSum hE₁ hE₂' h₁ h₂'

end Combinators

/-! ### 4. Section 1 Examples (Figures 1 and 2) and Standing Non-Vacuity -/

section Examples

/-- The 5-vertex, 5-edge bowtie graph of Figure 1, with center vertex `2`
joining triangle `{0, 1, 2}` and leaves `{3, 4}` attached to `2`. -/
@[expose] def fig1Bowtie : SimpleGraph (Fin 5) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
    (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2)
  symm.symm := fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp
  loopless := ⟨fun i h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact absurd (h1.symm.trans h2) (by decide)⟩

instance : DecidableRel fig1Bowtie.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
    (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2)))

/-- The Figure 1 vertex signing `(+1, -1, +1, +1, -1)` yields total score `-1` (Player N wins). -/
theorem fig1_bowtie_score :
    totalScore fig1Bowtie ![.pos, .neg, .pos, .pos, .neg] = -1 := by
  have h : 2 * totalScore fig1Bowtie ![.pos, .neg, .pos, .pos, .neg] = -2 := by
    rw [two_mul_totalScore]
    decide
  linarith

/-- Non-vacuity witness: on `fig1Bowtie`, `totalScore` achieves a negative value (`-1`), while
on the empty graph `⊥` the game is a draw. -/
theorem fig1_and_empty_nonvacuous :
    totalScore fig1Bowtie ![.pos, .neg, .pos, .pos, .neg] < 0 ∧
      IsDraw (⊥ : SimpleGraph (Fin 2)) .P := by
  refine ⟨by rw [fig1_bowtie_score]; omega, ?_⟩
  have hDraw : ∀ (fp p : SignPlayer), CanForce (⊥ : SimpleGraph (Fin 2)) (· = 0) p fp
      (emptyPos (Fin 2)) := by
    intro fp p
    have hZ : ∀ val : Fin 2 → Sign, totalScore (⊥ : SimpleGraph (Fin 2)) val = 0 :=
      fun val ↦ totalScore_bot val
    by_cases hfp : p = fp
    · rcases hfp with rfl
      refine CanForce.myTurn 0 (emptyPos_apply 0) .pos ?_
      refine CanForce.oppTurn ⟨1, by simp [emptyPos_apply]⟩ fun v hv s ↦ ?_
      have hv1 : v = 1 := by fin_cases v <;> simp_all [emptyPos_apply]
      subst hv1
      refine CanForce.done (fun w ↦ by fin_cases w <;> simp) (by simp)
    · have hfp' : p.other = fp := by cases p <;> cases fp <;> simp_all
      rcases hfp' with rfl
      exact CanForce.of_involution (Equiv.swap (0 : Fin 2) 1) (fun _ s ↦ s)
        (fun v ↦ by simp) (fun _ _ ↦ rfl)
        (fun v _ ↦ ⟨emptyPos_apply _, by fin_cases v <;> decide⟩) (fun val _ _ ↦ hZ val)
  rw [isDraw_def]
  exact ⟨(hDraw .P .P).mono fun z hz ↦ by omega, (hDraw .P .N).mono fun z hz ↦ by omega⟩

/-- Figure 2: partially signed `S_4` (center `0` assigned `+1`, leaves `1, 2`
assigned `+1, -1`) is SG-equivalent to `S_2` (center `0` assigned `+1`). -/
theorem fig2_star4_sgEquiv :
    let pos₁ : Fin 5 → Option Sign := ![some .pos, some .pos, some .neg, none, none]
    let pos₂ : Fin 3 → Option Sign := ![some .pos, none, none]
    SGEquivalent (SimpleGraph.starGraph (0 : Fin 5)) pos₁
      (SimpleGraph.starGraph (0 : Fin 3)) pos₂ := by
  intro pos₁ pos₂
  let e : {v : Fin 5 // pos₁ v = none} ≃ {w : Fin 3 // pos₂ w = none} :=
    { toFun := fun ⟨v, hv⟩ ↦ match v with
        | ⟨3, _⟩ => ⟨1, rfl⟩
        | ⟨4, _⟩ => ⟨2, rfl⟩
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => False.elim (by simp [pos₁] at hv)
      invFun := fun ⟨w, hw⟩ ↦ match w with
        | ⟨1, _⟩ => ⟨3, rfl⟩
        | ⟨2, _⟩ => ⟨4, rfl⟩
        | ⟨0, _⟩ => False.elim (by simp [pos₂] at hw)
      left_inv := fun ⟨v, hv⟩ ↦ by fin_cases v <;> simp [pos₁] at hv ⊢
      right_inv := fun ⟨w, hw⟩ ↦ by fin_cases w <;> simp [pos₂] at hw ⊢ }
  refine sgEquivalent_of_completionEquiv e fun val₁ val₂ h1 h2 hAgree ↦ ?_
  have h10 : val₁ 0 = .pos := h1 0 .pos rfl
  have h11 : val₁ 1 = .pos := h1 1 .pos rfl
  have h12 : val₁ 2 = .neg := h1 2 .neg rfl
  have h20 : val₂ 0 = .pos := h2 0 .pos rfl
  have h31 : val₁ 3 = val₂ 1 := hAgree ⟨3, rfl⟩
  have h42 : val₁ 4 = val₂ 2 := hAgree ⟨4, rfl⟩
  have hs1 : 2 * totalScore (SimpleGraph.starGraph (0 : Fin 5)) val₁ =
      2 * ((val₂ 1).toInt + (val₂ 2).toInt) := by
    rw [two_mul_totalScore]
    simp only [Fin.sum_univ_five, Fin.isValue, SimpleGraph.starGraph_adj, ne_eq]
    simp [h10, h11, h12, h31, h42]
    ring
  have hs2 : 2 * totalScore (SimpleGraph.starGraph (0 : Fin 3)) val₂ =
      2 * ((val₂ 1).toInt + (val₂ 2).toInt) := by
    rw [two_mul_totalScore]
    simp only [Fin.sum_univ_three, Fin.isValue, SimpleGraph.starGraph_adj, ne_eq]
    simp [h20]
    ring
  linarith

end Examples

end Papers.arxiv_2511_05451
