module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byeonguk Kang, Hwi Kim, Hee-Kap Ahn,
   "Guarding Terrains with Guards on a Line", arXiv:2505.02373,
   https://arxiv.org/abs/2505.02373. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2505_02373.Visibility
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Shortest Path Tree Algorithms on $x$-Monotone Terrains

This module provides explicit, verified $O(n)$-time monotone-chain stack algorithms in
`Cslib.Algorithms.Lean.TimeM` computing the shortest path trees $\mathsf{S}_n = \mathsf{SPT}(v_n)$
and $\mathsf{S}_1 = \mathsf{SPT}(v_1)$ for an $x$-monotone terrain (`main.tex:478-487, 544-546,
704`).

## Main definitions

- `Papers.arxiv_2505_02373.Terrain.computeSptRightM`: $O(n)$-time stack algorithm computing
  $\pi_n(v_i)$ for all $i < n - 1$.
- `Papers.arxiv_2505_02373.Terrain.computeSptLeftM`: $O(n)$-time stack algorithm computing
  $\pi_1(v_i)$ for all $0 < i$.

## Main results

- `Papers.arxiv_2505_02373.Terrain.computeSptRightM_correct`, `computeSptRightM_time`:
  exact correctness and `≤ 3 * T.n` tick bound for $\mathsf{S}_n$.
- `Papers.arxiv_2505_02373.Terrain.computeSptLeftM_correct`, `computeSptLeftM_time`:
  exact correctness and `≤ 3 * T.n` tick bound for $\mathsf{S}_1$.
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

namespace Terrain

variable (T : Terrain)

/-! ### Right-to-left stack algorithm for $\mathsf{S}_n = \mathsf{SPT}(v_n)$ -/

/-- Pop step of the right-to-left upper-convex-hull stack for computing $\mathsf{S}_n$.
Pops `s₀` while `slope(v_i, s₀) < slope(s₀, s₁)`, charging 1 tick per pop. -/
noncomputable def sptRightPopM (i : Fin T.n) : List (Fin T.n) → TimeM ℕ (List (Fin T.n))
  | s₀ :: s₁ :: rest => do
    ✓
    if segSlope (T.verts i) (T.verts s₀) < segSlope (T.verts s₀) (T.verts s₁) then
      sptRightPopM i (s₁ :: rest)
    else
      pure (s₀ :: s₁ :: rest)
  | stk => pure stk

/-- Potential-function time bound for `sptRightPopM`: `time + output.length ≤ input.length + 1`. -/
theorem sptRightPopM_time_add_len (i : Fin T.n) (stk : List (Fin T.n)) :
    (T.sptRightPopM i stk).time + ⟪T.sptRightPopM i stk⟫.length ≤ stk.length + 1 := by
  induction stk with
  | nil => simp [sptRightPopM]
  | cons s₀ tail ih =>
    cases tail with
    | nil => simp [sptRightPopM]
    | cons s₁ rest =>
      simp only [sptRightPopM, time_bind, time_tick, ret_bind]
      split_ifs with h
      · have ih' := ih
        simp only [List.length_cons] at ih' ⊢
        omega
      · simp only [time_pure, ret_pure, List.length_cons]
        omega

private lemma slope_strict_dominance {p₀ p₁ p₂ : ℝ × ℝ} (hx01 : p₀.1 < p₁.1) (hx12 : p₁.1 < p₂.1)
    (hlt : segSlope p₀ p₁ < segSlope p₁ p₂) :
    segSlope p₀ p₁ < segSlope p₀ p₂ ∧
    ∀ u : ℝ × ℝ, u.1 < p₀.1 →
      segSlope u p₁ < segSlope u p₀ ∨ segSlope u p₁ < segSlope u p₂ := by
  rw [segSlope_eq, segSlope_eq] at hlt
  have d01 : 0 < p₁.1 - p₀.1 := sub_pos.mpr hx01
  have d12 : 0 < p₂.1 - p₁.1 := sub_pos.mpr hx12
  have d02 : 0 < p₂.1 - p₀.1 := sub_pos.mpr (hx01.trans hx12)
  rw [div_lt_div_iff₀ d01 d12] at hlt
  refine ⟨by rw [segSlope_eq, segSlope_eq, div_lt_div_iff₀ d01 d02]; nlinarith, fun u hu => ?_⟩
  have du0 : 0 < p₀.1 - u.1 := sub_pos.mpr hu
  have du1 : 0 < p₁.1 - u.1 := sub_pos.mpr (hu.trans hx01)
  have du2 : 0 < p₂.1 - u.1 := sub_pos.mpr (hu.trans (hx01.trans hx12))
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, h2⟩
  rw [segSlope_eq, segSlope_eq, div_le_div_iff₀ du0 du1] at h1
  rw [segSlope_eq, segSlope_eq, div_le_div_iff₀ du2 du1] at h2
  nlinarith

private lemma slope_concave_step {p₀ p₁ p₂ : ℝ × ℝ} (hx01 : p₀.1 < p₁.1) (hx12 : p₁.1 < p₂.1)
    (hle : segSlope p₁ p₂ ≤ segSlope p₀ p₁) :
    segSlope p₀ p₂ ≤ segSlope p₀ p₁ ∧ segSlope p₁ p₂ ≤ segSlope p₀ p₂ := by
  rw [segSlope_eq, segSlope_eq] at hle
  have d01 : 0 < p₁.1 - p₀.1 := sub_pos.mpr hx01
  have d12 : 0 < p₂.1 - p₁.1 := sub_pos.mpr hx12
  have d02 : 0 < p₂.1 - p₀.1 := sub_pos.mpr (hx01.trans hx12)
  rw [div_le_div_iff₀ d12 d01] at hle
  exact ⟨by rw [segSlope_eq, segSlope_eq, div_le_div_iff₀ d02 d01]; nlinarith,
    by rw [segSlope_eq, segSlope_eq, div_le_div_iff₀ d12 d02]; nlinarith⟩

private lemma head_maximizes_slope_concave (i : Fin T.n) :
    ∀ (stk : List (Fin T.n)),
      (∀ s ∈ stk, i < s) →
      stk.Pairwise (· < ·) →
      (∀ l₁ a b c l₂, stk = l₁ ++ a :: b :: c :: l₂ →
        segSlope (T.verts b) (T.verts c) ≤ segSlope (T.verts a) (T.verts b)) →
      (∀ s₀ s₁ rest, stk = s₀ :: s₁ :: rest →
        segSlope (T.verts s₀) (T.verts s₁) ≤ segSlope (T.verts i) (T.verts s₀)) →
      ∀ s₀ rest, stk = s₀ :: rest →
        ∀ s ∈ rest, segSlope (T.verts i) (T.verts s) ≤ segSlope (T.verts i) (T.verts s₀) := by
  intro stk
  induction stk with
  | nil => intro _ _ _ _ _ _ h; cases h
  | cons a tail ih =>
    intro hgt hpw hconc hfirst s₀ rest heq s hs
    cases heq
    cases tail with
    | nil => cases hs
    | cons b tail' =>
      have hab : a < b := (List.pairwise_cons.mp hpw).1 b (List.mem_cons_self ..)
      have hia : i < a := hgt a (List.mem_cons_self ..)
      have h1 : segSlope (T.verts a) (T.verts b) ≤ segSlope (T.verts i) (T.verts a) :=
        hfirst a b tail' rfl
      have ⟨hb_le_a, hab_le_ib⟩ := slope_concave_step (T.strictMono_x hia) (T.strictMono_x hab) h1
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact hb_le_a
      · have hpw' : (b :: tail').Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
        have hconc' : ∀ l₁ x y z l₂, b :: tail' = l₁ ++ x :: y :: z :: l₂ →
            segSlope (T.verts y) (T.verts z) ≤ segSlope (T.verts x) (T.verts y) :=
          fun l₁ x y z l₂ h => hconc (a :: l₁) x y z l₂ (by simpa using congrArg (a :: ·) h)
        have hfirst' : ∀ x y rest', b :: tail' = x :: y :: rest' →
            segSlope (T.verts x) (T.verts y) ≤ segSlope (T.verts i) (T.verts x) := by
          intro x y rest' hxy
          cases hxy
          exact (hconc [] a b y rest' (by simp)).trans hab_le_ib
        exact (ih (fun x hx => hgt x (List.mem_cons_of_mem _ hx)) hpw' hconc' hfirst'
          b tail' rfl s hs').trans hb_le_a

private lemma sptRightPopM_core (i : Fin T.n) :
    ∀ (stk : List (Fin T.n)),
      stk ≠ [] →
      (∀ s ∈ stk, i.val + 1 ≤ s.val) →
      stk.Pairwise (· < ·) →
      (∀ l₁ a b c l₂, stk = l₁ ++ a :: b :: c :: l₂ →
        segSlope (T.verts b) (T.verts c) ≤ segSlope (T.verts a) (T.verts b)) →
      let stk' := ⟪T.sptRightPopM i stk⟫
      stk' ≠ [] ∧
      (∀ s ∈ stk', i.val + 1 ≤ s.val) ∧
      stk'.Pairwise (· < ·) ∧
      (∀ l₁ a b c l₂, stk' = l₁ ++ a :: b :: c :: l₂ →
        segSlope (T.verts b) (T.verts c) ≤ segSlope (T.verts a) (T.verts b)) ∧
      (∀ s₀ s₁ rest, stk' = s₀ :: s₁ :: rest →
        segSlope (T.verts s₀) (T.verts s₁) ≤ segSlope (T.verts i) (T.verts s₀)) ∧
      (∀ s ∈ stk, ∃ t ∈ stk',
        segSlope (T.verts i) (T.verts s) ≤ segSlope (T.verts i) (T.verts t) ∧
        (segSlope (T.verts i) (T.verts s) = segSlope (T.verts i) (T.verts t) → t ≤ s)) ∧
      (∀ (u : Fin T.n), u < i → ∀ s ∈ stk, ∃ t ∈ i :: stk',
        segSlope (T.verts u) (T.verts s) ≤ segSlope (T.verts u) (T.verts t) ∧
        (segSlope (T.verts u) (T.verts s) = segSlope (T.verts u) (T.verts t) → t ≤ s)) := by
  intro stk
  induction stk with
  | nil => intro h; exact (h rfl).elim
  | cons s₀ tail ih =>
    intro _ hge hpw hconc
    cases tail with
    | nil =>
      simp only [sptRightPopM, ret_pure]
      refine ⟨List.cons_ne_nil _ _, hge, hpw, hconc, ?_,
        fun s hs => ⟨s, hs, le_rfl, fun _ => le_rfl⟩,
        fun _ _ s hs => ⟨s, List.mem_cons_of_mem _ hs, le_rfl, fun _ => le_rfl⟩⟩
      intro _ _ _ h
      cases h
    | cons s₁ rest =>
      simp only [sptRightPopM, ret_bind]
      have his₀ : i < s₀ := by
        have := hge s₀ (List.mem_cons_self ..)
        change i.val < s₀.val; omega
      have hs₀s₁ : s₀ < s₁ := (List.pairwise_cons.mp hpw).1 s₁ (List.mem_cons_self ..)
      split_ifs with hpop
      · obtain ⟨hne', hge', hpw', hconc', hfirst', hdom_i, hdom_u⟩ :=
          ih (List.cons_ne_nil _ _)
            (fun s hs => hge s (List.mem_cons_of_mem _ hs))
            (List.pairwise_cons.mp hpw).2
            (fun l₁ a b c l₂ h => hconc (s₀ :: l₁) a b c l₂ (by simpa using congrArg (s₀ :: ·) h))
        have ⟨hi_lt, hu_or⟩ := slope_strict_dominance
          (T.strictMono_x his₀) (T.strictMono_x hs₀s₁) hpop
        refine ⟨hne', hge', hpw', hconc', hfirst', ?_, ?_⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · obtain ⟨t, ht, hle, _⟩ := hdom_i s₁ (List.mem_cons_self ..)
            exact ⟨t, ht, (hi_lt.trans_le hle).le, fun heq => by linarith⟩
          · exact hdom_i s hs'
        · intro u hui s hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · rcases hu_or (T.verts u) (T.strictMono_x hui) with hlt_i | hlt_s1
            · exact ⟨i, List.mem_cons_self .., hlt_i.le, fun heq => by linarith⟩
            · obtain ⟨t, ht, hle, _⟩ := hdom_u u hui s₁ (List.mem_cons_self ..)
              exact ⟨t, ht, (hlt_s1.trans_le hle).le, fun heq => by linarith⟩
          · exact hdom_u u hui s hs'
      · simp only [ret_pure]
        refine ⟨List.cons_ne_nil _ _, hge, hpw, hconc, ?_,
          fun s hs => ⟨s, hs, le_rfl, fun _ => le_rfl⟩,
          fun _ _ s hs => ⟨s, List.mem_cons_of_mem _ hs, le_rfl, fun _ => le_rfl⟩⟩
        intro a b r hab
        cases hab
        exact not_lt.mp hpop

/-- Strong right upper-hull stack invariant at index `k`. -/
private def IsUpperHullFrom (k : ℕ) (stk : List (Fin T.n)) : Prop :=
  stk ≠ [] ∧
  (∀ s ∈ stk, k ≤ s.val) ∧
  stk.Pairwise (· < ·) ∧
  (∀ l₁ a b c l₂, stk = l₁ ++ a :: b :: c :: l₂ →
    segSlope (T.verts b) (T.verts c) ≤ segSlope (T.verts a) (T.verts b)) ∧
  (∀ (u : Fin T.n), u.val < k → ∀ (j : Fin T.n), k ≤ j.val →
    ∃ s ∈ stk,
      segSlope (T.verts u) (T.verts j) ≤ segSlope (T.verts u) (T.verts s) ∧
      (segSlope (T.verts u) (T.verts j) = segSlope (T.verts u) (T.verts s) → s ≤ j))

private lemma sptRightPopM_spec (i : Fin T.n) (hi : i.val + 1 < T.n) (stk : List (Fin T.n))
    (hinv : T.IsUpperHullFrom (i.val + 1) stk) :
    let stk' := ⟪T.sptRightPopM i stk⟫
    stk' ≠ [] ∧
    stk'.headD ⟨T.n - 1, by have := T.hn; omega⟩ = T.sptRightParent i hi ∧
    T.IsUpperHullFrom i.val (i :: stk') := by
  obtain ⟨hne', hge', hpw', hconc', hfirst', hdom_i, hdom_u⟩ :=
    T.sptRightPopM_core i stk hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2.1
  set stk' := ⟪T.sptRightPopM i stk⟫
  refine ⟨hne', ?_, ?_⟩
  · cases hstk : stk' with
    | nil => exact (hne' hstk).elim
    | cons s₀ rest =>
      simp only [List.headD_cons]
      rw [T.eq_sptRightParent_iff]
      have his₀ : i < s₀ := by
        have := hge' s₀ (hstk ▸ List.mem_cons_self ..)
        change i.val < s₀.val; omega
      have hhead_max : ∀ t ∈ stk', segSlope (T.verts i) (T.verts t) ≤
          segSlope (T.verts i) (T.verts s₀) := by
        intro t ht
        rw [hstk] at ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact le_rfl
        · exact T.head_maximizes_slope_concave i stk'
            (fun s hs => by have := hge' s hs; change i.val < s.val; omega)
            hpw' hconc' hfirst' s₀ rest hstk t ht'
      have hhead_le : ∀ t ∈ stk', s₀ ≤ t := by
        intro t ht
        rw [hstk] at ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact le_rfl
        · exact ((List.pairwise_cons.mp (hstk ▸ hpw')).1 t ht').le
      refine ⟨his₀, ?_, ?_⟩
      · intro j hij
        have hjge : i.val + 1 ≤ j.val := Nat.succ_le_of_lt hij
        obtain ⟨s, hs, hle1, _⟩ := hinv.2.2.2.2 i (Nat.lt_succ_self _) j hjge
        obtain ⟨t, ht, hle2, _⟩ := hdom_i s hs
        exact (hle1.trans hle2).trans (hhead_max t ht)
      · intro j hij hjs₀
        have hjge : i.val + 1 ≤ j.val := Nat.succ_le_of_lt hij
        obtain ⟨s, hs, hle1, heq1⟩ := hinv.2.2.2.2 i (Nat.lt_succ_self _) j hjge
        obtain ⟨t, ht, hle2, heq2⟩ := hdom_i s hs
        have hle3 := hhead_max t ht
        have hle_all := (hle1.trans hle2).trans hle3
        rcases eq_or_lt_of_le hle_all with heq | hlt
        · exfalso
          have h1 : segSlope (T.verts i) (T.verts j) = segSlope (T.verts i) (T.verts s) := by
            linarith
          have h2 : segSlope (T.verts i) (T.verts s) = segSlope (T.verts i) (T.verts t) := by
            linarith
          exact hjs₀.not_ge (((hhead_le t ht).trans (heq2 h2)).trans (heq1 h1))
        · exact hlt
  · refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact le_rfl
      · have := hge' s hs'; omega
    · rw [List.pairwise_cons]
      refine ⟨fun s hs => ?_, hpw'⟩
      have := hge' s hs; change i.val < s.val; omega
    · intro l₁ a b c l₂ heq
      cases l₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, hstk'⟩
        exact hfirst' b c l₂ hstk'
      | cons x l₁' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact hconc' l₁' a b c l₂ heq.2
    · intro u hu j hj
      have hui : u < i := hu
      rcases eq_or_lt_of_le hj with hjeq | hjlt
      · have hj_eq : j = i := Fin.ext hjeq.symm
        subst hj_eq
        exact ⟨j, List.mem_cons_self .., le_rfl, fun _ => le_rfl⟩
      · have hjge : i.val + 1 ≤ j.val := Nat.succ_le_of_lt hjlt
        obtain ⟨s, hs, hle1, heq1⟩ := hinv.2.2.2.2 u (by omega) j hjge
        obtain ⟨t, ht, hle2, heq2⟩ := hdom_u u hui s hs
        refine ⟨t, ht, hle1.trans hle2, fun heq => ?_⟩
        have h1 : segSlope (T.verts u) (T.verts j) = segSlope (T.verts u) (T.verts s) := by
          linarith
        have h2 : segSlope (T.verts u) (T.verts s) = segSlope (T.verts u) (T.verts t) := by
          linarith
        exact (heq2 h2).trans (heq1 h1)

/-- Right-to-left stack loop computing `sptRightParent` for all indices `≤ m`. -/
noncomputable def sptRightLoopM (T : Terrain) :
    (m : ℕ) → (hm : m + 1 < T.n) → List (Fin T.n) → (Fin T.n → Fin T.n) →
      TimeM ℕ (List (Fin T.n) × (Fin T.n → Fin T.n))
  | 0, hm, stk, par => do
    let i : Fin T.n := ⟨0, by omega⟩
    let stk' ← T.sptRightPopM i stk
    ✓
    let p := stk'.headD ⟨T.n - 1, by have := T.hn; omega⟩
    pure (i :: stk', fun x => if x = i then p else par x)
  | m + 1, hm, stk, par => do
    let i : Fin T.n := ⟨m + 1, by omega⟩
    let stk' ← T.sptRightPopM i stk
    ✓
    let p := stk'.headD ⟨T.n - 1, by have := T.hn; omega⟩
    T.sptRightLoopM m (by omega) (i :: stk') (fun x => if x = i then p else par x)

/-- Potential-function time bound for `sptRightLoopM`. -/
theorem sptRightLoopM_time_add_len (m : ℕ) (hm : m + 1 < T.n) (stk : List (Fin T.n))
    (par : Fin T.n → Fin T.n) :
    (T.sptRightLoopM m hm stk par).time + ⟪T.sptRightLoopM m hm stk par⟫.1.length ≤
      stk.length + 3 * (m + 1) := by
  induction m generalizing stk par with
  | zero =>
    simp only [sptRightLoopM, time_bind, time_tick, time_pure, ret_bind, ret_pure,
      List.length_cons]
    have hpop := T.sptRightPopM_time_add_len ⟨0, by omega⟩ stk
    omega
  | succ m ih =>
    simp only [sptRightLoopM, time_bind, time_tick, ret_bind]
    set i : Fin T.n := ⟨m + 1, by omega⟩
    have hpop := T.sptRightPopM_time_add_len i stk
    have hrec := ih (by omega) (i :: ⟪T.sptRightPopM i stk⟫)
      (fun x => if x = i then ⟪T.sptRightPopM i stk⟫.headD ⟨T.n - 1, by have := T.hn; omega⟩
        else par x)
    simp only [List.length_cons] at hrec
    omega

private lemma sptRightLoopM_correct (m : ℕ) (hm : m + 1 < T.n) (stk : List (Fin T.n))
    (par : Fin T.n → Fin T.n) (hinv : T.IsUpperHullFrom (m + 1) stk)
    (hpar : ∀ (j : Fin T.n) (hj : j.val + 1 < T.n), m < j.val → par j = T.sptRightParent j hj) :
    ∀ (j : Fin T.n) (hj : j.val + 1 < T.n),
      ⟪T.sptRightLoopM m hm stk par⟫.2 j = T.sptRightParent j hj := by
  induction m generalizing stk par with
  | zero =>
    intro j hj
    simp only [sptRightLoopM, ret_bind, ret_pure]
    have ⟨_, hhead, _⟩ := T.sptRightPopM_spec ⟨0, by omega⟩ hm stk hinv
    split_ifs with hji
    · subst hji
      exact hhead
    · apply hpar j hj
      have : j.val ≠ 0 := fun h0 => hji (Fin.ext h0)
      omega
  | succ m ih =>
    simp only [sptRightLoopM, ret_bind]
    set i : Fin T.n := ⟨m + 1, by omega⟩
    have ⟨_, hhead, hinv'⟩ := T.sptRightPopM_spec i hm stk hinv
    apply ih (by omega) (i :: ⟪T.sptRightPopM i stk⟫) _ hinv'
    intro j hj hjm
    split_ifs with hji
    · subst hji
      exact hhead
    · apply hpar j hj
      have : j.val ≠ m + 1 := fun h1 => hji (Fin.ext h1)
      omega

/-- Full $O(n)$-time algorithm computing $\pi_n(v_i)$ for all $i < n - 1$ (`main.tex:484-487`). -/
noncomputable def computeSptRightM : TimeM ℕ (Fin T.n → Fin T.n) := do
  let last : Fin T.n := ⟨T.n - 1, by have := T.hn; omega⟩
  let res ← T.sptRightLoopM (T.n - 2) (by have := T.hn; omega) [last] (fun _ => last)
  pure res.2

/-- Exact correctness of `computeSptRightM`: for every vertex `j` with `j.val + 1 < T.n`,
`⟪T.computeSptRightM⟫ j = T.sptRightParent j hj`. -/
theorem computeSptRightM_correct (j : Fin T.n) (hj : j.val + 1 < T.n) :
    ⟪T.computeSptRightM⟫ j = T.sptRightParent j hj := by
  unfold computeSptRightM
  simp only [ret_bind, ret_pure]
  set last : Fin T.n := ⟨T.n - 1, by have := T.hn; omega⟩
  have hm : T.n - 2 + 1 < T.n := by have := T.hn; omega
  have hinv : T.IsUpperHullFrom (T.n - 2 + 1) [last] := by
    refine ⟨List.cons_ne_nil _ _, ?_, List.pairwise_singleton _ _, ?_, ?_⟩
    · intro s hs
      rcases List.mem_singleton.mp hs with rfl
      have := T.hn; simp only [last]; omega
    · intro l₁ a b c l₂ h
      have hlen := congrArg List.length h
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
    · intro u _ k hk
      have hkeq : k = last := by
        apply Fin.ext
        have := k.isLt; have := T.hn; simp only [last]; omega
      subst hkeq
      exact ⟨last, List.mem_singleton_self _, le_rfl, fun _ => le_rfl⟩
  apply T.sptRightLoopM_correct (T.n - 2) hm [last] (fun _ => last) hinv
  intro k hk hgt
  exfalso
  have := T.hn
  omega

/-- Running time of `computeSptRightM` is at most $3 n$ ticks ($O(n)$). -/
theorem computeSptRightM_time : (T.computeSptRightM).time ≤ 3 * T.n := by
  unfold computeSptRightM
  simp only [time_bind, time_pure, add_zero]
  have h := T.sptRightLoopM_time_add_len (T.n - 2) (by have := T.hn; omega)
    [⟨T.n - 1, by have := T.hn; omega⟩] (fun _ => ⟨T.n - 1, by have := T.hn; omega⟩)
  simp only [List.length_singleton] at h
  have := T.hn
  omega

/-! ### Left-to-right stack algorithm for $\mathsf{S}_1 = \mathsf{SPT}(v_1)$ -/

/-- Pop step of the left-to-right upper-convex-hull stack for computing $\mathsf{S}_1$. -/
noncomputable def sptLeftPopM (i : Fin T.n) : List (Fin T.n) → TimeM ℕ (List (Fin T.n))
  | s₀ :: s₁ :: rest => do
    ✓
    if revSlope (T.verts i) (T.verts s₀) < revSlope (T.verts s₀) (T.verts s₁) then
      sptLeftPopM i (s₁ :: rest)
    else
      pure (s₀ :: s₁ :: rest)
  | stk => pure stk

/-- Potential-function time bound for `sptLeftPopM`. -/
theorem sptLeftPopM_time_add_len (i : Fin T.n) (stk : List (Fin T.n)) :
    (T.sptLeftPopM i stk).time + ⟪T.sptLeftPopM i stk⟫.length ≤ stk.length + 1 := by
  induction stk with
  | nil => simp [sptLeftPopM]
  | cons s₀ tail ih =>
    cases tail with
    | nil => simp [sptLeftPopM]
    | cons s₁ rest =>
      simp only [sptLeftPopM, time_bind, time_tick, ret_bind]
      split_ifs with h
      · have ih' := ih
        simp only [List.length_cons] at ih' ⊢
        omega
      · simp only [time_pure, ret_pure, List.length_cons]
        omega

private lemma revSlope_strict_dominance {p₀ p₁ p₂ : ℝ × ℝ} (hx21 : p₂.1 < p₁.1) (hx10 : p₁.1 < p₀.1)
    (hlt : revSlope p₀ p₁ < revSlope p₁ p₂) :
    revSlope p₀ p₁ < revSlope p₀ p₂ ∧
    ∀ u : ℝ × ℝ, p₀.1 < u.1 →
      revSlope u p₁ < revSlope u p₀ ∨ revSlope u p₁ < revSlope u p₂ := by
  rw [revSlope_eq, revSlope_eq] at hlt
  have d10 : 0 < p₀.1 - p₁.1 := sub_pos.mpr hx10
  have d21 : 0 < p₁.1 - p₂.1 := sub_pos.mpr hx21
  have d20 : 0 < p₀.1 - p₂.1 := sub_pos.mpr (hx21.trans hx10)
  rw [div_lt_div_iff₀ d10 d21] at hlt
  refine ⟨by rw [revSlope_eq, revSlope_eq, div_lt_div_iff₀ d10 d20]; nlinarith, fun u hu => ?_⟩
  have du0 : 0 < u.1 - p₀.1 := sub_pos.mpr hu
  have du1 : 0 < u.1 - p₁.1 := sub_pos.mpr (hx10.trans hu)
  have du2 : 0 < u.1 - p₂.1 := sub_pos.mpr ((hx21.trans hx10).trans hu)
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, h2⟩
  rw [revSlope_eq, revSlope_eq, div_le_div_iff₀ du0 du1] at h1
  rw [revSlope_eq, revSlope_eq, div_le_div_iff₀ du2 du1] at h2
  nlinarith

private lemma revSlope_concave_step {p₀ p₁ p₂ : ℝ × ℝ} (hx21 : p₂.1 < p₁.1) (hx10 : p₁.1 < p₀.1)
    (hle : revSlope p₁ p₂ ≤ revSlope p₀ p₁) :
    revSlope p₀ p₂ ≤ revSlope p₀ p₁ ∧ revSlope p₁ p₂ ≤ revSlope p₀ p₂ := by
  rw [revSlope_eq, revSlope_eq] at hle
  have d10 : 0 < p₀.1 - p₁.1 := sub_pos.mpr hx10
  have d21 : 0 < p₁.1 - p₂.1 := sub_pos.mpr hx21
  have d20 : 0 < p₀.1 - p₂.1 := sub_pos.mpr (hx21.trans hx10)
  rw [div_le_div_iff₀ d21 d10] at hle
  exact ⟨by rw [revSlope_eq, revSlope_eq, div_le_div_iff₀ d20 d10]; nlinarith,
    by rw [revSlope_eq, revSlope_eq, div_le_div_iff₀ d21 d20]; nlinarith⟩

private lemma head_maximizes_revSlope_concave (i : Fin T.n) :
    ∀ (stk : List (Fin T.n)),
      (∀ s ∈ stk, s < i) →
      stk.Pairwise (· > ·) →
      (∀ l₁ a b c l₂, stk = l₁ ++ a :: b :: c :: l₂ →
        revSlope (T.verts b) (T.verts c) ≤ revSlope (T.verts a) (T.verts b)) →
      (∀ s₀ s₁ rest, stk = s₀ :: s₁ :: rest →
        revSlope (T.verts s₀) (T.verts s₁) ≤ revSlope (T.verts i) (T.verts s₀)) →
      ∀ s₀ rest, stk = s₀ :: rest →
        ∀ s ∈ rest, revSlope (T.verts i) (T.verts s) ≤ revSlope (T.verts i) (T.verts s₀) := by
  intro stk
  induction stk with
  | nil => intro _ _ _ _ _ _ h; cases h
  | cons a tail ih =>
    intro hlt hpw hconc hfirst s₀ rest heq s hs
    cases heq
    cases tail with
    | nil => cases hs
    | cons b tail' =>
      have hba : b < a := (List.pairwise_cons.mp hpw).1 b (List.mem_cons_self ..)
      have hai : a < i := hlt a (List.mem_cons_self ..)
      have h1 : revSlope (T.verts a) (T.verts b) ≤ revSlope (T.verts i) (T.verts a) :=
        hfirst a b tail' rfl
      have ⟨hb_le_a, hab_le_ib⟩ :=
        revSlope_concave_step (T.strictMono_x hba) (T.strictMono_x hai) h1
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact hb_le_a
      · have hpw' : (b :: tail').Pairwise (· > ·) := (List.pairwise_cons.mp hpw).2
        have hconc' : ∀ l₁ x y z l₂, b :: tail' = l₁ ++ x :: y :: z :: l₂ →
            revSlope (T.verts y) (T.verts z) ≤ revSlope (T.verts x) (T.verts y) :=
          fun l₁ x y z l₂ h => hconc (a :: l₁) x y z l₂ (by simpa using congrArg (a :: ·) h)
        have hfirst' : ∀ x y rest', b :: tail' = x :: y :: rest' →
            revSlope (T.verts x) (T.verts y) ≤ revSlope (T.verts i) (T.verts x) := by
          intro x y rest' hxy
          cases hxy
          exact (hconc [] a b y rest' (by simp)).trans hab_le_ib
        exact (ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) hpw' hconc' hfirst'
          b tail' rfl s hs').trans hb_le_a

private lemma sptLeftPopM_core (i : Fin T.n) :
    ∀ (stk : List (Fin T.n)),
      stk ≠ [] →
      (∀ s ∈ stk, s.val < i.val) →
      stk.Pairwise (· > ·) →
      (∀ l₁ a b c l₂, stk = l₁ ++ a :: b :: c :: l₂ →
        revSlope (T.verts b) (T.verts c) ≤ revSlope (T.verts a) (T.verts b)) →
      let stk' := ⟪T.sptLeftPopM i stk⟫
      stk' ≠ [] ∧
      (∀ s ∈ stk', s.val < i.val) ∧
      stk'.Pairwise (· > ·) ∧
      (∀ l₁ a b c l₂, stk' = l₁ ++ a :: b :: c :: l₂ →
        revSlope (T.verts b) (T.verts c) ≤ revSlope (T.verts a) (T.verts b)) ∧
      (∀ s₀ s₁ rest, stk' = s₀ :: s₁ :: rest →
        revSlope (T.verts s₀) (T.verts s₁) ≤ revSlope (T.verts i) (T.verts s₀)) ∧
      (∀ s ∈ stk, ∃ t ∈ stk',
        revSlope (T.verts i) (T.verts s) ≤ revSlope (T.verts i) (T.verts t) ∧
        (revSlope (T.verts i) (T.verts s) = revSlope (T.verts i) (T.verts t) → s ≤ t)) ∧
      (∀ (u : Fin T.n), i < u → ∀ s ∈ stk, ∃ t ∈ i :: stk',
        revSlope (T.verts u) (T.verts s) ≤ revSlope (T.verts u) (T.verts t) ∧
        (revSlope (T.verts u) (T.verts s) = revSlope (T.verts u) (T.verts t) → s ≤ t)) := by
  intro stk
  induction stk with
  | nil => intro h; exact (h rfl).elim
  | cons s₀ tail ih =>
    intro _ hlt hpw hconc
    cases tail with
    | nil =>
      simp only [sptLeftPopM, ret_pure]
      refine ⟨List.cons_ne_nil _ _, hlt, hpw, hconc, ?_,
        fun s hs => ⟨s, hs, le_rfl, fun _ => le_rfl⟩,
        fun _ _ s hs => ⟨s, List.mem_cons_of_mem _ hs, le_rfl, fun _ => le_rfl⟩⟩
      intro _ _ _ h
      cases h
    | cons s₁ rest =>
      simp only [sptLeftPopM, ret_bind]
      have hs₀i : s₀ < i := hlt s₀ (List.mem_cons_self ..)
      have hs₁s₀ : s₁ < s₀ := (List.pairwise_cons.mp hpw).1 s₁ (List.mem_cons_self ..)
      split_ifs with hpop
      · obtain ⟨hne', hlt', hpw', hconc', hfirst', hdom_i, hdom_u⟩ :=
          ih (List.cons_ne_nil _ _)
            (fun s hs => hlt s (List.mem_cons_of_mem _ hs))
            (List.pairwise_cons.mp hpw).2
            (fun l₁ a b c l₂ h => hconc (s₀ :: l₁) a b c l₂ (by simpa using congrArg (s₀ :: ·) h))
        have ⟨hi_lt, hu_or⟩ := revSlope_strict_dominance
          (T.strictMono_x hs₁s₀) (T.strictMono_x hs₀i) hpop
        refine ⟨hne', hlt', hpw', hconc', hfirst', ?_, ?_⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · obtain ⟨t, ht, hle, _⟩ := hdom_i s₁ (List.mem_cons_self ..)
            exact ⟨t, ht, (hi_lt.trans_le hle).le, fun heq => by linarith⟩
          · exact hdom_i s hs'
        · intro u hiu s hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · rcases hu_or (T.verts u) (T.strictMono_x hiu) with hlt_i | hlt_s1
            · exact ⟨i, List.mem_cons_self .., hlt_i.le, fun heq => by linarith⟩
            · obtain ⟨t, ht, hle, _⟩ := hdom_u u hiu s₁ (List.mem_cons_self ..)
              exact ⟨t, ht, (hlt_s1.trans_le hle).le, fun heq => by linarith⟩
          · exact hdom_u u hiu s hs'
      · simp only [ret_pure]
        refine ⟨List.cons_ne_nil _ _, hlt, hpw, hconc, ?_,
          fun s hs => ⟨s, hs, le_rfl, fun _ => le_rfl⟩,
          fun _ _ s hs => ⟨s, List.mem_cons_of_mem _ hs, le_rfl, fun _ => le_rfl⟩⟩
        intro a b r hab
        cases hab
        exact not_lt.mp hpop

private def IsLeftHullUpTo (k : ℕ) (stk : List (Fin T.n)) : Prop :=
  stk ≠ [] ∧
  (∀ s ∈ stk, s.val < k) ∧
  stk.Pairwise (· > ·) ∧
  (∀ l₁ a b c l₂, stk = l₁ ++ a :: b :: c :: l₂ →
    revSlope (T.verts b) (T.verts c) ≤ revSlope (T.verts a) (T.verts b)) ∧
  (∀ (u : Fin T.n), k ≤ u.val → ∀ (j : Fin T.n), j.val < k →
    ∃ s ∈ stk,
      revSlope (T.verts u) (T.verts j) ≤ revSlope (T.verts u) (T.verts s) ∧
      (revSlope (T.verts u) (T.verts j) = revSlope (T.verts u) (T.verts s) → j ≤ s))

private lemma sptLeftPopM_spec (i : Fin T.n) (hi : 0 < i.val) (stk : List (Fin T.n))
    (hinv : T.IsLeftHullUpTo i.val stk) :
    let stk' := ⟪T.sptLeftPopM i stk⟫
    stk' ≠ [] ∧
    stk'.headD ⟨0, by have := T.hn; omega⟩ = T.sptLeftParent i hi ∧
    T.IsLeftHullUpTo (i.val + 1) (i :: stk') := by
  obtain ⟨hne', hlt', hpw', hconc', hfirst', hdom_i, hdom_u⟩ :=
    T.sptLeftPopM_core i stk hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2.1
  set stk' := ⟪T.sptLeftPopM i stk⟫
  refine ⟨hne', ?_, ?_⟩
  · cases hstk : stk' with
    | nil => exact (hne' hstk).elim
    | cons s₀ rest =>
      simp only [List.headD_cons]
      rw [T.eq_sptLeftParent_iff]
      have hs₀i : s₀ < i := hlt' s₀ (hstk ▸ List.mem_cons_self ..)
      have hhead_max : ∀ t ∈ stk', revSlope (T.verts i) (T.verts t) ≤
          revSlope (T.verts i) (T.verts s₀) := by
        intro t ht
        rw [hstk] at ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact le_rfl
        · exact T.head_maximizes_revSlope_concave i stk' hlt' hpw' hconc' hfirst' s₀ rest hstk t ht'
      have hhead_ge : ∀ t ∈ stk', t ≤ s₀ := by
        intro t ht
        rw [hstk] at ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact le_rfl
        · exact ((List.pairwise_cons.mp (hstk ▸ hpw')).1 t ht').le
      refine ⟨hs₀i, ?_, ?_⟩
      · intro j hji
        obtain ⟨s, hs, hle1, _⟩ := hinv.2.2.2.2 i le_rfl j hji
        obtain ⟨t, ht, hle2, _⟩ := hdom_i s hs
        exact (hle1.trans hle2).trans (hhead_max t ht)
      · intro j hs₀j hji
        obtain ⟨s, hs, hle1, heq1⟩ := hinv.2.2.2.2 i le_rfl j hji
        obtain ⟨t, ht, hle2, heq2⟩ := hdom_i s hs
        have hle3 := hhead_max t ht
        have hle_all := (hle1.trans hle2).trans hle3
        rcases eq_or_lt_of_le hle_all with heq | hlt
        · exfalso
          have h1 : revSlope (T.verts i) (T.verts j) = revSlope (T.verts i) (T.verts s) := by
            linarith
          have h2 : revSlope (T.verts i) (T.verts s) = revSlope (T.verts i) (T.verts t) := by
            linarith
          exact hs₀j.not_ge ((heq1 h1).trans ((heq2 h2).trans (hhead_ge t ht)))
        · exact hlt
  · refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · omega
      · have := hlt' s hs'; omega
    · rw [List.pairwise_cons]
      exact ⟨fun s hs => hlt' s hs, hpw'⟩
    · intro l₁ a b c l₂ heq
      cases l₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, hstk'⟩
        exact hfirst' b c l₂ hstk'
      | cons x l₁' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact hconc' l₁' a b c l₂ heq.2
    · intro u hu j hj
      have hiu : i < u := by change i.val < u.val; omega
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with hjeq | hjlt
      · have hj_eq : j = i := Fin.ext hjeq
        subst hj_eq
        exact ⟨j, List.mem_cons_self .., le_rfl, fun _ => le_rfl⟩
      · obtain ⟨s, hs, hle1, heq1⟩ := hinv.2.2.2.2 u (by omega) j hjlt
        obtain ⟨t, ht, hle2, heq2⟩ := hdom_u u hiu s hs
        refine ⟨t, ht, hle1.trans hle2, fun heq => ?_⟩
        have h1 : revSlope (T.verts u) (T.verts j) = revSlope (T.verts u) (T.verts s) := by
          linarith
        have h2 : revSlope (T.verts u) (T.verts s) = revSlope (T.verts u) (T.verts t) := by
          linarith
        exact (heq1 h1).trans (heq2 h2)

/-- Left-to-right stack loop computing `sptLeftParent` for indices `k, k + 1, ..., n - 1`. -/
noncomputable def sptLeftLoopM (T : Terrain) (k : ℕ) (stk : List (Fin T.n))
    (par : Fin T.n → Fin T.n) : TimeM ℕ (List (Fin T.n) × (Fin T.n → Fin T.n)) :=
  if hk : k < T.n then do
    let i : Fin T.n := ⟨k, hk⟩
    let stk' ← T.sptLeftPopM i stk
    ✓
    let p := stk'.headD ⟨0, by have := T.hn; omega⟩
    T.sptLeftLoopM (k + 1) (i :: stk') (fun x => if x = i then p else par x)
  else
    pure (stk, par)
termination_by T.n - k

/-- Potential-function time bound for `sptLeftLoopM`. -/
theorem sptLeftLoopM_time_add_len (k : ℕ) (stk : List (Fin T.n)) (par : Fin T.n → Fin T.n) :
    (T.sptLeftLoopM k stk par).time + ⟪T.sptLeftLoopM k stk par⟫.1.length ≤
      stk.length + 3 * (T.n - k) := by
  induction hrem : T.n - k generalizing k stk par with
  | zero =>
    have hnk : ¬ k < T.n := by omega
    rw [sptLeftLoopM]
    simp only [hnk, ↓reduceDIte, time_pure, ret_pure, zero_add]
    omega
  | succ r ih =>
    have hk : k < T.n := by omega
    rw [sptLeftLoopM]
    simp only [hk, ↓reduceDIte, time_bind, time_tick, ret_bind]
    set i : Fin T.n := ⟨k, hk⟩
    have hpop := T.sptLeftPopM_time_add_len i stk
    have hrec := ih (k + 1) (i :: ⟪T.sptLeftPopM i stk⟫)
      (fun x => if x = i then ⟪T.sptLeftPopM i stk⟫.headD ⟨0, by have := T.hn; omega⟩ else par x)
      (by omega)
    simp only [List.length_cons] at hrec
    omega

private lemma sptLeftLoopM_correct (k : ℕ) (hk1 : 1 ≤ k) (stk : List (Fin T.n))
    (par : Fin T.n → Fin T.n) (hinv : T.IsLeftHullUpTo k stk)
    (hpar : ∀ (j : Fin T.n) (hj : 0 < j.val), j.val < k → par j = T.sptLeftParent j hj) :
    ∀ (j : Fin T.n) (hj : 0 < j.val),
      ⟪T.sptLeftLoopM k stk par⟫.2 j = T.sptLeftParent j hj := by
  induction hrem : T.n - k generalizing k stk par with
  | zero =>
    intro j hj
    have hnk : ¬ k < T.n := by omega
    rw [sptLeftLoopM]
    simp only [hnk, ↓reduceDIte, ret_pure]
    apply hpar j hj
    have := j.isLt
    omega
  | succ r ih =>
    have hk : k < T.n := by omega
    rw [sptLeftLoopM]
    simp only [hk, ↓reduceDIte, ret_bind]
    set i : Fin T.n := ⟨k, hk⟩
    have hi : 0 < i.val := by simp only [i]; omega
    have ⟨_, hhead, hinv'⟩ := T.sptLeftPopM_spec i hi stk hinv
    apply ih (k + 1) (by omega) (i :: ⟪T.sptLeftPopM i stk⟫) _ hinv' _ (by omega)
    intro j hj hjk
    split_ifs with hji
    · subst hji
      exact hhead
    · apply hpar j hj
      have : j.val ≠ k := fun h1 => hji (Fin.ext h1)
      omega

/-- Full $O(n)$-time algorithm computing $\pi_1(v_i)$ for all $0 < i$ (`main.tex:484-487`). -/
noncomputable def computeSptLeftM : TimeM ℕ (Fin T.n → Fin T.n) := do
  let first : Fin T.n := ⟨0, by have := T.hn; omega⟩
  let res ← T.sptLeftLoopM 1 [first] (fun _ => first)
  pure res.2

/-- Exact correctness of `computeSptLeftM`: for every vertex `j` with `0 < j.val`,
`⟪T.computeSptLeftM⟫ j = T.sptLeftParent j hj`. -/
theorem computeSptLeftM_correct (j : Fin T.n) (hj : 0 < j.val) :
    ⟪T.computeSptLeftM⟫ j = T.sptLeftParent j hj := by
  unfold computeSptLeftM
  simp only [ret_bind, ret_pure]
  set first : Fin T.n := ⟨0, by have := T.hn; omega⟩
  have hinv : T.IsLeftHullUpTo 1 [first] := by
    refine ⟨List.cons_ne_nil _ _, ?_, List.pairwise_singleton _ _, ?_, ?_⟩
    · intro s hs
      rcases List.mem_singleton.mp hs with rfl
      simp [first]
    · intro l₁ a b c l₂ h
      have hlen := congrArg List.length h
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
    · intro u _ k hk
      have hkeq : k = first := Fin.ext (by simp only [first]; omega)
      subst hkeq
      exact ⟨first, List.mem_singleton_self _, le_rfl, fun _ => le_rfl⟩
  apply T.sptLeftLoopM_correct 1 le_rfl [first] (fun _ => first) hinv
  intro k hk hlt
  omega

/-- Running time of `computeSptLeftM` is at most $3 n$ ticks ($O(n)$). -/
theorem computeSptLeftM_time : (T.computeSptLeftM).time ≤ 3 * T.n := by
  unfold computeSptLeftM
  simp only [time_bind, time_pure, add_zero]
  have h := T.sptLeftLoopM_time_add_len 1
    [⟨0, by have := T.hn; omega⟩] (fun _ => ⟨0, by have := T.hn; omega⟩)
  simp only [List.length_singleton] at h
  have := T.hn
  omega

end Terrain

end Papers.arxiv_2505_02373
