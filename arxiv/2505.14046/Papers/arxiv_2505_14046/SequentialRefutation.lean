module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, "Exploring Temporal Graphs
   with Frequent and Regular Edges", arXiv:2505.14046, https://arxiv.org/abs/2505.14046.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14046.SequentialSpider
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.2 Case-2 Refutation: Disproving the `4 * |E|` Sequential Connection Bound

This module completes the symbolic lower-bound proof on `spiderSeqGraph27` showing that every
exploring directed temporal walk from every starting vertex `v` has length strictly greater than
`4 * |E| = 1620`, refuting the Section 4.2 Theorem (`main.tex:548`) under all standing and local
hypotheses.

## Main results

- `spiderSeqGraph27_exploration_gt_four_edges`: Every exploring walk from every starting vertex
  has length strictly greater than `4 * |E|`.
- `sequential_connection_four_edges_refuted`: Packaged Case-2 refutation theorem with all standing
  and local hypotheses (including universal explorability within the graph's lifetime).
-/

namespace Papers.arxiv_2505_14046

public section

/-! ### Discrete IVT, Distinct-Natural Sum Bound, and Spider Helpers -/

/-- Discrete Intermediate Value Theorem (upward): if `f` rises by at most `1` per step on
`[a, b]`, it attains every value in `[f a, f b]`. -/
private theorem discrete_ivt_up {f : ℕ → ℕ} {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ j, a ≤ j → j < b → f (j + 1) ≤ f j + 1)
    {y : ℕ} (h1 : f a ≤ y) (h2 : y ≤ f b) :
    ∃ j, a ≤ j ∧ j ≤ b ∧ f j = y := by
  induction hb : b - a generalizing b with
  | zero =>
    have hba : b = a := by omega
    rw [hba] at h2
    exact ⟨a, le_refl a, by omega, by omega⟩
  | succ d ih =>
    by_cases hprev : y ≤ f (b - 1)
    · obtain ⟨j, hj1, hj2, hfj⟩ := ih (b := b - 1) (by omega)
        (fun k hk1 hk2 => hstep k hk1 (by omega)) hprev (by omega)
      exact ⟨j, hj1, by omega, hfj⟩
    · have hs := hstep (b - 1) (by omega) (by omega)
      have heq : b - 1 + 1 = b := by omega
      rw [heq] at hs
      exact ⟨b, hab, le_refl b, by omega⟩

/-- Discrete Intermediate Value Theorem (downward): if `f` drops by at most `1` per step on
`[a, b]`, it attains every value in `[f b, f a]`. -/
private theorem discrete_ivt_down {f : ℕ → ℕ} {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ j, a ≤ j → j < b → f j ≤ f (j + 1) + 1)
    {y : ℕ} (h1 : f b ≤ y) (h2 : y ≤ f a) :
    ∃ j, a ≤ j ∧ j ≤ b ∧ f j = y := by
  induction hb : b - a generalizing b with
  | zero =>
    have hba : b = a := by omega
    rw [hba] at h1
    exact ⟨a, le_refl a, by omega, by omega⟩
  | succ d ih =>
    by_cases hprev : f (b - 1) ≤ y
    · obtain ⟨j, hj1, hj2, hfj⟩ := ih (b := b - 1) (by omega)
        (fun k hk1 hk2 => hstep k hk1 (by omega)) hprev (by omega)
      exact ⟨j, hj1, by omega, hfj⟩
    · have hs := hstep (b - 1) (by omega) (by omega)
      have heq : b - 1 + 1 = b := by omega
      rw [heq] at hs
      exact ⟨b, hab, le_refl b, by omega⟩

/-- Any finite set `S : Finset ℕ` of cardinality `c` satisfies `c * (c - 1) ≤ 2 * ∑ x ∈ S, x`. -/
private theorem card_mul_pred_le_two_mul_sum :
    ∀ (c : ℕ) (S : Finset ℕ), S.card = c → c * (c - 1) ≤ 2 * ∑ x ∈ S, x := by
  intro c
  induction c with
  | zero => intro S _; simp
  | succ c ih =>
    intro S hcard
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let M := S.max' hne
    have hM_mem : M ∈ S := Finset.max'_mem S hne
    have hS_sub : S ⊆ Finset.range (M + 1) := fun x hx =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S x hx))
    have hM_ge : c ≤ M := by
      have := Finset.card_le_card hS_sub
      rw [Finset.card_range, hcard] at this
      omega
    have hcard_er : (S.erase M).card = c := by
      rw [Finset.card_erase_of_mem hM_mem, hcard]; omega
    have hih := ih (S.erase M) hcard_er
    have hsum_add := Finset.add_sum_erase S (fun x => x) hM_mem
    have hmul : (c + 1) * c = c * (c - 1) + 2 * c := by
      cases c with
      | zero => simp
      | succ c' =>
        simp only [Nat.add_sub_cancel]
        ring
    rw [Nat.add_sub_cancel, hmul, ← hsum_add]
    omega

/-- Depth of a spider vertex (`center ↦ 0`, `arm i j ↦ j.val + 1`). -/
private def spiderDepth : SpiderVertex 27 → ℕ
  | .center => 0
  | .arm _ j => j.val + 1

/-- Whether a vertex lies on arm `i` (`arm i _`). -/
private def onArm (i : Fin 27) : SpiderVertex 27 → Prop
  | .center => False
  | .arm i' _ => i' = i

private instance instDecidableOnArm (i : Fin 27) (v : SpiderVertex 27) : Decidable (onArm i v) := by
  cases v <;> dsimp [onArm] <;> infer_instance

/-- Every edge in `spiderSimpleGraph 27` changes `spiderDepth` by at most `1`. -/
private theorem spiderDepth_step {u v : SpiderVertex 27} (h : (spiderSimpleGraph 27).Adj u v) :
    spiderDepth v ≤ spiderDepth u + 1 ∧ spiderDepth u ≤ spiderDepth v + 1 := by
  cases u with
  | center =>
    cases v with
    | center => exact False.elim h
    | arm _ j => have hj0 : j.val = 0 := h; dsimp [spiderDepth]; omega
  | arm _ j₁ =>
    cases v with
    | center => have hj0 : j₁.val = 0 := h; dsimp [spiderDepth]; omega
    | arm _ j₂ => rcases h with ⟨_, h1 | h2⟩ <;> dsimp [spiderDepth] <;> omega

/-- Crossing into arm `i` from outside arm `i` must traverse `center → arm i 0`. -/
private theorem spider_enter_arm {i : Fin 27} {u v : SpiderVertex 27}
    (h : (spiderSimpleGraph 27).Adj u v) (hu : ¬ onArm i u) (hv : onArm i v) :
    u = .center ∧ v = .arm i ⟨0, by omega⟩ := by
  cases v with
  | center => exact False.elim hv
  | arm i' j' =>
    have hi : i' = i := hv
    subst hi
    cases u with
    | center =>
      have hj0 : j'.val = 0 := h
      exact ⟨rfl, congrArg (SpiderVertex.arm i') (Fin.ext hj0)⟩
    | arm i'' j'' =>
      rcases h with ⟨rfl, _⟩
      exact absurd rfl hu

/-- Crossing out of arm `i` must traverse `arm i 0 → center`. -/
private theorem spider_exit_arm {i : Fin 27} {u v : SpiderVertex 27}
    (h : (spiderSimpleGraph 27).Adj u v) (hu : onArm i u) (hv : ¬ onArm i v) :
    u = .arm i ⟨0, by omega⟩ ∧ v = .center := by
  have ⟨h1, h2⟩ := spider_enter_arm h.symm hv hu
  exact ⟨h2, h1⟩

/-- Helper: index congruence for `List.getElem`. -/
private theorem list_getElem_eq {α : Type*} {l : List α} {i j : ℕ} (h : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-- Helper: first step of any nonempty `DirTemporalWalk` starts at `v₀`. -/
private theorem walk_step_zero_src {V : Type*} {G : DirTemporalGraph V} {v₀ : V}
    (w : DirTemporalWalk G v₀) (h0 : 0 < w.steps.length) :
    (w.steps[0]'h0).src = v₀ := by
  have hhd : w.steps[0]'h0 ∈ w.steps.head? := by
    have haux : ∀ (l : List (TemporalStep V G.lifetime)) (hl : 0 < l.length),
        l[0]'hl ∈ l.head?
      | [], hl => absurd hl (Nat.not_lt_zero _)
      | _ :: _, _ => by simp
    exact haux w.steps h0
  exact w.start_eq _ hhd

/-- Helper: if a walk stays inside arm `i` on `[a, b]` with `depth(a) ≤ d + 1 ≤ depth(b)`, some
step in `[a, b]` lands at `arm i d`. -/
private theorem spider_arm_hit_up {v₀ : SpiderVertex 27}
    (w : DirTemporalWalk spiderSeqGraph27 v₀) {i : Fin 27} {a b : ℕ}
    (hab : a ≤ b) (hb : b < w.steps.length)
    (hstay : ∀ p (hp : p < w.steps.length), a ≤ p → p ≤ b → onArm i (w.steps[p]'hp).dst)
    {d : ℕ} (hd : d < i.val + 2)
    (h1 : spiderDepth (w.steps[a]'(by omega)).dst ≤ d + 1)
    (h2 : d + 1 ≤ spiderDepth (w.steps[b]'hb).dst) :
    ∃ q, ∃ hq : q < w.steps.length, a ≤ q ∧ q ≤ b ∧
      (w.steps[q]'hq).dst = .arm i ⟨d, hd⟩ := by
  let f : ℕ → ℕ := fun k =>
    if hk : k < w.steps.length then spiderDepth (w.steps[k]'hk).dst else 0
  have hf_step : ∀ k, a ≤ k → k < b → f (k + 1) ≤ f k + 1 := by
    intro k hk1 hk2
    have hk_lt : k < w.steps.length := by omega
    have hkp_lt : k + 1 < w.steps.length := by omega
    simp only [f, dite_eq_left_of_eq_true (eq_true hk_lt),
      dite_eq_left_of_eq_true (eq_true hkp_lt)]
    have hchk := List.isChain_iff_getElem.mp w.chain k hkp_lt
    have hadjk := spiderSeqGraph27_snapshot_le _ (w.active _ (List.getElem_mem hkp_lt))
    rw [← hchk.1] at hadjk
    exact (spiderDepth_step hadjk).1
  have hfa : f a = spiderDepth (w.steps[a]'(by omega)).dst := by
    simp [f, dite_eq_left_of_eq_true (eq_true (by omega : a < w.steps.length))]
  have hfb : f b = spiderDepth (w.steps[b]'hb).dst := by
    simp [f, dite_eq_left_of_eq_true (eq_true hb)]
  obtain ⟨q, hq1, hq2, hfq⟩ :=
    discrete_ivt_up hab hf_step (y := d + 1) (by omega) (by omega)
  have hq_lt : q < w.steps.length := by omega
  simp only [f, dite_eq_left_of_eq_true (eq_true hq_lt)] at hfq
  have hq_on := hstay q hq_lt hq1 hq2
  refine ⟨q, hq_lt, hq1, hq2, ?_⟩
  cases hqd : (w.steps[q]'hq_lt).dst with
  | center => rw [hqd] at hq_on; exact False.elim hq_on
  | arm i'' j'' =>
    rw [hqd] at hq_on hfq
    have hi'' : i'' = i := hq_on
    subst hi''
    dsimp [spiderDepth] at hfq
    exact congrArg (SpiderVertex.arm i'') (Fin.ext (by dsimp only; omega))

/-- Downward mirror of `spider_arm_hit_up`. -/
private theorem spider_arm_hit_down {v₀ : SpiderVertex 27}
    (w : DirTemporalWalk spiderSeqGraph27 v₀) {i : Fin 27} {a b : ℕ}
    (hab : a ≤ b) (hb : b < w.steps.length)
    (hstay : ∀ p (hp : p < w.steps.length), a ≤ p → p ≤ b → onArm i (w.steps[p]'hp).dst)
    {d : ℕ} (hd : d < i.val + 2)
    (h1 : spiderDepth (w.steps[b]'hb).dst ≤ d + 1)
    (h2 : d + 1 ≤ spiderDepth (w.steps[a]'(by omega)).dst) :
    ∃ q, ∃ hq : q < w.steps.length, a ≤ q ∧ q ≤ b ∧
      (w.steps[q]'hq).dst = .arm i ⟨d, hd⟩ := by
  let f : ℕ → ℕ := fun k =>
    if hk : k < w.steps.length then spiderDepth (w.steps[k]'hk).dst else 0
  have hf_step : ∀ k, a ≤ k → k < b → f k ≤ f (k + 1) + 1 := by
    intro k hk1 hk2
    have hk_lt : k < w.steps.length := by omega
    have hkp_lt : k + 1 < w.steps.length := by omega
    simp only [f, dite_eq_left_of_eq_true (eq_true hk_lt),
      dite_eq_left_of_eq_true (eq_true hkp_lt)]
    have hchk := List.isChain_iff_getElem.mp w.chain k hkp_lt
    have hadjk := spiderSeqGraph27_snapshot_le _ (w.active _ (List.getElem_mem hkp_lt))
    rw [← hchk.1] at hadjk
    exact (spiderDepth_step hadjk).2
  have hfa : f a = spiderDepth (w.steps[a]'(by omega)).dst := by
    simp [f, dite_eq_left_of_eq_true (eq_true (by omega : a < w.steps.length))]
  have hfb : f b = spiderDepth (w.steps[b]'hb).dst := by
    simp [f, dite_eq_left_of_eq_true (eq_true hb)]
  obtain ⟨q, hq1, hq2, hfq⟩ :=
    discrete_ivt_down hab hf_step (y := d + 1) (by omega) (by omega)
  have hq_lt : q < w.steps.length := by omega
  simp only [f, dite_eq_left_of_eq_true (eq_true hq_lt)] at hfq
  have hq_on := hstay q hq_lt hq1 hq2
  refine ⟨q, hq_lt, hq1, hq2, ?_⟩
  cases hqd : (w.steps[q]'hq_lt).dst with
  | center => rw [hqd] at hq_on; exact False.elim hq_on
  | arm i'' j'' =>
    rw [hqd] at hq_on hfq
    have hi'' : i'' = i := hq_on
    subst hi''
    dsimp [spiderDepth] at hfq
    exact congrArg (SpiderVertex.arm i'') (Fin.ext (by dsimp only; omega))

/-! ### Down-Traversal, Up-Traversal, and Complete Arm Excursion Bounds -/

/-- Down-traversal time bound inside arm `i`: stepping from entry `p₁` (`center → arm i 0`) to
any internal vertex `arm i d` (`d ≤ i.val`) while staying inside arm `i` takes an odd 1-indexed
timestamp at least `t(p₁) + 2 * d`. -/
private theorem spider_arm_down_bound {v₀ : SpiderVertex 27}
    (w : DirTemporalWalk spiderSeqGraph27 v₀) {i : Fin 27} {p₁ : ℕ} (hp₁ : p₁ < w.steps.length)
    (henter_src : (w.steps[p₁]'hp₁).src = .center)
    (henter_dst : (w.steps[p₁]'hp₁).dst = .arm i ⟨0, by omega⟩) :
    ∀ (d : ℕ) (_hd : d ≤ i.val) (p₂ : ℕ), p₁ ≤ p₂ → ∀ (hp₂ : p₂ < w.steps.length),
      (∀ p (hp : p < w.steps.length), p₁ ≤ p → p ≤ p₂ → onArm i (w.steps[p]'hp).dst) →
      (w.steps[p₂]'hp₂).dst = .arm i ⟨d, by omega⟩ →
      ∃ p, ∃ hp : p < w.steps.length, p₁ ≤ p ∧ p ≤ p₂ ∧
        ((w.steps[p]'hp).time.val + 1) % 2 = 1 ∧
        (w.steps[p₁]'hp₁).time.val + 1 + 2 * d ≤ (w.steps[p]'hp).time.val + 1 := by
  classical
  intro d
  induction d with
  | zero =>
    intro _ p₂ hp₁₂ _ _ _
    have hact := w.active _ (List.getElem_mem hp₁)
    rw [henter_src, henter_dst] at hact
    exact ⟨p₁, hp₁, le_refl p₁, hp₁₂, spiderSeqGraph27_enter_odd hact, by omega⟩
  | succ d ih =>
    intro hd p₂ hp₁₂ hp₂ hstay hp₂_dst
    let P : ℕ → Prop := fun p =>
      ∃ hp : p < w.steps.length, p₁ ≤ p ∧ p ≤ p₂ ∧
        (w.steps[p]'hp).dst = .arm i ⟨d + 1, by omega⟩
    have hexP : ∃ p, P p := ⟨p₂, hp₂, hp₁₂, le_refl p₂, hp₂_dst⟩
    set p := Nat.find hexP
    obtain ⟨hp_lt, hp_ge1, hp_le2, hp_dst⟩ := Nat.find_spec hexP
    change p < w.steps.length at hp_lt
    change p₁ ≤ p at hp_ge1
    change p ≤ p₂ at hp_le2
    change (w.steps[p]'hp_lt).dst = .arm i ⟨d + 1, by omega⟩ at hp_dst
    have hp_gt1 : p₁ < p := by
      rcases eq_or_lt_of_le hp_ge1 with hEq | hlt
      · have h1 := congrArg TemporalStep.dst (list_getElem_eq hEq hp₁ hp_lt)
        rw [henter_dst, hp_dst] at h1
        have hval := congrArg (fun v : SpiderVertex 27 => spiderDepth v) h1
        dsimp [spiderDepth] at hval; omega
      · exact hlt
    have hch := List.isChain_iff_getElem.mp w.chain (p - 1) (by omega)
    have hpm1_dst : (w.steps[p - 1]'(by omega)).dst = (w.steps[p]'hp_lt).src := by
      have heq : p - 1 + 1 = p := by omega
      simpa only [heq] using hch.1
    have hp_adj := spiderSeqGraph27_snapshot_le _ (w.active _ (List.getElem_mem hp_lt))
    rw [hp_dst] at hp_adj
    have hp_src : (w.steps[p]'hp_lt).src = .arm i ⟨d, by omega⟩ := by
      have hsrc_on : onArm i (w.steps[p]'hp_lt).src := by
        rw [← hpm1_dst]; exact hstay (p - 1) (by omega) (by omega) (by omega)
      cases hsu : (w.steps[p]'hp_lt).src with
      | center => rw [hsu] at hsrc_on; exact False.elim hsrc_on
      | arm i' j' =>
        rw [hsu] at hp_adj
        rcases hp_adj with ⟨hi', h1 | h2⟩
        · subst hi'
          dsimp only at h1
          exact congrArg (SpiderVertex.arm i') (Fin.ext (by dsimp only; omega))
        · subst hi'
          dsimp only at h2
          have hdep1 : spiderDepth (w.steps[p₁]'hp₁).dst ≤ (d + 1) + 1 := by
            rw [henter_dst]; dsimp [spiderDepth]; omega
          have hdep2 : (d + 1) + 1 ≤ spiderDepth (w.steps[p - 1]'(by omega)).dst := by
            rw [hpm1_dst, hsu]; dsimp [spiderDepth]; omega
          obtain ⟨q, hq_lt, hq1, hq2, hq_eq⟩ := spider_arm_hit_up w (by omega) (by omega)
            (fun k hk hk1 hk2 => hstay k hk hk1 (by omega)) (by omega) hdep1 hdep2
          exact absurd ⟨hq_lt, hq1, by omega, hq_eq⟩ (Nat.find_min hexP (m := q) (by omega))
    have hact_p := w.active _ (List.getElem_mem hp_lt)
    rw [hp_src, hp_dst] at hact_p
    have hp_odd := spiderSeqGraph27_down_odd hd hact_p
    obtain ⟨q, hq_lt, hq1, hq2, hq_odd, hq_ge⟩ :=
      ih (by omega) (p - 1) (by omega) (by omega)
        (fun k hk hk1 hk2 => hstay k hk hk1 (by omega)) (hpm1_dst.trans hp_src)
    have hlt_qp : (w.steps[q]'hq_lt).time.val < (w.steps[p]'hp_lt).time.val :=
      List.pairwise_iff_getElem.mp w.pairwise_time_lt q p hq_lt hp_lt (by omega)
    exact ⟨p, hp_lt, hp_ge1, hp_le2, hp_odd, by omega⟩

/-- Up-traversal time bound inside arm `i`: stepping back from leaf `arm i (i + 1)` at `p_leaf` to
`arm i (i - r)` (`r ≤ i.val`) while staying inside arm `i` takes an even 1-indexed timestamp at
least `t_odd + 3 + 2 * r` (for any odd `t_odd < t(p_leaf)`). -/
private theorem spider_arm_up_bound {v₀ : SpiderVertex 27}
    (w : DirTemporalWalk spiderSeqGraph27 v₀) {i : Fin 27} {p_leaf : ℕ}
    (hp_leaf : p_leaf < w.steps.length)
    (hleaf_dst : (w.steps[p_leaf]'hp_leaf).dst = .arm i ⟨i.val + 1, by omega⟩)
    {t_odd : ℕ} (ht_odd : t_odd % 2 = 1) (ht_lt : t_odd < (w.steps[p_leaf]'hp_leaf).time.val + 1) :
    ∀ (r : ℕ) (_hr : r ≤ i.val) (p₂ : ℕ), p_leaf < p₂ → ∀ (hp₂ : p₂ < w.steps.length),
      (∀ p (hp : p < w.steps.length), p_leaf ≤ p → p ≤ p₂ → onArm i (w.steps[p]'hp).dst) →
      (w.steps[p₂]'hp₂).dst = .arm i ⟨i.val - r, by omega⟩ →
      ∃ p, ∃ hp : p < w.steps.length, p_leaf < p ∧ p ≤ p₂ ∧
        ((w.steps[p]'hp).time.val + 1) % 2 = 0 ∧
        t_odd + 3 + 2 * r ≤ (w.steps[p]'hp).time.val + 1 := by
  classical
  intro r
  induction r with
  | zero =>
    intro _ p₂ hpl2 hp₂ hstay hp₂_dst
    let P : ℕ → Prop := fun p =>
      ∃ hp : p < w.steps.length, p_leaf < p ∧ p ≤ p₂ ∧
        (w.steps[p]'hp).dst = .arm i ⟨i.val, by omega⟩
    have hexP : ∃ p, P p := ⟨p₂, hp₂, hpl2, le_refl p₂, by simpa using hp₂_dst⟩
    set p := Nat.find hexP
    obtain ⟨hp_lt, hp_gtl, hp_le2, hp_dst⟩ := Nat.find_spec hexP
    change p < w.steps.length at hp_lt
    change p_leaf < p at hp_gtl
    change p ≤ p₂ at hp_le2
    change (w.steps[p]'hp_lt).dst = .arm i ⟨i.val, by omega⟩ at hp_dst
    have hch := List.isChain_iff_getElem.mp w.chain (p - 1) (by omega)
    have hpm1_dst : (w.steps[p - 1]'(by omega)).dst = (w.steps[p]'hp_lt).src := by
      have heq : p - 1 + 1 = p := by omega
      simpa only [heq] using hch.1
    have hp_adj := spiderSeqGraph27_snapshot_le _ (w.active _ (List.getElem_mem hp_lt))
    rw [hp_dst] at hp_adj
    have hp_src : (w.steps[p]'hp_lt).src = .arm i ⟨i.val + 1, by omega⟩ := by
      have hsrc_on : onArm i (w.steps[p]'hp_lt).src := by
        rw [← hpm1_dst]; exact hstay (p - 1) (by omega) (by omega) (by omega)
      cases hsu : (w.steps[p]'hp_lt).src with
      | center => rw [hsu] at hsrc_on; exact False.elim hsrc_on
      | arm i' j' =>
        rw [hsu] at hp_adj
        rcases hp_adj with ⟨hi', h1 | h2⟩
        · subst hi'
          dsimp only at h1
          have hdep1 : spiderDepth (w.steps[p - 1]'(by omega)).dst ≤ i'.val + 1 := by
            rw [hpm1_dst, hsu]; dsimp [spiderDepth]; omega
          have hdep2 : i'.val + 1 ≤ spiderDepth (w.steps[p_leaf]'hp_leaf).dst := by
            rw [hleaf_dst]; dsimp [spiderDepth]; omega
          obtain ⟨q, hq_lt, hq1, hq2, hq_eq⟩ := spider_arm_hit_down w (by omega) (by omega)
            (fun k hk hk1 hk2 => hstay k hk hk1 (by omega)) (by omega) hdep1 hdep2
          have hq_gtl : p_leaf < q := by
            rcases eq_or_lt_of_le hq1 with hEq | hlt
            · have h1 := congrArg TemporalStep.dst (list_getElem_eq hEq hp_leaf hq_lt)
              rw [hleaf_dst, hq_eq] at h1
              have hval := congrArg spiderDepth h1; dsimp [spiderDepth] at hval; omega
            · exact hlt
          exact absurd ⟨hq_lt, hq_gtl, by omega, hq_eq⟩ (Nat.find_min hexP (m := q) (by omega))
        · subst hi'
          dsimp only at h2
          exact congrArg (SpiderVertex.arm i') (Fin.ext (by dsimp only; omega))
    have hact_p := w.active _ (List.getElem_mem hp_lt)
    rw [hp_src, hp_dst] at hact_p
    have hp_even := spiderSeqGraph27_up_even (le_refl i.val) hact_p
    have hlt_lp : (w.steps[p_leaf]'hp_leaf).time.val < (w.steps[p]'hp_lt).time.val :=
      List.pairwise_iff_getElem.mp w.pairwise_time_lt p_leaf p hp_leaf hp_lt hp_gtl
    exact ⟨p, hp_lt, hp_gtl, hp_le2, hp_even, by omega⟩
  | succ r ih =>
    intro hr p₂ hpl2 hp₂ hstay hp₂_dst
    let P : ℕ → Prop := fun p =>
      ∃ hp : p < w.steps.length, p_leaf < p ∧ p ≤ p₂ ∧
        (w.steps[p]'hp).dst = .arm i ⟨i.val - (r + 1), by omega⟩
    have hexP : ∃ p, P p := ⟨p₂, hp₂, hpl2, le_refl p₂, hp₂_dst⟩
    set p := Nat.find hexP
    obtain ⟨hp_lt, hp_gtl, hp_le2, hp_dst⟩ := Nat.find_spec hexP
    change p < w.steps.length at hp_lt
    change p_leaf < p at hp_gtl
    change p ≤ p₂ at hp_le2
    change (w.steps[p]'hp_lt).dst = .arm i ⟨i.val - (r + 1), by omega⟩ at hp_dst
    have hch := List.isChain_iff_getElem.mp w.chain (p - 1) (by omega)
    have hpm1_dst : (w.steps[p - 1]'(by omega)).dst = (w.steps[p]'hp_lt).src := by
      have heq : p - 1 + 1 = p := by omega
      simpa only [heq] using hch.1
    have hp_adj := spiderSeqGraph27_snapshot_le _ (w.active _ (List.getElem_mem hp_lt))
    rw [hp_dst] at hp_adj
    have hp_src : (w.steps[p]'hp_lt).src = .arm i ⟨i.val - r, by omega⟩ := by
      have hsrc_on : onArm i (w.steps[p]'hp_lt).src := by
        rw [← hpm1_dst]; exact hstay (p - 1) (by omega) (by omega) (by omega)
      cases hsu : (w.steps[p]'hp_lt).src with
      | center => rw [hsu] at hsrc_on; exact False.elim hsrc_on
      | arm i' j' =>
        rw [hsu] at hp_adj
        rcases hp_adj with ⟨hi', h1 | h2⟩
        · subst hi'
          dsimp only at h1
          have hdep1 : spiderDepth (w.steps[p - 1]'(by omega)).dst ≤ i'.val - (r + 1) + 1 := by
            rw [hpm1_dst, hsu]; dsimp [spiderDepth]; omega
          have hdep2 : i'.val - (r + 1) + 1 ≤ spiderDepth (w.steps[p_leaf]'hp_leaf).dst := by
            rw [hleaf_dst]; dsimp [spiderDepth]; omega
          obtain ⟨q, hq_lt, hq1, hq2, hq_eq⟩ := spider_arm_hit_down w (by omega) (by omega)
            (fun k hk hk1 hk2 => hstay k hk hk1 (by omega)) (by omega) hdep1 hdep2
          have hq_gtl : p_leaf < q := by
            rcases eq_or_lt_of_le hq1 with hEq | hlt
            · have h1 := congrArg TemporalStep.dst (list_getElem_eq hEq hp_leaf hq_lt)
              rw [hleaf_dst, hq_eq] at h1
              have hval := congrArg spiderDepth h1; dsimp [spiderDepth] at hval; omega
            · exact hlt
          exact absurd ⟨hq_lt, hq_gtl, by omega, hq_eq⟩ (Nat.find_min hexP (m := q) (by omega))
        · subst hi'
          dsimp only at h2
          exact congrArg (SpiderVertex.arm i') (Fin.ext (by dsimp only; omega))
    have hact_p := w.active _ (List.getElem_mem hp_lt)
    rw [hp_src, hp_dst] at hact_p
    have hsub_eq : i.val - r = (i.val - (r + 1)) + 1 := by omega
    have hact_p' : (spiderSeqGraph27.snapshot (w.steps[p]'hp_lt).time).Adj
        (.arm i ⟨(i.val - (r + 1)) + 1, by omega⟩) (.arm i ⟨i.val - (r + 1), by omega⟩) := by
      simpa only [hsub_eq] using hact_p
    have hp_even := spiderSeqGraph27_up_even (by omega) hact_p'
    have hpm1_gtl : p_leaf < p - 1 := by
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hp_gtl) with hEq | hlt
      · have h1 := congrArg TemporalStep.dst (list_getElem_eq hEq hp_leaf (by omega))
        rw [hleaf_dst, hpm1_dst.trans hp_src] at h1
        have hval := congrArg spiderDepth h1; dsimp [spiderDepth] at hval; omega
      · exact hlt
    obtain ⟨q, hq_lt, hq_gtl, hq_le, hq_even, hq_ge⟩ :=
      ih (by omega) (p - 1) hpm1_gtl (by omega)
        (fun k hk hk1 hk2 => hstay k hk hk1 (by omega)) (hpm1_dst.trans hp_src)
    have hlt_qp : (w.steps[q]'hq_lt).time.val < (w.steps[p]'hp_lt).time.val :=
      List.pairwise_iff_getElem.mp w.pairwise_time_lt q p hq_lt hp_lt (by omega)
    exact ⟨p, hp_lt, hp_gtl, hp_le2, hp_even, by omega⟩

/-- Complete entry excursion bound for arm `i` up to a step `p_leaf` reaching `arm i (i + 1)`. -/
private theorem spider_arm_excursion {v₀ : SpiderVertex 27}
    (w : DirTemporalWalk spiderSeqGraph27 v₀) {i : Fin 27}
    (hv₀ : ¬ onArm i v₀) {p_leaf : ℕ} (hp_leaf : p_leaf < w.steps.length)
    (hleaf_dst : (w.steps[p_leaf]'hp_leaf).dst = .arm i ⟨i.val + 1, by omega⟩) :
    ∃ p_enter, ∃ hp_e : p_enter < w.steps.length,
      p_enter ≤ p_leaf ∧
      (w.steps[p_enter]'hp_e).src = .center ∧
      (w.steps[p_enter]'hp_e).dst = .arm i ⟨0, by omega⟩ ∧
      (∀ p (hp : p < w.steps.length), p_enter ≤ p → p ≤ p_leaf → onArm i (w.steps[p]'hp).dst) ∧
      (∃ t_odd : ℕ, t_odd % 2 = 1 ∧
        (w.steps[p_enter]'hp_e).time.val + 1 + 2 * i.val ≤ t_odd ∧
        t_odd < (w.steps[p_leaf]'hp_leaf).time.val + 1) := by
  classical
  let S : Finset ℕ := (Finset.range (p_leaf + 1)).filter (fun p =>
    ∃ hp : p < w.steps.length, ¬ onArm i (w.steps[p]'hp).src)
  have h0_mem : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, by omega, ?_⟩
    rw [walk_step_zero_src w (by omega)]
    exact hv₀
  let p_enter := S.max' ⟨0, h0_mem⟩
  have hpe_mem := Finset.max'_mem S ⟨0, h0_mem⟩
  rw [Finset.mem_filter, Finset.mem_range] at hpe_mem
  obtain ⟨hpe_le, hpe_lt, hpe_src_not⟩ := hpe_mem
  have hstay : ∀ p (hp : p < w.steps.length), p_enter ≤ p → p ≤ p_leaf →
      onArm i (w.steps[p]'hp).dst := by
    intro p hp hp1 hp2
    rcases eq_or_lt_of_le hp2 with rfl | hlt
    · rw [hleaf_dst]; rfl
    · by_contra hnot
      have hch := List.isChain_iff_getElem.mp w.chain p (by omega)
      have hmem : p + 1 ∈ S := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, by omega, ?_⟩
        rw [← hch.1]; exact hnot
      have hle_max := Finset.le_max' S (p + 1) hmem
      omega
  have hpe_adj := spiderSeqGraph27_snapshot_le _ (w.active _ (List.getElem_mem hpe_lt))
  have ⟨hpe_src, hpe_dst⟩ :=
    spider_enter_arm hpe_adj hpe_src_not (hstay p_enter hpe_lt (le_refl _) (by omega))
  have hpe_lt_l : p_enter < p_leaf := by
    rcases eq_or_lt_of_le (by omega : p_enter ≤ p_leaf) with hEq | hlt
    · have h1 := congrArg TemporalStep.dst (list_getElem_eq hEq hpe_lt hp_leaf)
      rw [hpe_dst, hleaf_dst] at h1
      have hval := congrArg spiderDepth h1; dsimp [spiderDepth] at hval; omega
    · exact hlt
  have hact_l := w.active _ (List.getElem_mem hp_leaf)
  rw [hleaf_dst] at hact_l
  have hpl_src := spiderSeqGraph27_leaf_src hact_l
  have hch_l := List.isChain_iff_getElem.mp w.chain (p_leaf - 1) (by omega)
  have hpm1_dst : (w.steps[p_leaf - 1]'(by omega)).dst = .arm i ⟨i.val, by omega⟩ := by
    have heq : p_leaf - 1 + 1 = p_leaf := by omega
    have h1 : (w.steps[p_leaf - 1]'(by omega)).dst = (w.steps[p_leaf]'hp_leaf).src := by
      simpa only [heq] using hch_l.1
    exact h1.trans hpl_src
  obtain ⟨q, hq_lt, hq1, hq2, hq_odd, hq_ge⟩ :=
    spider_arm_down_bound w hpe_lt hpe_src hpe_dst i.val (le_refl _) (p_leaf - 1)
      (by omega) (by omega) (fun p hp hp1 hp2 => hstay p hp hp1 (by omega)) hpm1_dst
  have hlt_ql : (w.steps[q]'hq_lt).time.val < (w.steps[p_leaf]'hp_leaf).time.val :=
    List.pairwise_iff_getElem.mp w.pairwise_time_lt q p_leaf hq_lt hp_leaf (by omega)
  exact ⟨p_enter, hpe_lt, by omega, hpe_src, hpe_dst, hstay,
    (w.steps[q]'hq_lt).time.val + 1, hq_odd, hq_ge, by omega⟩

/-! ### Main Lower Bound and Case-2 Refutation -/

/-- **Lower bound on `spiderSeqGraph27`**: EVERY exploring walk `w` from EVERY starting vertex `v₀`
satisfies `1620 < w.length` (i.e., `4 * |E| < w.length`). -/
theorem spiderSeqGraph27_exploration_gt_four_edges (v₀ : SpiderVertex 27)
    (w : DirTemporalWalk spiderSeqGraph27 v₀) (hexp : w.Explores) :
    4 * (spiderSimpleGraph 27).edgeFinset.card < w.length := by
  classical
  rw [spiderSimpleGraph27_card_edges]
  let A : Finset (Fin 27) := Finset.univ.filter (fun i : Fin 27 => ¬ onArm i v₀)
  set m := A.card
  have hm26 : 26 ≤ m := by
    cases v₀ with
    | center =>
      have : A = Finset.univ := by ext i; simp [A, onArm]
      have : m = 27 := by dsimp [m]; rw [this, Finset.card_univ, Fintype.card_fin]
      omega
    | arm i₀ j₀ =>
      have : A = Finset.univ.erase i₀ := by
        ext i
        dsimp only [A]
        rw [Finset.mem_filter, Finset.mem_erase]
        simp [onArm, ne_comm]
      have : m = 26 := by
        dsimp [m]; rw [this, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ, Fintype.card_fin]
      omega
  have hm_le27 : m ≤ 27 := by
    have := Finset.card_le_univ A
    rw [Fintype.card_fin] at this
    exact this
  -- Every arm `i ∈ A` has its leaf visited as `dst` of some step in `w.steps`.
  have hex_leaf : ∀ i ∈ A,
      ∃ p, ∃ hp : p < w.steps.length, (w.steps[p]'hp).dst = .arm i ⟨i.val + 1, by omega⟩ := by
    intro i hi
    have hnot_v0 : ¬ onArm i v₀ := (Finset.mem_filter.mp hi).2
    have hne_v0 : (.arm i ⟨i.val + 1, by omega⟩ : SpiderVertex 27) ≠ v₀ :=
      fun hEq => hnot_v0 (by rw [← hEq]; rfl)
    rcases hexp (.arm i ⟨i.val + 1, by omega⟩) with hEq | ⟨s, hs, hsrc | hdst⟩
    · exact absurd hEq hne_v0
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
      have hk_ne0 : k ≠ 0 := by
        intro h0; subst h0
        exact hne_v0 (hsrc.symm.trans (walk_step_zero_src w hk))
      have hch := List.isChain_iff_getElem.mp w.chain (k - 1) (by omega)
      refine ⟨k - 1, by omega, ?_⟩
      have heq : k - 1 + 1 = k := by omega
      have h1 : (w.steps[k - 1]'(by omega)).dst = (w.steps[k]'hk).src := by
        simpa only [heq] using hch.1
      exact h1.trans hsrc
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
      exact ⟨k, hk, hdst⟩
  let idxLeaf : Fin 27 → ℕ := fun i =>
    if hi : i ∈ A then Nat.find (hex_leaf i hi) else 0
  have hidxLeaf_spec : ∀ i ∈ A,
      ∃ hp : idxLeaf i < w.steps.length,
        (w.steps[idxLeaf i]'hp).dst = .arm i ⟨i.val + 1, by omega⟩ := by
    intro i hi
    simp only [idxLeaf, dite_eq_left_of_eq_true (eq_true hi)]
    exact Nat.find_spec (hex_leaf i hi)
  have hidxLeaf_inj : Set.InjOn idxLeaf A := by
    intro i hi j hj hEq
    obtain ⟨hpi, hdi⟩ := hidxLeaf_spec i hi
    obtain ⟨hpj, hdj⟩ := hidxLeaf_spec j hj
    have h1 := congrArg TemporalStep.dst (list_getElem_eq hEq hpi hpj)
    rw [hdi, hdj] at h1
    injection h1
  -- Order `A` by strictly increasing `idxLeaf`.
  let I : Finset ℕ := A.image idxLeaf
  have hI_card : I.card = m := Finset.card_image_of_injOn hidxLeaf_inj
  let emb : Fin m ↪o ℕ := I.orderEmbOfFin hI_card
  have hex_armOf : ∀ s : Fin m, ∃ i ∈ A, idxLeaf i = emb s := by
    intro s
    exact Finset.mem_image.mp (Finset.orderEmbOfFin_mem I hI_card s)
  let armOf : Fin m → Fin 27 := fun s => (hex_armOf s).choose
  have harmOf_mem : ∀ s : Fin m, armOf s ∈ A := fun s => (hex_armOf s).choose_spec.1
  have harmOf_idx : ∀ s : Fin m, idxLeaf (armOf s) = emb s :=
    fun s => (hex_armOf s).choose_spec.2
  have harmOf_inj : Function.Injective armOf := by
    intro s₁ s₂ hEq
    exact emb.injective (by rw [← harmOf_idx s₁, ← harmOf_idx s₂, hEq])
  have harmOf_strict : ∀ s₁ s₂ : Fin m, s₁ < s₂ → idxLeaf (armOf s₁) < idxLeaf (armOf s₂) := by
    intro s₁ s₂ hlt
    rw [harmOf_idx s₁, harmOf_idx s₂]
    exact emb.strictMono hlt
  -- Totalized `ℕ`-indexed view `armOfN` for clean `Finset.range` sums without dependent proofs.
  let armOfN : ℕ → Fin 27 := fun s => if hs : s < m then armOf ⟨s, hs⟩ else ⟨0, by omega⟩
  have harmOfN_eq : ∀ (s : ℕ) (hs : s < m), armOfN s = armOf ⟨s, hs⟩ := fun s hs => by
    simp [armOfN, dite_eq_left_of_eq_true (eq_true hs)]
  -- For every `s` with `s + 1 < m`, there is an exit step strictly between `idxLeaf (armOf s)`
  -- and `idxLeaf (armOf (s + 1))`.
  have hex_ret : ∀ (s : ℕ) (hs : s + 1 < m),
      ∃ p, ∃ hp : p < w.steps.length,
        idxLeaf (armOfN s) < p ∧
        p < idxLeaf (armOfN (s + 1)) ∧
        ¬ onArm (armOfN s) (w.steps[p]'hp).dst := by
    intro s hs
    rw [harmOfN_eq s (by omega), harmOfN_eq (s + 1) hs]
    set i₁ := armOf ⟨s, by omega⟩
    set i₂ := armOf ⟨s + 1, hs⟩
    have hlt_s : idxLeaf i₁ < idxLeaf i₂ :=
      harmOf_strict ⟨s, by omega⟩ ⟨s + 1, hs⟩ (Fin.mk_lt_mk.mpr (by omega))
    obtain ⟨hp_next, hd_next⟩ := hidxLeaf_spec i₂ (harmOf_mem ⟨s + 1, hs⟩)
    have hne : i₂ ≠ i₁ :=
      fun h => by have := congrArg Fin.val (harmOf_inj h); dsimp at this; omega
    have hact_n := w.active _ (List.getElem_mem hp_next)
    rw [hd_next] at hact_n
    have hsrc_n := spiderSeqGraph27_leaf_src hact_n
    have hpos_l2 : 1 ≤ idxLeaf i₂ := by omega
    have hch := List.isChain_iff_getElem.mp w.chain (idxLeaf i₂ - 1) (by omega)
    have hpm1_dst : (w.steps[idxLeaf i₂ - 1]'(by omega)).dst = .arm i₂ ⟨i₂.val, by omega⟩ := by
      have heq : idxLeaf i₂ - 1 + 1 = idxLeaf i₂ := by omega
      have h1 : (w.steps[idxLeaf i₂ - 1]'(by omega)).dst = (w.steps[idxLeaf i₂]'hp_next).src := by
        simpa only [heq] using hch.1
      exact h1.trans hsrc_n
    have hgt1 : idxLeaf i₁ < idxLeaf i₂ - 1 := by
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hlt_s) with hEq | hlt
      · obtain ⟨hp1, hd1⟩ := hidxLeaf_spec i₁ (harmOf_mem ⟨s, by omega⟩)
        have h1 := congrArg TemporalStep.dst (list_getElem_eq hEq hp1 (by omega))
        rw [hd1, hpm1_dst] at h1
        injection h1 with hi
        exact absurd hi.symm hne
      · exact hlt
    refine ⟨idxLeaf i₂ - 1, by omega, hgt1, by omega, ?_⟩
    rw [hpm1_dst]
    exact hne
  let pRet : ∀ (s : ℕ), s + 1 < m → ℕ := fun s hs => Nat.find (hex_ret s hs)
  have hpRet_props : ∀ (s : ℕ) (hs : s + 1 < m),
      ∃ hp : pRet s hs < w.steps.length,
        idxLeaf (armOfN s) < pRet s hs ∧
        pRet s hs < idxLeaf (armOfN (s + 1)) ∧
        (w.steps[pRet s hs]'hp).src = .arm (armOfN s) ⟨0, by omega⟩ ∧
        (w.steps[pRet s hs]'hp).dst = .center ∧
        ((w.steps[pRet s hs]'hp).time.val + 1) % 27 = (4 * (armOfN s).val + 4) % 27 ∧
        (∀ p (hp' : p < w.steps.length),
          idxLeaf (armOfN s) ≤ p → p < pRet s hs →
            onArm (armOfN s) (w.steps[p]'hp').dst) := by
    intro s hs
    set i := armOfN s
    have hi_mem : i ∈ A := by
      dsimp only [i]; rw [harmOfN_eq s (by omega)]; exact harmOf_mem ⟨s, by omega⟩
    obtain ⟨hp, hgt, hlt, hnot⟩ := Nat.find_spec (hex_ret s hs)
    change pRet s hs < w.steps.length at hp
    change idxLeaf i < pRet s hs at hgt
    change pRet s hs < idxLeaf (armOfN (s + 1)) at hlt
    change ¬ onArm i (w.steps[pRet s hs]'hp).dst at hnot
    have hstay_ret : ∀ p (hp' : p < w.steps.length),
        idxLeaf i ≤ p → p < pRet s hs → onArm i (w.steps[p]'hp').dst := by
      intro p hp' hp1 hp2
      rcases eq_or_lt_of_le hp1 with rfl | hgtl
      · obtain ⟨_, hdi⟩ := hidxLeaf_spec i hi_mem
        rw [hdi]; rfl
      · by_contra hn
        exact absurd ⟨hp', hgtl, lt_trans hp2 hlt, hn⟩ (Nat.find_min (hex_ret s hs) hp2)
    have hch := List.isChain_iff_getElem.mp w.chain (pRet s hs - 1) (by omega)
    have hsrc_on : onArm i (w.steps[pRet s hs]'hp).src := by
      have heq : pRet s hs - 1 + 1 = pRet s hs := by omega
      have h1 : (w.steps[pRet s hs - 1]'(by omega)).dst = (w.steps[pRet s hs]'hp).src := by
        simpa only [heq] using hch.1
      rw [← h1]
      exact hstay_ret (pRet s hs - 1) (by omega) (by omega) (by omega)
    have hadj := spiderSeqGraph27_snapshot_le _ (w.active _ (List.getElem_mem hp))
    have ⟨hsrc, hdst⟩ := spider_exit_arm hadj hsrc_on hnot
    have hmod : ((w.steps[pRet s hs]'hp).time.val + 1) % 27 = (4 * i.val + 4) % 27 := by
      have hact := w.active _ (List.getElem_mem hp)
      rw [hsrc, hdst] at hact
      exact hact.2
    exact ⟨hp, hgt, hlt, hsrc, hdst, hmod, hstay_ret⟩
  let tRet : ∀ (s : ℕ), s + 1 < m → ℕ := fun s hs =>
    (w.steps[pRet s hs]'(hpRet_props s hs).choose).time.val + 1
  -- Base bound for `s = 0`.
  have htRet_zero : 4 * ((armOfN 0).val + 2) - 3 ≤ tRet 0 (by omega) := by
    set i := armOfN 0
    have hi_mem : i ∈ A := by
      dsimp only [i]; rw [harmOfN_eq 0 (by omega)]; exact harmOf_mem ⟨0, by omega⟩
    obtain ⟨hpl, hdl⟩ := hidxLeaf_spec i hi_mem
    obtain ⟨p_e, hpe, _, _, _, _, t_odd, ht_odd, ht_ge, ht_lt⟩ :=
      spider_arm_excursion w (Finset.mem_filter.mp hi_mem).2 hpl hdl
    obtain ⟨hpr, hgt, _, hsrc_r, _, _, hstay_r⟩ := hpRet_props 0 (by omega)
    have hpm1_dst : (w.steps[pRet 0 (by omega) - 1]'(by omega)).dst = .arm i ⟨0, by omega⟩ := by
      have hch := List.isChain_iff_getElem.mp w.chain (pRet 0 (by omega) - 1) (by omega)
      have heq : pRet 0 (by omega) - 1 + 1 = pRet 0 (by omega) := by omega
      have h1 : (w.steps[pRet 0 (by omega) - 1]'(by omega)).dst =
          (w.steps[pRet 0 (by omega)]'hpr).src := by simpa only [heq] using hch.1
      exact h1.trans hsrc_r
    have hpm1_gtl : idxLeaf i < pRet 0 (by omega) - 1 := by
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hgt) with hEq | hlt
      · have h1 := congrArg TemporalStep.dst (list_getElem_eq hEq hpl (by omega))
        rw [hdl, hpm1_dst] at h1
        have hval := congrArg spiderDepth h1; dsimp [spiderDepth] at hval; omega
      · exact hlt
    obtain ⟨q, hq_lt, _, hq_le, _, hq_ge⟩ :=
      spider_arm_up_bound w hpl hdl ht_odd ht_lt i.val (le_refl _) (pRet 0 (by omega) - 1)
        hpm1_gtl (by omega) (fun p hp hp1 hp2 => hstay_r p hp hp1 (by omega))
        (by simpa [Nat.sub_self] using hpm1_dst)
    have hlt_qr : (w.steps[q]'hq_lt).time.val < (w.steps[pRet 0 (by omega)]'hpr).time.val :=
      List.pairwise_iff_getElem.mp w.pairwise_time_lt q (pRet 0 (by omega)) hq_lt hpr (by omega)
    dsimp only [tRet]
    omega
  -- Transition bound from `s` to `s + 1` with modulo-27 cancellation bonus.
  have htRet_step : ∀ (s : ℕ) (hs : s + 2 < m),
      tRet s (by omega) + (4 * ((armOfN (s + 1)).val + 2) - 3) +
        (26 - (4 * (armOfN s).val + 4) % 27) ≤ tRet (s + 1) hs := by
    intro s hs
    set i₁ := armOfN s
    set i₂ := armOfN (s + 1)
    have hi₂_mem : i₂ ∈ A := by
      dsimp only [i₂]; rw [harmOfN_eq (s + 1) (by omega)]; exact harmOf_mem ⟨s + 1, by omega⟩
    obtain ⟨hpr1, _, hlt_r1_l2, _, hdst_r1, hmod1, _⟩ := hpRet_props s (by omega)
    obtain ⟨hpl2, hdl2⟩ := hidxLeaf_spec i₂ hi₂_mem
    obtain ⟨p_e, hpe, hpe_le, _, _, hstay_e, t_odd, ht_odd, ht_ge, ht_lt⟩ :=
      spider_arm_excursion w (Finset.mem_filter.mp hi₂_mem).2 hpl2 hdl2
    have hr1_lt_pe : pRet s (by omega) < p_e := by
      by_contra hle
      have hnot_on : ¬ onArm i₂ (w.steps[pRet s (by omega)]'hpr1).dst := by
        rw [hdst_r1]; exact id
      change pRet s (by omega) < idxLeaf i₂ at hlt_r1_l2
      exact hnot_on (hstay_e (pRet s (by omega)) hpr1 (by omega) (by omega))
    have ht_r1_lt_pe :
        (w.steps[pRet s (by omega)]'hpr1).time.val < (w.steps[p_e]'hpe).time.val :=
      List.pairwise_iff_getElem.mp w.pairwise_time_lt (pRet s (by omega)) p_e hpr1 hpe hr1_lt_pe
    obtain ⟨hpr2, hgt2, _, hsrc_r2, _, hmod2, hstay_r2⟩ := hpRet_props (s + 1) hs
    have hpm1_dst : (w.steps[pRet (s + 1) hs - 1]'(by omega)).dst = .arm i₂ ⟨0, by omega⟩ := by
      have hch := List.isChain_iff_getElem.mp w.chain (pRet (s + 1) hs - 1) (by omega)
      have heq : pRet (s + 1) hs - 1 + 1 = pRet (s + 1) hs := by omega
      have h1 : (w.steps[pRet (s + 1) hs - 1]'(by omega)).dst =
          (w.steps[pRet (s + 1) hs]'hpr2).src := by simpa only [heq] using hch.1
      exact h1.trans hsrc_r2
    have hpm1_gtl : idxLeaf i₂ < pRet (s + 1) hs - 1 := by
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hgt2) with hEq | hlt
      · have h1 := congrArg TemporalStep.dst (list_getElem_eq hEq hpl2 (by omega))
        rw [hdl2, hpm1_dst] at h1
        have hval := congrArg spiderDepth h1; dsimp [spiderDepth] at hval; omega
      · exact hlt
    obtain ⟨q, hq_lt, _, hq_le, _, hq_ge⟩ :=
      spider_arm_up_bound w hpl2 hdl2 ht_odd ht_lt i₂.val (le_refl _) (pRet (s + 1) hs - 1)
        hpm1_gtl (by omega) (fun p hp hp1 hp2 => hstay_r2 p hp hp1 (by omega))
        (by simpa [Nat.sub_self] using hpm1_dst)
    have hlt_qr2 : (w.steps[q]'hq_lt).time.val < (w.steps[pRet (s + 1) hs]'hpr2).time.val :=
      List.pairwise_iff_getElem.mp w.pairwise_time_lt q (pRet (s + 1) hs) hq_lt hpr2 (by omega)
    have hbase : tRet s (by omega) + (4 * i₂.val + 5) ≤ tRet (s + 1) hs := by
      dsimp only [tRet]; omega
    let M := tRet (s + 1) hs - (tRet s (by omega) + (4 * i₂.val + 5))
    have ht2_eq : tRet (s + 1) hs = (M + tRet s (by omega) + 1) + (4 * i₂.val + 4) := by omega
    have hmod_cancel : (M + tRet s (by omega) + 1) % 27 = 0 := by
      have h1 : tRet (s + 1) hs % 27 = (4 * i₂.val + 4) % 27 := hmod2
      rw [ht2_eq] at h1
      omega
    have hmod_r1 : tRet s (by omega) % 27 = (4 * i₁.val + 4) % 27 := hmod1
    have hM_ge : 26 - (4 * i₁.val + 4) % 27 ≤ M := by omega
    omega
  -- Telescope from `0` to `m - 2`.
  have htele : ∀ (k : ℕ) (hk : k + 1 < m),
      (∑ s ∈ Finset.range (k + 1), (4 * ((armOfN s).val + 2) - 3)) +
      (∑ s ∈ Finset.range k, (26 - (4 * (armOfN s).val + 4) % 27)) ≤ tRet k hk := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.sum_range_zero, Nat.add_zero]
      simpa using htRet_zero
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hstep := htRet_step k hk
      rw [Finset.sum_range_succ (f := fun s => 4 * ((armOfN s).val + 2) - 3) (k + 1),
        Finset.sum_range_succ (f := fun s => 26 - (4 * (armOfN s).val + 4) % 27) k]
      omega
  -- Final arm `s = m - 1`.
  have hlast_arm :
      tRet (m - 2) (by omega) + (2 * ((armOfN (m - 1)).val + 2) - 2) ≤ w.length := by
    set i_last := armOfN (m - 1)
    have hlast_mem : i_last ∈ A := by
      dsimp only [i_last]; rw [harmOfN_eq (m - 1) (by omega)]; exact harmOf_mem ⟨m - 1, by omega⟩
    obtain ⟨hpr, _, hlt_r_l, _, hdst_r, _, _⟩ := hpRet_props (m - 2) (by omega)
    obtain ⟨hpl, hdl⟩ := hidxLeaf_spec i_last hlast_mem
    obtain ⟨p_e, hpe, _, _, _, hstay_e, t_odd, _, ht_ge, ht_lt⟩ :=
      spider_arm_excursion w (Finset.mem_filter.mp hlast_mem).2 hpl hdl
    have hr_lt_pe : pRet (m - 2) (by omega) < p_e := by
      by_contra hle
      have hnot_on : ¬ onArm i_last (w.steps[pRet (m - 2) (by omega)]'hpr).dst := by
        rw [hdst_r]; exact id
      have hidx_eq : m - 2 + 1 = m - 1 := by omega
      have hlt' : pRet (m - 2) (by omega) < idxLeaf i_last := by
        simpa only [i_last, hidx_eq] using hlt_r_l
      exact hnot_on (hstay_e (pRet (m - 2) (by omega)) hpr (by omega) (by omega))
    have ht_lt_pe :
        (w.steps[pRet (m - 2) (by omega)]'hpr).time.val < (w.steps[p_e]'hpe).time.val :=
      List.pairwise_iff_getElem.mp w.pairwise_time_lt (pRet (m - 2) (by omega)) p_e hpr hpe hr_lt_pe
    have hle_w := w.time_succ_le_length (List.getElem_mem hpl)
    dsimp only [tRet]
    omega
  have htele_top := htele (m - 2) (by omega)
  -- Modulo-27 bonus sum: at least `24 * 23 / 2 = 276`.
  let modVal : Fin (m - 2) → ℕ := fun s => 26 - (4 * (armOfN s.val).val + 4) % 27
  have hmodVal_inj : Function.Injective modVal := by
    intro s₁ s₂ hEq
    dsimp only [modVal] at hEq
    have hlt1 : (4 * (armOfN s₁.val).val + 4) % 27 < 27 := Nat.mod_lt _ (by omega)
    have hlt2 : (4 * (armOfN s₂.val).val + 4) % 27 < 27 := Nat.mod_lt _ (by omega)
    have heq_mod : centerPerm27 (armOfN s₁.val) = centerPerm27 (armOfN s₂.val) :=
      Fin.ext (by rw [centerPerm27_val, centerPerm27_val]; omega)
    have heq_armN := centerPerm27.injective heq_mod
    rw [harmOfN_eq s₁.val (by omega), harmOfN_eq s₂.val (by omega)] at heq_armN
    exact Fin.ext (by simpa using congrArg Fin.val (harmOf_inj heq_armN))
  have hbonus_ge : 276 ≤ ∑ s ∈ Finset.range (m - 2), (26 - (4 * (armOfN s).val + 4) % 27) := by
    have hsum_eq : (∑ s ∈ Finset.range (m - 2), (26 - (4 * (armOfN s).val + 4) % 27)) =
        ∑ x ∈ Finset.univ.image modVal, x := by
      rw [Finset.sum_image (fun a _ b _ h => hmodVal_inj h),
        Fin.sum_univ_eq_sum_range (fun s => 26 - (4 * (armOfN s).val + 4) % 27)]
    rw [hsum_eq]
    have hcard_img : (Finset.univ.image modVal).card = m - 2 := by
      rw [Finset.card_image_of_injective _ hmodVal_inj, Finset.card_univ, Fintype.card_fin]
    have hbd := card_mul_pred_le_two_mul_sum (m - 2) (Finset.univ.image modVal) hcard_img
    have h24 : 24 * 23 ≤ (m - 2) * (m - 2 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  -- Total arm-length sum: `∑_{i : Fin 27} 4 * (i.val + 2) = 1620`.
  have htotal_arms : (∑ i : Fin 27, 4 * (i.val + 2)) = 1620 := by decide
  have hA_sum : 1508 ≤ ∑ i ∈ A, 4 * (i.val + 2) := by
    have hcompl : (Finset.univ \ A).card ≤ 1 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    have hcompl_sum : ∑ i ∈ Finset.univ \ A, 4 * (i.val + 2) ≤ 112 := by
      calc
        ∑ i ∈ Finset.univ \ A, 4 * (i.val + 2)
          ≤ ∑ _i ∈ Finset.univ \ A, 112 := Finset.sum_le_sum fun i _ => by have := i.isLt; omega
        _ = (Finset.univ \ A).card * 112 := by simp
        _ ≤ 1 * 112 := Nat.mul_le_mul_right 112 hcompl
        _ = 112 := by omega
    have hsplit := Finset.sum_sdiff (f := fun i : Fin 27 => 4 * (i.val + 2)) (Finset.subset_univ A)
    omega
  have harmOf_sum : ∑ s ∈ Finset.range m, 4 * ((armOfN s).val + 2) =
      ∑ i ∈ A, 4 * (i.val + 2) := by
    have himg : Finset.univ.image armOf = A := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨s, _, rfl⟩ := hx
        exact harmOf_mem s
      · rw [Finset.card_image_of_injective _ harmOf_inj, Finset.card_univ, Fintype.card_fin]
    rw [← himg, Finset.sum_image (fun a _ b _ h => harmOf_inj h),
      ← Fin.sum_univ_eq_sum_range (fun s => 4 * ((armOfN s).val + 2))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [harmOfN_eq s.val s.isLt]
  have hsplit_last :
      (∑ s ∈ Finset.range (m - 1), 4 * ((armOfN s).val + 2)) +
        4 * ((armOfN (m - 1)).val + 2) = ∑ i ∈ A, 4 * (i.val + 2) := by
    rw [← harmOf_sum]
    have hm_eq : m = (m - 1) + 1 := by omega
    conv_rhs => rw [hm_eq, Finset.sum_range_succ]
  have hsub3 :
      (∑ s ∈ Finset.range (m - 1), 4 * ((armOfN s).val + 2)) ≤
        (∑ s ∈ Finset.range (m - 1), (4 * ((armOfN s).val + 2) - 3)) + 3 * (m - 1) := by
    have haux : ∀ k : ℕ,
        (∑ s ∈ Finset.range k, 4 * ((armOfN s).val + 2)) ≤
          (∑ s ∈ Finset.range k, (4 * ((armOfN s).val + 2) - 3)) + 3 * k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        omega
    exact haux (m - 1)
  have hlast_le : (armOfN (m - 1)).val + 2 ≤ 28 := by
    have := (armOfN (m - 1)).isLt; omega
  have hm1_eq : m - 2 + 1 = m - 1 := by omega
  have htele_top' :
      (∑ s ∈ Finset.range (m - 1), (4 * ((armOfN s).val + 2) - 3)) +
      (∑ s ∈ Finset.range (m - 2), (26 - (4 * (armOfN s).val + 4) % 27)) ≤
        tRet (m - 2) (by omega) := by
    simpa only [hm1_eq] using htele_top
  omega

/-- **Case-2 Refutation of the Section 4.2 Theorem (`4 * |E|` exploration claim)**:
There exists a finite, connected, loopless, symmetric sequential connection graph `G` with nonempty
snapshots (which is explorable from every starting vertex within its lifetime) such that for EVERY
starting vertex `v`, EVERY exploring directed temporal walk has length strictly greater than
`4 * |E|` (`2 * ∑_v Δ(v)`). -/
theorem sequential_connection_four_edges_refuted :
    ∃ G : DirTemporalGraph (SpiderVertex 27),
      G.HasNonemptySnapshots ∧
      G.IsSymmetric ∧
      G.IsLoopless ∧
      G.underlyingSimpleGraph.Connected ∧
      IsSequentialConnectionGraph G ∧
      4 * G.underlyingSimpleGraph.edgeSet.ncard ≤ G.lifetime ∧
      (∀ v : SpiderVertex 27, ∃ w : DirTemporalWalk G v, w.Explores) ∧
      ∀ (v : SpiderVertex 27) (w : DirTemporalWalk G v),
        w.Explores → 4 * G.underlyingSimpleGraph.edgeSet.ncard < w.length := by
  have hbasic := spiderSeqGraph27_basic
  have hcard : spiderSeqGraph27.underlyingSimpleGraph.edgeSet.ncard = 405 := by
    rw [hbasic.2.2.2, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      spiderSimpleGraph27_card_edges]
  refine ⟨spiderSeqGraph27, hbasic.2.2.1, hbasic.1, hbasic.2.1,
    by rw [hbasic.2.2.2]; exact spiderSimpleGraph27_isTree.connected,
    spiderSeqGraph27_isSequentialConnectionGraph,
    by rw [hcard]; decide,
    fun v => by obtain ⟨w, hexp, _⟩ := spiderSeqGraph27_explorable v; exact ⟨w, hexp⟩,
    fun v w hexp => by
      rw [hcard, ← spiderSimpleGraph27_card_edges]
      exact spiderSeqGraph27_exploration_gt_four_edges v w hexp⟩

end

end Papers.arxiv_2505_14046
