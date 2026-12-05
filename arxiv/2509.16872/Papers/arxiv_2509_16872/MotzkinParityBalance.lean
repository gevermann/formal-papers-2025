module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saintan Wu, Sen-Peng Eu, Kuo-Han Ku,
   Yu-Sheng Shih, "Combinatorial proofs of Petrie Pieri rule and Plethystic Pieri rule",
   arXiv:2509.16872, https://arxiv.org/abs/2509.16872v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16872.CyclePetrieMotzkin

/-!
# Red--Blue Motzkin Lattice-Point Parity Balance

Proves that for any Motzkin path from `0` to `0` satisfying the red--blue rule (`IsRedBlue`),
the integer lattice points strictly below the path have equally many even and odd coordinate sums
(`card_even_latticePointsBelow_eq_card_odd`), via top-plateau flattening and peak-flipping
induction on the number of underlying lattice points.

## Main declarations

* `latticePointsBelow`, `mem_latticePointsBelow`, `card_latticePointsBelow`.
* `card_even_latticePointsBelow_eq_card_odd`.

## Source correspondence

Source: `Rev1-Petri.tex` (`arXiv:2509.16872v2`):
* `\label{prop:MotzkinParity}` (§6.1, `L1958`): `latticePointsBelow`,
  `card_even_latticePointsBelow_eq_card_odd`.
-/

public section

namespace Papers.arxiv_2509_16872

open Finset Combinatorics

section LatticePointParity
/-! ### 1. Red--Blue Motzkin Lattice-Point Parity Balance -/

/-- Integer lattice points `(x, y)` strictly below a Motzkin path `ω` (`0 ≤ y < ω.height x`). -/
def latticePointsBelow {p j l : ℕ} (ω : MotzkinPath p j l) : Finset (Fin (p + 1) × ℕ) :=
  (univ : Finset (Fin (p + 1))).biUnion fun x ↦
    (Finset.range (ω.height x)).map ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩

/-- Definitional expansion of `latticePointsBelow`. -/
theorem latticePointsBelow_def {p j l : ℕ} (ω : MotzkinPath p j l) :
    latticePointsBelow ω =
      (univ : Finset (Fin (p + 1))).biUnion fun x ↦
        (Finset.range (ω.height x)).map ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩ :=
  (rfl)

/-- Membership in `latticePointsBelow ω`. -/
@[simp, grind =]
theorem mem_latticePointsBelow {p j l : ℕ} (ω : MotzkinPath p j l) (pt : Fin (p + 1) × ℕ) :
    pt ∈ latticePointsBelow ω ↔ pt.2 < ω.height pt.1 := by
  rcases pt with ⟨x, y⟩
  simp only [latticePointsBelow_def, mem_biUnion, mem_univ, true_and, mem_map, mem_range]
  exact ⟨fun ⟨_, _, hy', heq⟩ ↦ by cases heq; exact hy', fun hy ↦ ⟨x, y, hy, rfl⟩⟩

/-- Cardinality of `latticePointsBelow ω` is the sum of heights. -/
theorem card_latticePointsBelow {p j l : ℕ} (ω : MotzkinPath p j l) :
    #(latticePointsBelow ω) = ∑ x : Fin (p + 1), ω.height x := by
  rw [latticePointsBelow_def, card_biUnion]
  · simp
  · intro x _ x' _ hne
    change Disjoint _ _; rw [disjoint_left]; intro pt h1 h2
    simp only [mem_map, mem_range] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2'⟩ := h2
    exact hne (Prod.mk.inj h2').1.symm

private def motzkinOfSteps :
    ∀ (p j l : ℕ) (s : Fin p → MotzkinStep) (h : Fin (p + 1) → ℕ),
      h 0 = j → h (Fin.last p) = l →
      (∀ t : Fin p, (s t).nextHeight? (h t.castSucc) = some (h t.succ)) →
      MotzkinPath p j l
  | 0, j, l, _, h, h0, hl, _ => by
    have hjl : j = l := h0.symm.trans hl; subst hjl; exact MotzkinPath.nil j
  | p + 1, j, l, s, h, h0, hl, hstep =>
    MotzkinPath.cons (s 0) (h0 ▸ hstep 0)
      (motzkinOfSteps p (h (Fin.succ 0)) l (fun t ↦ s t.succ) (fun x ↦ h x.succ)
        rfl hl (fun t ↦ hstep t.succ))

private theorem step_motzkinOfSteps :
    ∀ (p j l : ℕ) (s : Fin p → MotzkinStep) (h : Fin (p + 1) → ℕ)
      (h0 : h 0 = j) (hl : h (Fin.last p) = l)
      (hstep : ∀ t : Fin p, (s t).nextHeight? (h t.castSucc) = some (h t.succ))
      (t : Fin p),
      (motzkinOfSteps p j l s h h0 hl hstep).step t = s t
  | 0, _, _, _, _, _, _, _, t => t.elim0
  | p + 1, _, l, s, h, _, hl, hstep, t => by
    refine Fin.cases (by dsimp only [motzkinOfSteps]; rw [MotzkinPath.step_cons_zero])
      (fun t' ↦ ?_) t
    dsimp only [motzkinOfSteps]; rw [MotzkinPath.step_cons_succ]
    exact step_motzkinOfSteps p (h (Fin.succ 0)) l (fun u ↦ s u.succ) (fun x ↦ h x.succ)
      rfl hl (fun u ↦ hstep u.succ) t'

private theorem height_motzkinOfSteps :
    ∀ (p j l : ℕ) (s : Fin p → MotzkinStep) (h : Fin (p + 1) → ℕ)
      (h0 : h 0 = j) (hl : h (Fin.last p) = l)
      (hstep : ∀ t : Fin p, (s t).nextHeight? (h t.castSucc) = some (h t.succ))
      (x : Fin (p + 1)),
      (motzkinOfSteps p j l s h h0 hl hstep).height x = h x
  | 0, j, l, _, h, h0, hl, _, x => by
    rw [Fin.eq_zero x]; have hjl : j = l := h0.symm.trans hl; subst hjl; simp [motzkinOfSteps, h0]
  | p + 1, _, l, s, h, h0, hl, hstep, x => by
    refine Fin.cases (by dsimp only [motzkinOfSteps]; rw [MotzkinPath.height_cons_zero, h0])
      (fun x' ↦ ?_) x
    dsimp only [motzkinOfSteps]; rw [MotzkinPath.height_cons_succ]
    exact height_motzkinOfSteps p (h (Fin.succ 0)) l (fun u ↦ s u.succ) (fun y ↦ h y.succ)
      rfl hl (fun u ↦ hstep u.succ) x'

private theorem height_step_relation {p j l : ℕ} (ω : MotzkinPath p j l) (t : Fin p) :
    (ω.step t = .up → ω.height t.succ = ω.height t.castSucc + 1) ∧
    (ω.step t = .level → ω.height t.succ = ω.height t.castSucc) ∧
    (ω.step t = .down → ω.height t.castSucc = ω.height t.succ + 1) := by
  have hn := ω.nextHeight?_height_castSucc t
  cases hs : ω.step t
  · rw [hs, MotzkinStep.nextHeight?_up, Option.some.injEq] at hn
    exact ⟨fun _ ↦ hn.symm, by simp, by simp⟩
  · rw [hs, MotzkinStep.nextHeight?_level, Option.some.injEq] at hn
    exact ⟨by simp, fun _ ↦ hn.symm, by simp⟩
  · rw [hs, MotzkinStep.nextHeight?_down] at hn
    by_cases h0 : ω.height t.castSucc = 0
    · simp [h0] at hn
    · rw [ite_eq_right h0, Option.some.injEq] at hn; exact ⟨by simp, by simp, fun _ ↦ by omega⟩

private theorem card_filter_lt_succ' {p : ℕ} (P : Fin p → Prop) [DecidablePred P] {k : ℕ}
    (hk : k < p) :
    #(univ.filter fun t : Fin p ↦ t.1 < k + 1 ∧ P t) =
      #(univ.filter fun t : Fin p ↦ t.1 < k ∧ P t) + if P ⟨k, hk⟩ then 1 else 0 := by
  let t₀ : Fin p := ⟨k, hk⟩
  let S := univ.filter fun t : Fin p ↦ t.1 < k ∧ P t
  by_cases hP : P t₀
  · have hset : (univ.filter fun t : Fin p ↦ t.1 < k + 1 ∧ P t) = insert t₀ S := by
      ext t; simp only [mem_filter, mem_univ, true_and, mem_insert, S]
      exact ⟨fun ⟨ht, hp⟩ ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht)).elim
          (fun h ↦ Or.inr ⟨h, hp⟩) (fun h ↦ Or.inl (Fin.ext h)),
        fun h ↦ h.elim (fun he ↦ he ▸ ⟨Nat.lt_succ_self k, hP⟩)
          (fun ⟨ht, hp⟩ ↦ ⟨Nat.lt_succ_of_lt ht, hp⟩)⟩
    rw [hset, card_insert_of_notMem (by simp [S, t₀]), ite_eq_left hP]
  · have hset : (univ.filter fun t : Fin p ↦ t.1 < k + 1 ∧ P t) = S := by
      ext t; simp only [mem_filter, mem_univ, true_and, S]
      refine ⟨fun ⟨ht, hp⟩ ↦ ⟨?_, hp⟩, fun ⟨ht, hp⟩ ↦ ⟨Nat.lt_succ_of_lt ht, hp⟩⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with h | h
      · exact h
      · exact False.elim (hP (by convert hp; exact Fin.ext h.symm))
    rw [hset, ite_eq_right hP, add_zero]

private theorem sum_step_parities {p : ℕ} (ω : MotzkinPath p 0 0) (k : Fin (p + 1)) :
    #(univ.filter fun t : Fin p ↦
        t.1 < k.1 ∧ ω.step t = .up ∧ Even (levelPrefixCount ω (t.1 + 1))) +
      #(univ.filter fun t : Fin p ↦
        t.1 < k.1 ∧ ω.step t = .up ∧ Odd (levelPrefixCount ω (t.1 + 1))) =
    ω.height k +
      #(univ.filter fun t : Fin p ↦
        t.1 < k.1 ∧ ω.step t = .down ∧ Even (levelPrefixCount ω (t.1 + 1))) +
      #(univ.filter fun t : Fin p ↦
        t.1 < k.1 ∧ ω.step t = .down ∧ Odd (levelPrefixCount ω (t.1 + 1))) := by
  have hbal : ∀ m : ℕ, (hm : m ≤ p) →
      #(univ.filter fun t : Fin p ↦ t.1 < m ∧ ω.step t = .up) =
        ω.height ⟨m, by omega⟩ + #(univ.filter fun t : Fin p ↦ t.1 < m ∧ ω.step t = .down) := by
    intro m; induction m with
    | zero => intro _; simp [show (⟨0, _⟩ : Fin (p + 1)) = 0 from rfl, ω.height_zero]
    | succ m ih =>
      intro hm; have ihm := ih (by omega)
      rw [card_filter_lt_succ' _ hm, card_filter_lt_succ' _ hm]
      have hrel := height_step_relation ω ⟨m, hm⟩
      have hcs : (⟨m, hm⟩ : Fin p).castSucc = ⟨m, by omega⟩ := rfl
      have hsc : (⟨m, hm⟩ : Fin p).succ = ⟨m + 1, by omega⟩ := rfl
      rw [hcs, hsc] at hrel
      cases hs : ω.step ⟨m, hm⟩
      · have := hrel.1 hs; simp only [reduceCtorEq, ite_true, ite_false]; omega
      · have := hrel.2.1 hs; simp only [reduceCtorEq, ite_false]; omega
      · have := hrel.2.2 hs; simp only [reduceCtorEq, ite_true, ite_false]; omega
  have hsplit (s : MotzkinStep) :
      #(univ.filter fun t : Fin p ↦ t.1 < k.1 ∧ ω.step t = s) =
        #(univ.filter fun t : Fin p ↦
            t.1 < k.1 ∧ ω.step t = s ∧ Even (levelPrefixCount ω (t.1 + 1))) +
          #(univ.filter fun t : Fin p ↦
            t.1 < k.1 ∧ ω.step t = s ∧ Odd (levelPrefixCount ω (t.1 + 1))) := by
    have hdisj : Disjoint
        (univ.filter fun t : Fin p ↦
          t.1 < k.1 ∧ ω.step t = s ∧ Even (levelPrefixCount ω (t.1 + 1)))
        (univ.filter fun t : Fin p ↦
          t.1 < k.1 ∧ ω.step t = s ∧ Odd (levelPrefixCount ω (t.1 + 1))) := by
      rw [disjoint_filter]; intro t _ ⟨_, _, he⟩ ⟨_, _, ho⟩
      exact Nat.not_odd_iff_even.mpr he ho
    rw [← card_union_of_disjoint hdisj]; congr 1; ext t
    simp only [mem_filter, mem_univ, true_and, mem_union]
    exact ⟨fun ⟨ht, hs⟩ ↦ (Nat.even_or_odd (levelPrefixCount ω (t.1 + 1))).elim
        (fun he ↦ Or.inl ⟨ht, hs, he⟩) (fun ho ↦ Or.inr ⟨ht, hs, ho⟩),
      fun h ↦ h.elim (fun ⟨ht, hs, _⟩ ↦ ⟨ht, hs⟩) (fun ⟨ht, hs, _⟩ ↦ ⟨ht, hs⟩)⟩
  have hk := hbal k.1 (Nat.lt_succ_iff.mp k.isLt)
  rw [Fin.eta, hsplit .up, hsplit .down] at hk; omega

private theorem exists_top_plateau {p : ℕ} (ω : MotzkinPath p 0 0)
    (hne : ∃ x : Fin (p + 1), 0 < ω.height x) :
    ∃ (u d : Fin p), u < d ∧ ω.step u = .up ∧ ω.step d = .down ∧
      (∀ t : Fin p, u < t → t < d → ω.step t = .level) ∧
      (∀ x : Fin (p + 1), u.1 < x.1 → x.1 ≤ d.1 → ω.height x = ω.height u.succ) := by
  let M := univ.sup ω.height
  have hM_le : ∀ x : Fin (p + 1), ω.height x ≤ M := fun x ↦ le_sup (mem_univ x)
  obtain ⟨x₀, hx₀⟩ := hne
  have hM_pos : 0 < M := lt_of_lt_of_le hx₀ (hM_le x₀)
  let U : Finset (Fin p) := univ.filter fun u ↦ ω.step u = .up ∧ ω.height u.succ = M
  have hU_ne : U.Nonempty := by
    obtain ⟨xm, _, hxm⟩ := exists_mem_eq_sup univ univ_nonempty ω.height
    change M = ω.height xm at hxm
    have hxm_pos : 0 < xm.1 := by
      by_contra h0
      have hxm0 : xm = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
      rw [hxm0, ω.height_zero] at hxm; omega
    have hprev : ∀ k : ℕ, (hk : k ≤ p) → ω.height ⟨k, by omega⟩ = M → 0 < k →
        ∃ t : Fin p, t.1 < k ∧ ω.step t = .up ∧ ω.height t.succ = M := by
      intro k; induction k with
      | zero => intro _ _ hk0; omega
      | succ k ih =>
        intro hk hMk _
        let tk : Fin p := ⟨k, hk⟩
        have hrel := height_step_relation ω tk
        have hcs : tk.castSucc = ⟨k, by omega⟩ := rfl
        have hsc : tk.succ = ⟨k + 1, by omega⟩ := rfl
        rw [hcs, hsc] at hrel
        cases hs : ω.step tk
        · exact ⟨tk, Nat.lt_succ_self k, hs, hMk⟩
        · have hkM : ω.height ⟨k, by omega⟩ = M := (hrel.2.1 hs).symm.trans hMk
          have hk_pos : 0 < k := by
            by_contra hk0
            have h0eq : (⟨k, by omega⟩ : Fin (p + 1)) = 0 := Fin.ext (Nat.eq_zero_of_not_pos hk0)
            rw [h0eq, ω.height_zero] at hkM; omega
          obtain ⟨t, ht1, ht2, ht3⟩ := ih (by omega) hkM hk_pos
          exact ⟨t, Nat.lt_succ_of_lt ht1, ht2, ht3⟩
        · exfalso; have := hrel.2.2 hs; have := hM_le ⟨k, by omega⟩; omega
    obtain ⟨t, _, ht1, ht2⟩ := hprev xm.1 (Nat.lt_succ_iff.mp xm.isLt) hxm.symm hxm_pos
    exact ⟨t, mem_filter.mpr ⟨mem_univ t, ht1, ht2⟩⟩
  let u := U.max' hU_ne
  obtain ⟨_, hu_up, hu_M⟩ := mem_filter.mp (U.max'_mem hU_ne)
  let D : Finset (Fin p) := univ.filter fun d ↦ u < d ∧ ω.step d = .down
  have hD_ne : D.Nonempty := by
    by_contra hD_emp; rw [not_nonempty_iff_eq_empty] at hD_emp
    have hstay : ∀ k : ℕ, (hk : k ≤ p) → u.1 < k → ω.height ⟨k, by omega⟩ = M := by
      intro k; induction k with
      | zero => intro _ huk; omega
      | succ k ih =>
        intro hk huk
        rcases eq_or_lt_of_le (show u.1 ≤ k by omega) with rfl | hlt
        · exact hu_M
        · have ihk := ih (by omega) hlt
          let tk : Fin p := ⟨k, hk⟩
          have hrel := height_step_relation ω tk
          have hcs : tk.castSucc = ⟨k, by omega⟩ := rfl
          have hsc : tk.succ = ⟨k + 1, by omega⟩ := rfl
          rw [hcs, hsc] at hrel
          cases hs : ω.step tk
          · exfalso; have := hrel.1 hs; have := hM_le ⟨k + 1, by omega⟩; omega
          · exact (hrel.2.1 hs).trans ihk
          · exfalso
            have hmem : tk ∈ D := mem_filter.mpr ⟨mem_univ tk, hlt, hs⟩
            rw [hD_emp] at hmem; exact notMem_empty tk hmem
    have hlast_M := hstay p le_rfl u.isLt
    have hlast_eq : (⟨p, by omega⟩ : Fin (p + 1)) = Fin.last p := rfl
    rw [hlast_eq, ω.height_last] at hlast_M; omega
  let d := D.min' hD_ne
  obtain ⟨_, hud, hd_dn⟩ := mem_filter.mp (D.min'_mem hD_ne)
  have hplat : ∀ k : ℕ, (hk : k ≤ d.1) → u.1 < k →
      ω.height ⟨k, by have := d.isLt; omega⟩ = M ∧
      (∀ (hk' : k < d.1), ω.step ⟨k, by have := d.isLt; omega⟩ = .level) := by
    intro k; induction k with
    | zero => intro _ huk; omega
    | succ k ih =>
      intro hk huk
      have hM_here : ω.height ⟨k + 1, by have := d.isLt; omega⟩ = M := by
        rcases eq_or_lt_of_le (show u.1 ≤ k by omega) with rfl | hlt
        · exact hu_M
        · obtain ⟨ihM, ihL⟩ := ih (by omega) hlt
          exact ((height_step_relation ω ⟨k, by have := d.isLt; omega⟩).2.1 (ihL (by omega))).trans
            ihM
      refine ⟨hM_here, fun hkd ↦ ?_⟩
      let tk : Fin p := ⟨k + 1, by have := d.isLt; omega⟩
      have hrel := height_step_relation ω tk
      cases hs : ω.step tk
      · exfalso
        have hgt := hrel.1 hs
        have hcs : tk.castSucc = ⟨k + 1, by have := d.isLt; omega⟩ := rfl
        rw [hcs, hM_here] at hgt; have := hM_le tk.succ; omega
      · rfl
      · exfalso
        have hle := D.min'_le tk (mem_filter.mpr ⟨mem_univ tk, by dsimp [tk]; omega, hs⟩)
        change d.1 ≤ k + 1 at hle; omega
  refine ⟨u, d, hud, hu_up, hd_dn, fun t htu htd ↦ ?_, fun x hxu hxd ↦ ?_⟩
  · simpa [Fin.eta] using (hplat t.1 htd.le htu).2 htd
  · have h1 := (hplat x.1 hxd hxu).1; rw [← hu_M] at h1; simpa [Fin.eta] using h1

private theorem levelPrefixCount_plateau_diff {p : ℕ} {ω : MotzkinPath p 0 0} {u d : Fin p}
    (hud : u < d) (hd_dn : ω.step d = .down)
    (hlev : ∀ t : Fin p, u < t → t < d → ω.step t = .level) :
    levelPrefixCount ω (d.1 + 1) = levelPrefixCount ω (u.1 + 1) + (d.1 - u.1 - 1) := by
  rw [levelPrefixCount_def, levelPrefixCount_def]
  have hsub : (univ.filter fun t : Fin p ↦ t.1 < u.1 + 1 ∧ ω.step t = .level) ⊆
      univ.filter fun t : Fin p ↦ t.1 < d.1 + 1 ∧ ω.step t = .level := fun t ht ↦ by
    obtain ⟨_, ht1, ht2⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_univ t, by have : u.1 < d.1 := hud; omega, ht2⟩
  have hsdiff : (univ.filter fun t : Fin p ↦ t.1 < d.1 + 1 ∧ ω.step t = .level) \
      (univ.filter fun t : Fin p ↦ t.1 < u.1 + 1 ∧ ω.step t = .level) =
      univ.filter fun t : Fin p ↦ u.1 < t.1 ∧ t.1 < d.1 := by
    ext t; simp only [mem_sdiff, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨htd, htl⟩, hnot⟩
      have hge : u.1 + 1 ≤ t.1 := by_contra fun hlt ↦ hnot ⟨by omega, htl⟩
      have hne_val : t.1 ≠ d.1 := fun hv ↦ by
        have htd_eq : t = d := Fin.ext hv; rw [htd_eq, hd_dn] at htl; simp at htl
      exact ⟨by omega, by omega⟩
    · exact fun ⟨hut, htd⟩ ↦ ⟨⟨by omega, hlev t hut htd⟩, fun ⟨hlt, _⟩ ↦ Nat.not_le_of_gt hlt hut⟩
  have hcard_mid : #(univ.filter fun t : Fin p ↦ u.1 < t.1 ∧ t.1 < d.1) = d.1 - u.1 - 1 := by
    rw [← Nat.card_Ioo u.1 d.1]
    exact card_bij (fun t _ ↦ t.1) (fun t ht ↦ mem_Ioo.mpr (mem_filter.mp ht).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ⟨⟨k, lt_trans (mem_Ioo.mp hk).2 d.isLt⟩,
        mem_filter.mpr ⟨mem_univ _, mem_Ioo.mp hk⟩, rfl⟩)
  have hadd := card_sdiff_add_card_eq_card hsub
  rw [hsdiff, hcard_mid, add_comm] at hadd; exact hadd.symm

private theorem card_even_odd_Ioc_height {p : ℕ} {u d : Fin p} (hud : u < d)
    (heven_len : Even (d.1 - u.1)) (y₀ : ℕ) :
    #((univ.filter fun x : Fin (p + 1) ↦ u.1 < x.1 ∧ x.1 ≤ d.1).filter
        fun x ↦ Even (x.1 + y₀)) =
      #((univ.filter fun x : Fin (p + 1) ↦ u.1 < x.1 ∧ x.1 ≤ d.1).filter
        fun x ↦ Odd (x.1 + y₀)) := by
  obtain ⟨k, hk⟩ := heven_len
  let f : Fin (p + 1) → Fin (p + 1) := fun x ↦
    if hx : u.1 < x.1 ∧ x.1 ≤ d.1 then
      if Even (x.1 - (u.1 + 1)) then ⟨x.1 + 1, by have := d.isLt; omega⟩
      else ⟨x.1 - 1, by have := d.isLt; omega⟩
    else x
  refine card_bij (fun x _ ↦ f x) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun y hy ↦ ?_)
  · obtain ⟨hxS, hxe⟩ := mem_filter.mp hx
    have hx_bd := (mem_filter.mp hxS).2
    dsimp only [f]; rw [dite_eq_left hx_bd]
    by_cases hp : Even (x.1 - (u.1 + 1))
    · rw [ite_eq_left hp]; obtain ⟨r, hr⟩ := hp; obtain ⟨q, hq⟩ := hxe
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega⟩,
        ⟨q, by dsimp; omega⟩⟩
    · rw [ite_eq_right hp]; obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hp; obtain ⟨q, hq⟩ := hxe
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega⟩,
        ⟨q - 1, by dsimp; omega⟩⟩
  · have h1 := (mem_filter.mp (mem_filter.mp hx₁).1).2
    have h2 := (mem_filter.mp (mem_filter.mp hx₂).1).2
    have hv := congrArg Fin.val heq; dsimp only [f] at hv
    rw [dite_eq_left h1, dite_eq_left h2] at hv
    by_cases hp1 : Even (x₁.1 - (u.1 + 1)) <;> by_cases hp2 : Even (x₂.1 - (u.1 + 1))
    · rw [ite_eq_left hp1, ite_eq_left hp2] at hv; dsimp at hv; exact Fin.ext (by omega)
    · rw [ite_eq_left hp1, ite_eq_right hp2] at hv; dsimp at hv
      obtain ⟨r₁, hr₁⟩ := hp1; obtain ⟨r₂, hr₂⟩ := Nat.not_even_iff_odd.mp hp2; omega
    · rw [ite_eq_right hp1, ite_eq_left hp2] at hv; dsimp at hv
      obtain ⟨r₁, hr₁⟩ := Nat.not_even_iff_odd.mp hp1; obtain ⟨r₂, hr₂⟩ := hp2; omega
    · rw [ite_eq_right hp1, ite_eq_right hp2] at hv; dsimp at hv; exact Fin.ext (by omega)
  · obtain ⟨hyS, hyo⟩ := mem_filter.mp hy
    have hy_bd := (mem_filter.mp hyS).2
    by_cases hp : Even (y.1 - (u.1 + 1))
    · obtain ⟨r, hr⟩ := hp; obtain ⟨q, hq⟩ := hyo
      let x : Fin (p + 1) := ⟨y.1 + 1, by have := d.isLt; omega⟩
      have hx_bd : u.1 < x.1 ∧ x.1 ≤ d.1 := ⟨by dsimp [x]; omega, by dsimp [x]; omega⟩
      have hxp : ¬ Even (x.1 - (u.1 + 1)) := Nat.not_even_iff_odd.mpr ⟨r, by dsimp [x]; omega⟩
      refine ⟨x, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx_bd⟩, ⟨q + 1, by dsimp [x]; omega⟩⟩,
        ?_⟩
      apply Fin.ext; dsimp only [f]; rw [dite_eq_left hx_bd, ite_eq_right hxp]; simp [x]
    · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hp; obtain ⟨q, hq⟩ := hyo
      let x : Fin (p + 1) := ⟨y.1 - 1, by have := d.isLt; omega⟩
      have hx_bd : u.1 < x.1 ∧ x.1 ≤ d.1 := ⟨by dsimp [x]; omega, by dsimp [x]; omega⟩
      have hxp : Even (x.1 - (u.1 + 1)) := ⟨r, by dsimp [x]; omega⟩
      refine ⟨x, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx_bd⟩, ⟨q, by dsimp [x]; omega⟩⟩, ?_⟩
      apply Fin.ext; dsimp only [f]; rw [dite_eq_left hx_bd, ite_eq_left hxp]; dsimp [x]; omega

private theorem flatten_top_plateau {p : ℕ} {ω : MotzkinPath p 0 0} (hRB : IsRedBlue ω)
    {u d : Fin p} (hud : u < d) (hu_up : ω.step u = .up) (hd_dn : ω.step d = .down)
    (hlev : ∀ t : Fin p, u < t → t < d → ω.step t = .level)
    (hplat : ∀ x : Fin (p + 1), u.1 < x.1 → x.1 ≤ d.1 → ω.height x = ω.height u.succ)
    (hodd_r : Odd (d.1 - u.1 - 1)) :
    ∃ ω' : MotzkinPath p 0 0,
      IsRedBlue ω' ∧
      #(latticePointsBelow ω') < #(latticePointsBelow ω) ∧
      (#((latticePointsBelow ω').filter fun pt ↦ Even ((pt.1 : ℕ) + pt.2)) =
        #((latticePointsBelow ω').filter fun pt ↦ Odd ((pt.1 : ℕ) + pt.2)) →
      #((latticePointsBelow ω).filter fun pt ↦ Even ((pt.1 : ℕ) + pt.2)) =
        #((latticePointsBelow ω).filter fun pt ↦ Odd ((pt.1 : ℕ) + pt.2))) := by
  have hRB_fn := (isRedBlue_iff ω).mp hRB
  have hM_pos : 1 ≤ ω.height u.succ := by have := (height_step_relation ω u).1 hu_up; omega
  let s' : Fin p → MotzkinStep := fun t ↦ if t = u ∨ t = d then .level else ω.step t
  let h' : Fin (p + 1) → ℕ := fun x ↦
    if u.1 < x.1 ∧ x.1 ≤ d.1 then ω.height x - 1 else ω.height x
  have hh0 : h' 0 = 0 := by simp [h', ω.height_zero]
  have hhl : h' (Fin.last p) = 0 := by
    have hnot : ¬ (u.1 < (Fin.last p).1 ∧ (Fin.last p).1 ≤ d.1) := by
      simp only [Fin.val_last]; have := d.isLt; omega
    dsimp only [h']; rw [ite_eq_right hnot, ω.height_last]
  have hstep' : ∀ t : Fin p, (s' t).nextHeight? (h' t.castSucc) = some (h' t.succ) := fun t ↦ by
    have hrel := height_step_relation ω t
    dsimp only [s', h']
    rcases lt_trichotomy t u with htu | htu | hut
    · have h1 : ¬ (t = u ∨ t = d) := not_or.mpr ⟨ne_of_lt htu, ne_of_lt (lt_trans htu hud)⟩
      have h2 : ¬ (u.1 < t.1 ∧ t.1 ≤ d.1) := fun h ↦ by have : t.1 < u.1 := htu; omega
      have h3 : ¬ (u.1 < t.1 + 1 ∧ t.1 + 1 ≤ d.1) := fun h ↦ by have : t.1 < u.1 := htu; omega
      simp only [h1, ite_false, Fin.val_castSucc, Fin.val_succ, h2, h3]
      exact ω.nextHeight?_height_castSucc t
    · rw [htu]
      have h2 : ¬ (u.1 < u.1 ∧ u.1 ≤ d.1) := by simp
      have h3 : u.1 < u.1 + 1 ∧ u.1 + 1 ≤ d.1 := ⟨Nat.lt_succ_self _, hud⟩
      simp only [true_or, ite_true, Fin.val_castSucc, Fin.val_succ, h2, ite_false, h3,
        MotzkinStep.nextHeight?_level, Option.some.injEq]
      have := (height_step_relation ω u).1 hu_up
      change ω.height u.succ = ω.height u.castSucc + 1 at this
      change ω.height u.castSucc = ω.height u.succ - 1; omega
    · rcases lt_trichotomy t d with htd | htd | hdt
      · have h1 : ¬ (t = u ∨ t = d) := not_or.mpr ⟨ne_of_gt hut, ne_of_lt htd⟩
        have h2 : u.1 < t.1 ∧ t.1 ≤ d.1 := ⟨hut, htd.le⟩
        have h3 : u.1 < t.1 + 1 ∧ t.1 + 1 ≤ d.1 := ⟨by have : u.1 < t.1 := hut; omega, htd⟩
        have hs_lvl := hlev t hut htd
        simp only [h1, ite_false, hs_lvl, Fin.val_castSucc, Fin.val_succ, h2, h3,
          MotzkinStep.nextHeight?_level, Option.some.injEq]
        have := hrel.2.1 hs_lvl; change ω.height t.succ = ω.height t.castSucc at this
        change ω.height t.castSucc - 1 = ω.height t.succ - 1; omega
      · rw [htd]
        have h2 : u.1 < d.1 ∧ d.1 ≤ d.1 := ⟨hud, le_rfl⟩
        have h3 : ¬ (u.1 < d.1 + 1 ∧ d.1 + 1 ≤ d.1) := by omega
        simp only [or_true, ite_true, Fin.val_castSucc, Fin.val_succ, h2, h3, ite_false,
          MotzkinStep.nextHeight?_level, Option.some.injEq]
        have := (height_step_relation ω d).2.2 hd_dn
        change ω.height d.castSucc = ω.height d.succ + 1 at this
        change ω.height d.castSucc - 1 = ω.height d.succ; omega
      · have h1 : ¬ (t = u ∨ t = d) := not_or.mpr ⟨ne_of_gt (lt_trans hud hdt), ne_of_gt hdt⟩
        have h2 : ¬ (u.1 < t.1 ∧ t.1 ≤ d.1) := fun h ↦ by have : d.1 < t.1 := hdt; omega
        have h3 : ¬ (u.1 < t.1 + 1 ∧ t.1 + 1 ≤ d.1) := fun h ↦ by have : d.1 < t.1 := hdt; omega
        simp only [h1, ite_false, Fin.val_castSucc, Fin.val_succ, h2, h3]
        exact ω.nextHeight?_height_castSucc t
  let ω' := motzkinOfSteps p 0 0 s' h' hh0 hhl hstep'
  have hω'_step : ∀ t : Fin p, ω'.step t = s' t := step_motzkinOfSteps p 0 0 s' h' hh0 hhl hstep'
  have hω'_height : ∀ x : Fin (p + 1), ω'.height x = h' x :=
    height_motzkinOfSteps p 0 0 s' h' hh0 hhl hstep'
  have hlev_shift : ∀ k : ℕ, levelPrefixCount ω' k = levelPrefixCount ω k +
      (if u.1 < k then 1 else 0) + (if d.1 < k then 1 else 0) := by
    intro k; rw [levelPrefixCount_def, levelPrefixCount_def]; simp_rw [hω'_step]
    have hne_ud : u ≠ d := ne_of_lt hud
    have hdisj1 : Disjoint (univ.filter fun t : Fin p ↦ t.1 < k ∧ ω.step t = .level)
        ((if u.1 < k then {u} else ∅) ∪ (if d.1 < k then {d} else ∅)) := by
      rw [disjoint_left]; intro t ht1 ht2
      have htl := (mem_filter.mp ht1).2.2
      rcases mem_union.mp ht2 with hu' | hd'
      · split_ifs at hu' with huk; · rw [mem_singleton.mp hu', hu_up] at htl; simp at htl
        · exact notMem_empty t hu'
      · split_ifs at hd' with hdk; · rw [mem_singleton.mp hd', hd_dn] at htl; simp at htl
        · exact notMem_empty t hd'
    have hdisj2 : Disjoint (if u.1 < k then ({u} : Finset (Fin p)) else ∅)
        (if d.1 < k then {d} else ∅) := by split_ifs <;> simp [hne_ud]
    have hunion : (univ.filter fun t : Fin p ↦ t.1 < k ∧ s' t = .level) =
        (univ.filter fun t : Fin p ↦ t.1 < k ∧ ω.step t = .level) ∪
          ((if u.1 < k then {u} else ∅) ∪ (if d.1 < k then {d} else ∅)) := by
      ext t; simp only [mem_filter, mem_univ, true_and, mem_union, s']
      constructor
      · rintro ⟨htk, hs⟩
        by_cases htu : t = u
        · rw [htu] at htk ⊢; right; left; rw [ite_eq_left htk]; exact mem_singleton_self _
        · by_cases htd : t = d
          · rw [htd] at htk ⊢; right; right; rw [ite_eq_left htk]; exact mem_singleton_self _
          · rw [ite_eq_right (not_or.mpr ⟨htu, htd⟩)] at hs; exact Or.inl ⟨htk, hs⟩
      · rintro (⟨htk, hs⟩ | hu' | hd')
        · refine ⟨htk, ?_⟩; split_ifs; exacts [rfl, hs]
        · split_ifs at hu' with huk
          · rw [mem_singleton.mp hu']; exact ⟨huk, by simp⟩
          · exact (notMem_empty t hu').elim
        · split_ifs at hd' with hdk
          · rw [mem_singleton.mp hd']; exact ⟨hdk, by simp⟩
          · exact (notMem_empty t hd').elim
    rw [hunion, card_union_of_disjoint hdisj1, card_union_of_disjoint hdisj2, add_assoc]
    congr 1; congr 1 <;> split_ifs <;> simp
  have hpar_after_d : ∀ t : Fin p, d < t →
      (Even (levelPrefixCount ω' (t.1 + 1)) ↔ Even (levelPrefixCount ω (t.1 + 1))) ∧
      (Odd (levelPrefixCount ω' (t.1 + 1)) ↔ Odd (levelPrefixCount ω (t.1 + 1))) := fun t hdt ↦ by
    have h1 : u.1 < t.1 + 1 := by have : u.1 < d.1 := hud; have : d.1 < t.1 := hdt; omega
    have h2 : d.1 < t.1 + 1 := by have : d.1 < t.1 := hdt; omega
    rw [hlev_shift (t.1 + 1), ite_eq_left h1, ite_eq_left h2]
    exact ⟨⟨fun ⟨r, hr⟩ ↦ ⟨r - 1, by omega⟩, fun ⟨r, hr⟩ ↦ ⟨r + 1, by omega⟩⟩,
      ⟨fun ⟨r, hr⟩ ↦ ⟨r - 1, by omega⟩, fun ⟨r, hr⟩ ↦ ⟨r + 1, by omega⟩⟩⟩
  have hlev_ud := levelPrefixCount_plateau_diff hud hd_dn hlev
  have hRB' : IsRedBlue ω' := by
    rw [isRedBlue_iff_forall_le]; intro i _
    rcases le_or_gt i u.1 with hiu | hui
    · have hsame (s : MotzkinStep) (P : ℕ → Prop) [DecidablePred P] :
          (univ.filter fun t : Fin p ↦
            t.1 < i ∧ ω'.step t = s ∧ P (levelPrefixCount ω' (t.1 + 1))) =
          (univ.filter fun t : Fin p ↦
            t.1 < i ∧ ω.step t = s ∧ P (levelPrefixCount ω (t.1 + 1))) := by
        ext t; simp only [mem_filter, mem_univ, true_and]
        refine and_congr_right fun hti ↦ ?_
        have htu : t ≠ u := Fin.ne_of_val_ne (by omega)
        have htd : t ≠ d := Fin.ne_of_val_ne (by have : u.1 < d.1 := hud; omega)
        have hs_eq : ω'.step t = ω.step t := by
          rw [hω'_step]; dsimp [s']; exact ite_eq_right (not_or.mpr ⟨htu, htd⟩)
        have hl_eq : levelPrefixCount ω' (t.1 + 1) = levelPrefixCount ω (t.1 + 1) := by
          rw [hlev_shift, ite_eq_right (by omega),
            ite_eq_right (by have : u.1 < d.1 := hud; omega)]; omega
        rw [hs_eq, hl_eq]
      rw [hsame, hsame, hsame, hsame]; exact hRB_fn i
    · rcases le_or_gt i (d.1 + 1) with hid | hdi
      · have hsame (s : MotzkinStep) (hsne : s ≠ .level) (P : ℕ → Prop) [DecidablePred P] :
            (univ.filter fun t : Fin p ↦
              t.1 < i ∧ ω'.step t = s ∧ P (levelPrefixCount ω' (t.1 + 1))) =
            (univ.filter fun t : Fin p ↦
              t.1 < u.1 ∧ ω.step t = s ∧ P (levelPrefixCount ω (t.1 + 1))) := by
          ext t; simp only [mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨hti, hst, hPt⟩
            have hlt_u : t.1 < u.1 := by
              by_contra hge
              rcases lt_trichotomy t u with h1 | htu | hut
              · exact hge h1
              · rw [hω'_step] at hst; dsimp [s'] at hst
                rw [ite_eq_left (Or.inl htu)] at hst; exact hsne hst.symm
              · rcases lt_trichotomy t d with htd | htd | hdt
                · rw [hω'_step] at hst; dsimp [s'] at hst
                  rw [ite_eq_right (not_or.mpr ⟨ne_of_gt hut, ne_of_lt htd⟩), hlev t hut htd] at hst
                  exact hsne hst.symm
                · rw [hω'_step] at hst; dsimp [s'] at hst
                  rw [ite_eq_left (Or.inr htd)] at hst; exact hsne hst.symm
                · have : d.1 < t.1 := hdt; omega
            have htu : t ≠ u := Fin.ne_of_val_ne (by omega)
            have htd : t ≠ d := Fin.ne_of_val_ne (by have : u.1 < d.1 := hud; omega)
            have hs_eq : ω'.step t = ω.step t := by
              rw [hω'_step]; dsimp [s']; exact ite_eq_right (not_or.mpr ⟨htu, htd⟩)
            have hl_eq : levelPrefixCount ω' (t.1 + 1) = levelPrefixCount ω (t.1 + 1) := by
              rw [hlev_shift, ite_eq_right (by omega),
                ite_eq_right (by have : u.1 < d.1 := hud; omega)]; omega
            rw [hs_eq] at hst; rw [hl_eq] at hPt; exact ⟨hlt_u, hst, hPt⟩
          · rintro ⟨hlt_u, hst, hPt⟩
            have htu : t ≠ u := Fin.ne_of_val_ne (by omega)
            have htd : t ≠ d := Fin.ne_of_val_ne (by have : u.1 < d.1 := hud; omega)
            have hs_eq : ω'.step t = ω.step t := by
              rw [hω'_step]; dsimp [s']; exact ite_eq_right (not_or.mpr ⟨htu, htd⟩)
            have hl_eq : levelPrefixCount ω' (t.1 + 1) = levelPrefixCount ω (t.1 + 1) := by
              rw [hlev_shift, ite_eq_right (by omega),
                ite_eq_right (by have : u.1 < d.1 := hud; omega)]; omega
            exact ⟨by omega, hs_eq.trans hst, hl_eq ▸ hPt⟩
        rw [hsame .down (by decide), hsame .up (by decide), hsame .down (by decide),
          hsame .up (by decide)]
        exact hRB_fn u.1
      · have herase_step (s : MotzkinStep) (z : Fin p) (hz_in : z = u ∨ z = d)
            (hz_s : ω.step z = s) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
            (hz_P : P (levelPrefixCount ω (z.1 + 1)))
            (hot_not : ∀ w : Fin p, (w = u ∨ w = d) → w ≠ z →
              ¬ (ω.step w = s ∧ P (levelPrefixCount ω (w.1 + 1))))
            (hPQ_lt : ∀ t : Fin p, t < u →
              (Q (levelPrefixCount ω' (t.1 + 1)) ↔ P (levelPrefixCount ω (t.1 + 1))))
            (hPQ_gt : ∀ t : Fin p, d < t →
              (Q (levelPrefixCount ω' (t.1 + 1)) ↔ P (levelPrefixCount ω (t.1 + 1))))
            (hsne : s ≠ .level) :
            (univ.filter fun t : Fin p ↦
              t.1 < i ∧ ω.step t = s ∧ P (levelPrefixCount ω (t.1 + 1))) =
            insert z (univ.filter fun t : Fin p ↦
              t.1 < i ∧ ω'.step t = s ∧ Q (levelPrefixCount ω' (t.1 + 1))) := by
          ext t; simp only [mem_filter, mem_univ, true_and, mem_insert]
          by_cases htz : t = z
          · rw [htz]
            have hzi : z.1 < i := by
              rcases hz_in with hzu | hzd
              · rw [hzu]; have : u.1 < d.1 := hud; omega
              · rw [hzd]; omega
            have hnot_s' : ¬ ω'.step z = s := by
              rw [hω'_step]; dsimp [s']; rw [ite_eq_left hz_in]; exact hsne.symm
            simp [hzi, hz_s, hz_P, hnot_s']
          · simp only [htz, false_or]
            refine and_congr_right fun _ ↦ ?_
            by_cases htu_d : t = u ∨ t = d
            · have hnot1 := hot_not t htu_d htz
              have hnot2 : ¬ (ω'.step t = s ∧ Q (levelPrefixCount ω' (t.1 + 1))) := by
                rw [hω'_step]; dsimp [s']; rw [ite_eq_left htu_d]; simp [hsne.symm]
              exact iff_of_false hnot1 hnot2
            · have hs_eq : ω'.step t = ω.step t := by
                rw [hω'_step]; dsimp [s']; exact ite_eq_right htu_d
              rw [hs_eq]; refine and_congr_right fun hst ↦ ?_
              rcases not_or.mp htu_d with ⟨htu, htd⟩
              rcases lt_or_gt_of_ne htu with hlt_u | hut
              · exact (hPQ_lt t hlt_u).symm
              · rcases lt_or_gt_of_ne htd with htd' | hdt
                · exfalso; exact hsne (hst.symm.trans (hlev t hut htd'))
                · exact (hPQ_gt t hdt).symm
        have hsame_step (s : MotzkinStep) (hsne : s ≠ .level)
            (P : ℕ → Prop) [DecidablePred P]
            (hud_not : ∀ w : Fin p, (w = u ∨ w = d) →
              ¬ (ω.step w = s ∧ P (levelPrefixCount ω (w.1 + 1))))
            (hPP_gt : ∀ t : Fin p, d < t →
              (P (levelPrefixCount ω' (t.1 + 1)) ↔ P (levelPrefixCount ω (t.1 + 1)))) :
            (univ.filter fun t : Fin p ↦
              t.1 < i ∧ ω'.step t = s ∧ P (levelPrefixCount ω' (t.1 + 1))) =
            (univ.filter fun t : Fin p ↦
              t.1 < i ∧ ω.step t = s ∧ P (levelPrefixCount ω (t.1 + 1))) := by
          ext t; simp only [mem_filter, mem_univ, true_and]
          refine and_congr_right fun _ ↦ ?_
          by_cases htu_d : t = u ∨ t = d
          · have hnot2 := hud_not t htu_d
            have hnot1 : ¬ (ω'.step t = s ∧ P (levelPrefixCount ω' (t.1 + 1))) := by
              rw [hω'_step]; dsimp [s']; rw [ite_eq_left htu_d]; simp [hsne.symm]
            exact iff_of_false hnot1 hnot2
          · have hs_eq : ω'.step t = ω.step t := by
              rw [hω'_step]; dsimp [s']; exact ite_eq_right htu_d
            rw [hs_eq]; refine and_congr_right fun hst ↦ ?_
            rcases not_or.mp htu_d with ⟨htu, htd⟩
            rcases lt_or_gt_of_ne htu with hlt_u | hut
            · have : t.1 < u.1 := hlt_u
              have hl_eq : levelPrefixCount ω' (t.1 + 1) = levelPrefixCount ω (t.1 + 1) := by
                rw [hlev_shift, ite_eq_right (by omega),
                  ite_eq_right (by have : u.1 < d.1 := hud; omega)]; omega
              rw [hl_eq]
            · rcases lt_or_gt_of_ne htd with htd' | hdt
              · exfalso; exact hsne (hst.symm.trans (hlev t hut htd'))
              · exact hPP_gt t hdt
        obtain ⟨r0, hr0⟩ := hodd_r
        have hlt_eq : ∀ t : Fin p, t < u →
            levelPrefixCount ω' (t.1 + 1) = levelPrefixCount ω (t.1 + 1) := fun t hlt_u ↦ by
          have : t.1 < u.1 := hlt_u
          rw [hlev_shift, ite_eq_right (by omega),
            ite_eq_right (by have : u.1 < d.1 := hud; omega)]; omega
        obtain ⟨h1, h2⟩ := hRB_fn i
        rcases Nat.even_or_odd (levelPrefixCount ω (u.1 + 1)) with hu_ev | hu_od
        · have hd_od : Odd (levelPrefixCount ω (d.1 + 1)) := by
            obtain ⟨q, hq⟩ := hu_ev; rw [hlev_ud, hq, hr0]; exact ⟨q + r0, by omega⟩
          have hu_not_od : ¬ Odd (levelPrefixCount ω (u.1 + 1)) := Nat.not_odd_iff_even.mpr hu_ev
          have hd_not_ev : ¬ Even (levelPrefixCount ω (d.1 + 1)) := Nat.not_even_iff_odd.mpr hd_od
          have he1 := herase_step .up u (Or.inl rfl) hu_up Even Even hu_ev
            (fun w hw hwne ⟨hw1, _⟩ ↦ by
              rcases hw with rfl | rfl; exacts [hwne rfl, by rw [hd_dn] at hw1; simp at hw1])
            (fun t ht ↦ by rw [hlt_eq t ht]) (fun t ht ↦ (hpar_after_d t ht).1) (by decide)
          have he2 := herase_step .down d (Or.inr rfl) hd_dn Odd Odd hd_od
            (fun w hw hwne ⟨hw1, _⟩ ↦ by
              rcases hw with rfl | rfl; exacts [by rw [hu_up] at hw1; simp at hw1, hwne rfl])
            (fun t ht ↦ by rw [hlt_eq t ht]) (fun t ht ↦ (hpar_after_d t ht).2) (by decide)
          have hs1 := hsame_step .down (by decide) Even
            (fun w hw ⟨hw1, hw2⟩ ↦ by
              rcases hw with rfl | rfl
              · rw [hu_up] at hw1; simp at hw1
              · exact hd_not_ev hw2)
            (fun t ht ↦ (hpar_after_d t ht).1)
          have hs2 := hsame_step .up (by decide) Odd
            (fun w hw ⟨hw1, hw2⟩ ↦ by
              rcases hw with rfl | rfl
              · exact hu_not_od hw2
              · rw [hd_dn] at hw1; simp at hw1)
            (fun t ht ↦ (hpar_after_d t ht).2)
          rw [he2, he1, card_insert_of_notMem (by simp [hω'_step, s']),
            card_insert_of_notMem (by simp [hω'_step, s'])] at h1
          rw [hs1, hs2]; exact ⟨by omega, h2⟩
        · have hd_ev : Even (levelPrefixCount ω (d.1 + 1)) := by
            obtain ⟨q, hq⟩ := hu_od; rw [hlev_ud, hq, hr0]; exact ⟨q + r0 + 1, by omega⟩
          have hu_not_ev : ¬ Even (levelPrefixCount ω (u.1 + 1)) := Nat.not_even_iff_odd.mpr hu_od
          have hd_not_od : ¬ Odd (levelPrefixCount ω (d.1 + 1)) := Nat.not_odd_iff_even.mpr hd_ev
          have he1 := herase_step .up u (Or.inl rfl) hu_up Odd Odd hu_od
            (fun w hw hwne ⟨hw1, _⟩ ↦ by
              rcases hw with rfl | rfl; exacts [hwne rfl, by rw [hd_dn] at hw1; simp at hw1])
            (fun t ht ↦ by rw [hlt_eq t ht]) (fun t ht ↦ (hpar_after_d t ht).2) (by decide)
          have he2 := herase_step .down d (Or.inr rfl) hd_dn Even Even hd_ev
            (fun w hw hwne ⟨hw1, _⟩ ↦ by
              rcases hw with rfl | rfl; exacts [by rw [hu_up] at hw1; simp at hw1, hwne rfl])
            (fun t ht ↦ by rw [hlt_eq t ht]) (fun t ht ↦ (hpar_after_d t ht).1) (by decide)
          have hs1 := hsame_step .down (by decide) Odd
            (fun w hw ⟨hw1, hw2⟩ ↦ by
              rcases hw with rfl | rfl
              · rw [hu_up] at hw1; simp at hw1
              · exact hd_not_od hw2)
            (fun t ht ↦ (hpar_after_d t ht).2)
          have hs2 := hsame_step .up (by decide) Even
            (fun w hw ⟨hw1, hw2⟩ ↦ by
              rcases hw with rfl | rfl
              · exact hu_not_ev hw2
              · rw [hd_dn] at hw1; simp at hw1)
            (fun t ht ↦ (hpar_after_d t ht).1)
          rw [he2, he1, card_insert_of_notMem (by simp [hω'_step, s']),
            card_insert_of_notMem (by simp [hω'_step, s'])] at h2
          rw [hs1, hs2]; exact ⟨h1, by omega⟩
  let Rset : Finset (Fin (p + 1) × ℕ) :=
    (univ.filter fun x : Fin (p + 1) ↦ u.1 < x.1 ∧ x.1 ≤ d.1).image
      fun x ↦ (x, ω.height u.succ - 1)
  have hdisj : Disjoint (latticePointsBelow ω') Rset := by
    rw [disjoint_left]; intro pt h1 h2
    rw [mem_latticePointsBelow, hω'_height] at h1
    simp only [Rset, mem_image, mem_filter, mem_univ, true_and] at h2
    obtain ⟨x, hx, heq⟩ := h2; rw [← heq] at h1
    dsimp [h'] at h1; rw [ite_eq_left hx, hplat x hx.1 hx.2] at h1; omega
  have hunion : latticePointsBelow ω = latticePointsBelow ω' ∪ Rset := by
    ext ⟨x, y⟩
    simp only [mem_union, mem_latticePointsBelow, hω'_height, Rset, mem_image, mem_filter,
      mem_univ, true_and]
    dsimp [h']
    by_cases hx : u.1 < x.1 ∧ x.1 ≤ d.1
    · rw [ite_eq_left hx, hplat x hx.1 hx.2]
      refine ⟨fun hy ↦ (lt_or_eq_of_le (Nat.le_sub_one_of_lt hy)).elim Or.inl
        fun heq ↦ Or.inr ⟨x, hx, Prod.ext rfl heq.symm⟩, ?_⟩
      rintro (hlt | ⟨x', _, heq⟩); · omega
      · cases heq; omega
    · rw [ite_eq_right hx]
      exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨x', hx', heq⟩ ↦ by cases heq; exact (hx hx').elim⟩
  have hR_ne : Rset.Nonempty :=
    ⟨(u.succ, ω.height u.succ - 1),
      mem_image.mpr ⟨u.succ, mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_self _, hud⟩, rfl⟩⟩
  have hcard_lt : #(latticePointsBelow ω') < #(latticePointsBelow ω) := by
    rw [hunion, card_union_of_disjoint hdisj]; have := Rset.card_pos.mpr hR_ne; omega
  refine ⟨ω', hRB', hcard_lt, fun hbal' ↦ ?_⟩
  have heven_len : Even (d.1 - u.1) := by
    obtain ⟨r0, hr0⟩ := hodd_r; have : u.1 < d.1 := hud; exact ⟨r0 + 1, by omega⟩
  have hR_bal : #(Rset.filter fun pt ↦ Even ((pt.1 : ℕ) + pt.2)) =
      #(Rset.filter fun pt ↦ Odd ((pt.1 : ℕ) + pt.2)) := by
    have hmap_f (P : ℕ → Prop) [DecidablePred P] :
        #(Rset.filter fun pt ↦ P ((pt.1 : ℕ) + pt.2)) =
        #((univ.filter fun x : Fin (p + 1) ↦ u.1 < x.1 ∧ x.1 ≤ d.1).filter
          fun x ↦ P (x.1 + (ω.height u.succ - 1))) := by
      refine card_bij (fun pt _ ↦ pt.1) (fun pt hpt ↦ ?_) (fun pt₁ h₁ pt₂ h₂ heq ↦ ?_)
        (fun x hx ↦ ?_)
      · obtain ⟨hptR, hP⟩ := mem_filter.mp hpt
        obtain ⟨x, hx, heq⟩ := mem_image.mp hptR; rw [← heq] at hP ⊢
        exact mem_filter.mpr ⟨hx, hP⟩
      · obtain ⟨x₁, _, heq₁⟩ := mem_image.mp (mem_filter.mp h₁).1
        obtain ⟨x₂, _, heq₂⟩ := mem_image.mp (mem_filter.mp h₂).1
        rw [← heq₁, ← heq₂] at heq ⊢; exact Prod.ext heq rfl
      · obtain ⟨hxS, hP⟩ := mem_filter.mp hx
        exact ⟨(x, ω.height u.succ - 1), mem_filter.mpr ⟨mem_image.mpr ⟨x, hxS, rfl⟩, hP⟩, rfl⟩
    rw [hmap_f Even, hmap_f Odd]
    exact card_even_odd_Ioc_height hud heven_len (ω.height u.succ - 1)
  rw [hunion, filter_union, filter_union,
    card_union_of_disjoint (disjoint_filter_filter hdisj),
    card_union_of_disjoint (disjoint_filter_filter hdisj), hbal', hR_bal]

private theorem flip_top_plateau {p : ℕ} {ω : MotzkinPath p 0 0} (hRB : IsRedBlue ω)
    {u d : Fin p} (hud : u < d) (hu_up : ω.step u = .up) (hd_dn : ω.step d = .down)
    (hlev : ∀ t : Fin p, u < t → t < d → ω.step t = .level)
    (hplat : ∀ x : Fin (p + 1), u.1 < x.1 → x.1 ≤ d.1 → ω.height x = ω.height u.succ)
    (heven_r : Even (d.1 - u.1 - 1)) :
    ∃ ω' : MotzkinPath p 0 0,
      IsRedBlue ω' ∧
      #(latticePointsBelow ω') < #(latticePointsBelow ω) ∧
      (#((latticePointsBelow ω').filter fun pt ↦ Even ((pt.1 : ℕ) + pt.2)) =
        #((latticePointsBelow ω').filter fun pt ↦ Odd ((pt.1 : ℕ) + pt.2)) →
      #((latticePointsBelow ω).filter fun pt ↦ Even ((pt.1 : ℕ) + pt.2)) =
        #((latticePointsBelow ω).filter fun pt ↦ Odd ((pt.1 : ℕ) + pt.2))) := by
  have hRB_fn := (isRedBlue_iff ω).mp hRB
  have hlev_ud := levelPrefixCount_plateau_diff hud hd_dn hlev
  have hslack :
      (Even (levelPrefixCount ω (u.1 + 1)) →
        #(univ.filter fun t : Fin p ↦
            t.1 < u.1 ∧ ω.step t = .down ∧ Even (levelPrefixCount ω (t.1 + 1))) + 1 ≤
          #(univ.filter fun t : Fin p ↦
            t.1 < u.1 ∧ ω.step t = .up ∧ Odd (levelPrefixCount ω (t.1 + 1)))) ∧
      (Odd (levelPrefixCount ω (u.1 + 1)) →
        #(univ.filter fun t : Fin p ↦
            t.1 < u.1 ∧ ω.step t = .down ∧ Odd (levelPrefixCount ω (t.1 + 1))) + 1 ≤
          #(univ.filter fun t : Fin p ↦
            t.1 < u.1 ∧ ω.step t = .up ∧ Even (levelPrefixCount ω (t.1 + 1)))) := by
    obtain ⟨r0, hr0⟩ := heven_r
    obtain ⟨hd1, hd2⟩ := hRB_fn (d.1 + 1)
    have hfilt_up (P : ℕ → Prop) [DecidablePred P] (hnot : ¬ P (levelPrefixCount ω (u.1 + 1))) :
        (univ.filter fun t : Fin p ↦
          t.1 < d.1 + 1 ∧ ω.step t = .up ∧ P (levelPrefixCount ω (t.1 + 1))) =
        (univ.filter fun t : Fin p ↦
          t.1 < u.1 ∧ ω.step t = .up ∧ P (levelPrefixCount ω (t.1 + 1))) := by
      ext t; simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨htd, hup_t, hPt⟩ ↦ ⟨?_, hup_t, hPt⟩,
        fun ⟨hlt, hup_t, hPt⟩ ↦ ⟨Nat.lt_trans hlt (Nat.lt_succ_of_lt hud), hup_t, hPt⟩⟩
      rcases lt_trichotomy t u with hlt | htu | hut
      · exact hlt
      · rw [htu] at hPt; exact (hnot hPt).elim
      · rcases lt_trichotomy t d with htd' | htd' | hdt
        · exfalso; have := hlev t hut htd'; rw [hup_t] at this; simp at this
        · rw [htd', hd_dn] at hup_t; simp at hup_t
        · exact (Nat.not_lt.mpr (Nat.lt_succ_iff.mp htd) hdt).elim
    have hfilt_dn (P : ℕ → Prop) [DecidablePred P] (hPd : P (levelPrefixCount ω (d.1 + 1))) :
        (univ.filter fun t : Fin p ↦
          t.1 < d.1 + 1 ∧ ω.step t = .down ∧ P (levelPrefixCount ω (t.1 + 1))) =
        insert d (univ.filter fun t : Fin p ↦
          t.1 < u.1 ∧ ω.step t = .down ∧ P (levelPrefixCount ω (t.1 + 1))) := by
      ext t; simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨htd, hdn_t, hPt⟩
        rcases lt_trichotomy t u with hlt | htu | hut
        · exact Or.inr ⟨hlt, hdn_t, hPt⟩
        · rw [htu, hu_up] at hdn_t; simp at hdn_t
        · rcases lt_trichotomy t d with htd' | htd' | hdt
          · exfalso; have := hlev t hut htd'; rw [hdn_t] at this; simp at this
          · exact Or.inl htd'
          · have : d.1 < t.1 := hdt; omega
      · rintro (rfl | ⟨hlt, hdn_t, hPt⟩)
        · exact ⟨Nat.lt_succ_self _, hd_dn, hPd⟩
        · exact ⟨by have : u.1 < d.1 := hud; omega, hdn_t, hPt⟩
    constructor
    · intro hue
      have hde : Even (levelPrefixCount ω (d.1 + 1)) := by
        obtain ⟨q, hq⟩ := hue; rw [hlev_ud, hq, hr0]; exact ⟨q + r0, by omega⟩
      rw [hfilt_dn Even hde, hfilt_up Odd (Nat.not_odd_iff_even.mpr hue),
        card_insert_of_notMem (by simp; have : u.1 < d.1 := hud; omega)] at hd2
      omega
    · intro huo
      have hdo : Odd (levelPrefixCount ω (d.1 + 1)) := by
        obtain ⟨q, hq⟩ := huo; rw [hlev_ud, hq, hr0]; exact ⟨q + r0, by omega⟩
      rw [hfilt_dn Odd hdo, hfilt_up Even (Nat.not_even_iff_odd.mpr huo),
        card_insert_of_notMem (by simp; have : u.1 < d.1 := hud; omega)] at hd1
      omega
  have hu_pos : 1 ≤ ω.height u.castSucc := by
    have hsum := sum_step_parities ω u.castSucc
    obtain ⟨h1, h2⟩ := hRB_fn u.1
    simp only [Fin.val_castSucc] at hsum
    rcases Nat.even_or_odd (levelPrefixCount ω (u.1 + 1)) with hue | huo
    · have hs := hslack.1 hue; omega
    · have hs := hslack.2 huo; omega
  have hM_ge2 : 2 ≤ ω.height u.succ := by have := (height_step_relation ω u).1 hu_up; omega
  let s' : Fin p → MotzkinStep := fun t ↦
    if t = u then .down else if t = d then .up else ω.step t
  let h' : Fin (p + 1) → ℕ := fun x ↦
    if u.1 < x.1 ∧ x.1 ≤ d.1 then ω.height x - 2 else ω.height x
  have hh0 : h' 0 = 0 := by simp [h', ω.height_zero]
  have hhl : h' (Fin.last p) = 0 := by
    have hnot : ¬ (u.1 < (Fin.last p).1 ∧ (Fin.last p).1 ≤ d.1) := by
      simp only [Fin.val_last]; have := d.isLt; omega
    dsimp only [h']; rw [ite_eq_right hnot, ω.height_last]
  have hne_ud : u ≠ d := ne_of_lt hud
  have hstep' : ∀ t : Fin p, (s' t).nextHeight? (h' t.castSucc) = some (h' t.succ) := fun t ↦ by
    have hrel := height_step_relation ω t
    dsimp only [s', h']
    rcases lt_trichotomy t u with htu | htu | hut
    · have h1 : t ≠ u := ne_of_lt htu
      have h2 : t ≠ d := ne_of_lt (lt_trans htu hud)
      have h3 : ¬ (u.1 < t.1 ∧ t.1 ≤ d.1) := fun h ↦ by have : t.1 < u.1 := htu; omega
      have h4 : ¬ (u.1 < t.1 + 1 ∧ t.1 + 1 ≤ d.1) := fun h ↦ by have : t.1 < u.1 := htu; omega
      simp only [h1, h2, ite_false, Fin.val_castSucc, Fin.val_succ, h3, h4]
      exact ω.nextHeight?_height_castSucc t
    · rw [htu]
      have h3 : ¬ (u.1 < u.1 ∧ u.1 ≤ d.1) := by simp
      have h4 : u.1 < u.1 + 1 ∧ u.1 + 1 ≤ d.1 := ⟨Nat.lt_succ_self _, hud⟩
      have hnz : ω.height u.castSucc ≠ 0 := by omega
      simp only [ite_true, Fin.val_castSucc, Fin.val_succ, h3, ite_false, h4,
        MotzkinStep.nextHeight?_down, hnz, Option.some.injEq]
      have := (height_step_relation ω u).1 hu_up
      change ω.height u.succ = ω.height u.castSucc + 1 at this
      change ω.height u.castSucc - 1 = ω.height u.succ - 2; omega
    · rcases lt_trichotomy t d with htd | htd | hdt
      · have h1 : t ≠ u := ne_of_gt hut
        have h2 : t ≠ d := ne_of_lt htd
        have h3 : u.1 < t.1 ∧ t.1 ≤ d.1 := ⟨hut, htd.le⟩
        have h4 : u.1 < t.1 + 1 ∧ t.1 + 1 ≤ d.1 := ⟨by have : u.1 < t.1 := hut; omega, htd⟩
        have hs_lvl := hlev t hut htd
        simp only [h1, h2, ite_false, hs_lvl, Fin.val_castSucc, Fin.val_succ, h3, h4,
          MotzkinStep.nextHeight?_level, Option.some.injEq]
        have := hrel.2.1 hs_lvl; change ω.height t.succ = ω.height t.castSucc at this
        change ω.height t.castSucc - 2 = ω.height t.succ - 2; omega
      · rw [htd]
        have h1 : d ≠ u := hne_ud.symm
        have h3 : u.1 < d.1 ∧ d.1 ≤ d.1 := ⟨hud, le_rfl⟩
        have h4 : ¬ (u.1 < d.1 + 1 ∧ d.1 + 1 ≤ d.1) := by omega
        have hd_ge2 : 2 ≤ ω.height d.castSucc := by rw [hplat d.castSucc hud le_rfl]; exact hM_ge2
        simp only [h1, ite_false, ite_true, Fin.val_castSucc, Fin.val_succ, h3, h4,
          MotzkinStep.nextHeight?_up, Option.some.injEq]
        have := (height_step_relation ω d).2.2 hd_dn
        change ω.height d.castSucc = ω.height d.succ + 1 at this
        change ω.height d.castSucc - 2 + 1 = ω.height d.succ; omega
      · have h1 : t ≠ u := ne_of_gt (lt_trans hud hdt)
        have h2 : t ≠ d := ne_of_gt hdt
        have h3 : ¬ (u.1 < t.1 ∧ t.1 ≤ d.1) := fun h ↦ by have : d.1 < t.1 := hdt; omega
        have h4 : ¬ (u.1 < t.1 + 1 ∧ t.1 + 1 ≤ d.1) := fun h ↦ by have : d.1 < t.1 := hdt; omega
        simp only [h1, h2, ite_false, Fin.val_castSucc, Fin.val_succ, h3, h4]
        exact ω.nextHeight?_height_castSucc t
  let ω' := motzkinOfSteps p 0 0 s' h' hh0 hhl hstep'
  have hω'_step : ∀ t : Fin p, ω'.step t = s' t := step_motzkinOfSteps p 0 0 s' h' hh0 hhl hstep'
  have hω'_height : ∀ x : Fin (p + 1), ω'.height x = h' x :=
    height_motzkinOfSteps p 0 0 s' h' hh0 hhl hstep'
  have hlev_eq : ∀ k : ℕ, levelPrefixCount ω' k = levelPrefixCount ω k := fun k ↦ by
    rw [levelPrefixCount_def, levelPrefixCount_def]
    congr 1; ext t; simp only [mem_filter, mem_univ, true_and, hω'_step, s']
    refine and_congr_right fun _ ↦ ?_
    by_cases htu : t = u
    · rw [htu]; simp [hu_up]
    · by_cases htd : t = d
      · rw [htd]; simp [hne_ud.symm, hd_dn]
      · simp [htu, htd]
  have hRB' : IsRedBlue ω' := by
    rw [isRedBlue_iff_forall_le]; intro i _; simp_rw [hlev_eq]
    rcases le_or_gt i u.1 with hiu | hui
    · have hsame (s : MotzkinStep) (P : ℕ → Prop) [DecidablePred P] :
          (univ.filter fun t : Fin p ↦
            t.1 < i ∧ ω'.step t = s ∧ P (levelPrefixCount ω (t.1 + 1))) =
          (univ.filter fun t : Fin p ↦
            t.1 < i ∧ ω.step t = s ∧ P (levelPrefixCount ω (t.1 + 1))) := by
        ext t; simp only [mem_filter, mem_univ, true_and, hω'_step, s']
        refine and_congr_right fun hti ↦ ?_
        have htu : t ≠ u := Fin.ne_of_val_ne (by omega)
        have htd : t ≠ d := Fin.ne_of_val_ne (by have : u.1 < d.1 := hud; omega)
        simp [htu, htd]
      rw [hsame, hsame, hsame, hsame]; exact hRB_fn i
    · rcases le_or_gt i (d.1) with hid | hdi
      · have hup_same (P : ℕ → Prop) [DecidablePred P] :
            (univ.filter fun t : Fin p ↦
              t.1 < i ∧ ω'.step t = .up ∧ P (levelPrefixCount ω (t.1 + 1))) =
            (univ.filter fun t : Fin p ↦
              t.1 < u.1 ∧ ω.step t = .up ∧ P (levelPrefixCount ω (t.1 + 1))) := by
          ext t; simp only [mem_filter, mem_univ, true_and, hω'_step, s']
          constructor
          · rintro ⟨hti, hst, hPt⟩
            rcases lt_trichotomy t u with hlt | htu | hut
            · rw [ite_eq_right (ne_of_lt hlt), ite_eq_right (ne_of_lt (lt_trans hlt hud))] at hst
              exact ⟨hlt, hst, hPt⟩
            · rw [ite_eq_left htu] at hst; simp at hst
            · rcases lt_trichotomy t d with htd' | htd' | hdt
              · rw [ite_eq_right (ne_of_gt hut), ite_eq_right (ne_of_lt htd'),
                  hlev t hut htd'] at hst
                simp at hst
              · rw [htd'] at hti; omega
              · have : d.1 < t.1 := hdt; omega
          · rintro ⟨hlt, hst, hPt⟩
            have htu : t ≠ u := Fin.ne_of_val_ne (by omega)
            have htd : t ≠ d := Fin.ne_of_val_ne (by have : u.1 < d.1 := hud; omega)
            rw [ite_eq_right htu, ite_eq_right htd]; exact ⟨by omega, hst, hPt⟩
        have hdn_ins (P : ℕ → Prop) [DecidablePred P] :
            #(univ.filter fun t : Fin p ↦
              t.1 < i ∧ ω'.step t = .down ∧ P (levelPrefixCount ω (t.1 + 1))) =
            #(univ.filter fun t : Fin p ↦
              t.1 < u.1 ∧ ω.step t = .down ∧ P (levelPrefixCount ω (t.1 + 1))) +
              if P (levelPrefixCount ω (u.1 + 1)) then 1 else 0 := by
          by_cases hPu : P (levelPrefixCount ω (u.1 + 1))
          · have hset : (univ.filter fun t : Fin p ↦
                t.1 < i ∧ ω'.step t = .down ∧ P (levelPrefixCount ω (t.1 + 1))) =
              insert u (univ.filter fun t : Fin p ↦
                t.1 < u.1 ∧ ω.step t = .down ∧ P (levelPrefixCount ω (t.1 + 1))) := by
              ext t; simp only [mem_filter, mem_univ, true_and, mem_insert, hω'_step, s']
              constructor
              · rintro ⟨hti, hst, hPt⟩
                rcases lt_trichotomy t u with hlt | htu | hut
                · rw [ite_eq_right (ne_of_lt hlt),
                    ite_eq_right (ne_of_lt (lt_trans hlt hud))] at hst
                  exact Or.inr ⟨hlt, hst, hPt⟩
                · exact Or.inl htu
                · rcases lt_trichotomy t d with htd' | htd' | hdt
                  · rw [ite_eq_right (ne_of_gt hut), ite_eq_right (ne_of_lt htd'),
                      hlev t hut htd'] at hst
                    simp at hst
                  · rw [htd'] at hti; omega
                  · have : d.1 < t.1 := hdt; omega
              · rintro (rfl | ⟨hlt, hst, hPt⟩)
                · simp [hui, hPu]
                · have htu : t ≠ u := Fin.ne_of_val_ne (by omega)
                  have htd : t ≠ d := Fin.ne_of_val_ne (by have : u.1 < d.1 := hud; omega)
                  rw [ite_eq_right htu, ite_eq_right htd]; exact ⟨by omega, hst, hPt⟩
            rw [hset, card_insert_of_notMem (by simp), ite_eq_left hPu]
          · have hset : (univ.filter fun t : Fin p ↦
                t.1 < i ∧ ω'.step t = .down ∧ P (levelPrefixCount ω (t.1 + 1))) =
              (univ.filter fun t : Fin p ↦
                t.1 < u.1 ∧ ω.step t = .down ∧ P (levelPrefixCount ω (t.1 + 1))) := by
              ext t; simp only [mem_filter, mem_univ, true_and, hω'_step, s']
              constructor
              · rintro ⟨hti, hst, hPt⟩
                rcases lt_trichotomy t u with hlt | htu | hut
                · rw [ite_eq_right (ne_of_lt hlt),
                    ite_eq_right (ne_of_lt (lt_trans hlt hud))] at hst
                  exact ⟨hlt, hst, hPt⟩
                · rw [htu] at hPt; exact (hPu hPt).elim
                · rcases lt_trichotomy t d with htd' | htd' | hdt
                  · rw [ite_eq_right (ne_of_gt hut), ite_eq_right (ne_of_lt htd'),
                      hlev t hut htd'] at hst
                    simp at hst
                  · rw [htd'] at hti; omega
                  · have : d.1 < t.1 := hdt; omega
              · rintro ⟨hlt, hst, hPt⟩
                have htu : t ≠ u := Fin.ne_of_val_ne (by omega)
                have htd : t ≠ d := Fin.ne_of_val_ne (by have : u.1 < d.1 := hud; omega)
                rw [ite_eq_right htu, ite_eq_right htd]; exact ⟨by omega, hst, hPt⟩
            rw [hset, ite_eq_right hPu, add_zero]
        rw [hup_same, hup_same, hdn_ins, hdn_ins]
        obtain ⟨hu1, hu2⟩ := hRB_fn u.1
        rcases Nat.even_or_odd (levelPrefixCount ω (u.1 + 1)) with hue | huo
        · have hnot : ¬ Odd (levelPrefixCount ω (u.1 + 1)) := Nat.not_odd_iff_even.mpr hue
          simp only [hue, hnot, ite_true, ite_false, add_zero]; exact ⟨hu1, hslack.1 hue⟩
        · have hnot : ¬ Even (levelPrefixCount ω (u.1 + 1)) := Nat.not_even_iff_odd.mpr huo
          simp only [huo, hnot, ite_true, ite_false, add_zero]; exact ⟨hslack.2 huo, hu2⟩
      · obtain ⟨r0, hr0⟩ := heven_r
        have hpar_ud : (Even (levelPrefixCount ω (u.1 + 1)) ↔ Even (levelPrefixCount ω (d.1 + 1))) ∧
            (Odd (levelPrefixCount ω (u.1 + 1)) ↔ Odd (levelPrefixCount ω (d.1 + 1))) := by
          rw [hlev_ud, hr0]
          exact ⟨⟨fun ⟨q, hq⟩ ↦ ⟨q + r0, by omega⟩, fun ⟨q, hq⟩ ↦ ⟨q - r0, by omega⟩⟩,
            ⟨fun ⟨q, hq⟩ ↦ ⟨q + r0, by omega⟩, fun ⟨q, hq⟩ ↦ ⟨q - r0, by omega⟩⟩⟩
        have hswap_card (s : MotzkinStep) (hs : s = .up ∨ s = .down)
            (P : ℕ → Prop) [DecidablePred P]
            (hPud : P (levelPrefixCount ω (u.1 + 1)) ↔ P (levelPrefixCount ω (d.1 + 1))) :
            #(univ.filter fun t : Fin p ↦
              t.1 < i ∧ ω'.step t = s ∧ P (levelPrefixCount ω (t.1 + 1))) =
            #(univ.filter fun t : Fin p ↦
              t.1 < i ∧ ω.step t = s ∧ P (levelPrefixCount ω (t.1 + 1))) := by
          let swapUD : Fin p → Fin p := fun t ↦ if t = u then d else if t = d then u else t
          refine card_bij (fun t _ ↦ swapUD t) (fun t ht ↦ ?_) (fun t₁ _ t₂ _ heq ↦ ?_)
            (fun t ht ↦ ?_)
          · obtain ⟨_, hti, hst, hPt⟩ := mem_filter.mp ht
            rw [hω'_step] at hst; dsimp only [s', swapUD] at hst ⊢
            by_cases htu : t = u
            · rw [ite_eq_left htu] at hst ⊢; rw [htu] at hPt
              rcases hs with rfl | rfl
              · simp at hst
              · exact mem_filter.mpr ⟨mem_univ _, by omega, hd_dn, hPud.mp hPt⟩
            · rw [ite_eq_right htu] at hst ⊢
              by_cases htd : t = d
              · rw [ite_eq_left htd] at hst ⊢; rw [htd] at hPt
                rcases hs with rfl | rfl
                · exact mem_filter.mpr ⟨mem_univ _, by have : u.1 < d.1 := hud; omega,
                    hu_up, hPud.mpr hPt⟩
                · simp at hst
              · rw [ite_eq_right htd] at hst ⊢
                exact mem_filter.mpr ⟨mem_univ _, hti, hst, hPt⟩
          · dsimp only [swapUD] at heq
            by_cases h1u : t₁ = u <;> by_cases h1d : t₁ = d <;>
              by_cases h2u : t₂ = u <;> by_cases h2d : t₂ = d <;>
              simp_all [hne_ud.symm]
          · obtain ⟨_, hti, hst, hPt⟩ := mem_filter.mp ht
            refine ⟨swapUD t, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
            · rw [hω'_step]; dsimp only [s', swapUD]
              by_cases htu : t = u
              · rw [ite_eq_left htu, ite_eq_right hne_ud.symm, ite_eq_left rfl]
                rw [htu] at hst hPt
                rcases hs with rfl | rfl
                · exact ⟨by omega, rfl, hPud.mp hPt⟩
                · rw [hu_up] at hst; simp at hst
              · rw [ite_eq_right htu]
                by_cases htd : t = d
                · rw [ite_eq_left htd, ite_eq_left rfl]; rw [htd] at hst hPt
                  rcases hs with rfl | rfl
                  · rw [hd_dn] at hst; simp at hst
                  · exact ⟨by have : u.1 < d.1 := hud; omega, rfl, hPud.mpr hPt⟩
                · rw [ite_eq_right htd, ite_eq_right htu, ite_eq_right htd]
                  exact ⟨hti, hst, hPt⟩
            · dsimp only [swapUD]
              by_cases htu : t = u
              · simp [htu, hne_ud.symm]
              · by_cases htd : t = d
                · simp [htd]
                · simp [htu, htd]
        rw [hswap_card .down (Or.inr rfl) Odd hpar_ud.2,
          hswap_card .up (Or.inl rfl) Even hpar_ud.1,
          hswap_card .down (Or.inr rfl) Even hpar_ud.1,
          hswap_card .up (Or.inl rfl) Odd hpar_ud.2]
        exact hRB_fn i
  let Rset : Finset (Fin (p + 1) × ℕ) :=
    (univ.filter fun x : Fin (p + 1) ↦ u.1 < x.1 ∧ x.1 ≤ d.1).biUnion fun x ↦
      {(x, ω.height u.succ - 2), (x, ω.height u.succ - 1)}
  have hdisj : Disjoint (latticePointsBelow ω') Rset := by
    rw [disjoint_left]; intro pt h1 h2
    rw [mem_latticePointsBelow, hω'_height] at h1
    simp only [Rset, mem_biUnion, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at h2
    obtain ⟨x, hx, rfl | rfl⟩ := h2 <;>
      (dsimp [h'] at h1; rw [ite_eq_left hx, hplat x hx.1 hx.2] at h1; omega)
  have hunion : latticePointsBelow ω = latticePointsBelow ω' ∪ Rset := by
    ext ⟨x, y⟩
    simp only [mem_union, mem_latticePointsBelow, hω'_height, Rset, mem_biUnion, mem_filter,
      mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    dsimp [h']
    by_cases hx : u.1 < x.1 ∧ x.1 ≤ d.1
    · rw [ite_eq_left hx, hplat x hx.1 hx.2]
      constructor
      · intro hy
        rcases lt_or_ge y (ω.height u.succ - 2) with hlt | hge
        · exact Or.inl hlt
        · right; refine ⟨x, hx, ?_⟩
          rcases eq_or_lt_of_le hge with rfl | hgt
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, by omega⟩
      · rintro (hlt | ⟨x', _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) <;> omega
    · rw [ite_eq_right hx]
      exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨x', hx', h''⟩ ↦ by
        rcases h'' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact (hx hx').elim⟩
  have hR_ne : Rset.Nonempty :=
    ⟨(u.succ, ω.height u.succ - 2), mem_biUnion.mpr ⟨u.succ,
      mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_self _, hud⟩, by simp⟩⟩
  have hcard_lt : #(latticePointsBelow ω') < #(latticePointsBelow ω) := by
    rw [hunion, card_union_of_disjoint hdisj]; have := Rset.card_pos.mpr hR_ne; omega
  refine ⟨ω', hRB', hcard_lt, fun hbal' ↦ ?_⟩
  have hR_bal : #(Rset.filter fun pt ↦ Even ((pt.1 : ℕ) + pt.2)) =
      #(Rset.filter fun pt ↦ Odd ((pt.1 : ℕ) + pt.2)) := by
    let flipY : Fin (p + 1) × ℕ → Fin (p + 1) × ℕ := fun pt ↦
      if pt.2 = ω.height u.succ - 2 then (pt.1, ω.height u.succ - 1)
      else (pt.1, ω.height u.succ - 2)
    have hneq_y : ω.height u.succ - 2 ≠ ω.height u.succ - 1 := by omega
    have hstep_y : ω.height u.succ - 1 = (ω.height u.succ - 2) + 1 := by omega
    refine card_bij (fun pt _ ↦ flipY pt) (fun pt hpt ↦ ?_) (fun pt₁ h₁ pt₂ h₂ heq ↦ ?_)
      (fun pt hpt ↦ ?_)
    · obtain ⟨hptR, hpe⟩ := mem_filter.mp hpt
      simp only [Rset, mem_biUnion, mem_filter, mem_univ, true_and, mem_insert,
        mem_singleton] at hptR
      obtain ⟨x, hx, rfl | rfl⟩ := hptR
      · dsimp [flipY]; rw [ite_eq_left rfl]
        refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, by simp⟩, ?_⟩
        obtain ⟨q, hq⟩ := hpe; exact ⟨q, by dsimp at hq ⊢; rw [hstep_y]; omega⟩
      · dsimp [flipY]; rw [ite_eq_right hneq_y.symm]
        refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, by simp⟩, ?_⟩
        obtain ⟨q, hq⟩ := hpe; dsimp at hq ⊢; rw [hstep_y] at hq; exact ⟨q - 1, by omega⟩
    · obtain ⟨h1R, _⟩ := mem_filter.mp h₁; obtain ⟨h2R, _⟩ := mem_filter.mp h₂
      simp only [Rset, mem_biUnion, mem_filter, mem_univ, true_and, mem_insert,
        mem_singleton] at h1R h2R
      obtain ⟨x₁, _, rfl | rfl⟩ := h1R <;> obtain ⟨x₂, _, rfl | rfl⟩ := h2R <;>
        simp_all [flipY, hneq_y.symm]
    · obtain ⟨hptR, hpo⟩ := mem_filter.mp hpt
      simp only [Rset, mem_biUnion, mem_filter, mem_univ, true_and, mem_insert,
        mem_singleton] at hptR
      obtain ⟨x, hx, rfl | rfl⟩ := hptR
      · refine ⟨(x, ω.height u.succ - 1), mem_filter.mpr
          ⟨mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, by simp⟩, ?_⟩, ?_⟩
        · obtain ⟨q, hq⟩ := hpo; dsimp at hq ⊢; rw [hstep_y]; exact ⟨q + 1, by omega⟩
        · dsimp [flipY]; rw [ite_eq_right hneq_y.symm]
      · refine ⟨(x, ω.height u.succ - 2), mem_filter.mpr
          ⟨mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, by simp⟩, ?_⟩, ?_⟩
        · obtain ⟨q, hq⟩ := hpo; dsimp at hq ⊢; rw [hstep_y] at hq; exact ⟨q, by omega⟩
        · dsimp [flipY]; rw [ite_eq_left rfl]
  rw [hunion, filter_union, filter_union,
    card_union_of_disjoint (disjoint_filter_filter hdisj),
    card_union_of_disjoint (disjoint_filter_filter hdisj), hbal', hR_bal]

/-- **Proposition (Red--Blue Lattice-Point Parity Balance)**: for any Motzkin path `ω` from `0` to
`0` satisfying `IsRedBlue ω`, the integer lattice points strictly below `ω` have equally many
even and odd coordinate sums `(x : ℕ) + y`. -/
theorem card_even_latticePointsBelow_eq_card_odd {p : ℕ} {ω : MotzkinPath p 0 0}
    (hRB : IsRedBlue ω) :
    #((latticePointsBelow ω).filter fun pt ↦ Even ((pt.1 : ℕ) + pt.2)) =
      #((latticePointsBelow ω).filter fun pt ↦ Odd ((pt.1 : ℕ) + pt.2)) := by
  suffices H : ∀ (N : ℕ) (ω : MotzkinPath p 0 0),
      #(latticePointsBelow ω) = N → IsRedBlue ω →
      #((latticePointsBelow ω).filter fun pt ↦ Even ((pt.1 : ℕ) + pt.2)) =
        #((latticePointsBelow ω).filter fun pt ↦ Odd ((pt.1 : ℕ) + pt.2)) by
    exact H #(latticePointsBelow ω) ω rfl hRB
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro ω hN hRB
    by_cases hne : ∃ x : Fin (p + 1), 0 < ω.height x
    · obtain ⟨u, d, hud, hu_up, hd_dn, hlev, hplat⟩ := exists_top_plateau ω hne
      rcases Nat.even_or_odd (d.1 - u.1 - 1) with hev | hod
      · obtain ⟨ω', hRB', hlt, himp⟩ := flip_top_plateau hRB hud hu_up hd_dn hlev hplat hev
        exact himp (ih #(latticePointsBelow ω') (hN ▸ hlt) ω' rfl hRB')
      · obtain ⟨ω', hRB', hlt, himp⟩ := flatten_top_plateau hRB hud hu_up hd_dn hlev hplat hod
        exact himp (ih #(latticePointsBelow ω') (hN ▸ hlt) ω' rfl hRB')
    · push Not at hne
      have hemp : latticePointsBelow ω = ∅ := by
        ext ⟨x, y⟩; simp only [mem_latticePointsBelow, notMem_empty, iff_false]
        have := hne x; omega
      simp [hemp]

end LatticePointParity

end Papers.arxiv_2509_16872

end
