module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01599.MonotoneCycles
public import Papers.arxiv_2501_01599.PrimitiveRootSubwords
public import Mathlib.Tactic.Ring

import Mathlib.Tactic.IntervalCases

/-!
# Sound Cases of Theorem 1.3 (`w = 0`, Cyclic, Exceptional, Empty)

This helper module for `MainTheorem.lean` establishes:
- `theorem_1_3_wind_zero` (Part 1),
- `theorem_1_3_cyclic_case` (Part 2),
- `theorem_1_3_exceptional_case` (Exceptional case: symmetric `D`, directed `C`),
- `theorem_1_3_empty_case` (`R / r < w`),
strictly inside `namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

private lemma transGen_of_reflTransGen_of_transGen_c {α : Type*} {R : α → α → Prop} {a b c : α}
    (h1 : Relation.ReflTransGen R a b) (h2 : Relation.TransGen R b c) :
    Relation.TransGen R a c := by
  induction h1 using Relation.ReflTransGen.head_induction_on with
  | refl => exact h2
  | head had _ ih => exact .head had ih

private lemma transGen_of_transGen_of_reflTransGen_c {α : Type*} {R : α → α → Prop} {a b c : α}
    (h1 : Relation.TransGen R a b) (h2 : Relation.ReflTransGen R b c) :
    Relation.TransGen R a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hbc ih => exact .tail ih hbc

private lemma reflTransGen_wind0_of_up {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    {a b : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hpath : Relation.ReflTransGen IsUpEdge a b) (ha : homWind a = 0) :
    Relation.ReflTransGen (fun p q ↦ homWind p = 0 ∧ homWind q = 0 ∧ IsUpEdge p q) a b := by
  induction hpath with
  | refl => exact .refl
  | @tail u v _ huv ih =>
    have hu : homWind u = 0 := by
      clear ih huv
      induction ‹Relation.ReflTransGen IsUpEdge a u› with
      | refl => exact ha
      | @tail p q _ hpq ihp =>
        rcases hpq.1.2 with hadj | hadj
        · rw [homWind_eq_of_adj hn hnc hadj]; exact ihp
        · rw [← homWind_eq_of_adj hn hnc hadj]; exact ihp
    have hv : homWind v = 0 := by
      rcases huv.1.2 with hadj | hadj
      · rw [homWind_eq_of_adj hn hnc hadj]; exact hu
      · rw [← homWind_eq_of_adj hn hnc hadj]; exact hu
    exact .tail ih ⟨hu, hv, huv⟩

private lemma reflTransGen_rev_wind0 {m n : ℕ} [NeZero m] [NeZero n] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    {a b : (reflexiveCycle m (revStr x)).Hom (reflexiveCycle n (revStr y))}
    (hpath : Relation.ReflTransGen IsUpEdge a b) (ha : homWind a = 0) :
    Relation.ReflTransGen (fun p q ↦ homWind p = 0 ∧ homWind q = 0 ∧ IsUpEdge p q)
      (revCodomainBackHom (revDomainBackHom b))
      (revCodomainBackHom (revDomainBackHom a)) := by
  have hnc_rev : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, revStr y j = .fwd) ∨ (∀ j, revStr y j = .bwd))) :=
    (revStr_strongNC_iff y).mpr hnc
  have h1 := reflTransGen_wind0_of_up hn hnc_rev hpath ha
  clear hpath ha
  induction h1 with
  | refl => exact .refl
  | @tail u v _ huv ih =>
    have hw_u : homWind (revCodomainBackHom (revDomainBackHom u)) = 0 := by
      rw [homWind_revCodomainBackHom hn, homWind_revDomainBackHom hn, huv.1, neg_neg]
    have hw_v : homWind (revCodomainBackHom (revDomainBackHom v)) = 0 := by
      rw [homWind_revCodomainBackHom hn, homWind_revDomainBackHom hn, huv.2.1, neg_neg]
    exact .head ⟨hw_v, hw_u, isUpEdge_revCodomainBackHom (isUpEdge_revDomainBackHom huv.2.2)⟩ ih

/-- **Theorem 1.3 (Part 1, `w = 0`)**: For `m, n ≥ 3` and non-contractible `D`, `Hom_0(C, D)`
consists of a single cyclic component containing a copy of `D` (`monZeroSubgraph x y ≃g D`). -/
theorem theorem_1_3_wind_zero {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd)))) :
    Nonempty (homWindSubgraph x y 0).WCC ∧
    Subsingleton (homWindSubgraph x y 0).WCC ∧
    IsCyclicSubgraph {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ = 0} ∧
    Nonempty ((monZeroSubgraph x y).Iso (reflexiveCycle n y)) := by
  have hcyc : IsCyclicSubgraph
      {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ = 0} := by
    intro φ hφ ψ hψ
    obtain ⟨φ', hpathφ, _, _, _, hconstφ⟩ := corollary_2_3_uptomono2 hm hn φ (by rw [hφ])
    have hφ'_eq : φ' = constHom x y (φ' 0) := RelHom.ext fun u ↦ hconstφ hφ u 0
    have hφ_up := reflTransGen_wind0_of_up hn hnc hpathφ hφ
    rw [hφ'_eq] at hφ_up
    let ψrev : (reflexiveCycle m (revStr x)).Hom (reflexiveCycle n (revStr y)) :=
      revDomainHom (revCodomainHom ψ)
    have hwrev : homWind ψrev = 0 := by
      dsimp only [ψrev]
      rw [homWind_revDomainHom hn, homWind_revCodomainHom hn, hψ, neg_zero, neg_zero]
    obtain ⟨χ', hpathψ, _, _, _, hconstψ⟩ := corollary_2_3_uptomono2 hm hn ψrev (by rw [hwrev])
    have hχ'_eq : χ' = constHom (revStr x) (revStr y) (χ' 0) := RelHom.ext fun u ↦ hconstψ hwrev u 0
    have hback_χ : revCodomainBackHom (revDomainBackHom χ') = constHom x y (-(χ' 0)) := by
      ext u
      rw [revCodomainBackHom_apply, revDomainBackHom_apply, hχ'_eq]
      rfl
    have hback_ψ : revCodomainBackHom (revDomainBackHom ψrev) = ψ :=
      RelHom.ext fun u ↦ by
        simp only [ψrev, revCodomainBackHom_apply, revDomainBackHom_apply,
          revDomainHom_apply, revCodomainHom_apply, neg_neg]
    have hψ_up := reflTransGen_rev_wind0 hn hnc hpathψ hwrev
    rw [hback_χ, hback_ψ] at hψ_up
    have hstep_const : ∀ j : ZMod n,
        (fun a b ↦ homWind a = 0 ∧ homWind b = 0 ∧ IsUpEdge a b)
          (constHom x y j) (constHom x y (j + 1)) := by
      intro j
      have hne : constHom x y j ≠ constHom x y (j + 1) := by
        intro heq
        exact zmod_ne_add_one (by omega) j (congrArg (fun f ↦ f 0) heq)
      refine ⟨homWind_constHom hn x y j, homWind_constHom hn x y (j +
        1), ⟨hne, ?_⟩, fun _ ↦ .inr rfl⟩
      rcases reflexiveCycle_adj_succ_or_pred n y j with h | h
      · exact .inl fun _ _ _ ↦ h
      · exact .inr fun _ _ _ ↦ h
    have hwalk_const : ∀ (a : ZMod n) (d : ℕ),
        Relation.ReflTransGen (fun p q ↦ homWind p = 0 ∧ homWind q = 0 ∧ IsUpEdge p q)
          (constHom x y a) (constHom x y (a + (d : ZMod n))) := by
      intro a d
      induction d with
      | zero => rw [Nat.cast_zero, add_zero]
      | succ d ih =>
        have hcast : a + ((d + 1 : ℕ) : ZMod n) = (a + (d : ZMod n)) + 1 := by push_cast; ring
        rw [hcast]
        exact .tail ih (hstep_const _)
    have hloop_const : ∀ a b : ZMod n,
        Relation.TransGen (fun p q ↦ homWind p = 0 ∧ homWind q = 0 ∧ IsUpEdge p q)
          (constHom x y a) (constHom x y b) := by
      intro a b
      have h1 := hstep_const a
      have h2 := hwalk_const (a + 1) (b - (a + 1)).val
      have heq : a + 1 + ((b - (a + 1)).val : ZMod n) = b := by
        rw [ZMod.natCast_zmod_val]; ring
      rw [heq] at h2
      exact transGen_of_transGen_of_reflTransGen_c (.single h1) h2
    exact transGen_of_reflTransGen_of_transGen_c hφ_up
      (transGen_of_transGen_of_reflTransGen_c (hloop_const (φ' 0) (-(χ' 0))) hψ_up)
  obtain ⟨hne, hsub⟩ := isCyclicSubgraph_homWind_wcc x y 0
    ⟨constHom x y 0, homWind_constHom hn x y 0⟩ hcyc
  exact ⟨hne, hsub, hcyc, ⟨fact_3_1_mon_zero_iso hn x y⟩⟩

/-- **Theorem 1.3 (Part 2, Cyclic Case)**: For `m, n ≥ 3`, non-contractible `D`, and `w ≥ 1`,
if `w * r < R` OR (`w * r = R` and `shiftExtendSet = Finset.univ`), then `Hom_w(C, D)` consists
of a single cyclic component. -/
theorem theorem_1_3_cyclic_case {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    {w : ℕ} (hw : 1 ≤ w)
    (hcond : w * (n / primitivePeriod y) < maxRepeatR x y ∨
      (w * (n / primitivePeriod y) = maxRepeatR x y ∧
        shiftExtendSet x y w (n / primitivePeriod y) = Finset.univ)) :
    Nonempty (homWindSubgraph x y w).WCC ∧
    Subsingleton (homWindSubgraph x y w).WCC ∧
    IsCyclicSubgraph {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ = w} := by
  have : NeZero (w * n) := ⟨by nlinarith [NeZero.pos n]⟩
  have hwn3 : 3 ≤ w * n := by nlinarith
  have hshift_all : shiftExtendSet x y w (n / primitivePeriod y) = Finset.univ := by
    rcases hcond with hlt | ⟨_, huniv⟩
    · exact shiftExtendSet_eq_univ_of_lt x y hw hlt
    · exact huniv
  have hall_wn : ∀ j : ZMod (w * n),
      SubwordStar (repeatStrPlusOne 1 (yPow w y) j) (fun k : Fin m ↦ x (k.val : ZMod m)) := by
    intro j
    have hiff := subwordStar_plusOne_yPow_iff_rootY x y hw j
    dsimp only at hiff
    rw [hiff]
    have hmem : (j.val : ZMod (primitivePeriod y)) ∈
        shiftExtendSet x y w (n / primitivePeriod y) := by
      rw [hshift_all]
      exact Finset.mem_univ _
    exact hmem
  have hwn_lt_m : w * n < m := by
    obtain ⟨γ, _⟩ := hall_wn 0
    have hle : 1 * (w * n) + 1 ≤ m := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective γ γ.injective
    omega
  have hnc_wn : 4 ≤ w * n ∨ (w * n = 3 ∧ ((∀ j, yPow w y j = .fwd) ∨
      (∀ j, yPow w y j = .bwd))) := by
    rcases eq_or_lt_of_le hwn3 with heq | hgt
    · have hw1 : w = 1 := by nlinarith
      have hn3 : n = 3 := by nlinarith
      subst hw1 hn3
      rcases hnc with h4 | ⟨_, hdir⟩
      · omega
      · right; refine ⟨rfl, ?_⟩
        rcases hdir with h | h
        · left; intro j; exact h _
        · right; intro j; exact h _
    · left; omega
  have hcyc1 := hom1_cyclic_of_all_shiftExtend hm hwn3 hwn_lt_m x (yPow w y) hnc_wn hall_wn
  have hcycW := (remark_1_2_wind_scaling hn x y hnc hw).2.2 hcyc1
  have hcycW' : IsCyclicSubgraph
      {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ = (w : ℤ)} := by
    convert hcycW using 1
  have hne1 : ∃ φw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y)),
      homWind φw = 1 := by
    obtain ⟨γ, hγ⟩ := hall_wn 0
    have hsub0 : SubwordStar (repeatStr 1 (shiftStr (0 : ZMod (w * n)) (yPow w y)))
        (fun k : Fin m ↦ x (k.val : ZMod m)) := by
      refine ⟨OrderEmbedding.ofStrictMono (fun t : Fin (1 * (w * n)) ↦ γ ⟨t.val, by omega⟩)
        (fun a b hab ↦ γ.strictMono (Fin.lt_def.mpr hab)), fun t ↦ ?_⟩
      have ht := hγ ⟨t.val, by omega⟩
      rw [repeatStrPlusOne_apply] at ht
      rw [repeatStr_apply, shiftStr_apply]
      exact ht
    obtain ⟨φw, _, hwind, _⟩ := (fact_1_5_monotone_wind_w hm hwn3 x (yPow w y) (le_refl 1) 0).mpr
      (by simpa using hsub0)
    exact ⟨φw, by simpa using hwind⟩
  obtain ⟨φw, hφw⟩ := hne1
  have hneW : ∃ φ : (reflexiveCycle m x).Hom (reflexiveCycle n y), homWind φ = (w : ℤ) :=
    ⟨coverHom hw φw, homWind_coverHom hn hw φw hφw⟩
  obtain ⟨hne_wcc, hsub_wcc⟩ := isCyclicSubgraph_homWind_wcc x y w hneW hcycW'
  exact ⟨hne_wcc, hsub_wcc, hcycW'⟩

private lemma exceptional_mul_eq_cyc {m : ℕ} [NeZero m] (hm : 4 ≤ m)
    (x y' : ZMod m → OrientationSym)
    (hys : ∀ j : ZMod m, y' j = .sym)
    (hxdir : (∀ i : ZMod m, x i = .fwd) ∨ (∀ i : ZMod m, x i = .bwd)) :
    IsCyclicSubgraph {φw : (reflexiveCycle m x).Hom (reflexiveCycle m y') | homWind φw = 1} := by
  have hm3 : 3 ≤ m := by omega
  have h_all_inc : ∀ φw : (reflexiveCycle m x).Hom (reflexiveCycle m y'),
      homWind φw = 1 → ∀ u : ZMod m, φw (u + 1) = φw u + 1 := by
    intro φw hφw u
    have hsum_m : homIncrease φw = (m : ℤ) := by
      have := homIncrease_eq_homWind_mul hm3 φw
      rw [hφw, one_mul] at this
      exact this
    by_contra hne
    have hlt1 : cycleStepSign (φw u) (φw (u + 1)) ≤ 0 := by
      rcases cycleStepSign_hom_mem hm3 φw u with h0 | h1 | hn1
      · omega
      · exact absurd (succ_of_cycleStepSign_eq_one hm3 φw u h1) hne
      · omega
    have hle1 : ∀ v : ZMod m, cycleStepSign (φw v) (φw (v + 1)) ≤ 1 := fun v ↦ by
      rcases cycleStepSign_hom_mem hm3 φw v with h0 | h1 | hn1 <;> omega
    have herase := Finset.add_sum_erase Finset.univ
      (fun v : ZMod m ↦ cycleStepSign (φw v) (φw (v + 1))) (Finset.mem_univ u)
    have hrest : ∑ v ∈ Finset.univ.erase u, cycleStepSign (φw v) (φw (v + 1)) ≤
        ((Finset.univ.erase u).card : ℤ) := by
      calc ∑ v ∈ Finset.univ.erase u, cycleStepSign (φw v) (φw (v + 1))
          ≤ ∑ _v ∈ Finset.univ.erase u, (1 : ℤ) := Finset.sum_le_sum fun v _ ↦ hle1 v
        _ = ((Finset.univ.erase u).card : ℤ) := by simp
    have hcard : (Finset.univ.erase u : Finset (ZMod m)).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, ZMod.card]
    change cycleStepSign (φw u) (φw (u + 1)) + _ = homIncrease φw at herase
    omega
  let shiftHom : ZMod m → (reflexiveCycle m x).Hom (reflexiveCycle m y') := fun k ↦
    ⟨fun u ↦ k + u, fun {u v} huv ↦ by
      simp only [reflexiveCycle_adj] at huv ⊢
      rcases huv with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact .inl rfl
      · exact .inr (.inl ⟨by ring, by rw [hys]; decide⟩)
      · exact .inr (.inr ⟨by ring, by rw [hys]; decide⟩)⟩
  have hshift_eq : ∀ φw : (reflexiveCycle m x).Hom (reflexiveCycle m y'),
      homWind φw = 1 → φw = shiftHom (φw 0) := by
    intro φw hφw
    have hinc := h_all_inc φw hφw
    have hnat : ∀ k : ℕ, φw (k : ZMod m) = φw 0 + (k : ZMod m) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => push_cast; rw [hinc _, ih]; ring
    ext u
    have hu := hnat u.val
    rwa [ZMod.natCast_zmod_val] at hu
  have hstep_up : ∀ k : ZMod m,
      homWind (shiftHom k) = 1 ∧ IsUpEdge (shiftHom k) (shiftHom (k + 1)) := by
    intro k
    have hinc_k : homIncrease (shiftHom k) = (m : ℤ) := by
      rw [homIncrease_def]
      calc ∑ u : ZMod m, cycleStepSign (k + u) (k + (u + 1))
          = ∑ _u : ZMod m, (1 : ℤ) := Finset.sum_congr rfl fun u _ ↦ by
              rw [show k + (u + 1) = (k + u) + 1 by ring, cycleStepSign_succ]
        _ = (m : ℤ) := by simp
    have hwk : homWind (shiftHom k) = 1 := by
      rw [homWind_def, hinc_k, Int.ediv_self (by omega)]
    refine ⟨hwk, ⟨fun heq ↦ zmod_ne_add_one (by omega) k
        (by simpa [shiftHom] using congrArg (fun f ↦ f 0) heq), ?_⟩,
      fun u ↦ .inr (by change (k + 1) + u = (k + u) + 1; ring)⟩
    rcases hxdir with hfwd | hbwd
    · right; intro u v huv
      simp only [reflexiveCycle_adj] at huv ⊢
      rcases huv with rfl | ⟨rfl, _⟩ | ⟨rfl, hne⟩
      · exact .inr (.inr ⟨by change (k + 1) + u = (k + u) + 1; ring, by rw [hys]; decide⟩)
      · exact .inl (by change (k + 1) + u = k + (u + 1); ring)
      · exact absurd (hfwd v) hne
    · left; intro u v huv
      simp only [reflexiveCycle_adj] at huv ⊢
      rcases huv with rfl | ⟨rfl, hne⟩ | ⟨rfl, _⟩
      · exact .inr (.inl ⟨by change (k + 1) + u = (k + u) + 1; ring, by rw [hys]; decide⟩)
      · exact absurd (hbwd u) hne
      · exact .inl (by change k + (v + 1) = (k + 1) + v; ring)
  have hwalk_shift : ∀ (a : ZMod m) (d : ℕ),
      Relation.ReflTransGen (fun p q ↦ homWind p = 1 ∧ homWind q = 1 ∧ IsUpEdge p q)
        (shiftHom a) (shiftHom (a + (d : ZMod m))) := by
    intro a d
    induction d with
    | zero => rw [Nat.cast_zero, add_zero]
    | succ d ih =>
      have hcast : a + ((d + 1 : ℕ) : ZMod m) = (a + (d : ZMod m)) + 1 := by push_cast; ring
      rw [hcast]
      exact .tail ih ⟨(hstep_up _).1, (hstep_up _).1, (hstep_up _).2⟩
  intro φw hφw ψw hψw
  rw [hshift_eq φw hφw, hshift_eq ψw hψw]
  have h1 := hstep_up (φw 0)
  have h2 := hwalk_shift (φw 0 + 1) (ψw 0 - (φw 0 + 1)).val
  have heq' : φw 0 + 1 + ((ψw 0 - (φw 0 + 1)).val : ZMod m) = ψw 0 := by
    rw [ZMod.natCast_zmod_val]; ring
  rw [heq'] at h2
  exact transGen_of_transGen_of_reflTransGen_c
    (.single ⟨h1.1, (hstep_up (φw 0 + 1)).1, h1.2⟩) h2

private lemma exceptional_mul_eq_case {m n : ℕ} [NeZero m] [NeZero n] (hm : 4 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    (hys : ∀ j : ZMod n, y j = .sym)
    (hxdir : (∀ i : ZMod m, x i = .fwd) ∨ (∀ i : ZMod m, x i = .bwd))
    {w : ℕ} (hw : 1 ≤ w) (heq : w * n = m) :
    Nonempty (homWindSubgraph x y w).WCC ∧
    Subsingleton (homWindSubgraph x y w).WCC ∧
    IsCyclicSubgraph {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ = w} := by
  subst heq
  have hwn4 : 4 ≤ w * n := hm
  have hys_pow : ∀ j : ZMod (w * n), yPow w y j = .sym := fun j ↦ hys _
  have hcyc1 : IsCyclicSubgraph
      {φw : (reflexiveCycle (w * n) x).Hom (reflexiveCycle (w * n) (yPow w y)) |
        homWind φw = 1} :=
    exceptional_mul_eq_cyc hwn4 x (yPow w y) hys_pow hxdir
  have hcycW := (remark_1_2_wind_scaling hn x y hnc hw).2.2 hcyc1
  have hcycW' : IsCyclicSubgraph
      {φ : (reflexiveCycle (w * n) x).Hom (reflexiveCycle n y) | homWind φ = (w : ℤ)} := by
    convert hcycW using 1
  have hneW : ∃ φ : (reflexiveCycle (w * n) x).Hom (reflexiveCycle n y),
      homWind φ = (w : ℤ) := by
    let φw : (reflexiveCycle (w * n) x).Hom (reflexiveCycle (w * n) (yPow w y)) :=
      ⟨fun u ↦ u, fun {u v} huv ↦ by
        simp only [reflexiveCycle_adj] at huv ⊢
        rcases huv with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact .inl rfl
        · exact .inr (.inl ⟨rfl, by rw [hys_pow]; decide⟩)
        · exact .inr (.inr ⟨rfl, by rw [hys_pow]; decide⟩)⟩
    have hwφ : homWind φw = 1 := by
      have hwn3 : 3 ≤ w * n := by omega
      have hinc : homIncrease φw = ((w * n : ℕ) : ℤ) := by
        rw [homIncrease_def]
        calc ∑ u : ZMod (w * n), cycleStepSign (φw u) (φw (u + 1))
            = ∑ _u : ZMod (w * n), (1 : ℤ) := Finset.sum_congr rfl fun u _ ↦ by
                change cycleStepSign u (u + 1) = 1
                rw [cycleStepSign_succ]
          _ = ((w * n : ℕ) : ℤ) := by simp
      rw [homWind_def, hinc, Int.ediv_self (by omega)]
    exact ⟨coverHom hw φw, homWind_coverHom hn hw φw hwφ⟩
  obtain ⟨hne_wcc, hsub_wcc⟩ := isCyclicSubgraph_homWind_wcc x y w hneW hcycW'
  exact ⟨hne_wcc, hsub_wcc, hcycW'⟩

/-- **Theorem 1.3 (Exceptional Case)**: If `D` is symmetric (`∀ j, y j = .sym`), `C` is directed,
and `0 < w * r ≤ R`, then `Hom_w(C, D)` consists of a single cyclic component. -/
theorem theorem_1_3_exceptional_case {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    (hys : ∀ j : ZMod n, y j = .sym)
    (hxdir : (∀ i : ZMod m, x i = .fwd) ∨ (∀ i : ZMod m, x i = .bwd))
    {w : ℕ} (hw : 1 ≤ w) (hle : w * (n / primitivePeriod y) ≤ maxRepeatR x y) :
    Nonempty (homWindSubgraph x y w).WCC ∧
    Subsingleton (homWindSubgraph x y w).WCC ∧
    IsCyclicSubgraph {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ = w} := by
  have hn4 : 4 ≤ n := by
    rcases hnc with h4 | ⟨_, hdir⟩
    · exact h4
    · rcases hdir with h | h <;> have h0 := h 0 <;> rw [hys 0] at h0 <;> cases h0
  have hp1 : primitivePeriod y = 1 := by
    rw [primitivePeriod_def, Nat.find_eq_iff]
    exact ⟨⟨by decide, fun j ↦ by rw [hys, hys]⟩, fun k hk _ ↦ by omega⟩
  have hR_eq : maxRepeatR x y = m := by
    rw [maxRepeatR_eq_with x y hp1, maxRepeatRWith_def]
    apply le_antisymm
    · refine Finset.sup_le fun R hR ↦ ?_
      rw [Finset.mem_range] at hR
      split_ifs <;> omega
    · refine Finset.le_sup_of_le (b := m) (Finset.mem_range.mpr (by omega)) ?_
      have hm_sub : SubwordStar (fun k : Fin (m * 1) ↦
          shiftStr (0 : ZMod 1) (fun j : ZMod 1 ↦ y (j.val : ZMod n)) (k.val : ZMod 1))
          (fun k : Fin m ↦ x (k.val : ZMod m)) := by
        refine ⟨OrderEmbedding.ofStrictMono (fun k : Fin (m * 1) ↦ ⟨k.val, by omega⟩)
          (fun a b hab ↦ Fin.lt_def.mpr hab), fun k ↦ ?_⟩
        dsimp only
        rw [shiftStr_apply, hys]
        exact OrientationSym.sym_leStar _
      rw [ite_eq_left_iff.mpr (fun hn' ↦ absurd ⟨0, hm_sub⟩ hn')]
  have hwn_le_m : w * n ≤ m := by
    have hr_eq : n / primitivePeriod y = n := by rw [hp1, Nat.div_one]
    rw [hr_eq, hR_eq] at hle
    exact hle
  rcases lt_or_eq_of_le hwn_le_m with hlt | heq
  · have hlt_R : w * (n / primitivePeriod y) < maxRepeatR x y := by
      rw [hp1, Nat.div_one, hR_eq]; exact hlt
    exact theorem_1_3_cyclic_case hm hn x y hnc hw (.inl hlt_R)
  · have hm4 : 4 ≤ m := by nlinarith
    exact exceptional_mul_eq_case hm4 hn x y hnc hys hxdir hw heq

/-- **Theorem 1.3 (Empty Case)**: For `m, n ≥ 3`, non-contractible `D`, and `w : ℕ`, if
`R < w * r`, then `Hom_w(C, D)` is empty. -/
theorem theorem_1_3_empty_case {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    (w : ℕ) (hlt : maxRepeatR x y < w * (n / primitivePeriod y)) :
    IsEmpty {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) // homWind φ = (w : ℤ)} := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_⟩
  have hw_pos : 1 ≤ w := by
    by_contra h0
    have hw0 : w = 0 := by omega
    rw [hw0, zero_mul] at hlt
    omega
  have : NeZero (w * n) := ⟨by nlinarith [NeZero.pos n]⟩
  have hwn3 : 3 ≤ w * n := by nlinarith
  obtain ⟨φw, hφw, _⟩ := (remark_1_2_wind_scaling hn x y hnc hw_pos).1 φ hφ
  obtain ⟨ψw, _, hinc_eq, _, hinc, _⟩ := corollary_2_3_uptomono2 hm hwn3 φw (by rw [hφw]; omega)
  have hψw_inc := hinc (by rw [hφw]; omega)
  have hψw_w : homWind ψw = 1 := by
    rw [homWind_def, hinc_eq, ← homWind_def, hφw]
  have hsub_wn := (fact_1_5_monotone_wind_w hm hwn3 x (yPow w y) (le_refl 1) (ψw 0)).mp
    ⟨ψw, hψw_inc, by simpa using hψw_w, rfl⟩
  have hiff := subwordStar_repeat_yPow_iff_rootY x y hw_pos (ψw 0)
  dsimp only at hiff
  rw [hiff] at hsub_wn
  have hle_R := le_maxRepeatR_of_exists_subword x y (w * (n / primitivePeriod y))
    ⟨((ψw 0).val : ZMod (primitivePeriod y)), hsub_wn⟩
  omega

end Papers.arxiv_2501_01599
