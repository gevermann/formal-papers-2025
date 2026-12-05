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

public import Papers.arxiv_2501_01599.NonCyclicMulEq
public import Mathlib.Tactic.Ring

import Mathlib.Tactic.IntervalCases

/-!
# Non-Cyclic Component Count of Repaired `Theorem 1.3` (`theorem_1_3_noncyclic_case`)

This helper module for `MainTheorem.lean` proves `theorem_1_3_noncyclic_case`:
when `0 < w`, `w * r = R`, `shiftExtendSet ≠ Finset.univ`, and `C, D` are outside the
exceptional case, `Hom_w(C, D)` is non-cyclic and its number of connected components equals
`r * #{i : ZMod s | σ^i(√D)^(w*r) ≤* C ∧ σ^i(√D)^(w*r) y_{i+1} ≰* C}`,
strictly inside `namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

private lemma reflTransGen_wind1_of_fiber {m n : ℕ} [NeZero m]
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {i : ZMod n}
    {a b : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hc : Relation.ReflTransGen (fun u v ↦ IsOneStepUpEdge u v ∧ IsIncreasingHom u ∧
      IsIncreasingHom v ∧ homWind u = 1 ∧ homWind v = 1 ∧ u 0 = i ∧ v 0 = i) a b) :
    Relation.ReflTransGen (fun u v ↦ homWind u = 1 ∧ homWind v = 1 ∧ IsUpEdge u v) a b := by
  induction hc with
  | refl => exact .refl
  | @tail u v _ huv ih => exact .tail ih ⟨huv.2.2.2.1, huv.2.2.2.2.1, huv.1.1⟩

private lemma wrapProj_monotonePushUp_zero {m n : ℕ} [NeZero m] [NeZero n]
    (hn : 3 ≤ n) {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    {w : ℕ} (hwn3 : 3 ≤ w * n) (hw : 1 ≤ w)
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (hinc : 0 < homIncrease φ)
    (φw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y)))
    (hinc_w : 0 < homIncrease φw) (hcov : coverHom hw φw = φ) :
    wrapProj w n (monotonePushUp hwn3 φw hinc_w 0) =
      monotonePushUp hn φ hinc 0 := by
  rw [show (0 : ZMod m) = ((0 : ℤ) : ZMod m) from Int.cast_zero.symm,
    monotonePushUp_apply_int hwn3 φw hinc_w 0,
    monotonePushUp_apply_int hn φ hinc 0, map_add, wrapProj_apply_int]
  have h0 : wrapProj w n (φw 0) = φ 0 := by rw [← hcov, coverHom_apply]
  have hp := pushUpLiftInt_coverHom hn hw φw 0
  rw [hcov] at hp
  rw [h0, hp]

/-- **Theorem 1.3 (Part 3, Repaired Non-Cyclic Case)**: For `m, n ≥ 3`, non-contractible `D`,
`0 < w`, `w * r = R`, and `shiftExtendSet ≠ Finset.univ` outside the exceptional case (`D`
symmetric ∧ `C` directed), `Hom_w(C, D)` is NOT cyclic and has `r * #{i : ZMod s | σ^i(√D)^(w*r)
≤* C ∧ σ^i(√D)^(w*r) y_{i+1} ≰* C}` connected components. -/
theorem theorem_1_3_noncyclic_case {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    (hnonexc : ¬ ((∀ j : ZMod n, y j = .sym) ∧
      ((∀ i : ZMod m, x i = .fwd) ∨ (∀ i : ZMod m, x i = .bwd))))
    {w : ℕ} (hw : 1 ≤ w)
    (heqR : w * (n / primitivePeriod y) = maxRepeatR x y)
    (hnot_all : shiftExtendSet x y w (n / primitivePeriod y) ≠ Finset.univ) :
    let s := primitivePeriod y
    let r := n / s
    let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
    Nat.card (homWindSubgraph x y w).WCC =
      r * (Finset.univ.filter fun i : ZMod s ↦
        SubwordStar (fun k : Fin (w * r * s) ↦ shiftStr i rootY (k.val : ZMod s))
          (fun k : Fin m ↦ x (k.val : ZMod m)) ∧
        i ∉ shiftExtendSet x y w r).card ∧
    ¬ IsCyclicSubgraph {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ = w} := by
  let s := primitivePeriod y
  let r := n / s
  let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
  have hs_pos : 0 < s := primitivePeriod_pos y
  have hr_mul : r * s = n := Nat.div_mul_cancel (primitivePeriod_dvd y)
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hr_mul; have := NeZero.pos n; omega
  have : NeZero s := ⟨by omega⟩
  have : NeZero r := ⟨by omega⟩
  have : NeZero (w * n) := ⟨by nlinarith [NeZero.pos n]⟩
  have hwn3 : 3 ≤ w * n := by nlinarith
  have hR_witness := exists_subword_of_le_maxRepeatR x y (w * r) (by rw [heqR])
  obtain ⟨i₀, α₀, _⟩ := hR_witness
  have hwn_le_m : w * n ≤ m := by
    have hcard : w * r * s ≤ m := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective α₀ α₀.injective
    have hlen : w * r * s = w * n := by rw [← hr_mul]; ring
    omega
  rcases eq_or_lt_of_le hwn_le_m with hwn_eq | hwn_lt
  · exact noncyclic_mul_eq_case hm hn x y hnc hnonexc hw hwn_eq.symm
      (exists_subword_of_le_maxRepeatR x y (w * r) (by rw [heqR]))
  · have h_bad_ex : ∃ i_bad : ZMod s, i_bad ∉ shiftExtendSet x y w r := by
      by_contra hnone
      push Not at hnone
      apply hnot_all; ext j
      exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ hnone j⟩
    obtain ⟨i_bad, hi_bad⟩ := h_bad_ex
    have hex_bad : ∀ j : ZMod n, ∃ t : ℕ, ((j + (t : ZMod n)).val : ZMod s) ∉
        shiftExtendSet x y w r := by
      intro j
      refine ⟨(i_bad - (j.val : ZMod s)).val, ?_⟩
      rw [zmod_add_nat_val_cast_s (primitivePeriod_dvd y), ZMod.natCast_zmod_val,
        add_sub_cancel]
      exact hi_bad
    let stepsToBad : ZMod n → ℕ := fun j ↦ Nat.find (hex_bad j)
    let intervalEndN : ZMod n → ZMod n := fun j ↦ j + (stepsToBad j : ZMod n)
    have hend_not_mem : ∀ j : ZMod n, ((intervalEndN j).val : ZMod s) ∉
        shiftExtendSet x y w r := fun j ↦ Nat.find_spec (hex_bad j)
    have hprefix_mem : ∀ (j : ZMod n) (t : ℕ), t < stepsToBad j →
        ((j + (t : ZMod n)).val : ZMod s) ∈ shiftExtendSet x y w r := by
      intro j t ht
      by_contra hnot
      exact Nat.find_min (hex_bad j) ht hnot
    let GoodAndBad : Finset (ZMod s) := Finset.univ.filter fun i : ZMod s ↦
      SubwordStar (fun k : Fin (w * r * s) ↦ shiftStr i rootY (k.val : ZMod s))
        (fun k : Fin m ↦ x (k.val : ZMod m)) ∧
      i ∉ shiftExtendSet x y w r
    have hgood_succ : ∀ i : ZMod s, i ∈ shiftExtendSet x y w r →
        SubwordStar (fun k : Fin (w * r * s) ↦ shiftStr (i + 1) rootY (k.val : ZMod s))
          (fun k : Fin m ↦ x (k.val : ZMod m)) := by
      intro i hi
      change i ∈ shiftExtendSetWith (s := s) x y w r at hi
      rw [mem_shiftExtendSetWith] at hi
      obtain ⟨γ, hγ⟩ := hi
      refine ⟨OrderEmbedding.ofStrictMono (fun k : Fin (w * r * s) ↦ γ ⟨k.val + 1, by omega⟩)
        (fun a b hab ↦ γ.strictMono (Fin.lt_def.mpr (by dsimp; omega))), fun k ↦ ?_⟩
      have hk := hγ ⟨k.val + 1, by omega⟩
      rw [repeatStrPlusOne_apply] at hk
      change (shiftStr (i + 1) rootY (k.val : ZMod s)).leStar _
      rw [shiftStr_apply]
      have hcast : i + (((⟨k.val + 1, by omega⟩ : Fin (w * r * s + 1)).val : ℕ) : ZMod s) =
          i + 1 + (k.val : ZMod s) := by
        dsimp only [Fin.val_mk]; push_cast; ring
      rwa [hcast] at hk
    have hend_mem_GB : ∀ j : ZMod n,
        SubwordStar (fun k : Fin (w * r * s) ↦
          shiftStr (j.val : ZMod s) rootY (k.val : ZMod s))
          (fun k : Fin m ↦ x (k.val : ZMod m)) →
        ((intervalEndN j).val : ZMod s) ∈ GoodAndBad := by
      intro j hgood
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hend_not_mem j⟩
      rcases Nat.eq_zero_or_pos (stepsToBad j) with hz | hpos
      · simpa [intervalEndN, hz] using hgood
      · have hprev := hprefix_mem j (stepsToBad j - 1) (by omega)
        have hsucc := hgood_succ _ hprev
        have hcast : ((intervalEndN j).val : ZMod s) =
            ((j + ((stepsToBad j - 1 : ℕ) : ZMod n)).val : ZMod s) + 1 := by
          dsimp only [intervalEndN]
          rw [zmod_add_nat_val_cast_s (primitivePeriod_dvd y),
            zmod_add_nat_val_cast_s (primitivePeriod_dvd y)]
          have h1 : stepsToBad j = (stepsToBad j - 1) + 1 := by omega
          conv_lhs => rw [h1]
          push_cast; ring
        rwa [hcast]
    have hend_step : ∀ j : ZMod n, ((j.val : ZMod s) ∈ shiftExtendSet x y w r) →
        intervalEndN (j + 1) = intervalEndN j := by
      intro j hj
      have hpos : 1 ≤ stepsToBad j := by
        by_contra h0
        have hst0 : stepsToBad j = 0 := by omega
        have hspec := hend_not_mem j
        dsimp only [intervalEndN] at hspec
        rw [hst0, Nat.cast_zero, add_zero] at hspec
        exact hspec hj
      have hsteps_eq : stepsToBad (j + 1) = stepsToBad j - 1 := by
        dsimp only [stepsToBad]
        rw [Nat.find_eq_iff]
        refine ⟨?_, fun k hk hbad ↦ ?_⟩
        · have h1 : j + 1 + ((stepsToBad j - 1 : ℕ) : ZMod n) =
              j + (stepsToBad j : ZMod n) := by
            have heq' : stepsToBad j = 1 + (stepsToBad j - 1) := by omega
            conv_rhs => rw [heq']
            push_cast; ring
          rw [h1]
          exact hend_not_mem j
        · have h1 : j + 1 + (k : ZMod n) = j + ((k + 1 : ℕ) : ZMod n) := by push_cast; ring
          rw [h1] at hbad
          have hlt : k + 1 < stepsToBad j := by dsimp only [stepsToBad] at hk ⊢; omega
          exact hbad (hprefix_mem j (k + 1) hlt)
      dsimp only [intervalEndN]
      rw [hsteps_eq]
      have heq' : stepsToBad j = 1 + (stepsToBad j - 1) := by omega
      conv_rhs => rw [heq']
      push_cast; ring
    have hend_self : ∀ j : ZMod n, ((j.val : ZMod s) ∉ shiftExtendSet x y w r) →
        intervalEndN j = j := by
      intro j hj
      have h0 : stepsToBad j = 0 := by
        dsimp only [stepsToBad]
        rw [Nat.find_eq_iff]
        exact ⟨by simpa using hj, fun k hk _ ↦ by omega⟩
      simp [intervalEndN, h0]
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
    let V := {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) // homWind φ = (w : ℤ)}
    let J := {j : ZMod n // (j.val : ZMod s) ∈ GoodAndBad}
    have hinc_pos_of_V : ∀ φ : V, 0 < homIncrease φ.1 := fun φ ↦ by
      have := homIncrease_eq_homWind_mul hn φ.1
      rw [φ.2] at this
      nlinarith [NeZero.pos n]
    let toBase : V → ZMod n := fun φ ↦ monotonePushUp hn φ.1 (hinc_pos_of_V φ) 0
    let toEnd : V → ZMod n := fun φ ↦ intervalEndN (toBase φ)
    have hbase_good : ∀ φ : V, SubwordStar (fun k : Fin (w * r * s) ↦
        shiftStr ((toBase φ).val : ZMod s) rootY (k.val : ZMod s))
        (fun k : Fin m ↦ x (k.val : ZMod m)) := by
      intro φ
      let i₀ : ZMod (w * n) := ((φ.1 0).val : ZMod (w * n))
      have hi₀ : wrapProj w n i₀ = φ.1 0 := by
        dsimp only [i₀]; rw [wrapProj_apply_nat, ZMod.natCast_zmod_val]
      let φw := liftHom hn φ.1 hw φ.2 i₀ hi₀
      have hinc_w : 0 < homIncrease φw := by
        have := homIncrease_eq_homWind_mul hwn3 φw
        rw [homWind_liftHom hn φ.1 hw φ.2 i₀ hi₀, one_mul] at this
        omega
      let φw_push := monotonePushUp hwn3 φw hinc_w
      have hinc_push := monotonePushUp_isIncreasingHom hwn3 φw hinc_w
      have hw_push : homWind φw_push = 1 :=
        (monotonePushUp_homWind hwn3 φw hinc_w).trans (homWind_liftHom hn φ.1 hw φ.2 i₀ hi₀)
      have hwrap0 : wrapProj w n (φw_push 0) = toBase φ :=
        wrapProj_monotonePushUp_zero hn hwn3 hw φ.1 (hinc_pos_of_V φ) φw hinc_w
          (coverHom_liftHom hn φ.1 hw φ.2 i₀ hi₀)
      have hsub_wn := (fact_1_5_monotone_wind_w hm hwn3 x (yPow w y) (le_refl 1) (φw_push 0)).mp
        ⟨φw_push, hinc_push, by simpa using hw_push, rfl⟩
      have hiff := subwordStar_repeat_yPow_iff_rootY x y hw (φw_push 0)
      dsimp only at hiff
      rw [hiff] at hsub_wn
      have hmod : (((φw_push 0).val : ℕ) : ZMod s) = ((toBase φ).val : ZMod s) := by
        rw [← zmod_wrap_val_cast_s (primitivePeriod_dvd y) (φw_push 0), hwrap0]
      rwa [← hmod]
    have hend_up : ∀ φ ψ : V, IsUpEdge φ.1 ψ.1 → toEnd φ = toEnd ψ := by
      intro φ ψ hup
      let i₀ : ZMod (w * n) := ((φ.1 0).val : ZMod (w * n))
      have hi₀ : wrapProj w n i₀ = φ.1 0 := by
        dsimp only [i₀]; rw [wrapProj_apply_nat, ZMod.natCast_zmod_val]
      let φw := liftHom hn φ.1 hw φ.2 i₀ hi₀
      have hcovφ : coverHom hw φw = φ.1 := coverHom_liftHom hn φ.1 hw φ.2 i₀ hi₀
      have hup' : IsUpEdge (coverHom hw φw) ψ.1 := by rwa [hcovφ]
      obtain ⟨ψw, hcovψ, hupw⟩ := liftUpEdge hn hnc hw φw hup'
      have hwφ : homWind φw = 1 := homWind_liftHom hn φ.1 hw φ.2 i₀ hi₀
      have hinc_wφ : 0 < homIncrease φw := homIncrease_pos_of_homWind_one hwn3 hwφ
      obtain ⟨hinc_wψ, hstep_plus, hpush⟩ := monotonePushUp_of_isUpEdge hwn3 hnc_wn hupw hinc_wφ
      have hwψ : homWind ψw = 1 := by
        rcases hupw.1.2 with hadj | hadj
        · rw [homWind_eq_of_adj hwn3 hnc_wn hadj]; exact hwφ
        · rw [← homWind_eq_of_adj hwn3 hnc_wn hadj]; exact hwφ
      have hwrapφ : wrapProj w n (monotonePushUp hwn3 φw hinc_wφ 0) = toBase φ :=
        wrapProj_monotonePushUp_zero hn hwn3 hw φ.1 (hinc_pos_of_V φ) φw hinc_wφ hcovφ
      have hwrapψ : wrapProj w n (monotonePushUp hwn3 ψw hinc_wψ 0) = toBase ψ :=
        wrapProj_monotonePushUp_zero hn hwn3 hw ψ.1 (hinc_pos_of_V ψ) ψw hinc_wψ hcovψ
      rcases hpush with heq_push | hup_push
      · have hb_eq : toBase φ = toBase ψ := by
          rw [← hwrapφ, ← hwrapψ, heq_push]
        dsimp only [toEnd]; rw [hb_eq]
      · rcases hstep_plus 0 with h0 | h0
        · have hb_eq : toBase φ = toBase ψ := by
            rw [← hwrapφ, ← hwrapψ, h0]
          dsimp only [toEnd]; rw [hb_eq]
        · have hinφ : inMonPlus hwn3 (monotonePushUp hwn3 φw hinc_wφ 0) φw :=
            ⟨hinc_wφ, hwφ, rfl⟩
          have hninψ : ¬ inMonPlus hwn3 (monotonePushUp hwn3 φw hinc_wφ 0) ψw := by
            intro hmem
            have heq0 := inMonPlus_unique hwn3 hmem ⟨hinc_wψ, hwψ, rfl⟩
            rw [h0] at heq0
            have hm2 : 2 ≤ w * n := by omega
            exact zmod_ne_add_one hm2 _ heq0
          have hsub_wn := (prop_3_7_mon_reduction hm hwn3 hwn_lt x (yPow w y) hnc_wn
            (monotonePushUp hwn3 φw hinc_wφ 0)).1.mp ⟨φw, ψw, hinφ, hninψ, hupw⟩
          have hiff := subwordStar_plusOne_yPow_iff_rootY x y hw (monotonePushUp hwn3 φw hinc_wφ 0)
          dsimp only at hiff
          rw [hiff] at hsub_wn
          have hmod : (((monotonePushUp hwn3 φw hinc_wφ 0).val : ℕ) : ZMod s) =
              ((toBase φ).val : ZMod s) := by
            rw [← zmod_wrap_val_cast_s (primitivePeriod_dvd y), hwrapφ]
          rw [hmod] at hsub_wn
          have hbaseψ : toBase ψ = toBase φ + 1 := by
            rw [← hwrapψ, h0, map_add, wrapProj_one, hwrapφ]
          dsimp only [toEnd]
          rw [hbaseψ, hend_step (toBase φ) hsub_wn]
    have hend_reach : ∀ a b : V,
        (homWindSubgraph x y w).toSimpleGraphInclusive.Reachable a b → toEnd a = toEnd b := by
      have hwalk : ∀ {a0 b0 : (reflexiveCycle m x).Hom (reflexiveCycle n y)},
          Relation.ReflTransGen (fun p q ↦ IsUpEdge p q ∨ IsUpEdge q p) a0 b0 →
          ∀ (ha0 : homWind a0 = (w : ℤ)) (hb0 : homWind b0 = (w : ℤ)),
            toEnd ⟨a0, ha0⟩ = toEnd ⟨b0, hb0⟩ := by
        intro a0 b0 hsp
        induction hsp with
        | refl => intro ha0 hb0; rfl
        | @tail u v _ huv ih =>
          intro ha0 hv0
          have hu0 : homWind u = (w : ℤ) := by
            rcases huv with hup | hdn
            · rcases hup.1.2 with hadj | hadj
              · rw [← hv0]; exact (homWind_eq_of_adj hn hnc hadj).symm
              · rw [← hv0]; exact homWind_eq_of_adj hn hnc hadj
            · rcases hdn.1.2 with hadj | hadj
              · rw [← hv0]; exact homWind_eq_of_adj hn hnc hadj
              · rw [← hv0]; exact (homWind_eq_of_adj hn hnc hadj).symm
          refine (ih ha0 hu0).trans ?_
          rcases huv with hup | hdn
          · exact hend_up ⟨u, hu0⟩ ⟨v, hv0⟩ hup
          · exact (hend_up ⟨v, hv0⟩ ⟨u, hu0⟩ hdn).symm
      intro a b hreach
      have hr := (homWindSubgraph_reachable_iff hn x y hnc w a.2 b.2).mp hreach
      exact hwalk (reachable_splits_to_up_or_down hn hnc hr) a.2 b.2
    let toJ : V → J := fun φ ↦ ⟨toEnd φ, hend_mem_GB (toBase φ) (hbase_good φ)⟩
    let jGood_to_sel : ∀ j : ZMod (w * n),
        SubwordStar (fun k : Fin (w * r * s) ↦ shiftStr (j.val : ZMod s) rootY (k.val : ZMod s))
          (fun k : Fin m ↦ x (k.val : ZMod m)) →
        Nonempty (SelectionSubword x (yPow w y) 1 j) := by
      intro j hj
      have hiff := subwordStar_repeat_yPow_iff_rootY x y hw j
      dsimp only at hiff
      rw [← hiff] at hj
      obtain ⟨α, hα⟩ := hj
      exact ⟨⟨α, hα⟩⟩
    let invJ : J → V := fun jb ↦
      let bLift : ZMod (w * n) := (jb.1.val : ZMod (w * n))
      have hne_b : Nonempty (SelectionSubword x (yPow w y) 1 bLift) :=
        jGood_to_sel bLift (by
          have hmod : (bLift.val : ZMod s) = (jb.1.val : ZMod s) := by
            dsimp only [bLift]
            rw [ZMod.val_natCast, ← ZMod.natCast_mod,
              Nat.mod_mod_of_dvd _ (dvd_mul_of_dvd_right (primitivePeriod_dvd y) w),
              ZMod.natCast_mod]
          rw [hmod]
          exact (Finset.mem_filter.mp jb.2).2.1)
      ⟨coverHom hw (phiMax hm hwn3 x (yPow w y) bLift hne_b),
        homWind_coverHom hn hw _ (homOfSelection_homWind hm hwn3 (le_refl 1) bLift (selMin hne_b))⟩
    let e_WCC_J : (homWindSubgraph x y w).WCC ≃ J :=
      { toFun := SimpleGraph.ConnectedComponent.lift toJ (fun a b h _ ↦
          Subtype.ext (hend_reach a b ⟨h⟩))
        invFun := fun j ↦ (homWindSubgraph x y w).toWCC (invJ j)
        left_inv := fun W ↦ by
          obtain ⟨φ, rfl⟩ := (homWindSubgraph x y w).toWCC_surjective W
          change (homWindSubgraph x y w).toWCC (invJ (toJ φ)) = (homWindSubgraph x y w).toWCC φ
          rw [Digraph.toWCC_eq_iff_reachable]
          let b := toEnd φ
          let bLift : ZMod (w * n) := (b.val : ZMod (w * n))
          let t := stepsToBad (toBase φ)
          let jLift : ZMod (w * n) := bLift - (t : ZMod (w * n))
          have hwrap_b : wrapProj w n bLift = b := by
            dsimp only [bLift]; rw [wrapProj_apply_nat, ZMod.natCast_zmod_val]
          have hwrap_j : wrapProj w n jLift = toBase φ := by
            dsimp only [jLift]
            rw [map_sub, hwrap_b, wrapProj_apply_nat]
            change b - (t : ZMod n) = toBase φ
            dsimp only [b, intervalEndN, t]; ring
          let i₀ : ZMod (w * n) := jLift - (pushUpLiftInt φ.1 0 : ZMod (w * n))
          have hi₀ : wrapProj w n i₀ = φ.1 0 := by
            dsimp only [i₀]
            rw [map_sub, hwrap_j, wrapProj_apply_int]
            dsimp only [toBase]
            have hm0 := monotonePushUp_apply_int hn φ.1 (hinc_pos_of_V φ) 0
            rw [Int.cast_zero] at hm0
            rw [hm0]; ring
          let φw := liftHom hn φ.1 hw φ.2 i₀ hi₀
          have hcovφ : coverHom hw φw = φ.1 := coverHom_liftHom hn φ.1 hw φ.2 i₀ hi₀
          have hwφw : homWind φw = 1 := homWind_liftHom hn φ.1 hw φ.2 i₀ hi₀
          have hinc_wφ : 0 < homIncrease φw := homIncrease_pos_of_homWind_one hwn3 hwφw
          let φw_push := monotonePushUp hwn3 φw hinc_wφ
          have hpush0 : φw_push 0 = jLift := by
            dsimp only [φw_push]
            have hm0 := monotonePushUp_apply_int hwn3 φw hinc_wφ 0
            rw [Int.cast_zero] at hm0
            rw [hm0]
            have hφw0 : φw 0 = i₀ := by simp [φw, liftHom_apply]
            have hcov := pushUpLiftInt_coverHom hn hw φw 0
            rw [hcovφ] at hcov
            rw [hφw0, ← hcov]
            dsimp only [i₀]; ring
          have hne_all : ∀ d ≤ t, Nonempty (SelectionSubword x (yPow w y) 1
              (jLift + (d : ZMod (w * n)))) := by
            intro d hd
            refine jGood_to_sel _ ?_
            rcases Nat.eq_zero_or_pos d with rfl | hd_pos
            · have hmod : (((jLift + ((0 : ℕ) : ZMod (w * n))).val : ℕ) : ZMod s) =
                  ((toBase φ).val : ZMod s) := by
                rw [Nat.cast_zero, add_zero, ← zmod_wrap_val_cast_s (primitivePeriod_dvd y),
                  hwrap_j]
              rw [hmod]; exact hbase_good φ
            · have hprev := hprefix_mem (toBase φ) (d - 1) (by omega)
              have hsucc := hgood_succ _ hprev
              have hmod : (((jLift + (d : ZMod (w * n))).val : ℕ) : ZMod s) =
                  (((toBase φ + ((d - 1 : ℕ) : ZMod n)).val : ℕ) : ZMod s) + 1 := by
                rw [← zmod_wrap_val_cast_s (primitivePeriod_dvd y), map_add, hwrap_j,
                  wrapProj_apply_nat, zmod_add_nat_val_cast_s (primitivePeriod_dvd y),
                  zmod_add_nat_val_cast_s (primitivePeriod_dvd y)]
                have h1 : d = (d - 1) + 1 := by omega
                conv_lhs => rw [h1]
                push_cast; ring
              rwa [hmod]
          have phiMax_eq_of_eq : ∀ {i₁ i₂ : ZMod (w * n)}
              (h₁ : Nonempty (SelectionSubword x (yPow w y) 1 i₁))
              (h₂ : Nonempty (SelectionSubword x (yPow w y) 1 i₂)),
              i₁ = i₂ → phiMax hm hwn3 x (yPow w y) i₁ h₁ = phiMax hm hwn3 x (yPow w y) i₂ h₂ := by
            rintro i₁ _ h₁ h₂ rfl; rfl
          have hne0 : Nonempty (SelectionSubword x (yPow w y) 1 jLift) := by
            have h := hne_all 0 (Nat.zero_le t)
            rwa [Nat.cast_zero, add_zero] at h
          have hwalk_j_b : Relation.ReflTransGen
              (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b)
              (phiMax hm hwn3 x (yPow w y) jLift hne0)
              (phiMax hm hwn3 x (yPow w y) (jLift + (t : ZMod (w * n))) (hne_all t le_rfl)) := by
            have hind : ∀ d : ℕ, (hd : d ≤ t) →
                Relation.ReflTransGen (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b)
                  (phiMax hm hwn3 x (yPow w y) jLift hne0)
                  (phiMax hm hwn3 x (yPow w y) (jLift + (d : ZMod (w * n))) (hne_all d hd)) := by
              intro d hd
              induction d with
              | zero =>
                rw [phiMax_eq_of_eq (hne_all 0 hd) hne0 (by rw [Nat.cast_zero, add_zero])]
              | succ d ih =>
                have hd0 : d < t := by omega
                have hprev := hprefix_mem (toBase φ) d hd0
                have hmod : (((jLift + (d : ZMod (w * n))).val : ℕ) : ZMod s) =
                    (((toBase φ + (d : ZMod n)).val : ℕ) : ZMod s) := by
                  rw [← zmod_wrap_val_cast_s (primitivePeriod_dvd y), map_add, hwrap_j,
                    wrapProj_apply_nat]
                have hsub_ext : SubwordStar (repeatStrPlusOne 1 (yPow w y) (jLift +
                  (d : ZMod (w * n))))
                    (fun k : Fin m ↦ x (k.val : ZMod m)) := by
                  have hiff := subwordStar_plusOne_yPow_iff_rootY x y hw (jLift +
                    (d : ZMod (w * n)))
                  dsimp only at hiff
                  rw [hiff, hmod]
                  exact hprev
                obtain ⟨ψ', hup1, hinc', hw', hz'⟩ := (fact_3_6_mon_red_easy hm hwn3 x (yPow w y)
                  (jLift + (d : ZMod (w * n))) (hne_all d (by omega))).mpr hsub_ext
                have hcast : jLift + ((d + 1 : ℕ) : ZMod (w * n)) =
                    (jLift + (d : ZMod (w * n))) + 1 := by push_cast; ring
                have hz'' : ψ' 0 = jLift + ((d + 1 : ℕ) : ZMod (w * n)) := by rwa [hcast]
                have hconn := (fact_3_5_mon_fiber_connected hm hwn3 x (yPow w y)
                  (jLift + ((d + 1 : ℕ) : ZMod (w * n))) (hne_all (d + 1) hd) ψ' hinc' hw' hz'').2
                have hstep1 : Relation.ReflTransGen
                    (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b)
                    (phiMax hm hwn3 x (yPow w y) (jLift +
                      (d : ZMod (w * n))) (hne_all d (by omega)))
                    ψ' :=
                  .single ⟨homOfSelection_homWind hm hwn3 (le_refl 1) _ _, hw', hup1.1⟩
                have hstep2 := reflTransGen_wind1_of_fiber hconn
                exact Relation.ReflTransGen.trans (ih (by omega))
                  (Relation.ReflTransGen.trans hstep1 hstep2)
            exact hind t le_rfl
          have hjt : jLift + (t : ZMod (w * n)) = bLift := by dsimp only [jLift]; ring
          have hpath_push : Relation.ReflTransGen
              (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b)
              φw φw_push :=
            reflTransGen_wind1_of_up hwn3 hnc_wn (monotonePushUp_reachable hm hwn3 φw hinc_wφ) hwφw
          have hpath_max : Relation.ReflTransGen
              (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b)
              φw_push (phiMax hm hwn3 x (yPow w y) jLift hne0) := by
            have hconn := (fact_3_5_mon_fiber_connected hm hwn3 x (yPow w y) jLift hne0
              φw_push (monotonePushUp_isIncreasingHom hwn3 φw hinc_wφ)
              ((monotonePushUp_homWind hwn3 φw hinc_wφ).trans hwφw) hpush0).2
            exact reflTransGen_wind1_of_fiber hconn
          have hfull_w : Relation.ReflTransGen
              (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b)
              φw (phiMax hm hwn3 x (yPow w y) bLift
                (by rw [← hjt]; exact hne_all t le_rfl)) := by
            have htot := Relation.ReflTransGen.trans hpath_push
              (Relation.ReflTransGen.trans hpath_max hwalk_j_b)
            have hcongr := phiMax_eq_of_eq (hne_all t le_rfl)
              (by rw [← hjt]; exact hne_all t le_rfl) hjt
            rwa [hcongr] at htot
          have hreach_cov : ∀ {u v : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y))},
              Relation.ReflTransGen (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b) u v →
              (hu : homWind u = 1) → (hv : homWind v = 1) →
              (homWindSubgraph x y w).toSimpleGraphInclusive.Reachable
                ⟨coverHom hw u, homWind_coverHom hn hw u hu⟩
                ⟨coverHom hw v, homWind_coverHom hn hw v hv⟩ := by
            intro u v hpath hu hv
            induction hpath with
            | refl => rfl
            | @tail a b hab_path hab ih =>
              have ha : homWind a = 1 := hab.1
              refine (ih ha).trans (SimpleGraph.Adj.reachable ?_)
              have hup_cov := coverHom_isUpEdge hn hw hab.2.2
              refine ⟨fun hEq ↦ hup_cov.1.1 (congrArg Subtype.val hEq), ?_⟩
              rcases hup_cov.1.2 with hadj | hadj
              · exact .inl (Digraph.induce_adj.mpr hadj)
              · exact .inr (Digraph.induce_adj.mpr hadj)
          have hw_b : homWind (phiMax hm hwn3 x (yPow w y) bLift
              (by rw [← hjt]; exact hne_all t le_rfl)) = 1 :=
            homOfSelection_homWind hm hwn3 (le_refl 1) bLift _
          have hreach_sub := hreach_cov hfull_w hwφw hw_b
          have hcov_end : (⟨coverHom hw (phiMax hm hwn3 x (yPow w y) bLift
              (by rw [← hjt]; exact hne_all t le_rfl)),
              homWind_coverHom hn hw _ hw_b⟩ : V) = invJ (toJ φ) := by
            apply Subtype.ext
            dsimp only [invJ, toJ]
          have hcov_start : (⟨coverHom hw φw, homWind_coverHom hn hw φw hwφw⟩ : V) = φ :=
            Subtype.ext hcovφ
          rw [hcov_start, hcov_end] at hreach_sub
          exact hreach_sub.symm
        right_inv := fun ⟨b, hb⟩ ↦ by
          apply Subtype.ext
          change intervalEndN (toBase (invJ ⟨b, hb⟩)) = b
          have hbase_b : toBase (invJ ⟨b, hb⟩) = b := by
            let bLift : ZMod (w * n) := (b.val : ZMod (w * n))
            have hne_b : Nonempty (SelectionSubword x (yPow w y) 1 bLift) := by
              refine jGood_to_sel bLift ?_
              have hmod : (bLift.val : ZMod s) = (b.val : ZMod s) := by
                dsimp only [bLift]; rw [ZMod.val_natCast, ← ZMod.natCast_mod,
                  Nat.mod_mod_of_dvd _ (dvd_mul_of_dvd_right (primitivePeriod_dvd y) w),
                  ZMod.natCast_mod]
              rw [hmod]; exact (Finset.mem_filter.mp hb).2.1
            let Φb := phiMax hm hwn3 x (yPow w y) bLift hne_b
            have hinc_b : 0 < homIncrease Φb := homIncrease_pos_of_homWind_one hwn3
              (homOfSelection_homWind hm hwn3 (le_refl 1) bLift _)
            have hidem := monotonePushUp_eq_self_of_isIncreasingHom hwn3 Φb hinc_b
              (homOfSelection_isIncreasingHom hm hwn3 (le_refl 1) bLift _)
            have hinv_eq : coverHom hw Φb = (invJ ⟨b, hb⟩).1 := by
              dsimp only [invJ, Φb]
            have hwrap := wrapProj_monotonePushUp_zero hn hwn3 hw (invJ ⟨b, hb⟩).1
              (hinc_pos_of_V _) Φb hinc_b hinv_eq
            rw [hidem] at hwrap
            dsimp only [Φb] at hwrap
            rw [phiMax_def, phiMaxWith_def, homOfSelection_zero, wrapProj_apply_nat,
              ZMod.natCast_zmod_val] at hwrap
            exact hwrap.symm
          rw [hbase_b]
          exact hend_self b (Finset.mem_filter.mp hb).2.2 }
    have hcard_eq : Nat.card (homWindSubgraph x y w).WCC = r * GoodAndBad.card := by
      rw [Nat.card_congr e_WCC_J]
      exact card_subtype_zmod_mod_eq hr_mul GoodAndBad
    refine ⟨hcard_eq, fun hcyc ↦ ?_⟩
    obtain ⟨i₀, α₀, hα₀⟩ := exists_subword_of_le_maxRepeatR x y (w * r) (by rw [heqR])
    let j₀ : ZMod n := (i₀.val : ZMod n)
    have hj₀_good : SubwordStar (fun k : Fin (w * r * s) ↦
        shiftStr (j₀.val : ZMod s) rootY (k.val : ZMod s))
        (fun k : Fin m ↦ x (k.val : ZMod m)) := by
      rw [zmod_s_to_n_val_cast_s (primitivePeriod_dvd y)]; exact ⟨α₀, hα₀⟩
    let b := intervalEndN j₀
    let hb_mem : J := ⟨b, hend_mem_GB j₀ hj₀_good⟩
    let φ_b := invJ ⟨b, hb_mem.2⟩
    have htr := hcyc φ_b.1 φ_b.2 φ_b.1 φ_b.2
    have hex_up_of : ∀ {p q : (reflexiveCycle m x).Hom (reflexiveCycle n y)},
        Relation.TransGen (fun u v ↦ homWind u = (w : ℤ) ∧ homWind v = (w : ℤ) ∧ IsUpEdge u v)
          p q → ∃ ψ, IsUpEdge p ψ := by
      intro p q hpq
      induction hpq with
      | single h => exact ⟨_, h.2.2⟩
      | tail _ _ ih => exact ih
    obtain ⟨ψ, hup⟩ := hex_up_of htr
    let bLift : ZMod (w * n) := (b.val : ZMod (w * n))
    have hne_b : Nonempty (SelectionSubword x (yPow w y) 1 bLift) :=
      jGood_to_sel bLift (by
        have hmod : (bLift.val : ZMod s) = (b.val : ZMod s) := by
          dsimp only [bLift]; rw [ZMod.val_natCast, ← ZMod.natCast_mod,
            Nat.mod_mod_of_dvd _ (dvd_mul_of_dvd_right (primitivePeriod_dvd y) w),
            ZMod.natCast_mod]
        rw [hmod]
        exact (Finset.mem_filter.mp hb_mem.2).2.1)
    let Φb := phiMax hm hwn3 x (yPow w y) bLift hne_b
    have hup' : IsUpEdge (coverHom hw Φb) ψ := hup
    obtain ⟨ψw, _, hup_w⟩ := liftUpEdge hn hnc hw Φb hup'
    have hnot_ext : ¬ SubwordStar (repeatStrPlusOne 1 (yPow w y) bLift)
        (fun k : Fin m ↦ x (k.val : ZMod m)) := by
      have hiff := subwordStar_plusOne_yPow_iff_rootY x y hw bLift
      dsimp only at hiff
      rw [hiff]
      have hmod : (bLift.val : ZMod s) = (b.val : ZMod s) := by
        dsimp only [bLift]; rw [ZMod.val_natCast, ← ZMod.natCast_mod,
          Nat.mod_mod_of_dvd _ (dvd_mul_of_dvd_right (primitivePeriod_dvd y) w),
          ZMod.natCast_mod]
      rw [hmod]
      exact (Finset.mem_filter.mp hb_mem.2).2.2
    exact no_up_edge_from_phiMax hm hwn3 hwn_lt x (yPow w y) hnc_wn bLift hne_b hnot_ext ⟨ψw, hup_w⟩

end Papers.arxiv_2501_01599
