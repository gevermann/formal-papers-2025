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

public import Papers.arxiv_2501_01599.AlgorithmsReconHelpers
public import Mathlib.Tactic.Ring

import Mathlib.Tactic.IntervalCases

/-!
# Non-Cyclic Reachability Equivalence for `Proposition 4.3`

This module proves `noncyclic_reachable_iff_interval_check`: in any non-cyclic wind-`w`
component (`w ≥ 1`, `w * n < m`, `shiftExtendSet x y w r ≠ Finset.univ`, strongly
non-contractible `D`), two homomorphisms `φ, ψ : C → D` of wind `w` lie in the same connected
component of `Hom_w(C, D)` if and only if every shift between `φ 0` and `ψ 0` (in at least one
cyclic direction mod `n`) lies in `shiftExtendSet x y w r`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

theorem noncyclic_reachable_iff_interval_check {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    {w : ℕ} (hw : 1 ≤ w) (hwn_lt : w * n < m)
    (hnot : shiftExtendSet x y w (n / primitivePeriod y) ≠ Finset.univ)
    {φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hφ : homWind φ = (w : ℤ)) (hψ : homWind ψ = (w : ℤ)) :
    (homWindSubgraph x y w).toSimpleGraphInclusive.Reachable ⟨φ, hφ⟩ ⟨ψ, hψ⟩ ↔
      (∀ c < (ψ 0 - φ 0).val,
        ((φ 0 + (c : ZMod n)).val : ZMod (primitivePeriod y)) ∈
          shiftExtendSet x y w (n / primitivePeriod y)) ∨
      (∀ c < (φ 0 - ψ 0).val,
        ((ψ 0 + (c : ZMod n)).val : ZMod (primitivePeriod y)) ∈
          shiftExtendSet x y w (n / primitivePeriod y)) := by
  let s := primitivePeriod y
  let r := n / s
  let Γ := shiftExtendSet x y w r
  have : NeZero (w * n) := ⟨by nlinarith [NeZero.pos n]⟩
  have hwn3 : 3 ≤ w * n := by nlinarith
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
  have hex : ∀ j : ZMod n, ∃ t : ℕ, ((j + (t : ZMod n)).val : ZMod s) ∉ Γ := by
    intro j
    obtain ⟨i_bad, hi_bad⟩ : ∃ i_bad : ZMod s, i_bad ∉ Γ := by
      by_contra hnone; push Not at hnone
      exact hnot (Finset.eq_univ_iff_forall.mpr hnone)
    refine ⟨(i_bad - (j.val : ZMod s)).val, ?_⟩
    rw [zmod_add_nat_val_cast_s (primitivePeriod_dvd y), ZMod.natCast_zmod_val, add_sub_cancel]
    exact hi_bad
  let stepsToBad : ZMod n → ℕ := fun j ↦ Nat.find (hex j)
  let intervalEndN : ZMod n → ZMod n := fun j ↦ j + (stepsToBad j : ZMod n)
  have hspec : ∀ j : ZMod n, ((intervalEndN j).val : ZMod s) ∉ Γ :=
    fun j ↦ Nat.find_spec (hex j)
  have hpref : ∀ (j : ZMod n) (c : ℕ), c < stepsToBad j →
      ((j + (c : ZMod n)).val : ZMod s) ∈ Γ :=
    fun j c hc ↦ by by_contra hmem; exact Nat.find_min (hex j) hc hmem
  have hend_step : ∀ j : ZMod n, ((j.val : ZMod s) ∈ Γ) →
      intervalEndN (j + 1) = intervalEndN j := by
    intro j hj
    have hpos : 1 ≤ stepsToBad j := by
      by_contra h0
      have hst0 : stepsToBad j = 0 := by omega
      have hs := hspec j
      dsimp only [intervalEndN] at hs; rw [hst0, Nat.cast_zero, add_zero] at hs
      exact hs hj
    have hsteps_eq : stepsToBad (j + 1) = stepsToBad j - 1 := by
      dsimp only [stepsToBad]; rw [Nat.find_eq_iff]
      refine ⟨?_, fun k hk hbad ↦ ?_⟩
      · have h1 : j + 1 + ((stepsToBad j - 1 : ℕ) : ZMod n) = j + (stepsToBad j : ZMod n) := by
          have : stepsToBad j = 1 + (stepsToBad j - 1) := by omega
          conv_rhs => rw [this]
          push_cast; ring
        rw [h1]; exact hspec j
      · have h1 : j + 1 + (k : ZMod n) = j + ((k + 1 : ℕ) : ZMod n) := by push_cast; ring
        rw [h1] at hbad
        have hk' : k < stepsToBad j - 1 := hk
        exact hbad (hpref j (k + 1) (by omega))
    dsimp only [intervalEndN]; rw [hsteps_eq]
    have : stepsToBad j = 1 + (stepsToBad j - 1) := by omega
    conv_rhs => rw [this]
    push_cast; ring
  have htoEnd_eq : ∀ χ : (reflexiveCycle m x).Hom (reflexiveCycle n y),
      (hχ : homWind χ = (w : ℤ)) →
      intervalEndN (χ 0) = intervalEndN (monotonePushUp hn χ
        (by have := homIncrease_eq_homWind_mul hn χ; rw [hχ] at this; nlinarith [NeZero.pos n])
        0) := by
    intro χ hχ
    let i₀ : ZMod (w * n) := ((χ 0).val : ZMod (w * n))
    have hi₀ : wrapProj w n i₀ = χ 0 := by
      dsimp only [i₀]; rw [wrapProj_apply_nat, ZMod.natCast_zmod_val]
    let χw := liftHom hn χ hw hχ i₀ hi₀
    have hinc_w : 0 < homIncrease χw := by
      have := homIncrease_eq_homWind_mul hwn3 χw
      rw [homWind_liftHom hn χ hw hχ i₀ hi₀, one_mul] at this
      omega
    have hnonneg : 0 ≤ pushUpLiftInt χw 0 := by
      have := le_pushUpLiftInt_of_le χw hinc_w (le_rfl : (0 : ℤ) ≤ 0)
      rwa [homLiftInt_zero] at this
    let d := (pushUpLiftInt χw 0).toNat
    have hd_eq : (d : ℤ) = pushUpLiftInt χw 0 := Int.toNat_of_nonneg hnonneg
    have hpush_base : monotonePushUp hn χ
        (by have := homIncrease_eq_homWind_mul hn χ; rw [hχ] at this; nlinarith [NeZero.pos n])
        0 = χ 0 + (d : ZMod n) := by
      have hm0 := monotonePushUp_apply_int hn χ
        (by have := homIncrease_eq_homWind_mul hn χ; rw [hχ] at this; nlinarith [NeZero.pos n])
        0
      rw [Int.cast_zero] at hm0
      have hcov := pushUpLiftInt_coverHom hn hw χw 0
      rw [coverHom_liftHom hn χ hw hχ i₀ hi₀] at hcov
      rw [hm0, hcov, ← hd_eq, Int.cast_natCast]
    rw [hpush_base]
    have hwalk : ∀ t ≤ d, intervalEndN (χ 0 + (t : ZMod n)) = intervalEndN (χ 0) := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have ih' := ih (by omega)
        have hlt_w : (t : ℤ) < pushUpLiftInt
            (liftHom hn χ hw hχ ((χ 0).val : ZMod (w * n))
              (by rw [wrapProj_apply_nat, ZMod.natCast_zmod_val])) 0 := by
          change (t : ℤ) < pushUpLiftInt χw 0
          omega
        have hmem : ((χ 0 + (t : ZMod n)).val : ZMod s) ∈ Γ :=
          pushUp_interval_mem_gamma hm hn x y hw χ hχ t hlt_w
        have hcast : χ 0 + ((t + 1 : ℕ) : ZMod n) = (χ 0 + (t : ZMod n)) + 1 := by
          push_cast; ring
        rw [hcast, hend_step _ hmem, ih']
    exact (hwalk d le_rfl).symm
  let V := {α : (reflexiveCycle m x).Hom (reflexiveCycle n y) // homWind α = (w : ℤ)}
  have hup_end : ∀ a b : V, IsUpEdge a.1 b.1 → intervalEndN (a.1 0) = intervalEndN (b.1 0) := by
    intro a b hup
    rw [htoEnd_eq a.1 a.2, htoEnd_eq b.1 b.2]
    let i₀ : ZMod (w * n) := ((a.1 0).val : ZMod (w * n))
    have hi₀ : wrapProj w n i₀ = a.1 0 := by
      dsimp only [i₀]; rw [wrapProj_apply_nat, ZMod.natCast_zmod_val]
    let aw := liftHom hn a.1 hw a.2 i₀ hi₀
    have hcova : coverHom hw aw = a.1 := coverHom_liftHom hn a.1 hw a.2 i₀ hi₀
    obtain ⟨bw, hcovb, hupw⟩ := liftUpEdge hn hnc hw aw (by rwa [hcova])
    have hwa : homWind aw = 1 := homWind_liftHom hn a.1 hw a.2 i₀ hi₀
    have hinca : 0 < homIncrease aw := homIncrease_pos_of_homWind_one hwn3 hwa
    obtain ⟨hincb, hstep_pos, hpush⟩ := monotonePushUp_of_isUpEdge hwn3 hnc_wn hupw hinca
    have hwb : homWind bw = 1 := by
      rcases hupw.1.2 with hadj | hadj
      · rw [homWind_eq_of_adj hwn3 hnc_wn hadj]; exact hwa
      · rw [← homWind_eq_of_adj hwn3 hnc_wn hadj]; exact hwa
    have hinca_n : 0 < homIncrease a.1 := by
      have := homIncrease_eq_homWind_mul hn a.1; rw [a.2] at this; nlinarith [NeZero.pos n]
    have hincb_n : 0 < homIncrease b.1 := by
      have := homIncrease_eq_homWind_mul hn b.1; rw [b.2] at this; nlinarith [NeZero.pos n]
    have hwrapa : wrapProj w n (monotonePushUp hwn3 aw hinca 0) =
        monotonePushUp hn a.1 hinca_n 0 := by
      have hma0 := monotonePushUp_apply_int hwn3 aw hinca 0
      have ha0 := monotonePushUp_apply_int hn a.1 hinca_n 0
      rw [Int.cast_zero] at hma0 ha0
      have haw0 : aw 0 = i₀ := by simp [aw, liftHom_apply]
      rw [hma0, ha0, haw0, map_add, hi₀, wrapProj_apply_int]
      have hcov := pushUpLiftInt_coverHom hn hw aw 0
      rw [hcova] at hcov; rw [hcov]
    have hwrapb : wrapProj w n (monotonePushUp hwn3 bw hincb 0) =
        monotonePushUp hn b.1 hincb_n 0 := by
      have hmb0 := monotonePushUp_apply_int hwn3 bw hincb 0
      have hb0 := monotonePushUp_apply_int hn b.1 hincb_n 0
      rw [Int.cast_zero] at hmb0 hb0
      rw [hmb0, hb0, map_add, wrapProj_apply_int]
      have h0 : wrapProj w n (bw 0) = b.1 0 := by rw [← hcovb, coverHom_apply]
      have hcov := pushUpLiftInt_coverHom hn hw bw 0
      rw [hcovb] at hcov; rw [h0, hcov]
    rcases hpush with heq | hup_push
    · rw [← hwrapa, ← hwrapb, heq]
    · rcases hstep_pos 0 with h0 | h0
      · rw [← hwrapa, ← hwrapb, h0]
      · have hin_a : inMonPlus hwn3 (monotonePushUp hwn3 aw hinca 0) aw := ⟨hinca, hwa, rfl⟩
        have hnin_b : ¬ inMonPlus hwn3 (monotonePushUp hwn3 aw hinca 0) bw := by
          intro hmem
          have heq0 := inMonPlus_unique hwn3 hmem ⟨hincb, hwb, rfl⟩
          rw [h0] at heq0
          exact zmod_ne_add_one (n := w * n) (by omega) _ heq0
        have hsub := (prop_3_7_mon_reduction hm hwn3 hwn_lt x (yPow w y) hnc_wn
          (monotonePushUp hwn3 aw hinca 0)).1.mp ⟨aw, bw, hin_a, hnin_b, hupw⟩
        have hsub' := (subwordStar_plusOne_yPow_iff_rootY x y hw
          (monotonePushUp hwn3 aw hinca 0)).mp hsub
        have hmod : (((monotonePushUp hwn3 aw hinca 0).val : ℕ) : ZMod s) =
            ((monotonePushUp hn a.1 hinca_n 0).val : ZMod s) := by
          rw [← zmod_wrap_val_cast_s (primitivePeriod_dvd y), hwrapa]
        rw [hmod] at hsub'
        have hb_eq : monotonePushUp hn b.1 hincb_n 0 = monotonePushUp hn a.1 hinca_n 0 + 1 := by
          rw [← hwrapb, h0, map_add, wrapProj_one, hwrapa]
        rw [hb_eq, hend_step _ hsub']
  rw [← intervalEndN_eq_iff_cyclic_interval (primitivePeriod_dvd y) Γ hnot (φ 0) (ψ 0)]
  constructor
  · intro hreach
    have hr := (homWindSubgraph_reachable_iff hn x y hnc w hφ hψ).mp hreach
    have hsp := reachable_splits_to_up_or_down hn hnc hr
    have ha : homWind φ = (w : ℤ) := hφ
    clear hreach hr
    induction hsp with
    | refl => rfl
    | @tail u v _ huv ih =>
      have hu : homWind u = (w : ℤ) := by
        clear ih huv
        induction ‹Relation.ReflTransGen (fun p q ↦ IsUpEdge p q ∨ IsUpEdge q p) φ u› with
        | refl => exact ha
        | @tail p q _ hpq ihp =>
          rcases hpq with hpq | hpq <;> rcases hpq.1.2 with hadj | hadj
          · rw [homWind_eq_of_adj hn hnc hadj]; exact ihp
          · rw [← homWind_eq_of_adj hn hnc hadj]; exact ihp
          · rw [← homWind_eq_of_adj hn hnc hadj]; exact ihp
          · rw [homWind_eq_of_adj hn hnc hadj]; exact ihp
      have hv : homWind v = (w : ℤ) := by
        rcases huv with huv | huv <;> rcases huv.1.2 with hadj | hadj
        · rw [homWind_eq_of_adj hn hnc hadj]; exact hu
        · rw [← homWind_eq_of_adj hn hnc hadj]; exact hu
        · rw [← homWind_eq_of_adj hn hnc hadj]; exact hu
        · rw [homWind_eq_of_adj hn hnc hadj]; exact hu
      refine (ih hu).trans ?_
      rcases huv with hup | hdn
      · exact hup_end ⟨u, hu⟩ ⟨v, hv⟩ hup
      · exact (hup_end ⟨v, hv⟩ ⟨u, hu⟩ hdn).symm
  · intro hend
    have hreach_to_end : ∀ χ : V, ∃ χ_end : (reflexiveCycle m x).Hom (reflexiveCycle n y),
        ∃ hχ_end : homWind χ_end = (w : ℤ),
        (homWindSubgraph x y w).toSimpleGraphInclusive.Reachable χ ⟨χ_end, hχ_end⟩ ∧
        ∃ hne_end : Nonempty (SelectionSubword x (yPow w y) 1
            ((intervalEndN (χ.1 0)).val : ZMod (w * n))),
          χ_end = coverHom hw (phiMax hm hwn3 x (yPow w y) _ hne_end) := by
      intro χ
      let i₀ : ZMod (w * n) := ((χ.1 0).val : ZMod (w * n))
      have hi₀ : wrapProj w n i₀ = χ.1 0 := by
        dsimp only [i₀]; rw [wrapProj_apply_nat, ZMod.natCast_zmod_val]
      let χw := liftHom hn χ.1 hw χ.2 i₀ hi₀
      have hcovχ : coverHom hw χw = χ.1 := coverHom_liftHom hn χ.1 hw χ.2 i₀ hi₀
      have hwχ : homWind χw = 1 := homWind_liftHom hn χ.1 hw χ.2 i₀ hi₀
      have hincχ : 0 < homIncrease χw := homIncrease_pos_of_homWind_one hwn3 hwχ
      let χw_push := monotonePushUp hwn3 χw hincχ
      have hpush_base : wrapProj w n (χw_push 0) =
          monotonePushUp hn χ.1
            (by have := homIncrease_eq_homWind_mul hn χ.1
                rw [χ.2] at this; nlinarith [NeZero.pos n]) 0 := by
        have hmχw := monotonePushUp_apply_int hwn3 χw hincχ 0
        have hmχ := monotonePushUp_apply_int hn χ.1
          (by have := homIncrease_eq_homWind_mul hn χ.1
              rw [χ.2] at this; nlinarith [NeZero.pos n]) 0
        rw [Int.cast_zero] at hmχw hmχ
        have hχw0 : χw 0 = i₀ := by simp [χw, liftHom_apply]
        dsimp only [χw_push]
        rw [hmχw, hmχ, hχw0, map_add, hi₀, wrapProj_apply_int]
        have hcov := pushUpLiftInt_coverHom hn hw χw 0
        rw [hcovχ] at hcov; rw [hcov]
      have hne_push : Nonempty (SelectionSubword x (yPow w y) 1 (χw_push 0)) := by
        have hincp := monotonePushUp_isIncreasingHom hwn3 χw hincχ
        have hwp : homWind χw_push = 1 := (monotonePushUp_homWind hwn3 χw hincχ).trans hwχ
        obtain ⟨α, hα⟩ := (fact_1_5_monotone_wind_w hm hwn3 x (yPow w y) (le_refl 1)
          (χw_push 0)).mp ⟨χw_push, hincp, by simpa using hwp, rfl⟩
        exact ⟨⟨α, hα⟩⟩
      let base := monotonePushUp hn χ.1 (by
        have := homIncrease_eq_homWind_mul hn χ.1
        rw [χ.2] at this; nlinarith [NeZero.pos n]) 0
      let t := stepsToBad base
      let j0 : ZMod (w * n) := χw_push 0
      have hne_all : ∀ d ≤ t, Nonempty (SelectionSubword x (yPow w y) 1
          (j0 + (d : ZMod (w * n)))) := by
        intro d hd
        induction d with
        | zero => simpa using hne_push
        | succ d ih =>
          have hmem : (((j0 + (d : ZMod (w * n))).val : ℕ) : ZMod s) ∈ Γ := by
            rw [← zmod_wrap_val_cast_s (primitivePeriod_dvd y), map_add, hpush_base,
              wrapProj_apply_nat]
            exact hpref base d (by omega)
          have hsub_ext : SubwordStar (repeatStrPlusOne 1 (yPow w y) (j0 + (d : ZMod (w * n))))
              (fun k : Fin m ↦ x (k.val : ZMod m)) :=
            (subwordStar_plusOne_yPow_iff_rootY x y hw (j0 + (d : ZMod (w * n)))).mpr hmem
          obtain ⟨ψ', _, hinc', hw', hz'⟩ := (fact_3_6_mon_red_easy hm hwn3 x (yPow w y)
            (j0 + (d : ZMod (w * n))) (ih (by omega))).mpr hsub_ext
          have hcast : j0 + ((d + 1 : ℕ) : ZMod (w * n)) = (j0 + (d : ZMod (w * n))) + 1 := by
            push_cast; ring
          obtain ⟨α, hα⟩ := (fact_1_5_monotone_wind_w hm hwn3 x (yPow w y) (le_refl 1)
            (j0 + ((d + 1 : ℕ) : ZMod (w * n)))).mp
            ⟨ψ', hinc', by simpa using hw', by rw [hcast]; exact hz'⟩
          exact ⟨⟨α, hα⟩⟩
      have hreach_cov : ∀ {u v : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y))},
          Relation.ReflTransGen (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b) u v →
          (hu : homWind u = 1) → (hv : homWind v = 1) →
          (homWindSubgraph x y w).toSimpleGraphInclusive.Reachable
            ⟨coverHom hw u, homWind_coverHom hn hw u hu⟩
            ⟨coverHom hw v, homWind_coverHom hn hw v hv⟩ := by
        intro u v hpath hu hv
        induction hpath with
        | refl => rfl
        | @tail a b _ hab ih =>
          refine (ih hab.1).trans (SimpleGraph.Adj.reachable ?_)
          have hup_cov := coverHom_isUpEdge hn hw hab.2.2
          refine ⟨fun hEq ↦ hup_cov.1.1 (congrArg Subtype.val hEq), ?_⟩
          rcases hup_cov.1.2 with hadj | hadj
          · exact .inl (Digraph.induce_adj.mpr hadj)
          · exact .inr (Digraph.induce_adj.mpr hadj)
      have hpath_push : Relation.ReflTransGen
          (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b) χw χw_push :=
        reflTransGen_wind1_of_up hwn3 hnc_wn (monotonePushUp_reachable hm hwn3 χw hincχ) hwχ
      have hpath_max : Relation.ReflTransGen
          (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b)
          χw_push (phiMax hm hwn3 x (yPow w y) j0 hne_push) := by
        have hconn := (fact_3_5_mon_fiber_connected hm hwn3 x (yPow w y) j0
          hne_push χw_push (monotonePushUp_isIncreasingHom hwn3 χw hincχ)
          ((monotonePushUp_homWind hwn3 χw hincχ).trans hwχ) rfl).2
        generalize htg : phiMax hm hwn3 x (yPow w y) j0 hne_push = t' at hconn ⊢
        clear htg
        induction hconn with
        | refl => exact .refl
        | @tail u v _ huv ih => exact .tail ih ⟨huv.2.2.2.1, huv.2.2.2.2.1, huv.1.1⟩
      have hwalk_d : ∀ d : ℕ, (hd : d ≤ t) →
          Relation.ReflTransGen (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b)
            (phiMax hm hwn3 x (yPow w y) j0 hne_push)
            (phiMax hm hwn3 x (yPow w y) (j0 + (d : ZMod (w * n))) (hne_all d hd)) := by
        intro d hd
        induction d with
        | zero =>
          have hcongr : phiMax hm hwn3 x (yPow w y) (j0 + ((0 : ℕ) : ZMod (w * n)))
              (hne_all 0 hd) =
              phiMax hm hwn3 x (yPow w y) j0 hne_push := by
            congr 1; simp
          rw [hcongr]
        | succ d ih =>
          have hmem : (((j0 + (d : ZMod (w * n))).val : ℕ) : ZMod s) ∈ Γ := by
            rw [← zmod_wrap_val_cast_s (primitivePeriod_dvd y), map_add, hpush_base,
              wrapProj_apply_nat]
            exact hpref base d (by omega)
          have hsub_ext : SubwordStar (repeatStrPlusOne 1 (yPow w y) (j0 + (d : ZMod (w * n))))
              (fun k : Fin m ↦ x (k.val : ZMod m)) :=
            (subwordStar_plusOne_yPow_iff_rootY x y hw (j0 + (d : ZMod (w * n)))).mpr hmem
          obtain ⟨ψ', hup1, hinc', hw', hz'⟩ := (fact_3_6_mon_red_easy hm hwn3 x (yPow w y)
            (j0 + (d : ZMod (w * n))) (hne_all d (by omega))).mpr hsub_ext
          have hcast : j0 + ((d + 1 : ℕ) : ZMod (w * n)) = (j0 + (d : ZMod (w * n))) + 1 := by
            push_cast; ring
          have hz'' : ψ' 0 = j0 + ((d + 1 : ℕ) : ZMod (w * n)) := by rwa [hcast]
          have hconn := (fact_3_5_mon_fiber_connected hm hwn3 x (yPow w y)
            (j0 + ((d + 1 : ℕ) : ZMod (w * n))) (hne_all (d + 1) hd) ψ' hinc' hw' hz'').2
          have hstep1 : Relation.ReflTransGen
              (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b)
              (phiMax hm hwn3 x (yPow w y) (j0 + (d : ZMod (w * n))) (hne_all d (by omega))) ψ' :=
            .single ⟨homOfSelection_homWind hm hwn3 (le_refl 1) _ _, hw', hup1.1⟩
          have hstep2 : Relation.ReflTransGen
              (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b)
              ψ' (phiMax hm hwn3 x (yPow w y) (j0 + ((d + 1 : ℕ) : ZMod (w * n)))
                (hne_all (d + 1) hd)) := by
            clear hstep1 hup1 hinc' hw' hz' hz'' hsub_ext hmem ih
            generalize htg : phiMax hm hwn3 x (yPow w y)
              (j0 + ((d + 1 : ℕ) : ZMod (w * n))) (hne_all (d + 1) hd) = t' at hconn ⊢
            clear htg
            induction hconn with
            | refl => exact .refl
            | @tail u v _ huv ih' => exact .tail ih' ⟨huv.2.2.2.1, huv.2.2.2.2.1, huv.1.1⟩
          exact Relation.ReflTransGen.trans (ih (by omega))
            (Relation.ReflTransGen.trans hstep1 hstep2)
      let j_end : ZMod (w * n) := j0 + (t : ZMod (w * n))
      let b_end : ZMod (w * n) := ((intervalEndN (χ.1 0)).val : ZMod (w * n))
      have hwrap_jend : wrapProj w n j_end = intervalEndN (χ.1 0) := by
        dsimp only [j_end, intervalEndN, t]
        rw [map_add, hpush_base, wrapProj_apply_nat]
        exact (htoEnd_eq χ.1 χ.2).symm
      have hwrap_bend : wrapProj w n b_end = intervalEndN (χ.1 0) := by
        dsimp only [b_end]; rw [wrapProj_apply_nat, ZMod.natCast_zmod_val]
      have hwrap_eq : wrapProj w n j_end = wrapProj w n b_end := hwrap_jend.trans hwrap_bend.symm
      obtain ⟨α_end⟩ := hne_all t le_rfl
      have hne_end : Nonempty (SelectionSubword x (yPow w y) 1 b_end) :=
        ⟨selectionSubword_yPow_congr_wrap x y hw hwrap_eq α_end⟩
      let φw_end := phiMax hm hwn3 x (yPow w y) j_end (hne_all t le_rfl)
      have hw_end : homWind φw_end = 1 :=
        homOfSelection_homWind hm hwn3 (le_refl 1) j_end _
      have hfull_path : Relation.ReflTransGen
          (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b) χw φw_end :=
        Relation.ReflTransGen.trans hpath_push
          (Relation.ReflTransGen.trans hpath_max (hwalk_d t le_rfl))
      have hreach_end := hreach_cov hfull_path hwχ hw_end
      have hcov_χ : (⟨coverHom hw χw, homWind_coverHom hn hw χw hwχ⟩ : V) = χ :=
        Subtype.ext hcovχ
      rw [hcov_χ] at hreach_end
      refine ⟨coverHom hw φw_end, homWind_coverHom hn hw φw_end hw_end, hreach_end, hne_end, ?_⟩
      exact coverHom_phiMax_congr_wrap hm hn x y hw hwrap_eq (hne_all t le_rfl) hne_end
    obtain ⟨φ_end, hφ_end, hreach_φ, hne_φ, hφ_eq⟩ := hreach_to_end ⟨φ, hφ⟩
    obtain ⟨ψ_end, hψ_end, hreach_ψ, hne_ψ, hψ_eq⟩ := hreach_to_end ⟨ψ, hψ⟩
    have hsame : (⟨φ_end, hφ_end⟩ : V) = ⟨ψ_end, hψ_end⟩ := by
      have hend_wrap : intervalEndN (φ 0) = intervalEndN (ψ 0) := hend
      apply Subtype.ext
      dsimp only
      rw [hφ_eq, hψ_eq]
      exact coverHom_phiMax_congr_wrap hm hn x y hw
        (by rw [wrapProj_apply_nat, wrapProj_apply_nat, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val]; exact hend_wrap) hne_φ hne_ψ
    exact hreach_φ.trans (hsame ▸ hreach_ψ.symm)

end Papers.arxiv_2501_01599
