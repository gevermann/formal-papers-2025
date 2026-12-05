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

public import Papers.arxiv_2501_01599.AlgorithmsReconInterval
public import Mathlib.Tactic.Ring

import Mathlib.Tactic.IntervalCases

/-!
# Exact `Recon(D)` Decision Predicate Across All Winds (`Proposition 4.3`)

This module defines the computable decision procedure `decideRecon` (via `decideReconPos` and
orientation reversal for negative winds) and proves `decideRecon_iff_reachable`: across all
cycle lengths `3 ≤ m`, strongly non-contractible `D`, and homomorphisms `φ, ψ : C → D`,
`decideRecon x y φ ψ = true` if and only if `φ` and `ψ` lie in the same connected component
of `homGraph C D`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

/-- Computable `Bool` decision procedure for `Recon(D)` at positive wind `w ≥ 1` given
`φ₀ = φ 0` and `ψ₀ = ψ 0`. -/
def decideReconPos {m n : ℕ} [NeZero m] [NeZero n]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (w : ℕ) (φ₀ ψ₀ : ZMod n) : Bool :=
  let s := primitivePeriod y
  let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
  if (∀ j : ZMod n, y j = .sym) ∧
      ((∀ i : ZMod m, x i = .fwd) ∨ (∀ i : ZMod m, x i = .bwd)) then
    true
  else if ∃ i : ZMod s,
      w * n + s ≤ greedyRepeatCount (shiftStr i rootY) (cycleStringList x) then
    true
  else if m = w * n then
    decide (φ₀ = ψ₀)
  else if ∀ i : ZMod s,
      w * n + 1 ≤ greedyRepeatCount (shiftStr i rootY) (cycleStringList x) then
    true
  else
    decide ((∀ c < (ψ₀ - φ₀).val,
        w * n + 1 ≤ greedyRepeatCount
          (shiftStr (((φ₀ + (c : ZMod n)).val : ZMod s)) rootY) (cycleStringList x)) ∨
      (∀ c < (φ₀ - ψ₀).val,
        w * n + 1 ≤ greedyRepeatCount
          (shiftStr (((ψ₀ + (c : ZMod n)).val : ZMod s)) rootY) (cycleStringList x)))

/-- Exact computable `Bool` decision procedure for `Recon(D)` on any instance `(C, φ, ψ)`
across all winds (`w = 0`, `w > 0`, and `w < 0` via `revStr y`). -/
def decideRecon {m n : ℕ} [NeZero m] [NeZero n]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) : Bool :=
  if homWind φ ≠ homWind ψ then
    false
  else if homWind φ = 0 then
    true
  else if 0 < homWind φ then
    decideReconPos x y (homWind φ).natAbs (φ 0) (ψ 0)
  else
    decideReconPos x (revStr y) (homWind φ).natAbs (-(φ 0)) (-(ψ 0))

/-- Constant-time boolean evaluation of `Recon(D)` from the pre-computed scalar/shift summaries
produced by a single streaming pass over `(x, φ, ψ)`. -/
def evalReconFromSummary (n s : ℕ) [NeZero s]
    (yAllSym : Bool) (xAllFwd xAllBwd : Bool)
    (sameWind zeroWind posWind mulEq : Bool)
    (φ₀ ψ₀ : ZMod n)
    (fwdStrict fwdGamma revStrict revGamma : ZMod s → Bool) : Bool :=
  if !sameWind then
    false
  else if zeroWind then
    true
  else if posWind then
    if yAllSym && (xAllFwd || xAllBwd) then
      true
    else if ∃ i : ZMod s, fwdStrict i = true then
      true
    else if mulEq then
      decide (φ₀ = ψ₀)
    else if ∀ i : ZMod s, fwdGamma i = true then
      true
    else
      decide ((∀ c < (ψ₀ - φ₀).val, fwdGamma ((φ₀ + (c : ZMod n)).val : ZMod s) = true) ∨
        (∀ c < (φ₀ - ψ₀).val, fwdGamma ((ψ₀ + (c : ZMod n)).val : ZMod s) = true))
  else
    if yAllSym && (xAllFwd || xAllBwd) then
      true
    else if ∃ i : ZMod s, revStrict i = true then
      true
    else if mulEq then
      decide (-(φ₀) = -(ψ₀))
    else if ∀ i : ZMod s, revGamma i = true then
      true
    else
      decide ((∀ c < ((-(ψ₀)) - (-(φ₀))).val,
          revGamma (((-(φ₀)) + (c : ZMod n)).val : ZMod s) = true) ∨
        (∀ c < ((-(φ₀)) - (-(ψ₀))).val,
          revGamma (((-(ψ₀)) + (c : ZMod n)).val : ZMod s) = true))

theorem decideReconPos_def {m n : ℕ} [NeZero m] [NeZero n]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (w : ℕ) (φ₀ ψ₀ : ZMod n) :
    decideReconPos x y w φ₀ ψ₀ =
      (let s := primitivePeriod y
       let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
       if (∀ j : ZMod n, y j = .sym) ∧
           ((∀ i : ZMod m, x i = .fwd) ∨ (∀ i : ZMod m, x i = .bwd)) then
         true
       else if ∃ i : ZMod s,
           w * n + s ≤ greedyRepeatCount (shiftStr i rootY) (cycleStringList x) then
         true
       else if m = w * n then
         decide (φ₀ = ψ₀)
       else if ∀ i : ZMod s,
           w * n + 1 ≤ greedyRepeatCount (shiftStr i rootY) (cycleStringList x) then
         true
       else
         decide ((∀ c < (ψ₀ - φ₀).val,
             w * n + 1 ≤ greedyRepeatCount
               (shiftStr (((φ₀ + (c : ZMod n)).val : ZMod s)) rootY) (cycleStringList x)) ∨
           (∀ c < (φ₀ - ψ₀).val,
             w * n + 1 ≤ greedyRepeatCount
               (shiftStr (((ψ₀ + (c : ZMod n)).val : ZMod s)) rootY) (cycleStringList x)))) := rfl

theorem decideRecon_def {m n : ℕ} [NeZero m] [NeZero n]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    decideRecon x y φ ψ =
      (if homWind φ ≠ homWind ψ then
         false
       else if homWind φ = 0 then
         true
       else if 0 < homWind φ then
         decideReconPos x y (homWind φ).natAbs (φ 0) (ψ 0)
       else
         decideReconPos x (revStr y) (homWind φ).natAbs (-(φ 0)) (-(ψ 0))) := rfl

theorem evalReconFromSummary_def (n s : ℕ) [NeZero s]
    (yAllSym : Bool) (xAllFwd xAllBwd : Bool)
    (sameWind zeroWind posWind mulEq : Bool)
    (φ₀ ψ₀ : ZMod n)
    (fwdStrict fwdGamma revStrict revGamma : ZMod s → Bool) :
    evalReconFromSummary n s yAllSym xAllFwd xAllBwd sameWind zeroWind posWind mulEq φ₀ ψ₀
      fwdStrict fwdGamma revStrict revGamma =
      (if !sameWind then
         false
       else if zeroWind then
         true
       else if posWind then
         if yAllSym && (xAllFwd || xAllBwd) then
           true
         else if ∃ i : ZMod s, fwdStrict i = true then
           true
         else if mulEq then
           decide (φ₀ = ψ₀)
         else if ∀ i : ZMod s, fwdGamma i = true then
           true
         else
           decide ((∀ c < (ψ₀ - φ₀).val, fwdGamma ((φ₀ + (c : ZMod n)).val : ZMod s) = true) ∨
             (∀ c < (φ₀ - ψ₀).val, fwdGamma ((ψ₀ + (c : ZMod n)).val : ZMod s) = true))
       else
         if yAllSym && (xAllFwd || xAllBwd) then
           true
         else if ∃ i : ZMod s, revStrict i = true then
           true
         else if mulEq then
           decide (-(φ₀) = -(ψ₀))
         else if ∀ i : ZMod s, revGamma i = true then
           true
         else
           decide ((∀ c < ((-(ψ₀)) - (-(φ₀))).val,
               revGamma (((-(φ₀)) + (c : ZMod n)).val : ZMod s) = true) ∨
             (∀ c < ((-(φ₀)) - (-(ψ₀))).val,
               revGamma (((-(ψ₀)) + (c : ZMod n)).val : ZMod s) = true))) := rfl

theorem decideReconPos_iff_reachable {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    {w : ℕ} (hw : 1 ≤ w)
    {φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hφ : homWind φ = (w : ℤ)) (hψ : homWind ψ = (w : ℤ)) :
    decideReconPos x y w (φ 0) (ψ 0) = true ↔
      (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).toSimpleGraphInclusive.Reachable
        φ ψ := by
  let s := primitivePeriod y
  let r := n / s
  let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
  have hs_pos : 0 < s := primitivePeriod_pos y
  have hr_mul : r * s = n := Nat.div_mul_cancel (primitivePeriod_dvd y)
  have : NeZero s := ⟨by omega⟩
  have hR_ge : w * r ≤ maxRepeatR x y := by
    by_contra hlt
    have hemp := theorem_1_3_empty_case hm hn x y hnc w (by dsimp only [r, s] at hlt; omega)
    exact hemp.false ⟨φ, hφ⟩
  dsimp only [decideReconPos]
  rw [← homWindSubgraph_reachable_iff hn x y hnc (w : ℤ) hφ hψ]
  by_cases hexc : (∀ j : ZMod n, y j = .sym) ∧
      ((∀ i : ZMod m, x i = .fwd) ∨ (∀ i : ZMod m, x i = .bwd))
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hexc h), eq_self_iff_true, true_iff]
    obtain ⟨_, hsub, _⟩ := theorem_1_3_exceptional_case hm hn x y hnc hexc.1 hexc.2 hw hR_ge
    rw [← Digraph.toWCC_eq_iff_reachable]
    exact hsub.elim _ _
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hexc)]
    by_cases hstrict : ∃ i : ZMod s,
        w * n + s ≤ greedyRepeatCount (shiftStr i rootY) (cycleStringList x)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hstrict h), eq_self_iff_true, true_iff]
      have hltR := le_maxRepeatR_of_strict_greedy x y hstrict
      obtain ⟨_, hsub, _⟩ := theorem_1_3_cyclic_case hm hn x y hnc hw (.inl hltR)
      rw [← Digraph.toWCC_eq_iff_reachable]
      exact hsub.elim _ _
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hstrict)]
      have hR_le : maxRepeatR x y ≤ w * r :=
        (le_maxRepeatR_iff_no_strict_greedy x y).mpr hstrict
      have hR_eq : w * r = maxRepeatR x y := le_antisymm hR_ge hR_le
      by_cases hmul_eq : m = w * n
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmul_eq h), decide_eq_true_eq]
        constructor
        · intro h0
          have heq := eq_of_zero_eq_of_mul_eq hn hmul_eq hφ hψ h0
          subst heq; rfl
        · rintro ⟨walk⟩
          suffices h : ∀ a b : {χ : (reflexiveCycle m x).Hom (reflexiveCycle n y) //
              homWind χ = (w : ℤ)},
              (homWindSubgraph x y w).toSimpleGraphInclusive.Walk a b → a.1 0 = b.1 0 from
            h ⟨φ, hφ⟩ ⟨ψ, hψ⟩ walk
          intro a b wk
          induction wk with
          | nil => rfl
          | @cons u v z huv _ ih =>
            have heq_uv : u.1 = v.1 := by
              rcases huv.2 with h | h
              · exact no_adj_of_mul_eq_non_exc hn x y hnc hexc hw hmul_eq u.2
                  (Digraph.induce_adj.mp h)
              · exact (no_adj_of_mul_eq_non_exc hn x y hnc hexc hw hmul_eq v.2
                  (Digraph.induce_adj.mp h)).symm
            exact (congrFun (congrArg DFunLike.coe heq_uv) 0).trans ih
      · have hwn_le : w * n ≤ m := wind_mul_le_of_hom hn hφ
        have hwn_lt : w * n < m := lt_of_le_of_ne hwn_le (Ne.symm hmul_eq)
        have hgamma : ∀ i : ZMod s, i ∈ shiftExtendSet x y w r ↔
            w * n + 1 ≤ greedyRepeatCount (shiftStr i rootY) (cycleStringList x) := by
          intro i
          have h3 := (lemma_4_2_streaming_complexity x y rootY rfl 0 w r).2.2 i
          have hmul : w * r * s + 1 = w * n + 1 := by rw [mul_assoc, hr_mul]
          rwa [hmul] at h3
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmul_eq)]
        by_cases hall : ∀ i : ZMod s,
            w * n + 1 ≤ greedyRepeatCount (shiftStr i rootY) (cycleStringList x)
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hall h), eq_self_iff_true, true_iff]
          have huniv : shiftExtendSet x y w r = Finset.univ := by
            ext i; simp only [Finset.mem_univ, iff_true]; exact (hgamma i).mpr (hall i)
          obtain ⟨_, hsub, _⟩ := theorem_1_3_cyclic_case hm hn x y hnc hw
            (.inr ⟨hR_eq, huniv⟩)
          rw [← Digraph.toWCC_eq_iff_reachable]
          exact hsub.elim _ _
        · have hnot : shiftExtendSet x y w r ≠ Finset.univ := by
            intro huniv; apply hall; intro i
            exact (hgamma i).mp (by rw [huniv]; exact Finset.mem_univ i)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hall), decide_eq_true_eq]
          have hiff := noncyclic_reachable_iff_interval_check hm hn x y hnc hw hwn_lt hnot hφ hψ
          refine Iff.trans ?_ hiff.symm
          constructor <;> rintro (h | h)
          · left; exact fun c hc ↦ (hgamma _).mpr (h c hc)
          · right; exact fun c hc ↦ (hgamma _).mpr (h c hc)
          · left; exact fun c hc ↦ (hgamma _).mp (h c hc)
          · right; exact fun c hc ↦ (hgamma _).mp (h c hc)

private lemma revCodomain_reachable_iff {m n : ℕ}
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).toSimpleGraphInclusive.Reachable
      φ ψ ↔
    (homGraph (reflexiveCycle m x) (reflexiveCycle n (revStr y))).toSimpleGraphInclusive.Reachable
      (revCodomainHom φ) (revCodomainHom ψ) := by
  let f : (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).toSimpleGraphInclusive →g
      (homGraph (reflexiveCycle m x) (reflexiveCycle n (revStr y))).toSimpleGraphInclusive :=
    { toFun := revCodomainHom
      map_rel' := by
        intro u v huv
        refine ⟨fun hEq ↦ huv.1 (RelHom.ext fun i ↦ ?_), ?_⟩
        · have := congrArg (fun g ↦ -(g i)) hEq
          simpa [revCodomainHom_apply] using this
        · rcases huv.2 with h | h
          · exact .inl fun _ _ hxy ↦ ((revCycleIso y).map_rel_iff).mpr (h hxy)
          · exact .inr fun _ _ hxy ↦ ((revCycleIso y).map_rel_iff).mpr (h hxy) }
  let g : (homGraph (reflexiveCycle m x) (reflexiveCycle n (revStr y))).toSimpleGraphInclusive →g
      (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).toSimpleGraphInclusive :=
    { toFun := revCodomainBackHom
      map_rel' := by
        intro u v huv
        refine ⟨fun hEq ↦ huv.1 (RelHom.ext fun i ↦ ?_), ?_⟩
        · have := congrArg (fun h ↦ -(h i)) hEq
          simpa [revCodomainBackHom_apply] using this
        · rcases huv.2 with h | h
          · exact .inl fun _ _ hxy ↦
              ((revCycleIso y).map_rel_iff (a := -(u _)) (b := -(v _))).mp
                (by simpa [revCodomainBackHom_apply] using h hxy)
          · exact .inr fun _ _ hxy ↦
              ((revCycleIso y).map_rel_iff (a := -(v _)) (b := -(u _))).mp
                (by simpa [revCodomainBackHom_apply] using h hxy) }
  constructor
  · rintro ⟨walk⟩
    exact ⟨walk.map f⟩
  · rintro ⟨walk⟩
    have hback : ∀ χ : (reflexiveCycle m x).Hom (reflexiveCycle n y),
        revCodomainBackHom (revCodomainHom χ) = χ := fun χ ↦ RelHom.ext fun i ↦ by simp
    rw [← hback φ, ← hback ψ]
    exact ⟨walk.map g⟩

theorem decideRecon_iff_reachable {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    (φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    decideRecon x y φ ψ = true ↔
      (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).toSimpleGraphInclusive.Reachable
        φ ψ := by
  dsimp only [decideRecon]
  by_cases hweq : homWind φ = homWind ψ
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd hweq h)]
    by_cases hw0 : homWind φ = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hw0 h), eq_self_iff_true, true_iff]
      obtain ⟨_, hsub, _, _⟩ := theorem_1_3_wind_zero hm hn x y hnc
      rw [← homWindSubgraph_reachable_iff hn x y hnc 0 hw0 (hweq.symm.trans hw0)]
      rw [← Digraph.toWCC_eq_iff_reachable]
      exact hsub.elim _ _
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw0)]
      rcases lt_or_gt_of_ne hw0 with hwneg | hwpos
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (le_of_lt hwneg)))]
        have hw1 : 1 ≤ (homWind φ).natAbs := by omega
        have hweq_abs : -(homWind φ) = ((homWind φ).natAbs : ℤ) := by omega
        have hrev_nc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, revStr y j = .fwd) ∨
            (∀ j, revStr y j = .bwd))) := (revStr_strongNC_iff y).mpr hnc
        have hφ_rev : homWind (revCodomainHom φ) = ((homWind φ).natAbs : ℤ) := by
          rw [homWind_revCodomainHom hn φ, hweq_abs]
        have hψ_rev : homWind (revCodomainHom ψ) = ((homWind φ).natAbs : ℤ) := by
          rw [homWind_revCodomainHom hn ψ, ← hweq, hweq_abs]
        have hiff_pos := decideReconPos_iff_reachable hm hn x (revStr y) hrev_nc hw1 hφ_rev hψ_rev
        simp only [revCodomainHom_apply] at hiff_pos
        rw [hiff_pos]
        exact (revCodomain_reachable_iff x y φ ψ).symm
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hwpos h)]
        have hw1 : 1 ≤ (homWind φ).natAbs := by omega
        have hφ_eq : homWind φ = ((homWind φ).natAbs : ℤ) := by omega
        have hψ_eq : homWind ψ = ((homWind φ).natAbs : ℤ) := by omega
        exact decideReconPos_iff_reachable hm hn x y hnc hw1 hφ_eq hψ_eq
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hweq h)]
    simp only [Bool.false_eq_true, false_iff]
    intro hreach
    exact hweq (fact_1_3_wind_invariance hn x y hnc hreach)

/-- `revStr y` has the exact same primitive period as `y`. -/
theorem primitivePeriod_revStr {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym) :
    primitivePeriod (revStr y) = primitivePeriod y := by
  have hle : ∀ z : ZMod n → OrientationSym, primitivePeriod (revStr z) ≤ primitivePeriod z := by
    intro z
    rw [primitivePeriod_def]
    refine Nat.find_min' _ ⟨primitivePeriod_pos z, fun j ↦ ?_⟩
    simp only [revStr_apply]
    have hper := primitivePeriod_periodic z (-1 - (j + (primitivePeriod z : ZMod n)))
    have hEq : -1 - (j + (primitivePeriod z : ZMod n)) + (primitivePeriod z : ZMod n) = -1 - j := by
      ring
    rw [hEq] at hper
    rw [hper]
  exact le_antisymm (hle y) (by simpa [revStr_revStr] using hle (revStr y))

end Papers.arxiv_2501_01599
