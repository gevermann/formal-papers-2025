module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Lhomme, Nicolas Catusse, Nadia
   Brauner, "On the convergence of computational methods for the online bin stretching problem",
   arXiv:2506.17271, https://arxiv.org/abs/2506.17271. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17271.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of Lower and Upper Bound Games for Online Bin Stretching

This module proves the fundamental inequalities relating the optimal stretching factor `v*` to
the computational lower bound game (`ℓ_g`) and upper bound game (`u_g`) from Section 1 of
Lhomme, Catusse, and Brauner (arXiv:2506.17271):

* `1 ≤ optStretchingFactor m` and `optStretchingFactor m ≤ m` for `0 < m`,
* `lbValue m g ≤ optStretchingFactor m` for `0 < m` and `0 < g`,
* `optStretchingFactor m ≤ ubValue m g` for `0 < m` and `0 < g`,
* `4 / 3 ≤ lbValue 2 3` and `4 / 3 ≤ optStretchingFactor 2` via the adversarial strategy tree
  for two bins and granularity three.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2506_17271

public section

noncomputable section

/-! ### Trivial bounds on the optimal stretching factor -/

private lemma validInput_singleton_one {m : ℕ} (hm : 0 < m) :
    ValidInput m [(1 : ℝ)] := by
  rw [validInput_def, fitsInBins_def]
  refine ⟨by simp, ⟨fun _ => ⟨0, hm⟩, fun b => ?_⟩⟩
  by_cases hb : (⟨0, hm⟩ : Fin m) = b
  · subst hb; simp
  · simp [hb]

/-- Every online bin stretching algorithm has stretching factor at least `1` when `0 < m`. -/
theorem one_le_optStretchingFactor {m : ℕ} (hm : 0 < m) :
    1 ≤ optStretchingFactor m := by
  rw [le_optStretchingFactor_iff hm]
  intro A
  have hvalid : ValidInput m [(1 : ℝ)] := validInput_singleton_one hm
  have h1 : (1 : ℝ) ≤ onlineMakespan A [(1 : ℝ)] := by
    rw [onlineMakespan_def]
    have hload : runOnlineLoads A [(1 : ℝ)] (A [] 1) = 1 := by
      have hnil : [(1 : ℝ)] = [] ++ [(1 : ℝ)] := rfl
      rw [hnil, runOnlineLoads_append_singleton]
      simp
    calc (1 : ℝ) = runOnlineLoads A [(1 : ℝ)] (A [] 1) := hload.symm
      _ ≤ maxLoad (runOnlineLoads A [(1 : ℝ)]) := le_maxLoad _ _
  exact h1.trans (onlineMakespan_le_stretchingFactor A hvalid)

/-- The optimal stretching factor for `m` bins is at most `m` when `0 < m`. -/
theorem optStretchingFactor_le_bins {m : ℕ} (hm : 0 < m) :
    optStretchingFactor m ≤ m := by
  let A : OnlineAlgorithm m := fun _ _ => ⟨0, hm⟩
  refine (optStretchingFactor_le_stretchingFactor A).trans ?_
  rw [stretchingFactor_le_iff]
  intro I hI
  exact onlineMakespan_le_bins A hI

/-! ### Soundness of the lower bound game -/

private def restrictToLB {m : ℕ} (g : ℕ) (A : OnlineAlgorithm m) : LBAlgorithm m :=
  fun hist x => A (hist.map (fun y : ℕ => (y : ℝ) / g)) ((x : ℝ) / g)

private lemma runOnlineLoads_map_div {m : ℕ} (g : ℕ) (A : OnlineAlgorithm m) (I : List ℕ)
    (b : Fin m) :
    runOnlineLoads A (I.map (fun y : ℕ => (y : ℝ) / g)) b =
      (runLBLoads (restrictToLB g A) I b : ℝ) / g := by
  induction I using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [List.map_append, List.map_singleton, runOnlineLoads_append_singleton,
      runLBLoads_append_singleton]
    have hbin : restrictToLB g A l x = A (l.map (fun y : ℕ => (y : ℝ) / g)) ((x : ℝ) / g) := rfl
    rw [hbin]
    by_cases hb : b = A (l.map (fun y : ℕ => (y : ℝ) / g)) ((x : ℝ) / g)
    · subst hb
      simp [ih, Nat.cast_add, add_div]
    · simp [Function.update_of_ne hb, ih]

/-- The minimax value `ℓ_g` of the lower bound game is a lower bound on `v*`. -/
theorem lbValue_le_optStretchingFactor {m g : ℕ} (hm : 0 < m) (hg : 0 < g) :
    lbValue m g ≤ optStretchingFactor m := by
  rw [le_optStretchingFactor_iff hm]
  intro A
  have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  let Alb : LBAlgorithm m := restrictToLB g A
  have hbound : ∀ I : List ℕ, ValidLBInput m g I →
      lbMakespanNat Alb I ≤ ⌊(g : ℝ) * stretchingFactor A⌋₊ := by
    intro I hI
    apply Nat.le_floor
    rcases exists_eq_maxLoadNat hm (runLBLoads Alb I) with ⟨b, hb⟩
    have hmk : (lbMakespanNat Alb I : ℝ) / g ≤ onlineMakespan A
        (I.map (fun y : ℕ => (y : ℝ) / g)) := by
      rw [lbMakespanNat_def, ← hb, ← runOnlineLoads_map_div g A I b, onlineMakespan_def]
      exact le_maxLoad _ b
    have hsf : (lbMakespanNat Alb I : ℝ) / g ≤ stretchingFactor A :=
      hmk.trans (onlineMakespan_le_stretchingFactor A (hI.toValidInput hg))
    have hmul : (lbMakespanNat Alb I : ℝ) ≤ stretchingFactor A * (g : ℝ) :=
      (div_le_iff₀ hgR).mp hsf
    linarith
  have hnat : lbValueNat m g ≤ ⌊(g : ℝ) * stretchingFactor A⌋₊ :=
    (lbValueNat_le Alb).trans ((lbAlgMakespanNat_le_iff Alb _).mpr hbound)
  have hreal : (lbValueNat m g : ℝ) ≤ (g : ℝ) * stretchingFactor A := by
    have hnonneg : 0 ≤ (g : ℝ) * stretchingFactor A :=
      mul_nonneg (Nat.cast_nonneg g) (stretchingFactor_nonneg A)
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hnonneg)
  rw [lbValue_def, div_le_iff₀ hgR]
  linarith

/-! ### Soundness of the upper bound game -/

private def simBin {m : ℕ} (g : ℕ) (hm : 0 < m) (A : UBAlgorithm m)
    (P : List (ℕ × Bool)) (x : ℝ) : Fin m :=
  if 0 < x then A P (⌈(g : ℝ) * x⌉₊ - 1) else ⟨0, hm⟩

private def simStep {m : ℕ} (g : ℕ) (hm : 0 < m) (A : UBAlgorithm m)
    (st : List (ℕ × Bool) × (Fin m → ℝ) × (Fin m → ℕ)) (x : ℝ) :
    List (ℕ × Bool) × (Fin m → ℝ) × (Fin m → ℕ) :=
  let P := st.1
  let realLoads := st.2.1
  let clsLoads := st.2.2
  if 0 < x then
    let y := ⌈(g : ℝ) * x⌉₊ - 1
    let j := A P y
    let L' := realLoads j + x
    let realLoads' := Function.update realLoads j L'
    if y = 0 then
      if L' ≤ ((clsLoads j + 1 : ℕ) : ℝ) / g then
        (P, realLoads', clsLoads)
      else
        (P ++ [(0, true)], realLoads', Function.update clsLoads j (clsLoads j + 1))
    else
      let o : Bool := decide (((clsLoads j + y + 1 : ℕ) : ℝ) / g < L')
      (P ++ [(y, o)], realLoads', Function.update clsLoads j (clsLoads j + y + o.toNat))
  else
    (P, Function.update realLoads ⟨0, hm⟩ (realLoads ⟨0, hm⟩ + x), clsLoads)

private def simRealState {m : ℕ} (g : ℕ) (hm : 0 < m) (A : UBAlgorithm m) (I : List ℝ) :
    List (ℕ × Bool) × (Fin m → ℝ) × (Fin m → ℕ) :=
  I.foldl (simStep g hm A) ([], fun _ => 0, fun _ => 0)

private lemma simRealState_nil {m : ℕ} (g : ℕ) (hm : 0 < m) (A : UBAlgorithm m) :
    simRealState g hm A [] = ([], fun _ => 0, fun _ => 0) := rfl

private lemma simRealState_append_singleton {m : ℕ} (g : ℕ) (hm : 0 < m) (A : UBAlgorithm m)
    (I : List ℝ) (x : ℝ) :
    simRealState g hm A (I ++ [x]) = simStep g hm A (simRealState g hm A I) x := by
  rw [simRealState, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

private def onlineOfUBAlg {m : ℕ} (g : ℕ) (hm : 0 < m) (A : UBAlgorithm m) :
    OnlineAlgorithm m :=
  fun hist x => simBin g hm A (simRealState g hm A hist).1 x

private lemma item_class_bounds {g : ℕ} (hg : 0 < g) {x : ℝ} (hx : 0 < x) :
    ((⌈(g : ℝ) * x⌉₊ - 1 : ℕ) : ℝ) / g < x ∧
      x ≤ (((⌈(g : ℝ) * x⌉₊ - 1) + 1 : ℕ) : ℝ) / g := by
  have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have hgx : 0 < (g : ℝ) * x := mul_pos hgR hx
  have hceil_pos : 0 < ⌈(g : ℝ) * x⌉₊ := Nat.ceil_pos.mpr hgx
  have hsucc : (⌈(g : ℝ) * x⌉₊ - 1) + 1 = ⌈(g : ℝ) * x⌉₊ := Nat.sub_add_cancel hceil_pos
  constructor
  · rw [div_lt_iff₀ hgR]
    have hlt : ⌈(g : ℝ) * x⌉₊ - 1 < ⌈(g : ℝ) * x⌉₊ := Nat.sub_lt hceil_pos Nat.one_pos
    have hltR : ((⌈(g : ℝ) * x⌉₊ - 1 : ℕ) : ℝ) < (g : ℝ) * x := Nat.lt_ceil.mp hlt
    linarith
  · rw [hsucc, le_div_iff₀ hgR]
    have hle : (g : ℝ) * x ≤ (⌈(g : ℝ) * x⌉₊ : ℝ) := Nat.le_ceil _
    linarith

private def SimInv {m : ℕ} (g : ℕ) (hm : 0 < m) (A : UBAlgorithm m) (I : List ℝ)
    (st : List (ℕ × Bool) × (Fin m → ℝ) × (Fin m → ℕ)) : Prop :=
  st.2.1 = runOnlineLoads (onlineOfUBAlg g hm A) I ∧
  st.2.2 = runUBLoads A st.1 ∧
  (∀ b : Fin m,
    st.2.1 b ≤ ((st.2.2 b + 1 : ℕ) : ℝ) / g ∧
    (st.2.1 b = 0 → st.2.2 b = 0) ∧
    (0 < st.2.1 b → (st.2.2 b : ℝ) / g < st.2.1 b)) ∧
  (∀ p ∈ st.1, p.1 = 0 → p.2 = true) ∧
  (∃ sub : List ℝ, List.Sublist sub I ∧ ∃ hlen : sub.length = st.1.length,
    ∀ k (hk : k < st.1.length), ((st.1[k].1 : ℕ) : ℝ) / g < sub[k]'(hlen.symm ▸ hk))

private lemma simRealState_invariant {m g : ℕ} (hm : 0 < m) (hg : 0 < g) (A : UBAlgorithm m)
    {I : List ℝ} (hnn : ∀ x ∈ I, 0 ≤ x) :
    SimInv g hm A I (simRealState g hm A I) := by
  have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  induction I using List.reverseRecOn with
  | nil =>
    rw [simRealState_nil, SimInv]
    refine ⟨(runOnlineLoads_nil _).symm, (runUBLoads_nil _).symm,
      fun _ => ⟨by positivity, fun _ => rfl, fun h => by linarith⟩,
      fun _ h => by simp at h, ⟨[], List.Sublist.slnil, rfl, fun k hk => by simp at hk⟩⟩
  | append_singleton l x ih =>
    have hnn_l : ∀ z ∈ l, 0 ≤ z := fun z hz => hnn z (List.mem_append_left _ hz)
    have hx_nn : 0 ≤ x := hnn x (by simp)
    rw [simRealState_append_singleton]
    rcases ih hnn_l with ⟨ha, hb, hc, hd, sub, hsub, hsub_len, hsub_lt⟩
    generalize hst : simRealState g hm A l = st at ha hb hc hd hsub_len hsub_lt ⊢
    rcases st with ⟨P, realLoads, clsLoads⟩
    dsimp only at ha hb hc hd hsub_len hsub_lt
    have hbin_eq : onlineOfUBAlg g hm A l x = simBin g hm A P x := by
      simp [onlineOfUBAlg, hst]
    have hrl_nn : ∀ b : Fin m, 0 ≤ realLoads b := by
      intro b
      rw [ha]
      exact runOnlineLoads_nonneg (onlineOfUBAlg g hm A) hnn_l b
    have hcls_le_rl : ∀ b : Fin m, (clsLoads b : ℝ) / g ≤ realLoads b := by
      intro b
      rcases eq_or_lt_of_le (hrl_nn b) with h0 | hpos
      · have hc0 := (hc b).2.1 h0.symm
        simp [hc0, ← h0]
      · exact ((hc b).2.2 hpos).le
    by_cases hx : 0 < x
    · have hbin : onlineOfUBAlg g hm A l x = A P (⌈(g : ℝ) * x⌉₊ - 1) := by
        rw [hbin_eq]
        simp [simBin, hx]
      set y := ⌈(g : ℝ) * x⌉₊ - 1
      set j := A P y
      set L' := realLoads j + x
      have hL'_pos : 0 < L' := by linarith [hrl_nn j]
      rcases item_class_bounds hg hx with ⟨hy_lt, hx_le⟩
      have hy_lt' : (y : ℝ) / g < x := hy_lt
      have hx_le' : x ≤ ((y + 1 : ℕ) : ℝ) / g := hx_le
      have ha_step : Function.update realLoads j L' =
          runOnlineLoads (onlineOfUBAlg g hm A) (l ++ [x]) := by
        rw [runOnlineLoads_append_singleton, hbin, ← ha]
      by_cases hy0 : y = 0
      · by_cases hnoov : L' ≤ ((clsLoads j + 1 : ℕ) : ℝ) / g
        · have hstep : simStep g hm A (P, realLoads, clsLoads) x =
              (P, Function.update realLoads j L', clsLoads) := by
            simp only [simStep, hx, ↓reduceIte]
            change (if y = 0 then
              if L' ≤ ((clsLoads j + 1 : ℕ) : ℝ) / g then
                (P, Function.update realLoads j L', clsLoads)
              else _ else _) = _
            simp only [hy0, hnoov, ↓reduceIte]
          rw [hstep, SimInv]
          refine ⟨ha_step, hb, fun b => ?_, hd, sub,
            hsub.trans (List.sublist_append_left l [x]), hsub_len, hsub_lt⟩
          rcases eq_or_ne b j with rfl | hbj
          · refine ⟨by simpa using hnoov, fun h => ?_, fun _ => ?_⟩
            · simp only [Function.update_self] at h
              linarith [hL'_pos]
            · simp only [Function.update_self]
              linarith [hcls_le_rl j]
          · simpa [Function.update_of_ne hbj] using hc b
        · have hstep : simStep g hm A (P, realLoads, clsLoads) x =
              (P ++ [(0, true)], Function.update realLoads j L',
                Function.update clsLoads j (clsLoads j + 1)) := by
            simp only [simStep, hx, ↓reduceIte]
            change (if y = 0 then
              if L' ≤ ((clsLoads j + 1 : ℕ) : ℝ) / g then _
              else (P ++ [(0, true)], Function.update realLoads j L',
                Function.update clsLoads j (clsLoads j + 1)) else _) = _
            simp only [hy0, hnoov, ↓reduceIte]
          rw [hstep, SimInv]
          push Not at hnoov
          have hb_step : Function.update clsLoads j (clsLoads j + 1) =
              runUBLoads A (P ++ [(0, true)]) := by
            rw [runUBLoads_append_singleton, ← hb]
            have hj0 : A P 0 = j := by simp [j, hy0]
            simp [hj0]
          refine ⟨ha_step, hb_step, fun b => ?_, ?_, sub ++ [x],
            hsub.append (List.Sublist.refl [x]), by simp [hsub_len], ?_⟩
          · rcases eq_or_ne b j with rfl | hbj
            · refine ⟨?_, fun h => ?_, fun _ => ?_⟩
              · simp only [Function.update_self]
                have h1 := (hc j).1
                have hx_le0 : x ≤ (1 : ℝ) / g := by
                  rw [hy0] at hx_le'
                  simpa using hx_le'
                have hcast : ((clsLoads j + 1 + 1 : ℕ) : ℝ) / g =
                    ((clsLoads j + 1 : ℕ) : ℝ) / g + 1 / g := by
                  push_cast; ring
                linarith
              · simp only [Function.update_self] at h
                linarith [hL'_pos]
              · simpa using hnoov
            · simpa [Function.update_of_ne hbj] using hc b
          · intro p hp hp0
            rcases List.mem_append.mp hp with hpP | hplast
            · exact hd p hpP hp0
            · simp only [List.mem_singleton] at hplast
              subst hplast; rfl
          · intro k hk
            simp only [List.length_append, List.length_singleton] at hk
            by_cases hkl : k < P.length
            · simp only [List.getElem_append_left hkl,
                List.getElem_append_left (hsub_len ▸ hkl)]
              exact hsub_lt k hkl
            · have hk_eq : k = P.length := by omega
              subst hk_eq
              simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton,
                List.getElem_append_right hsub_len.le, hsub_len]
              simpa using hx
      · set o : Bool := decide (((clsLoads j + y + 1 : ℕ) : ℝ) / g < L')
        have hstep : simStep g hm A (P, realLoads, clsLoads) x =
            (P ++ [(y, o)], Function.update realLoads j L',
              Function.update clsLoads j (clsLoads j + y + o.toNat)) := by
          simp only [simStep, hx, ↓reduceIte]
          change (if y = 0 then _
            else (P ++ [(y, o)], Function.update realLoads j L',
              Function.update clsLoads j (clsLoads j + y + o.toNat))) = _
          simp only [hy0, ↓reduceIte]
        rw [hstep, SimInv]
        have hb_step : Function.update clsLoads j (clsLoads j + y + o.toNat) =
            runUBLoads A (P ++ [(y, o)]) := by
          rw [runUBLoads_append_singleton, ← hb]
        refine ⟨ha_step, hb_step, fun b => ?_, ?_, sub ++ [x],
          hsub.append (List.Sublist.refl [x]), by simp [hsub_len], ?_⟩
        · rcases eq_or_ne b j with rfl | hbj
          · refine ⟨?_, fun h => ?_, fun _ => ?_⟩
            · simp only [Function.update_self]
              cases ho : o
              · have hle : L' ≤ ((clsLoads j + y + 1 : ℕ) : ℝ) / g := by
                  have hfalse : ¬ (((clsLoads j + y + 1 : ℕ) : ℝ) / g < L') := by
                    simpa [o] using ho
                  linarith
                simpa using hle
              · have h1 := (hc j).1
                have hcast : ((clsLoads j + y + 1 + 1 : ℕ) : ℝ) / g =
                    ((clsLoads j + 1 : ℕ) : ℝ) / g + ((y + 1 : ℕ) : ℝ) / g := by
                  push_cast; ring
                simpa using show L' ≤ ((clsLoads j + y + 1 + 1 : ℕ) : ℝ) / g by linarith
            · simp only [Function.update_self] at h
              linarith [hL'_pos]
            · simp only [Function.update_self]
              cases ho : o
              · have hcast : ((clsLoads j + y + 0 : ℕ) : ℝ) / g =
                    (clsLoads j : ℝ) / g + (y : ℝ) / g := by
                  push_cast; ring
                have hlt : ((clsLoads j + y + 0 : ℕ) : ℝ) / g < L' := by
                  rw [hcast]
                  linarith [hcls_le_rl j, hy_lt']
                exact hlt
              · have hgt : ((clsLoads j + y + 1 : ℕ) : ℝ) / g < L' := by
                  simpa [o] using ho
                simpa using hgt
          · simpa [Function.update_of_ne hbj] using hc b
        · intro p hp hp0
          rcases List.mem_append.mp hp with hpP | hplast
          · exact hd p hpP hp0
          · simp only [List.mem_singleton] at hplast
            subst hplast
            exact absurd hp0 hy0
        · intro k hk
          simp only [List.length_append, List.length_singleton] at hk
          by_cases hkl : k < P.length
          · simp only [List.getElem_append_left hkl,
              List.getElem_append_left (hsub_len ▸ hkl)]
            exact hsub_lt k hkl
          · have hk_eq : k = P.length := by omega
            subst hk_eq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton,
              List.getElem_append_right hsub_len.le, hsub_len]
            exact hy_lt'
    · have hstep : simStep g hm A (P, realLoads, clsLoads) x =
          (P, Function.update realLoads ⟨0, hm⟩ (realLoads ⟨0, hm⟩ + x), clsLoads) := by
        simp only [simStep, hx, ↓reduceIte]
      rw [hstep, SimInv]
      have hx0 : x = 0 := le_antisymm (not_lt.mp hx) hx_nn
      have hbin : onlineOfUBAlg g hm A l x = ⟨0, hm⟩ := by
        rw [hbin_eq]
        simp [simBin, hx]
      have hupd_eq : Function.update realLoads ⟨0, hm⟩ (realLoads ⟨0, hm⟩ + x) = realLoads := by
        simp [hx0]
      have ha_step : Function.update realLoads ⟨0, hm⟩ (realLoads ⟨0, hm⟩ + x) =
          runOnlineLoads (onlineOfUBAlg g hm A) (l ++ [x]) := by
        rw [runOnlineLoads_append_singleton, hbin, ← ha]
      refine ⟨ha_step, hb, ?_, hd, sub,
        hsub.trans (List.sublist_append_left l [x]), hsub_len, hsub_lt⟩
      simpa [hupd_eq] using hc

private lemma mem_le_sum_of_nonneg {I : List ℝ} (hnn : ∀ x ∈ I, 0 ≤ x) {x : ℝ} (hx : x ∈ I) :
    x ≤ I.sum := by
  induction I with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hxl
    · have hlsum : 0 ≤ l.sum := List.sum_nonneg (fun z hz => hnn z (List.mem_cons_of_mem _ hz))
      linarith
    · have ha : 0 ≤ a := hnn a (by simp)
      have hle := ih (fun z hz => hnn z (List.mem_cons_of_mem _ hz)) hxl
      linarith

private lemma simRealState_validUBPlay {m g : ℕ} (hm : 0 < m) (hg : 0 < g) (A : UBAlgorithm m)
    {I : List ℝ} (hI : ValidInput m I) :
    ValidUBPlay m g (simRealState g hm A I).1 := by
  have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  rcases simRealState_invariant hm hg A hI.nonneg with
    ⟨ha, hb, hc, hd, sub, hsub, hsub_len, hsub_lt⟩
  set st := simRealState g hm A I
  set P := st.1
  set realLoads := st.2.1
  set clsLoads := st.2.2
  rw [validUBPlay_def]
  refine ⟨?_, ?_, hd⟩
  · -- Constraint 1: P.map Prod.fst fits into m bins of capacity g - 1
    have hsub_valid : ValidInput m sub := hI.sublist hsub
    rcases (fitsInBins_def m (1 : ℝ) sub).mp hsub_valid.fits with ⟨assign, hassign⟩
    rw [fitsInBins_def]
    let e : Fin (P.map Prod.fst).length ≃ Fin sub.length :=
      finCongr (by rw [List.length_map, hsub_len])
    refine ⟨fun i => assign (e i), fun b => ?_⟩
    set F := Finset.univ.filter (fun i : Fin (P.map Prod.fst).length => assign (e i) = b)
    by_cases hF : F.Nonempty
    · have hsum_lt : ∑ i ∈ F, (((P.map Prod.fst)[i] : ℕ) : ℝ) / g <
          ∑ i ∈ F, sub[e i] := by
        refine Finset.sum_lt_sum_of_nonempty hF fun i _ => ?_
        have hi : i.1 < P.length := by simpa using i.isLt
        simpa [e] using hsub_lt i.1 hi
      have hsum_sub : ∑ i ∈ F, sub[e i] =
          ∑ j ∈ Finset.univ.filter (fun j : Fin sub.length => assign j = b), sub[j] := by
        refine Finset.sum_bij (fun i _ => e i) ?_ ?_ ?_ ?_
        · intro i hi; simpa [F] using hi
        · intro i₁ _ i₂ _ h; exact e.injective h
        · intro j hj
          refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
          simpa [F] using hj
        · intro _ _; rfl
      have hlt_one : ((∑ i ∈ F, (P.map Prod.fst)[i] : ℕ) : ℝ) / g < 1 := by
        rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
        simp only [← div_eq_mul_inv]
        exact hsum_lt.trans_le (hsum_sub.symm ▸ hassign b)
      have hlt_g : ((∑ i ∈ F, (P.map Prod.fst)[i] : ℕ) : ℝ) < (g : ℝ) := by
        have := (div_lt_iff₀ hgR).mp hlt_one
        linarith
      have hnat_lt : ∑ i ∈ F, (P.map Prod.fst)[i] < g := Nat.cast_lt.mp hlt_g
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.sum_empty]
      exact Nat.zero_le _
  · -- Constraint 2: sum of (y + o) is at most m * g - 1
    by_cases hP : P = []
    · simp [hP]
    · have hP_pos : 0 < P.length := List.length_pos_of_ne_nil hP
      have hsub0_pos : (0 : ℝ) < sub[0]'(by omega) := by
        have h0 := hsub_lt 0 hP_pos
        have hnn0 : (0 : ℝ) ≤ ((P[0].1 : ℕ) : ℝ) / g := by positivity
        linarith
      have hsub0_mem : sub[0]'(by omega) ∈ I := hsub.subset (List.getElem_mem (by omega))
      have hIsum_pos : 0 < I.sum :=
        hsub0_pos.trans_le (mem_le_sum_of_nonneg hI.nonneg hsub0_mem)
      have hrl_sum : ∑ b : Fin m, realLoads b = I.sum := by
        rw [ha]
        exact sum_runOnlineLoads (onlineOfUBAlg g hm A) I
      have hex_pos : ∃ b₀ : Fin m, 0 < realLoads b₀ := by
        by_contra hall
        push Not at hall
        have hle0 : ∑ b : Fin m, realLoads b ≤ 0 :=
          Finset.sum_nonpos fun b _ => hall b
        linarith
      rcases hex_pos with ⟨b₀, hb₀⟩
      have hrl_nn : ∀ b : Fin m, 0 ≤ realLoads b := by
        intro b; rw [ha]; exact runOnlineLoads_nonneg (onlineOfUBAlg g hm A) hI.nonneg b
      have hle_each : ∀ b ∈ (Finset.univ : Finset (Fin m)),
          (clsLoads b : ℝ) / g ≤ realLoads b := by
        intro b _
        rcases eq_or_lt_of_le (hrl_nn b) with h0 | hpos
        · have hc0 := (hc b).2.1 h0.symm
          simp [hc0, ← h0]
        · exact ((hc b).2.2 hpos).le
      have hsum_lt : ∑ b : Fin m, (clsLoads b : ℝ) / g < ∑ b : Fin m, realLoads b :=
        Finset.sum_lt_sum hle_each ⟨b₀, Finset.mem_univ b₀, (hc b₀).2.2 hb₀⟩
      have hcls_sum_eq : (P.map (fun p => p.1 + p.2.toNat)).sum = ∑ b : Fin m, clsLoads b := by
        rw [hb, sum_runUBLoads]
      have hlt_m : ((∑ b : Fin m, clsLoads b : ℕ) : ℝ) / g < (m : ℝ) := by
        rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
        simp only [← div_eq_mul_inv]
        exact hsum_lt.trans_le (hrl_sum.symm ▸ hI.sum_le)
      have hlt_mg : ((∑ b : Fin m, clsLoads b : ℕ) : ℝ) < ((m * g : ℕ) : ℝ) := by
        have h1 := (div_lt_iff₀ hgR).mp hlt_m
        rw [Nat.cast_mul]
        exact h1
      have hnat_lt : ∑ b : Fin m, clsLoads b < m * g := Nat.cast_lt.mp hlt_mg
      rw [hcls_sum_eq]
      omega

/-- The minimax value `u_g` of the upper bound game is an upper bound on `v*`. -/
theorem optStretchingFactor_le_ubValue {m g : ℕ} (hm : 0 < m) (hg : 0 < g) :
    optStretchingFactor m ≤ ubValue m g := by
  rcases exists_optimal_ubAlgorithm hm g with ⟨A, hA⟩
  refine (optStretchingFactor_le_stretchingFactor (onlineOfUBAlg g hm A)).trans ?_
  rw [stretchingFactor_le_iff]
  intro I hI
  rw [onlineMakespan_def, maxLoad_le_iff hm]
  intro b
  rcases simRealState_invariant hm hg A hI.nonneg with ⟨ha, hb, hc, _, _⟩
  have hP : ValidUBPlay m g (simRealState g hm A I).1 := simRealState_validUBPlay hm hg A hI
  have h1 : runOnlineLoads (onlineOfUBAlg g hm A) I b ≤
      (((simRealState g hm A I).2.2 b + 1 : ℕ) : ℝ) / g := by
    rw [← ha]
    exact (hc b).1
  have h2 : (simRealState g hm A I).2.2 b + 1 ≤ ubValueNat m g := by
    have hle1 : (simRealState g hm A I).2.2 b + 1 ≤
        ubPlayScoreNat A (simRealState g hm A I).1 := by
      rw [ubPlayScoreNat_def, ← hb]
      exact Nat.add_le_add_right (le_maxLoadNat _ b) 1
    exact hle1.trans ((ubPlayScoreNat_le_ubAlgScoreNat A hP).trans hA.le)
  have h3 : (((simRealState g hm A I).2.2 b + 1 : ℕ) : ℝ) / g ≤ ubValue m g := by
    rw [ubValue_def]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h2) (Nat.cast_nonneg g)
  exact h1.trans h3

/-! ### Explicit `4 / 3` lower bound for two bins and granularity three -/

private lemma validLBInput_113 : ValidLBInput 2 3 [1, 1, 3] := by
  rw [validLBInput_def, fitsInBins_def]
  refine ⟨by simp, ⟨fun i => if i.1 < 2 then 0 else 1, fun b => ?_⟩⟩
  fin_cases b <;> decide

private lemma validLBInput_112 : ValidLBInput 2 3 [1, 1, 2] := by
  rw [validLBInput_def, fitsInBins_def]
  refine ⟨by simp, ⟨fun i => if i.1 < 2 then 0 else 1, fun b => ?_⟩⟩
  fin_cases b <;> decide

private lemma validLBInput_1122 : ValidLBInput 2 3 [1, 1, 2, 2] := by
  rw [validLBInput_def, fitsInBins_def]
  refine ⟨by simp, ⟨fun i => if i.1 % 2 = 0 then 0 else 1, fun b => ?_⟩⟩
  fin_cases b <;> decide

private lemma four_le_lbAlgMakespanNat_two_three (A : LBAlgorithm 2) :
    4 ≤ lbAlgMakespanNat 3 A := by
  set b₁ := A [] 1
  set b₂ := A [1] 1
  have hstep1 : runLBLoads A [1] = Function.update (fun _ => 0) b₁ 1 := by
    have h : ([1] : List ℕ) = [] ++ [1] := rfl
    rw [h, runLBLoads_append_singleton]
    simp [b₁]
  have hstep2 : runLBLoads A [1, 1] =
      Function.update (runLBLoads A [1]) b₂ (runLBLoads A [1] b₂ + 1) := by
    have h : ([1, 1] : List ℕ) = [1] ++ [1] := rfl
    rw [h, runLBLoads_append_singleton]
  by_cases h12 : b₂ = b₁
  · -- Both `1/3` items placed in bin `b₁`; adversary sends `2/3`.
    set b₃ := A [1, 1] 2
    have hload11_b1 : runLBLoads A [1, 1] b₁ = 2 := by
      rw [hstep2, h12, Function.update_self, hstep1, Function.update_self]
    have hstep3 : runLBLoads A [1, 1, 2] =
        Function.update (runLBLoads A [1, 1]) b₃ (runLBLoads A [1, 1] b₃ + 2) := by
      have h : ([1, 1, 2] : List ℕ) = [1, 1] ++ [2] := rfl
      rw [h, runLBLoads_append_singleton]
    by_cases h31 : b₃ = b₁
    · -- Third item placed in `b₁`, reaching load `4`.
      have h4 : 4 ≤ lbMakespanNat A [1, 1, 2] := by
        rw [lbMakespanNat_def]
        have hl : runLBLoads A [1, 1, 2] b₁ = 4 := by
          rw [hstep3, h31, Function.update_self, hload11_b1]
        exact hl ▸ le_maxLoadNat (runLBLoads A [1, 1, 2]) b₁
      exact h4.trans (lbMakespanNat_le_lbAlgMakespanNat A validLBInput_112)
    · -- Third item placed in the other bin `b₃ ≠ b₁`, so both bins have load `2`; send `2/3`.
      have hload11_b3 : runLBLoads A [1, 1] b₃ = 0 := by
        rw [hstep2, h12, Function.update_of_ne h31, hstep1, Function.update_of_ne h31]
      have hload112 : ∀ b : Fin 2, runLBLoads A [1, 1, 2] b = 2 := by
        intro b
        by_cases hbb3 : b = b₃
        · subst hbb3
          rw [hstep3, Function.update_self, hload11_b3]
        · have hbb1 : b = b₁ := by omega
          subst hbb1
          rw [hstep3, Function.update_of_ne (Ne.symm h31), hload11_b1]
      set b₄ := A [1, 1, 2] 2
      have h4 : 4 ≤ lbMakespanNat A [1, 1, 2, 2] := by
        rw [lbMakespanNat_def]
        have hstep4 : runLBLoads A [1, 1, 2, 2] b₄ = 4 := by
          have h : ([1, 1, 2, 2] : List ℕ) = [1, 1, 2] ++ [2] := rfl
          rw [h, runLBLoads_append_singleton]
          simp [b₄, hload112]
        exact hstep4 ▸ le_maxLoadNat (runLBLoads A [1, 1, 2, 2]) b₄
      exact h4.trans (lbMakespanNat_le_lbAlgMakespanNat A validLBInput_1122)
  · -- First two `1/3` items placed in distinct bins, so both bins have load `1`; send `1`.
    have hload11 : ∀ b : Fin 2, runLBLoads A [1, 1] b = 1 := by
      intro b
      by_cases hbb2 : b = b₂
      · subst hbb2
        rw [hstep2, Function.update_self, hstep1, Function.update_of_ne h12]
      · have hbb1 : b = b₁ := by omega
        subst hbb1
        rw [hstep2, Function.update_of_ne (Ne.symm h12), hstep1, Function.update_self]
    set b₃ := A [1, 1] 3
    have h4 : 4 ≤ lbMakespanNat A [1, 1, 3] := by
      rw [lbMakespanNat_def]
      have hstep3 : runLBLoads A [1, 1, 3] b₃ = 4 := by
        have h : ([1, 1, 3] : List ℕ) = [1, 1] ++ [3] := rfl
        rw [h, runLBLoads_append_singleton]
        simp [b₃, hload11]
      exact hstep3 ▸ le_maxLoadNat (runLBLoads A [1, 1, 3]) b₃
    exact h4.trans (lbMakespanNat_le_lbAlgMakespanNat A validLBInput_113)

/-- The lower bound game with `2` bins and granularity `3` has value at least `4 / 3`,
realizing the adversarial tree strategy for two-bin online bin stretching. -/
theorem four_thirds_le_lbValue_two_three :
    (4 : ℝ) / 3 ≤ lbValue 2 3 := by
  rcases exists_optimal_lbAlgorithm (by decide : 0 < 2) 3 with ⟨A, hA⟩
  have h4 : 4 ≤ lbValueNat 2 3 := hA ▸ four_le_lbAlgMakespanNat_two_three A
  rw [lbValue_def]
  have hcast : (4 : ℝ) ≤ (lbValueNat 2 3 : ℝ) := by exact_mod_cast h4
  have h3 : (0 : ℝ) < ((3 : ℕ) : ℝ) := by norm_num
  have hdiv : (4 : ℝ) / ((3 : ℕ) : ℝ) ≤ (lbValueNat 2 3 : ℝ) / ((3 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right hcast h3.le
  norm_num at hdiv ⊢
  exact hdiv

/-- For `2` bins, the optimal online bin stretching factor is at least `4 / 3`. -/
theorem four_thirds_le_optStretchingFactor_two :
    (4 : ℝ) / 3 ≤ optStretchingFactor 2 :=
  four_thirds_le_lbValue_two_three.trans
    (lbValue_le_optStretchingFactor (by decide) (by decide))

end

end

end Papers.arxiv_2506_17271
