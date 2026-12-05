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

public import Papers.arxiv_2501_01599.NonCyclicHelpers
public import Mathlib.Tactic.Ring

import Mathlib.Tactic.IntervalCases

/-!
# Equality-Boundary Non-Cyclic Case (`m = w * n`) and Cover-Lift Helpers

This helper module for `MainTheoremNonCyclic.lean` proves:
- `pushUpLiftInt_coverHom` and `zmod_*` modular arithmetic bridge lemmas,
- `noncyclic_mul_eq_case`: the non-cyclic component count `r * GoodAndBad.card` when
  `m = w * n` outside the exceptional case,
strictly inside `namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

private lemma homIncrease_coverHom_eq {m n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {w : ℕ} (hw : 1 ≤ w)
    (φw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y))) (t : ℕ) :
    homLiftNat (coverHom hw φw) t = homLiftNat φw t := by
  have : NeZero (w * n) := ⟨by nlinarith [NeZero.pos n]⟩
  have hwn : 3 ≤ w * n := by nlinarith
  induction t with
  | zero => simp
  | succ t ih =>
    rw [homLiftNat_succ, homLiftNat_succ, ih]
    congr 1
    have hstep : (reflexiveCycle (w * n) (yPow w y)).Adj (φw (t : ZMod m))
        (φw ((t + 1 : ℕ) : ZMod m)) ∨
        (reflexiveCycle (w * n) (yPow w y)).Adj (φw ((t + 1 : ℕ) : ZMod m))
          (φw (t : ZMod m)) := by
      have hcast : ((t + 1 : ℕ) : ZMod m) = (t : ZMod m) + 1 := by push_cast; ring
      rw [hcast]
      exact (reflexiveCycle_adj_succ_or_pred m x (t : ZMod m)).elim
        (fun h ↦ .inl (φw.map_rel h)) (fun h ↦ .inr (φw.map_rel h))
    rcases reflexiveCycle_step_cases (yPow w y) hstep with h0 | h1 | h2
    · rw [coverHom_apply, coverHom_apply, h0, cycleStepSign_self hn, cycleStepSign_self hwn]
    · rw [coverHom_apply, coverHom_apply, h1, map_add (wrapProj w n), wrapProj_one,
        cycleStepSign_succ, cycleStepSign_succ]
    · rw [coverHom_apply, coverHom_apply, h2, map_add (wrapProj w n), wrapProj_one,
        cycleStepSign_pred hn, cycleStepSign_pred hwn]

theorem pushUpLiftInt_coverHom {m n : ℕ} [NeZero m] [NeZero n] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {w : ℕ} (hw : 1 ≤ w)
    (φw : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y))) (k : ℤ) :
    pushUpLiftInt (coverHom hw φw) k = pushUpLiftInt φw k := by
  have : NeZero (w * n) := ⟨by nlinarith [NeZero.pos n]⟩
  have hL : ∀ j : ℤ, homLiftInt (coverHom hw φw) j = homLiftInt φw j := by
    intro j
    rw [homLiftInt_def, homLiftInt_def, homIncrease_coverHom hn hw, homIncrease_coverHom_eq hn hw]
  rw [pushUpLiftInt_def, pushUpLiftInt_def]
  refine congr_arg _ (funext fun t ↦ hL (k - (t : ℤ)))

theorem zmod_add_nat_val_cast_s {n s : ℕ} [NeZero n] (hdvd : s ∣ n)
    (j : ZMod n) (k : ℕ) :
    (((j + (k : ZMod n)).val : ℕ) : ZMod s) = (j.val : ZMod s) + (k : ZMod s) := by
  have hcast : ∀ a : ZMod n, (a.val : ZMod s) = ZMod.castHom hdvd (ZMod s) a := fun a ↦ by
    have ha := congrArg (ZMod.castHom hdvd (ZMod s)) (ZMod.natCast_zmod_val a)
    rw [map_natCast] at ha; exact ha
  rw [hcast, map_add, hcast, map_natCast]

theorem zmod_wrap_val_cast_s {w n s : ℕ} [NeZero n] [NeZero (w * n)]
    (hdvd : s ∣ n) (j : ZMod (w * n)) :
    (((wrapProj w n j).val : ℕ) : ZMod s) = (j.val : ZMod s) := by
  rw [wrapProj_apply_val (by
    by_contra h0
    have hw0 : w = 0 := by omega
    have hne : w * n ≠ 0 := NeZero.ne (w * n)
    rw [hw0, zero_mul] at hne
    exact hne rfl), ZMod.val_natCast, ← ZMod.natCast_mod, Nat.mod_mod_of_dvd _ hdvd,
    ZMod.natCast_mod]

theorem zmod_s_to_n_val_cast_s {n s : ℕ} [NeZero n] [NeZero s] (hdvd : s ∣ n)
    (i : ZMod s) : (((i.val : ZMod n).val : ℕ) : ZMod s) = i := by
  have hs_le : s ≤ n := Nat.le_of_dvd (NeZero.pos n) hdvd
  have hlt : i.val < n := lt_of_lt_of_le (ZMod.val_lt i) hs_le
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val]

private lemma all_succ_of_homWind_one_mul_eq {m n w : ℕ} [NeZero m]
    (hwn3 : 3 ≤ w * n) (heq : m = w * n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (χ : (reflexiveCycle m x).Hom (reflexiveCycle (w * n) (yPow w y)))
    (hχ : homWind χ = 1) : ∀ u : ZMod m, χ (u + 1) = χ u + 1 := by
  have : NeZero (w * n) := ⟨by rw [← heq]; exact NeZero.ne m⟩
  have hsum : homIncrease χ = (w * n : ℤ) := by
    have := homIncrease_eq_homWind_mul hwn3 χ
    rw [hχ, one_mul] at this
    exact this
  intro u
  by_contra hne
  have hle0 : cycleStepSign (χ u) (χ (u + 1)) ≤ 0 := by
    rcases cycleStepSign_hom_mem hwn3 χ u with hz | ho | hn1
    · omega
    · exact absurd (succ_of_cycleStepSign_eq_one hwn3 χ u ho) hne
    · omega
  have hle1 : ∀ v : ZMod m, cycleStepSign (χ v) (χ (v + 1)) ≤ 1 := fun v ↦ by
    rcases cycleStepSign_hom_mem hwn3 χ v with hz | ho | hn1 <;> omega
  have herase := Finset.add_sum_erase Finset.univ
    (fun v : ZMod m ↦ cycleStepSign (χ v) (χ (v + 1))) (Finset.mem_univ u)
  have hrest : ∑ v ∈ Finset.univ.erase u, cycleStepSign (χ v) (χ (v + 1)) ≤
      ((Finset.univ.erase u).card : ℤ) := by
    calc ∑ v ∈ Finset.univ.erase u, cycleStepSign (χ v) (χ (v + 1))
        ≤ ∑ _v ∈ Finset.univ.erase u, (1 : ℤ) := Finset.sum_le_sum fun v _ ↦ hle1 v
      _ = ((Finset.univ.erase u).card : ℤ) := by simp
  have hcard : (Finset.univ.erase u : Finset (ZMod m)).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, ZMod.card]
  change cycleStepSign (χ u) (χ (u + 1)) + _ = homIncrease χ at herase
  omega

/-- Non-cyclic component count and non-cyclicity when `m = w * n` outside the exceptional case. -/
theorem noncyclic_mul_eq_case {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    (hnonexc : ¬ ((∀ j : ZMod n, y j = .sym) ∧
      ((∀ i : ZMod m, x i = .fwd) ∨ (∀ i : ZMod m, x i = .bwd))))
    {w : ℕ} (hw : 1 ≤ w) (heq : m = w * n)
    (hR : ∃ i₀ : ZMod (primitivePeriod y), SubwordStar
      (fun k : Fin (w * (n / primitivePeriod y) * primitivePeriod y) ↦
        shiftStr i₀ (fun a : ZMod (primitivePeriod y) ↦ y (a.val : ZMod n))
          (k.val : ZMod (primitivePeriod y)))
      (fun k : Fin m ↦ x (k.val : ZMod m))) :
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
  let GoodAndBad : Finset (ZMod s) := Finset.univ.filter fun i : ZMod s ↦
    SubwordStar (fun k : Fin (w * r * s) ↦ shiftStr i rootY (k.val : ZMod s))
      (fun k : Fin m ↦ x (k.val : ZMod m)) ∧
    i ∉ shiftExtendSet x y w r
  have h_empty_ext : ∀ i : ZMod s, i ∉ shiftExtendSet x y w r := by
    intro i hi
    change i ∈ shiftExtendSetWith (s := s) x y w r at hi
    rw [mem_shiftExtendSetWith] at hi
    obtain ⟨γ, _⟩ := hi
    have hcard : w * r * s + 1 ≤ m := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective γ γ.injective
    have hlen : w * r * s = w * n := by rw [← hr_mul]; ring
    omega
  have hreach_eq : ∀ u v : {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) //
      homWind φ = (w : ℤ)},
      (homWindSubgraph x y w).toSimpleGraphInclusive.Reachable u v → u = v := by
    intro u v ⟨walk⟩
    induction walk with
    | nil => rfl
    | @cons a b c hadj _ ih =>
      have hab : a = b := by
        rcases hadj.2 with h | h
        · exact Subtype.ext (no_adj_of_mul_eq_non_exc hn x y hnc hnonexc hw heq a.2
            (Digraph.induce_adj.mp h))
        · exact Subtype.ext (no_adj_of_mul_eq_non_exc hn x y hnc hnonexc hw heq b.2
            (Digraph.induce_adj.mp h)).symm
      exact hab.trans ih
  let V := {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) // homWind φ = (w : ℤ)}
  let J := {j : ZMod n // (j.val : ZMod s) ∈ GoodAndBad}
  have h_eq_of_zero : ∀ φ₁ φ₂ : V, φ₁.1 0 = φ₂.1 0 → φ₁ = φ₂ := by
    intro ⟨φ₁, h1⟩ ⟨φ₂, h2⟩ h0
    let i₀ : ZMod (w * n) := ((φ₁ 0).val : ZMod (w * n))
    have hi₀ : wrapProj w n i₀ = φ₁ 0 := by
      dsimp only [i₀]; rw [wrapProj_apply_nat, ZMod.natCast_zmod_val]
    have hi₀' : wrapProj w n i₀ = φ₂ 0 := hi₀.trans h0
    let φw₁ := liftHom hn φ₁ hw h1 i₀ hi₀
    let φw₂ := liftHom hn φ₂ hw h2 i₀ hi₀'
    have hw1 : homWind φw₁ = 1 := homWind_liftHom hn φ₁ hw h1 i₀ hi₀
    have hw2 : homWind φw₂ = 1 := homWind_liftHom hn φ₂ hw h2 i₀ hi₀'
    have hinc1 := all_succ_of_homWind_one_mul_eq hwn3 heq φw₁ hw1
    have hinc2 := all_succ_of_homWind_one_mul_eq hwn3 heq φw₂ hw2
    have heq_w : φw₁ = φw₂ := by
      have hnat : ∀ k : ℕ, φw₁ (k : ZMod m) = φw₂ (k : ZMod m) := by
        intro k
        induction k with
        | zero => simp [φw₁, φw₂, liftHom_apply]
        | succ k ih => push_cast; rw [hinc1 _, hinc2 _, ih]
      ext u
      have hu := hnat u.val
      rwa [ZMod.natCast_zmod_val] at hu
    have hcov_eq : φ₁ = φ₂ := by
      rw [← coverHom_liftHom hn φ₁ hw h1 i₀ hi₀, ← coverHom_liftHom hn φ₂ hw h2 i₀ hi₀']
      change coverHom hw φw₁ = coverHom hw φw₂
      rw [heq_w]
    exact Subtype.ext hcov_eq
  have hmem_of_V : ∀ φ : V, ((φ.1 0).val : ZMod s) ∈ GoodAndBad := by
    intro ⟨φ, hφ⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, h_empty_ext _⟩
    let i₀ : ZMod (w * n) := ((φ 0).val : ZMod (w * n))
    have hi₀ : wrapProj w n i₀ = φ 0 := by
      dsimp only [i₀]; rw [wrapProj_apply_nat, ZMod.natCast_zmod_val]
    let φw := liftHom hn φ hw hφ i₀ hi₀
    have hwφ : homWind φw = 1 := homWind_liftHom hn φ hw hφ i₀ hi₀
    have hinc_step := all_succ_of_homWind_one_mul_eq hwn3 heq φw hwφ
    have hinc_φw : IsIncreasingHom φw :=
      ⟨fun u ↦ .inl (by rw [hinc_step u, cycleStepSign_succ]), 0,
        by rw [hinc_step 0, cycleStepSign_succ]⟩
    have hsub := (fact_1_5_monotone_wind_w hm hwn3 x (yPow w y) (le_refl 1) i₀).mp
      ⟨φw, hinc_φw, by simpa using hwφ, by simp [φw, liftHom_apply]⟩
    have hiff := subwordStar_repeat_yPow_iff_rootY x y hw i₀
    dsimp only at hiff
    rw [hiff] at hsub
    have hmod : (i₀.val : ZMod s) = ((φ 0).val : ZMod s) := by
      rw [← zmod_wrap_val_cast_s (primitivePeriod_dvd y) i₀, hi₀]
    rwa [← hmod]
  let mk_sub : ∀ j : J, SubwordStar (repeatStr 1 (shiftStr (j.1.val : ZMod (w * n)) (yPow w y)))
      (fun k : Fin m ↦ x (k.val : ZMod m)) := fun ⟨j, hj⟩ ↦ by
    have hiff := subwordStar_repeat_yPow_iff_rootY x y hw (j.val : ZMod (w * n))
    dsimp only at hiff
    rw [hiff]
    have hmod : (((j.val : ZMod (w * n)).val : ℕ) : ZMod s) = (j.val : ZMod s) := by
      rw [ZMod.val_natCast, ← ZMod.natCast_mod, Nat.mod_mod_of_dvd _ (dvd_mul_of_dvd_right
        (primitivePeriod_dvd y) w), ZMod.natCast_mod]
    rw [hmod]
    exact (Finset.mem_filter.mp hj).2.1
  let e_VJ : V ≃ J :=
    { toFun := fun φ ↦ ⟨φ.1 0, hmem_of_V φ⟩
      invFun := fun j ↦ by
        let h := (fact_1_5_monotone_wind_w hm hwn3 x (yPow w y) (le_refl 1)
          (j.1.val : ZMod (w * n))).mpr (mk_sub j)
        exact ⟨coverHom hw (Classical.choose h),
          homWind_coverHom hn hw _ (by simpa using (Classical.choose_spec h).2.1)⟩
      left_inv := fun φ ↦ by
        apply h_eq_of_zero
        dsimp only
        let j : J := ⟨φ.1 0, hmem_of_V φ⟩
        have hspec := Classical.choose_spec
          ((fact_1_5_monotone_wind_w hm hwn3 x (yPow w y) (le_refl 1)
            (j.1.val : ZMod (w * n))).mpr (mk_sub j))
        change wrapProj w n _ = φ.1 0
        rw [hspec.2.2, wrapProj_apply_nat, ZMod.natCast_zmod_val]
      right_inv := fun j ↦ by
        apply Subtype.ext
        have hspec := Classical.choose_spec
          ((fact_1_5_monotone_wind_w hm hwn3 x (yPow w y) (le_refl 1)
            (j.1.val : ZMod (w * n))).mpr (mk_sub j))
        change wrapProj w n _ = j.1
        rw [hspec.2.2, wrapProj_apply_nat, ZMod.natCast_zmod_val] }
  let e_WCC_V : (homWindSubgraph x y w).WCC ≃ V :=
    { toFun := SimpleGraph.ConnectedComponent.lift (fun v : V ↦ v)
        (fun a b h _ ↦ hreach_eq a b ⟨h⟩)
      invFun := (homWindSubgraph x y w).toWCC
      left_inv := fun W ↦ by
        obtain ⟨v, rfl⟩ := (homWindSubgraph x y w).toWCC_surjective W
        rfl
      right_inv := fun _ ↦ rfl }
  have hcard_eq : Nat.card (homWindSubgraph x y w).WCC = r * GoodAndBad.card := by
    rw [Nat.card_congr (e_WCC_V.trans e_VJ)]
    exact card_subtype_zmod_mod_eq hr_mul GoodAndBad
  refine ⟨hcard_eq, fun hcyc ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := hR
  have hi₀_mem : i₀ ∈ GoodAndBad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀, h_empty_ext i₀⟩
  let φ₀ := e_VJ.symm ⟨(i₀.val : ZMod n), by
    rwa [zmod_s_to_n_val_cast_s (primitivePeriod_dvd y)]⟩
  have htr := hcyc φ₀.1 φ₀.2 φ₀.1 φ₀.2
  have hex_up_of : ∀ {a b : (reflexiveCycle m x).Hom (reflexiveCycle n y)},
      Relation.TransGen (fun p q ↦ homWind p = (w : ℤ) ∧ homWind q = (w : ℤ) ∧ IsUpEdge p q)
        a b → ∃ ψ, IsUpEdge a ψ := by
    intro a b hab
    induction hab with
    | single h => exact ⟨_, h.2.2⟩
    | tail _ _ ih => exact ih
  obtain ⟨ψ, hup⟩ := hex_up_of htr
  have heq_ψ : φ₀.1 = ψ := by
    rcases hup.1.2 with hadj | hadj
    · exact no_adj_of_mul_eq_non_exc hn x y hnc hnonexc hw heq φ₀.2 hadj
    · have hψ_w : homWind ψ = (w : ℤ) := by
        rw [← φ₀.2]; exact (homWind_eq_of_adj hn hnc hadj).symm
      exact (no_adj_of_mul_eq_non_exc hn x y hnc hnonexc hw heq hψ_w hadj).symm
  exact hup.1.1 heq_ψ

end Papers.arxiv_2501_01599
