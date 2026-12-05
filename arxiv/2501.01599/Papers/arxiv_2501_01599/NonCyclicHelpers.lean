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

public import Papers.arxiv_2501_01599.MainTheoremCases
public import Mathlib.Tactic.Ring

import Mathlib.Tactic.IntervalCases

/-!
# Helpers for Non-Cyclic Components of `Theorem 1.3`

This helper module provides:
- `arc_splits_to_up_or_down` and `reachable_splits_to_up_or_down`: decomposing any edge or
  walk in `Hom_w(C, D)` into `IsUpEdge` / `IsDownEdge` steps via `lemma_2_4_mz_repaired` and
  `lemma_2_5_bls21_up_or_down`,
- `no_adj_of_mul_eq_non_exc`: when `m = w * n` outside the exceptional case, `Hom_w(C, D)` has
  no non-loop edges,
- `zmod_mul_equiv` and `card_filter_zmod_mod_eq`: exact `r * S.card` counting bijection on
  `ZMod n` for `n = r * s`,
strictly inside `namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

private lemma isUpEdge_of_isDownEdge {m n : ℕ} {x : ZMod m → OrientationSym}
    {y : ZMod n → OrientationSym}
    {φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)} (hdn : IsDownEdge φ ψ) :
    IsUpEdge ψ φ := by
  refine ⟨⟨hdn.1.1.symm, hdn.1.2.symm⟩, fun u ↦ ?_⟩
  rcases hdn.2 u with h | h
  · left; exact h.symm
  · right; exact h.symm

private lemma reflTransGen_symm_of_symm {α : Type*} {R : α → α → Prop}
    (hsymm : ∀ a b, R a b → R b a) {a b : α} (h : Relation.ReflTransGen R a b) :
    Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact .refl
  | @tail c d _ hcd ih => exact Relation.ReflTransGen.head (hsymm c d hcd) ih

/-- Every arc `φ → ψ` in `homGraph C D` (for strongly non-contractible `D`) splits into a finite
chain of `IsUpEdge` and flipped `IsUpEdge` (`IsDownEdge`) steps. -/
theorem arc_splits_to_up_or_down {m n : ℕ} [NeZero m] [NeZero n] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    {φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hadj : (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ ψ) :
    Relation.ReflTransGen (fun a b ↦ IsUpEdge a b ∨ IsUpEdge b a) φ ψ := by
  classical
  have hrec : ∀ N : ℕ, ∀ φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y),
      (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ ψ →
      (Finset.univ.filter fun u : ZMod m ↦ φ u ≠ ψ u).card ≤ N →
      Relation.ReflTransGen (fun a b ↦ IsUpEdge a b ∨ IsUpEdge b a) φ ψ := by
    intro N
    induction N with
    | zero =>
      intro φ ψ _ hcard
      have heq : φ = ψ := by
        ext u
        by_contra hne
        have hpos : 0 < (Finset.univ.filter fun v : ZMod m ↦ φ v ≠ ψ v).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
        omega
      rw [heq]
    | succ N ih =>
      intro φ ψ hadj' hcard
      by_cases heq : φ = ψ
      · rw [heq]
      · by_cases hnr : IsNonRefinableEdge (reflexiveCycle m x) (reflexiveCycle n y) φ ψ
        · rcases lemma_2_5_bls21_up_or_down (reflexiveCycle m x)
              (reflexiveCycle_isReflexive m x) y (isNonContractibleCycle_of_strong hn y hnc)
              φ ψ hnr heq with hup | hdn
          · exact .single (.inl hup)
          · exact .single (.inr (isUpEdge_of_isDownEdge hdn))
        · have hex : ∃ T : Set (ZMod m), T.Nonempty ∧ T ⊂ neqSet φ ψ ∧
              ∀ ⦃u v : ZMod m⦄, (reflexiveCycle m x).Adj u v →
                (reflexiveCycle n y).Adj
                  (if (Classical.propDecidable (u ∈ T)).decide then ψ u else φ u)
                  (if (Classical.propDecidable (v ∈ T)).decide then ψ v else φ v) := by
            by_contra hno
            exact hnr ⟨hadj', hno⟩
          obtain ⟨T, hT_ne, hT_ssub, hT_hom⟩ := hex
          let φT : (reflexiveCycle m x).Hom (reflexiveCycle n y) :=
            ⟨fun u ↦ if (Classical.propDecidable (u ∈ T)).decide then ψ u else φ u,
              fun {u v} huv ↦ hT_hom huv⟩
          have hadj1 : (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ φT := by
            intro u v huv
            change (reflexiveCycle n y).Adj (φ u)
              (if (Classical.propDecidable (v ∈ T)).decide then ψ v else φ v)
            split_ifs
            · exact hadj' huv
            · exact φ.map_rel huv
          have hadj2 : (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φT ψ := by
            intro u v huv
            change (reflexiveCycle n y).Adj
              (if (Classical.propDecidable (u ∈ T)).decide then ψ u else φ u) (ψ v)
            split_ifs
            · exact ψ.map_rel huv
            · exact hadj' huv
          have hdec : ∀ (P : Prop) (a b : ZMod n),
              (if (Classical.propDecidable P).decide then a else b) = if P then a else b := by
            intro P a b
            by_cases hP : P <;> simp [hP]
          have hcard1 : (Finset.univ.filter fun u : ZMod m ↦ φ u ≠ φT u).card <
              (Finset.univ.filter fun u : ZMod m ↦ φ u ≠ ψ u).card := by
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
            · intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
              change φ u ≠ (if (Classical.propDecidable (u ∈ T)).decide then ψ u else φ u) at hu
              rw [hdec] at hu
              by_cases huT : u ∈ T
              · exact hT_ssub.1 huT
              · simp [huT] at hu
            · obtain ⟨v, hv_neq, hv_nT⟩ := Set.exists_of_ssubset hT_ssub
              intro hEq
              have hv_in : v ∈ Finset.univ.filter fun u : ZMod m ↦ φ u ≠ φT u := by
                rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_neq⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_in
              change φ v ≠ (if (Classical.propDecidable (v ∈ T)).decide then ψ v else φ v) at hv_in
              rw [hdec] at hv_in
              simp [hv_nT] at hv_in
          have hcard2 : (Finset.univ.filter fun u : ZMod m ↦ φT u ≠ ψ u).card <
              (Finset.univ.filter fun u : ZMod m ↦ φ u ≠ ψ u).card := by
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
            · intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
              change (if (Classical.propDecidable (u ∈ T)).decide then ψ u else φ u) ≠ ψ u at hu
              rw [hdec] at hu
              by_cases huT : u ∈ T
              · simp [huT] at hu
              · simpa [huT] using hu
            · obtain ⟨v, hvT⟩ := hT_ne
              intro hEq
              have hv_in : v ∈ Finset.univ.filter fun u : ZMod m ↦ φT u ≠ ψ u := by
                rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT_ssub.1 hvT⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_in
              change (if (Classical.propDecidable (v ∈ T)).decide then ψ v else φ v) ≠ ψ v at hv_in
              rw [hdec] at hv_in
              simp [hvT] at hv_in
          exact Relation.ReflTransGen.trans (ih φ φT hadj1 (by omega)) (ih φT ψ hadj2 (by omega))
  exact hrec (Finset.univ.filter fun u : ZMod m ↦ φ u ≠ ψ u).card φ ψ hadj le_rfl

/-- Any reachable pair in `homGraph C D` (for strongly non-contractible `D`) is connected by a
chain of `IsUpEdge` and reversed `IsUpEdge` steps. -/
theorem reachable_splits_to_up_or_down {m n : ℕ} [NeZero m] [NeZero n] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    {φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hreach : (homGraph (reflexiveCycle m x)
      (reflexiveCycle n y)).toSimpleGraphInclusive.Reachable φ ψ) :
    Relation.ReflTransGen (fun a b ↦ IsUpEdge a b ∨ IsUpEdge b a) φ ψ := by
  rcases hreach with ⟨walk⟩
  induction walk with
  | nil => exact .refl
  | @cons a b c hadj _ ih =>
    have h1 : Relation.ReflTransGen (fun p q ↦ IsUpEdge p q ∨ IsUpEdge q p) a b := by
      rcases hadj.2 with h | h
      · exact arc_splits_to_up_or_down hn hnc h
      · exact reflTransGen_symm_of_symm (fun _ _ hxy ↦ hxy.symm)
          (arc_splits_to_up_or_down hn hnc h)
    exact Relation.ReflTransGen.trans h1 ih

private lemma all_succ_of_homWind_one_eq {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {x y' : ZMod m → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle m y')) (hφ : homWind φ = 1) :
    ∀ u : ZMod m, φ (u + 1) = φ u + 1 := by
  have hsum : homIncrease φ = (m : ℤ) := by
    have := homIncrease_eq_homWind_mul hm φ
    rw [hφ, one_mul] at this
    exact this
  intro u
  by_contra hne
  have hle0 : cycleStepSign (φ u) (φ (u + 1)) ≤ 0 := by
    rcases cycleStepSign_hom_mem hm φ u with h0 | h1 | hn1
    · omega
    · exact absurd (succ_of_cycleStepSign_eq_one hm φ u h1) hne
    · omega
  have hle1 : ∀ v : ZMod m, cycleStepSign (φ v) (φ (v + 1)) ≤ 1 := fun v ↦ by
    rcases cycleStepSign_hom_mem hm φ v with h0 | h1 | hn1 <;> omega
  have herase := Finset.add_sum_erase Finset.univ
    (fun v : ZMod m ↦ cycleStepSign (φ v) (φ (v + 1))) (Finset.mem_univ u)
  have hrest : ∑ v ∈ Finset.univ.erase u, cycleStepSign (φ v) (φ (v + 1)) ≤
      ((Finset.univ.erase u).card : ℤ) := by
    calc ∑ v ∈ Finset.univ.erase u, cycleStepSign (φ v) (φ (v + 1))
        ≤ ∑ _v ∈ Finset.univ.erase u, (1 : ℤ) := Finset.sum_le_sum fun v _ ↦ hle1 v
      _ = ((Finset.univ.erase u).card : ℤ) := by simp
  have hcard : (Finset.univ.erase u : Finset (ZMod m)).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, ZMod.card]
  change cycleStepSign (φ u) (φ (u + 1)) + _ = homIncrease φ at herase
  omega

/-- When `m = w * n` outside the exceptional case (`¬ (D symmetric ∧ C directed)`), `Hom_w(C, D)`
has no non-loop edges at all (`∀ φ ψ, Adj φ ψ → φ = ψ`). -/
theorem no_adj_of_mul_eq_non_exc {m n : ℕ} [NeZero m] [NeZero n] (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    (hnonexc : ¬ ((∀ j : ZMod n, y j = .sym) ∧
      ((∀ i : ZMod m, x i = .fwd) ∨ (∀ i : ZMod m, x i = .bwd))))
    {w : ℕ} (hw : 1 ≤ w) (heq : m = w * n)
    {φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hφ : homWind φ = (w : ℤ))
    (hadj : (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ ψ) :
    φ = ψ := by
  by_contra hne
  have hm3 : 3 ≤ m := by nlinarith
  have hwn3 : 3 ≤ w * n := by nlinarith
  have : NeZero (w * n) := ⟨by nlinarith⟩
  let i₀ : ZMod (w * n) := ((φ 0).val : ZMod (w * n))
  have hi₀ : wrapProj w n i₀ = φ 0 := by
    dsimp only [i₀]; rw [wrapProj_apply_nat, ZMod.natCast_zmod_val]
  let φw := liftHom hn φ hw hφ i₀ hi₀
  have hcovφ : coverHom hw φw = φ := coverHom_liftHom hn φ hw hφ i₀ hi₀
  have hwφw : homWind φw = 1 := homWind_liftHom hn φ hw hφ i₀ hi₀
  rw [← hcovφ] at hadj
  obtain ⟨ψw, hcovψ, _, hadjw⟩ := liftEdgeFwd hn hnc hw φw hadj
  have hψw_w : homWind ψw = 1 := by
    have hadj_orig : (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ ψ := by
      rwa [← hcovφ]
    have hψ_w : homWind ψ = (w : ℤ) := by
      rw [← hφ]; exact homWind_eq_of_adj hn hnc hadj_orig
    have hinc := homIncrease_coverHom hn hw ψw
    rw [hcovψ] at hinc
    have hmul := homIncrease_eq_homWind_mul hn ψ
    rw [hψ_w] at hmul
    rw [homWind_def, ← hinc, hmul]
    rw [show ((w * n : ℕ) : ℤ) = (w : ℤ) * (n : ℤ) by push_cast; rfl]
    exact Int.ediv_self (mul_ne_zero (by omega) (by have := NeZero.pos n; omega))
  subst heq
  have hφ_inc := all_succ_of_homWind_one_eq hwn3 φw hwφw
  have hψ_inc := all_succ_of_homWind_one_eq hwn3 ψw hψw_w
  let d : ZMod (w * n) := ψw 0 - φw 0
  have hdiff : ∀ u : ZMod (w * n), ψw u = φw u + d := by
    have hnat : ∀ k : ℕ, ψw (k : ZMod (w * n)) = φw (k : ZMod (w * n)) + d := by
      intro k
      induction k with
      | zero => simp [d]
      | succ k ih =>
        push_cast; rw [hψ_inc _, hφ_inc _, ih]; ring
    intro u
    have hu := hnat u.val
    rwa [ZMod.natCast_zmod_val] at hu
  have hd_ne0 : d ≠ 0 := by
    intro h0
    apply hne
    rw [← hcovφ, ← hcovψ]
    congr 1; ext u; rw [hdiff u, h0, add_zero]
  have hd_step : d = 1 ∨ d = -1 := by
    have h00 := hadjw (reflexiveCycle_isReflexive (w * n) x 0)
    rw [hdiff 0] at h00
    rcases reflexiveCycle_step_cases (yPow w y) (.inl h00) with h | h | h
    · exact absurd (add_left_cancel (show φw 0 + d = φw 0 + 0 by rw [add_zero]; exact h)) hd_ne0
    · left; exact add_left_cancel h
    · right
      have h' : φw 0 + (d + 1) = φw 0 + 0 := by rw [← add_assoc, ← h, add_zero]
      exact eq_neg_iff_add_eq_zero.mpr (add_left_cancel h')
  have hsurj : Function.Surjective φw := by
    have hnat : ∀ k : ℕ, φw (k : ZMod (w * n)) = φw 0 + (k : ZMod (w * n)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => push_cast; rw [hφ_inc _, ih]; ring
    intro j
    refine ⟨((j - φw 0).val : ZMod (w * n)), ?_⟩
    rw [hnat, ZMod.natCast_zmod_val]; ring
  rcases hd_step with hd1 | hdm1
  · have hy_nbwd : ∀ j : ZMod (w * n), (reflexiveCycle (w * n) (yPow w y)).Adj j (j + 1) := by
      intro j
      obtain ⟨u, rfl⟩ := hsurj j
      have := hadjw (reflexiveCycle_isReflexive (w * n) x u)
      rwa [hdiff u, hd1] at this
    have hx_bwd : ∀ u : ZMod (w * n), x u = .bwd := by
      intro u
      by_contra hnb
      have hc : (reflexiveCycle (w * n) x).Adj u (u + 1) :=
        (reflexiveCycle_adj_succ_iff hwn3 x u).mpr hnb
      have hadj2 := hadjw hc
      rw [hdiff (u + 1), hd1, hφ_inc u, add_assoc,
        show (1 : ZMod (w * n)) + 1 = 2 by ring] at hadj2
      rcases eq_or_lt_of_le hwn3 with hw3 | hw4
      · have hw1 : w = 1 := by nlinarith
        have hn3 : n = 3 := by nlinarith
        subst hw1 hn3
        rcases hnc with h4 | ⟨_, hfwd | hbwd⟩
        · omega
        · exact not_both_adj_succ_pred_of_dir3 (yPow 1 y)
            (.inl fun j ↦ by simp [yPow_apply, hfwd]) (hy_nbwd (φw u)) hadj2
        · have := (reflexiveCycle_adj_succ_iff (by decide) (yPow 1 y) (φw u)).mp (hy_nbwd (φw u))
          exact this (by simp [yPow_apply, hbwd])
      · exact not_adj_add_two_of_four hw4 (yPow w y) (φw u) hadj2
    have hy_sym : ∀ j : ZMod n, y j = .sym := by
      have hy_nfwd : ∀ j : ZMod (w * n), (reflexiveCycle (w * n) (yPow w y)).Adj (j + 1) j := by
        intro j
        obtain ⟨u, hu⟩ := hsurj (j - 1)
        have hc : (reflexiveCycle (w * n) x).Adj (u + 1) u :=
          (reflexiveCycle_adj_pred_iff hwn3 x u).mpr (by rw [hx_bwd u]; decide)
        have hstep := ψw.map_rel hc
        rw [hdiff (u + 1), hdiff u, hφ_inc u, hd1, hu] at hstep
        have h1 : j - 1 + 1 + 1 = j + 1 := by ring
        have h2 : j - 1 + 1 = j := by ring
        rwa [h1, h2] at hstep
      have hyp_sym : ∀ j : ZMod (w * n), yPow w y j = .sym := fun j ↦
        reflexiveCycle_adj_sym_of_both hwn3 (yPow w y) j (hy_nbwd j) (hy_nfwd j)
      intro j
      have hj := hyp_sym (j.val : ZMod (w * n))
      change y (((j.val : ZMod (w * n)).val : ℕ) : ZMod n) = .sym at hj
      have hmod : ((j.val : ZMod (w * n)).val : ZMod n) = j := by
        rw [ZMod.val_natCast, ← ZMod.natCast_mod, Nat.mod_mod_of_dvd _ (dvd_mul_left n w),
          ZMod.natCast_mod, ZMod.natCast_zmod_val]
      rwa [hmod] at hj
    exact hnonexc ⟨hy_sym, .inr hx_bwd⟩
  · have hy_nfwd : ∀ j : ZMod (w * n), (reflexiveCycle (w * n) (yPow w y)).Adj (j + 1) j := by
      intro j
      obtain ⟨u, hu⟩ := hsurj (j + 1)
      have := hadjw (reflexiveCycle_isReflexive (w * n) x u)
      rw [hdiff u, hdm1, hu] at this
      have h1 : j + 1 + -1 = j := by ring
      rwa [h1] at this
    have hx_fwd : ∀ u : ZMod (w * n), x u = .fwd := by
      intro u
      by_contra hnf
      have hc : (reflexiveCycle (w * n) x).Adj (u + 1) u :=
        (reflexiveCycle_adj_pred_iff hwn3 x u).mpr hnf
      have hadj2 := hadjw hc
      rw [hdiff u, hdm1, hφ_inc u] at hadj2
      rcases eq_or_lt_of_le hwn3 with hw3 | hw4
      · have hw1 : w = 1 := by nlinarith
        have hn3 : n = 3 := by nlinarith
        subst hw1 hn3
        rcases hnc with h4 | ⟨_, hfwd | hbwd⟩
        · omega
        · have := (reflexiveCycle_adj_pred_iff (by decide) (yPow 1 y) (φw u)).mp (hy_nfwd (φw u))
          exact this (by simp [yPow_apply, hfwd])
        · have heq3 : (φw u + -1 : ZMod 3) = φw u + 2 := by
            have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
            calc φw u + -1 = φw u - 1 + ((3 : ℕ) : ZMod 3) := by rw [h3, add_zero]; ring
              _ = φw u + 2 := by push_cast; ring
          rw [heq3] at hadj2
          have hadj_succ : (reflexiveCycle 3 (yPow 1 y)).Adj (φw u + 1) ((φw u + 1) + 1) := by
            rwa [show (φw u + 1) + 1 = φw u + 2 by ring]
          exact (reflexiveCycle_adj_succ_iff (by decide) (yPow 1 y) (φw u + 1)).mp hadj_succ
            (by simp [yPow_apply, hbwd])
      · have zne : ∀ c : ℕ, 0 < c → c < w * n → (c : ZMod (w * n)) ≠ 0 := by
          intro c hc0 hck h
          have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hck, ZMod.val_zero] at hv
          omega
        simp only [reflexiveCycle_adj] at hadj2
        rcases hadj2 with h | ⟨h, _⟩ | ⟨h, _⟩
        · exact zne 2 (by omega) (by omega)
            (by rw [show ((2 : ℕ) : ZMod (w * n)) = (φw u + 1) - (φw u + -1) by push_cast; ring,
              h, sub_self])
        · exact zne 3 (by omega) (by omega)
            (by rw [show ((3 : ℕ) : ZMod (w * n)) = (φw u + 1 + 1) - (φw u + -1) by
              push_cast; ring, ← h, sub_self])
        · exact zne 1 (by omega) (by omega)
            (by rw [show ((1 : ℕ) : ZMod (w * n)) = (φw u + 1) - (φw u + -1 + 1) by
              push_cast; ring, h, sub_self])
    have hy_sym : ∀ j : ZMod n, y j = .sym := by
      have hy_nbwd : ∀ j : ZMod (w * n), (reflexiveCycle (w * n) (yPow w y)).Adj j (j + 1) := by
        intro j
        obtain ⟨u, hu⟩ := hsurj (j + 1)
        have hc : (reflexiveCycle (w * n) x).Adj u (u + 1) :=
          (reflexiveCycle_adj_succ_iff hwn3 x u).mpr (by rw [hx_fwd u]; decide)
        have hstep := ψw.map_rel hc
        rw [hdiff u, hdiff (u + 1), hφ_inc u, hdm1, hu] at hstep
        have h1 : j + 1 + -1 = j := by ring
        have h2 : j + 1 + 1 + -1 = j + 1 := by ring
        rwa [h1, h2] at hstep
      have hyp_sym : ∀ j : ZMod (w * n), yPow w y j = .sym := fun j ↦
        reflexiveCycle_adj_sym_of_both hwn3 (yPow w y) j (hy_nbwd j) (hy_nfwd j)
      intro j
      have hj := hyp_sym (j.val : ZMod (w * n))
      change y (((j.val : ZMod (w * n)).val : ℕ) : ZMod n) = .sym at hj
      have hmod : ((j.val : ZMod (w * n)).val : ZMod n) = j := by
        rw [ZMod.val_natCast, ← ZMod.natCast_mod, Nat.mod_mod_of_dvd _ (dvd_mul_left n w),
          ZMod.natCast_mod, ZMod.natCast_zmod_val]
      rwa [hmod] at hj
    exact hnonexc ⟨hy_sym, .inl hx_fwd⟩

/-! ### Exact `r * S.card` Counting Equivalence on `ZMod n` -/

/-- Canonical product decomposition `ZMod n ≃ Fin r × ZMod s` when `n = r * s`. -/
def zmodMulEquiv (n r s : ℕ) [NeZero n] [NeZero s] (hr : r * s = n) :
    ZMod n ≃ Fin r × ZMod s where
  toFun j :=
    (⟨j.val / s, Nat.div_lt_of_lt_mul (by rw [mul_comm, hr]; exact ZMod.val_lt j)⟩,
     (j.val : ZMod s))
  invFun p := ((p.1.val * s + p.2.val : ℕ) : ZMod n)
  left_inv j := by
    have hdiv : (j.val / s) * s + (j.val : ZMod s).val = j.val := by
      rw [ZMod.val_natCast, mul_comm (j.val / s) s, Nat.div_add_mod j.val s]
    simp only [hdiv, ZMod.natCast_zmod_val]
  right_inv p := by
    rcases p with ⟨q, a⟩
    have hlt_n : q.val * s + a.val < n := by
      have hq : q.val + 1 ≤ r := q.isLt
      have ha : a.val < s := ZMod.val_lt a
      have : (q.val + 1) * s ≤ r * s := Nat.mul_le_mul_right s hq
      nlinarith
    have hval : ((q.val * s + a.val : ℕ) : ZMod n).val = q.val * s + a.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_n]
    ext1
    · ext
      dsimp only
      rw [hval, add_comm, Nat.add_mul_div_right _ _ (NeZero.pos s),
        Nat.div_eq_of_lt (ZMod.val_lt a), zero_add]
    · dsimp only
      rw [hval, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
        ZMod.natCast_zmod_val]

theorem card_subtype_zmod_mod_eq {n r s : ℕ} [NeZero n] [NeZero s] (hr : r * s = n)
    (S : Finset (ZMod s)) :
    Nat.card {j : ZMod n // (j.val : ZMod s) ∈ S} = r * S.card := by
  let e : {j : ZMod n // (j.val : ZMod s) ∈ S} ≃ Fin r × {a : ZMod s // a ∈ S} :=
    { toFun := fun ⟨j, hj⟩ ↦ ⟨(zmodMulEquiv n r s hr j).1, ⟨(j.val : ZMod s), hj⟩⟩
      invFun := fun ⟨q, ⟨a, ha⟩⟩ ↦ ⟨(zmodMulEquiv n r s hr).symm (q, a), by
        have h := congrArg Prod.snd ((zmodMulEquiv n r s hr).apply_symm_apply (q, a))
        change (((zmodMulEquiv n r s hr).symm (q, a)).val : ZMod s) = a at h
        rwa [h]⟩
      left_inv := fun ⟨j, _⟩ ↦ Subtype.ext ((zmodMulEquiv n r s hr).left_inv j)
      right_inv := fun ⟨q, ⟨a, _⟩⟩ ↦ by
        have h := (zmodMulEquiv n r s hr).apply_symm_apply (q, a)
        have h1 : ((zmodMulEquiv n r s hr) ((zmodMulEquiv n r s hr).symm (q, a))).1 = q :=
          congrArg Prod.fst h
        have h2 : (((zmodMulEquiv n r s hr).symm (q, a)).val : ZMod s) = a :=
          congrArg Prod.snd h
        dsimp only
        exact Prod.ext h1 (Subtype.ext h2) }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_coe]

end Papers.arxiv_2501_01599
