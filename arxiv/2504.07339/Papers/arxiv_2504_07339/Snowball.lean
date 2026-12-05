module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavio T. Principato, Javier Esparza,
   Philipp Czerner, "Undecidability of the Emptiness Problem for Weak Models of Distributed
   Computing", arXiv:2504.07339, https://arxiv.org/abs/2504.07339. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07339.SnowballCore
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Snowball Fight! No-Error Lemma (`lem:sf_nerror`) and `Da$f` Automaton

This module proves Lemma `lem:sf_nerror` (`main.tex:578-583`) for the repaired Snowball Fight!
machine `snowballMachine` and packages it as the `Da$f` distributed automaton `snowballAut`.

## Main definitions

* `snowballAut`: `Da$f` distributed automaton built from `snowballMachine`.

## Main results

* `lem_sf_nerror`: if no `⊥` state occurs in the synchronous run of `snowballMachine` on `G`,
  then `G` is an `SFNLG` and the run is accepting.
* `snowballAut_spec`: `snowballAut` is a `Da$f`-automaton with `L(snowballAut) ⊆ {G | IsSFNLG G}`.
-/

public section

namespace Papers.arxiv_2504_07339

universe u

/-! ### Lemma `lem:sf_nerror` (`main.tex:578-583`) -/

/-- Lemma `lem:sf_nerror` (`main.tex:578-583`, for the repaired `snowballMachine`): if no `⊥`
state occurs in the synchronous run of `snowballMachine` on `G`, then `G` is an `SFNLG` and the
run is accepting. -/
theorem lem_sf_nerror (G : LabelledGraph.{u} SFLabel)
    (hno_bot : ∀ i v, syncRun snowballMachine G i v ≠ .bot) :
    IsSFNLG G ∧ IsAcceptingRun snowballMachine (syncRun snowballMachine G) := by
  classical
  have hvalid : IsLocallyMod3Valid (G.mapLabel Prod.fst) := by
    rw [isLocallyMod3Valid_iff]
    refine ⟨fun u w hadj ↦ ?_, fun v w₁ w₂ ha₁ ha₂ heq ↦ ?_⟩
    · exact ((sfMachine_good_local true G (hno_bot 1 u)).1 w hadj).symm
    · exact (sfMachine_good_local true G (hno_bot 1 v)).2 w₁ w₂ ha₁ ha₂ heq
  -- At step 1, every vertex removed its marker via repaired `SF-init`.
  have hstep1 : ∀ v : G.V,
      syncRun snowballMachine G 1 v =
        .active (G.label v).1 (G.label v).2.1 (G.label v).2.2 ∧
      (((G.label v).2.2 = true ∧ ∀ w, G.graph.Adj v w → (G.label w).2.2 = false) ∨
       ((G.label v).2.2 = false ∧
         ∃ w₁ w₂ : G.V, w₁ ≠ w₂ ∧ G.graph.Adj v w₁ ∧ G.graph.Adj v w₂ ∧
           (G.label w₁).2.2 = true ∧ (G.label w₂).2.2 = true)) := by
    intro v
    have hne := hno_bot 1 v
    have hloc := sfMachine_good_local true G hne
    rw [syncRun_succ, syncRun_zero, sfMachine_init, sfMachine_delta_marked] at hne ⊢
    have hnb_bot : ¬ 0 < (nbhdCount snowballMachine G
        (syncRun snowballMachine G 0) v SFState.bot).val := by
      intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
      rw [syncRun_zero, sfMachine_init] at hw; cases hw
    have hnb_chk : ¬ 0 < (nbhdCount snowballMachine G
        (syncRun snowballMachine G 0) v SFState.check).val := by
      intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
      rw [syncRun_zero, sfMachine_init] at hw; cases hw
    have hnb_box : ¬ 0 < (nbhdCount snowballMachine G
        (syncRun snowballMachine G 0) v SFState.box).val := by
      intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
      rw [syncRun_zero, sfMachine_init] at hw; cases hw
    have hno_err : ¬ (0 < sfMarkedNumSum (nbhdCount snowballMachine G
        (syncRun snowballMachine G 0) v) (G.label v).1 ∨
        2 ≤ sfMarkedNumSum (nbhdCount snowballMachine G (syncRun snowballMachine G 0) v) 0 ∨
        2 ≤ sfMarkedNumSum (nbhdCount snowballMachine G (syncRun snowballMachine G 0) v) 1 ∨
        2 ≤ sfMarkedNumSum (nbhdCount snowballMachine G (syncRun snowballMachine G 0) v) 2) := by
      rintro (h | h | h | h)
      · obtain ⟨w, hadj, heq⟩ := (sfMarkedNumSum_pos_iff true G v _).mp h
        exact hloc.1 w hadj heq
      · obtain ⟨w₁, w₂, hne', ha₁, ha₂, h1, h2⟩ := (sfMarkedNumSum_ge_two_iff true G v 0).mp h
        exact hne' (hloc.2 w₁ w₂ ha₁ ha₂ (h1.trans h2.symm))
      · obtain ⟨w₁, w₂, hne', ha₁, ha₂, h1, h2⟩ := (sfMarkedNumSum_ge_two_iff true G v 1).mp h
        exact hne' (hloc.2 w₁ w₂ ha₁ ha₂ (h1.trans h2.symm))
      · obtain ⟨w₁, w₂, hne', ha₁, ha₂, h1, h2⟩ := (sfMarkedNumSum_ge_two_iff true G v 2).mp h
        exact hne' (hloc.2 w₁ w₂ ha₁ ha₂ (h1.trans h2.symm))
    simp only [hnb_bot, hno_err, hnb_chk, hnb_box, or_self, ↓reduceIte] at hne ⊢
    have hcond : ((G.label v).2.2 = true ∧ sfMarkedBallSum (nbhdCount snowballMachine G
        (syncRun snowballMachine G 0) v) = 0) ∨
        ((G.label v).2.2 = false ∧ 2 ≤ sfMarkedBallSum (nbhdCount snowballMachine G
          (syncRun snowballMachine G 0) v)) := by
      by_contra hnc; simp only [hnc, ↓reduceIte] at hne; exact hne rfl
    simp only [hcond, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    rcases hcond with ⟨hs, hz⟩ | ⟨hs, h2⟩
    · left; exact ⟨hs, (sfMarkedBallSum_eq_zero_iff true G v).mp hz⟩
    · right; exact ⟨hs, (sfMarkedBallSum_ge_two_iff true G v).mp h2⟩
  -- Bipartition: every edge connects opposite initial snowball values.
  have hbip : ∀ u w : G.V, G.graph.Adj u w → (G.label u).2.2 ≠ (G.label w).2.2 := by
    intro u w hadj heq
    rcases (hstep1 u).2 with ⟨hu, hall⟩ | ⟨hu, _⟩
    · have hw := hall w hadj; rw [hu, hw] at heq; cases heq
    · rcases (hstep1 w).2 with ⟨hw, _⟩ | ⟨hw, _⟩
      · rw [hu, hw] at heq; cases heq
      · -- Both `u` and `w` have `s = false`, impossible since `u` has 2 `true` neighbours.
        rcases (hstep1 u).2 with ⟨hu', _⟩ | ⟨_, w₁, w₂, hne12, ha₁, ha₂, hs₁, hs₂⟩
        · rw [hu] at hu'; cases hu'
        · have hloc := sfMachine_good_local true G (hno_bot 1 u)
          have hne_w1 : w ≠ w₁ := fun h ↦ by rw [h, hs₁] at hw; cases hw
          have hne_w2 : w ≠ w₂ := fun h ↦ by rw [h, hs₂] at hw; cases hw
          rcases (zmod3_ne_iff_add_or_sub (G.label u).1 (G.label w).1).mp (hloc.1 w hadj).symm with
            hlw | hlw <;>
          rcases (zmod3_ne_iff_add_or_sub (G.label u).1 (G.label w₁).1).mp (hloc.1 w₁ ha₁).symm with
            hl1 | hl1 <;>
          rcases (zmod3_ne_iff_add_or_sub (G.label u).1 (G.label w₂).1).mp (hloc.1 w₂ ha₂).symm with
            hl2 | hl2
          · exact hne_w1 (hloc.2 w w₁ hadj ha₁ (hlw.trans hl1.symm))
          · exact hne_w1 (hloc.2 w w₁ hadj ha₁ (hlw.trans hl1.symm))
          · exact hne_w2 (hloc.2 w w₂ hadj ha₂ (hlw.trans hl2.symm))
          · exact hne12 (hloc.2 w₁ w₂ ha₁ ha₂ (hl1.trans hl2.symm))
          · exact hne12 (hloc.2 w₁ w₂ ha₁ ha₂ (hl1.trans hl2.symm))
          · exact hne_w2 (hloc.2 w w₂ hadj ha₂ (hlw.trans hl2.symm))
          · exact hne_w1 (hloc.2 w w₁ hadj ha₁ (hlw.trans hl1.symm))
          · exact hne_w1 (hloc.2 w w₁ hadj ha₁ (hlw.trans hl1.symm))
  -- Step 1: Prove that some `.box` state MUST eventually appear!
  have hex_box : ∃ t ≥ 1, ∃ v : G.V, syncRun snowballMachine G t v = .box := by
    by_contra hno_box
    push Not at hno_box
    -- Without `.box` or `.bot`, every vertex stays `.active` forever (cannot reach `.check`
    -- either!).
    have hall_act : ∀ t ≥ 1, ∀ v : G.V,
        ∃ d s, syncRun snowballMachine G t v = .active (G.label v).1 d s := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => intro v; exact ⟨_, _, (hstep1 v).1⟩
      | succ k hk ih =>
        intro v
        obtain ⟨d, s, hv⟩ := ih v
        have hne_bot := hno_bot (k + 1) v
        have hne_box := hno_box (k + 1) (by omega) v
        rw [syncRun_succ, hv, sfMachine_delta_active] at hne_bot hne_box ⊢
        have hnb_bot : ¬ 0 < (nbhdCount snowballMachine G
            (syncRun snowballMachine G k) v SFState.bot).val := by
          intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
          exact hno_bot k w hw
        have hnb_box : ¬ 0 < (nbhdCount snowballMachine G
            (syncRun snowballMachine G k) v SFState.box).val := by
          intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
          exact hno_box k hk w hw
        have hnb_chk : ¬ 0 < (nbhdCount snowballMachine G
            (syncRun snowballMachine G k) v SFState.check).val := by
          intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
          obtain ⟨_, _, hw'⟩ := ih w; rw [hw'] at hw; cases hw
        simp only [hnb_bot, hnb_box, hnb_chk, ↓reduceIte] at hne_bot hne_box ⊢
        split_ifs at hne_bot hne_box ⊢ <;>
          first | exact ⟨_, _, rfl⟩ | exact (hne_bot rfl).elim | exact (hne_box rfl).elim
    let dir (t : ℕ) (v : G.V) : Dir :=
      if h : 1 ≤ t then (hall_act t h v).choose else (G.label v).2.1
    let ball (t : ℕ) (v : G.V) : Bool :=
      if h : 1 ≤ t then (hall_act t h v).choose_spec.choose else (G.label v).2.2
    have hact_eq : ∀ t (ht : 1 ≤ t) (v : G.V),
        syncRun snowballMachine G t v = .active (G.label v).1 (dir t v) (ball t v) := by
      intro t ht v
      simp only [dir, ball, ht, ↓reduceDIte]
      exact (hall_act t ht v).choose_spec.choose_spec
    have hball1 : ∀ v : G.V, ball 1 v = (G.label v).2.2 := by
      intro v
      have h1 := (hact_eq 1 (le_refl 1) v).symm.trans (hstep1 v).1
      exact (SFState.active.inj h1).2.2
    -- Unique directional neighbour function `nb v d`.
    let nb (v : G.V) (d : Dir) : Option G.V :=
      if h : ∃ w : G.V, G.graph.Adj v w ∧ (G.label w).1 = (G.label v).1 + d.toZMod3 then
        some h.choose
      else none
    have hnb_some : ∀ {v : G.V} {d : Dir} {w : G.V},
        nb v d = some w ↔ G.graph.Adj v w ∧ (G.label w).1 = (G.label v).1 + d.toZMod3 := by
      intro v d w
      dsimp only [nb]
      split_ifs with h
      · simp only [Option.some.injEq]
        constructor
        · rintro rfl; exact h.choose_spec
        · intro hw
          exact (sfMachine_good_local true G (hno_bot 1 v)).2 h.choose w h.choose_spec.1 hw.1
            (h.choose_spec.2.trans hw.2.symm)
      · simp only [false_iff]; intro hw; exact h ⟨w, hw⟩
    have hnb_symm : ∀ {u w : G.V} {d : Dir}, nb u d = some w ↔ nb w d.neg = some u := by
      intro u w d
      rw [hnb_some, hnb_some]
      constructor <;> rintro ⟨ha, hl⟩ <;> refine ⟨ha.symm, ?_⟩
      · rw [hl, Dir.toZMod3_neg, add_neg_cancel_right]
      · rw [hl, Dir.toZMod3_neg, neg_add_cancel_right]
    -- Exact single-step equations for `ball` and `dir`.
    have hstep_ball_true : ∀ t (ht : 1 ≤ t) (v : G.V), ball t v = true →
        ∃ w : G.V, nb v (dir t v) = some w ∧
          (ball t w = false → dir (t + 1) v = dir t v ∧ ball (t + 1) v = false) := by
      intro t ht v hbt
      have hnext := hact_eq (t + 1) (by omega) v
      rw [syncRun_succ, hact_eq t ht v, hbt, sfMachine_delta_active] at hnext
      have hnb_bot : ¬ 0 < (nbhdCount snowballMachine G
          (syncRun snowballMachine G t) v SFState.bot).val := by
        intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
        exact hno_bot t w hw
      have hnb_box : ¬ 0 < (nbhdCount snowballMachine G
          (syncRun snowballMachine G t) v SFState.box).val := by
        intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
        exact hno_box t ht w hw
      have hnb_chk : ¬ 0 < (nbhdCount snowballMachine G
          (syncRun snowballMachine G t) v SFState.check).val := by
        intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
        rw [hact_eq t ht w] at hw; cases hw
      simp only [hnb_bot, hnb_box, hnb_chk, ↓reduceIte] at hnext
      have hhas_target : sfHasActiveNum (nbhdCount snowballMachine G
          (syncRun snowballMachine G t) v) ((G.label v).1 + (dir t v).toZMod3) := by
        by_contra hnt
        split_ifs at hnext with h1
      obtain ⟨w, hadj_w, _, _, hw_act⟩ := (sfHasActiveNum_iff true G _ v _).mp hhas_target
      have hwl : (G.label w).1 = (G.label v).1 + (dir t v).toZMod3 :=
        (sfMachine_active_label true G hw_act).symm
      refine ⟨w, hnb_some.mpr ⟨hadj_w, hwl⟩, fun hbw ↦ ?_⟩
      have hhas_noball : sfHasActiveNumNoBall (nbhdCount snowballMachine G
          (syncRun snowballMachine G t) v) ((G.label v).1 + (dir t v).toZMod3) := by
        rw [sfHasActiveNumNoBall_iff]
        exact ⟨w, hadj_w, dir t w, by rw [hact_eq t ht w, hwl, hbw]⟩
      have hnot_e1 : ¬ ((G.label v).1 = 0 ∧ dir t v = .left ∧
          ¬ sfHasActiveNum (nbhdCount snowballMachine G (syncRun snowballMachine G t) v) 2) := by
        rintro ⟨hv0, hdl, hno2⟩
        rw [hv0, hdl] at hhas_target
        have h02 : (0 : ZMod 3) + Dir.left.toZMod3 = 2 := by decide
        rw [h02] at hhas_target
        exact hno2 hhas_target
      simp only [hnot_e1, hhas_target, not_true_eq_false, hhas_noball, ↓reduceIte] at hnext
      obtain ⟨_, hd, hb⟩ := SFState.active.inj hnext
      exact ⟨hd.symm, hb.symm⟩
    have hstep_ball_false : ∀ t (ht : 1 ≤ t) (v : G.V), ball t v = false →
        ((∃ u : G.V, nb v (dir t v) = some u ∧ dir t u = (dir t v).neg ∧ ball t u = true) ∧
          dir (t + 1) v = (dir t v).neg ∧ ball (t + 1) v = true) ∨
        ((∀ u : G.V, nb v (dir t v) = some u → ¬ (dir t u = (dir t v).neg ∧ ball t u = true)) ∧
          (∀ u : G.V, nb v (dir t v).neg = some u → ¬ (dir t u = dir t v ∧ ball t u = true)) ∧
          dir (t + 1) v = dir t v ∧ ball (t + 1) v = false) := by
      intro t ht v hbf
      have hnext := hact_eq (t + 1) (by omega) v
      rw [syncRun_succ, hact_eq t ht v, hbf, sfMachine_delta_active] at hnext
      have hnb_bot : ¬ 0 < (nbhdCount snowballMachine G
          (syncRun snowballMachine G t) v SFState.bot).val := by
        intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
        exact hno_bot t w hw
      have hnb_box : ¬ 0 < (nbhdCount snowballMachine G
          (syncRun snowballMachine G t) v SFState.box).val := by
        intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
        exact hno_box t ht w hw
      have hnb_chk : ¬ 0 < (nbhdCount snowballMachine G
          (syncRun snowballMachine G t) v SFState.check).val := by
        intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
        rw [hact_eq t ht w] at hw; cases hw
      simp only [hnb_bot, hnb_box, hnb_chk, Bool.false_eq_true, ↓reduceIte] at hnext
      by_cases hcatch : 0 < (nbhdCount snowballMachine G (syncRun snowballMachine G t) v
          (.active ((G.label v).1 + (dir t v).toZMod3) (dir t v).neg true)).val
      · simp only [hcatch, ↓reduceIte] at hnext
        obtain ⟨u, ha_u, hu⟩ := (nbhdCount_pos_iff _ G _ v _).mp hcatch
        rw [hact_eq t ht u] at hu
        obtain ⟨hl_u, hd_u, hb_u⟩ := SFState.active.inj hu
        obtain ⟨_, hd', hb'⟩ := SFState.active.inj hnext
        left
        exact ⟨⟨u, hnb_some.mpr ⟨ha_u, hl_u⟩, hd_u, hb_u⟩, hd'.symm, hb'.symm⟩
      · have hnohit : ¬ 0 < (nbhdCount snowballMachine G (syncRun snowballMachine G t) v
            (.active ((G.label v).1 - (dir t v).toZMod3) (dir t v) true)).val := by
          intro hhit
          simp only [hcatch, hhit, ↓reduceIte] at hnext
          cases hnext
        simp only [hcatch, hnohit, ↓reduceIte] at hnext
        obtain ⟨_, hd', hb'⟩ := SFState.active.inj hnext
        right
        refine ⟨?_, ?_, hd'.symm, hb'.symm⟩
        · rintro u hu ⟨hdu, hbu⟩
          obtain ⟨ha_u, hl_u⟩ := hnb_some.mp hu
          exact hcatch ((nbhdCount_pos_iff _ G _ v _).mpr
            ⟨u, ha_u, by rw [hact_eq t ht u, hl_u, hdu, hbu]⟩)
        · rintro u hu ⟨hdu, hbu⟩
          obtain ⟨ha_u, hl_u⟩ := hnb_some.mp hu
          have hl' : (G.label u).1 = (G.label v).1 - (dir t v).toZMod3 := by
            rw [hl_u, Dir.toZMod3_neg, sub_eq_add_neg]
          exact hnohit ((nbhdCount_pos_iff _ G _ v _).mpr
            ⟨u, ha_u, by rw [hact_eq t ht u, hl', hdu, hbu]⟩)
    -- Bipartition invariant: all snowballs at step `t` sit on side `(t % 2 == 1)`.
    have hball_bip : ∀ t (ht : 1 ≤ t) (v : G.V),
        ball t v = true → (G.label v).2.2 = decide (t % 2 = 1) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        intro v hbv
        rw [hball1 v] at hbv; exact hbv
      | succ k hk ih =>
        intro v hbv
        cases hbk : ball k v with
        | true =>
          obtain ⟨w, hnw, hthrow⟩ := hstep_ball_true k hk v hbk
          have hbw : ball k w = false := by
            by_contra hwt
            have hwt' : ball k w = true := Bool.eq_true_of_not_eq_false hwt
            have h1 := ih v hbk
            have h2 := ih w hwt'
            exact hbip v w (hnb_some.mp hnw).1 (h1.trans h2.symm)
          have := (hthrow hbw).2
          rw [hbv] at this; cases this
        | false =>
          rcases hstep_ball_false k hk v hbk with ⟨⟨u, hnu, _, hbu⟩, _, _⟩ | ⟨_, _, _, hbf⟩
          · have h1 := ih u hbu
            have hne := hbip v u (hnb_some.mp hnu).1
            rw [h1] at hne
            have hmod : decide ((k + 1) % 2 = 1) ≠ decide (k % 2 = 1) := by
              have : k % 2 = 0 ∨ k % 2 = 1 := Nat.mod_two_eq_zero_or_one k
              rcases this with h | h <;> simp [Nat.add_mod, h]
            cases hv : (G.label v).2.2 <;>
              cases hm1 : decide (k % 2 = 1) <;> cases hm2 : decide ((k + 1) % 2 = 1) <;>
              simp only [hv, hm1, hm2] at hne hmod ⊢
            all_goals first | exact (hne rfl).elim | exact (hmod rfl).elim
          · rw [hbv] at hbf; cases hbf
    -- Every snowball throws into a `ball = false` neighbour, which catches (so `B(t) ≥ 1` always!).
    have hthrow_catch : ∀ t (ht : 1 ≤ t) (u : G.V), ball t u = true →
        ∃ w : G.V, nb u (dir t u) = some w ∧ ball t w = false ∧
          ball (t + 1) u = false ∧ ball (t + 1) w = true ∧
          (dir t w = (dir t u).neg → dir (t + 1) w = dir t u) := by
      intro t ht u hbu
      obtain ⟨w, hnw, hthrow⟩ := hstep_ball_true t ht u hbu
      have hbw : ball t w = false := by
        by_contra hwt
        exact hbip u w (hnb_some.mp hnw).1
          ((hball_bip t ht u hbu).trans (hball_bip t ht w (Bool.eq_true_of_not_eq_false hwt)).symm)
      refine ⟨w, hnw, hbw, (hthrow hbw).2, ?_, ?_⟩
      · rcases hstep_ball_false t ht w hbw with ⟨_, _, hbw'⟩ | ⟨hnc, hnh, _, _⟩
        · exact hbw'
        · exfalso
          cases hdw : dir t w == dir t u with
          | true =>
            have hdw_eq : dir t w = dir t u := eq_of_beq hdw
            have hwu : nb w (dir t w).neg = some u := by rw [hdw_eq]; exact hnb_symm.mp hnw
            exact hnh u hwu ⟨hdw_eq.symm, hbu⟩
          | false =>
            have hdw_ne : dir t w ≠ dir t u := fun h ↦ by simp [h] at hdw
            have hdw_neg : dir t w = (dir t u).neg := by
              cases h1 : dir t w <;> cases h2 : dir t u
              · rw [h1, h2] at hdw_ne; exact (hdw_ne rfl).elim
              · rfl
              · rfl
              · rw [h1, h2] at hdw_ne; exact (hdw_ne rfl).elim
            have hwu : nb w (dir t w) = some u := by
              rw [hdw_neg]; exact hnb_symm.mp hnw
            have hdu_neg : dir t u = (dir t w).neg := by rw [hdw_neg, Dir.neg_neg]
            exact hnc u hwu ⟨hdu_neg, hbu⟩
      · intro hdw
        rcases hstep_ball_false t ht w hbw with ⟨_, hdw', _⟩ | ⟨hnc, _, _, _⟩
        · rw [hdw', hdw, Dir.neg_neg]
        · exfalso
          have hwu : nb w (dir t w) = some u := by rw [hdw]; exact hnb_symm.mp hnw
          exact hnc u hwu ⟨by rw [hdw, Dir.neg_neg], hbu⟩
    -- Count of snowballs `B(t)` is positive and non-increasing.
    have := G.finiteV
    let _ : Fintype G.V := Fintype.ofFinite G.V
    let B (t : ℕ) : ℕ := (Finset.univ.filter fun v : G.V ↦ ball t v = true).card
    have hB_pos : ∀ t ≥ 1, 1 ≤ B t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        obtain ⟨v₀⟩ := G.connected.nonempty
        rcases (hstep1 v₀).2 with ⟨hs, _⟩ | ⟨_, w₁, _, _, _, _, hs₁, _⟩
        · exact Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hball1,
          hs]⟩⟩
        · exact Finset.card_pos.mpr ⟨w₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hball1,
          hs₁]⟩⟩
      | succ k hk ih =>
        obtain ⟨u, hu⟩ := Finset.card_pos.mp ih
        have hbu : ball k u = true := (Finset.mem_filter.mp hu).2
        obtain ⟨w, _, _, _, hbw', _⟩ := hthrow_catch k hk u hbu
        exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbw'⟩⟩
    -- Catch-source injection: every snowball at `t + 1` comes from a unique thrower at `t`,
    -- and any facing-away throw causes a strict decrease `B(t + 1) < B(t)`!
    have hB_le_and_merge : ∀ t (ht : 1 ≤ t),
        B (t + 1) ≤ B t ∧
        (∀ u w : G.V, ball t u = true → nb u (dir t u) = some w → dir t w = dir t u →
          B (t + 1) < B t) := by
      intro t ht
      have hsrc : ∀ w : G.V, ball (t + 1) w = true →
          ∃ u : G.V, nb w (dir t w) = some u ∧ dir t u = (dir t w).neg ∧ ball t u = true := by
        intro w hbw'
        have hbw : ball t w = false := by
          by_contra hwt
          obtain ⟨_, _, _, hbf, _, _⟩ := hthrow_catch t ht w (Bool.eq_true_of_not_eq_false hwt)
          rw [hbw'] at hbf; cases hbf
        rcases hstep_ball_false t ht w hbw with ⟨h, _, _⟩ | ⟨_, _, _, hbf⟩
        · exact h
        · rw [hbw'] at hbf; cases hbf
      let S1 := Finset.univ.filter fun w : G.V ↦ ball (t + 1) w = true
      let S0 := Finset.univ.filter fun u : G.V ↦ ball t u = true
      let f : G.V → G.V := fun w ↦
        if h : ball (t + 1) w = true then (hsrc w h).choose else w
      have hf_mem : ∀ w ∈ S1, f w ∈ S0 := by
        intro w hw
        have hbw' : ball (t + 1) w = true := (Finset.mem_filter.mp hw).2
        simp only [f, hbw', ↓reduceDIte, S0, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hsrc w hbw').choose_spec.2.2
      have hf_inj : Set.InjOn f S1 := by
        intro w₁ hw₁ w₂ hw₂ hfeq
        have h1 : ball (t + 1) w₁ = true := (Finset.mem_filter.mp hw₁).2
        have h2 : ball (t + 1) w₂ = true := (Finset.mem_filter.mp hw₂).2
        simp only [f, h1, h2, ↓reduceDIte] at hfeq
        set u₁ := (hsrc w₁ h1).choose
        set u₂ := (hsrc w₂ h2).choose
        have hu₁ := (hsrc w₁ h1).choose_spec
        have hu₂ := (hsrc w₂ h2).choose_spec
        have hnb1 : nb u₁ (dir t u₁) = some w₁ := by
          rw [hu₁.2.1]; exact hnb_symm.mp hu₁.1
        have hnb2 : nb u₂ (dir t u₂) = some w₂ := by
          rw [hu₂.2.1]; exact hnb_symm.mp hu₂.1
        rw [hfeq] at hnb1
        exact Option.some.inj (hnb1.symm.trans hnb2)
      refine ⟨Finset.card_le_card_of_injOn f hf_mem hf_inj, ?_⟩
      intro u w hbu hnu hdw
      -- `u ∈ S0`, yet `u ∉ f '' S1` because `nb u (dir t u) = some w`, and if `f w' = u` then
      -- `w' = w`, giving `nb w (dir t w) = some u`, contradicting `nb w (dir t u).neg = some u`!
      have hu_mem : u ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbu⟩
      have hu_not_img : u ∉ S1.image f := by
        rw [Finset.mem_image]
        rintro ⟨w', hw', hfw'⟩
        have hbw' : ball (t + 1) w' = true := (Finset.mem_filter.mp hw').2
        simp only [f, hbw', ↓reduceDIte] at hfw'
        have hu' := (hsrc w' hbw').choose_spec
        have hnb' : nb ((hsrc w' hbw').choose) (dir t ((hsrc w' hbw').choose)) = some w' := by
          rw [hu'.2.1]; exact hnb_symm.mp hu'.1
        rw [hfw', hnu] at hnb'
        have hww' : w' = w := (Option.some.inj hnb').symm
        have h1' : nb w' (dir t w') = some u := by rw [← hfw']; exact hu'.1
        rw [hww'] at h1'
        have h1 : nb w (dir t u) = some u := by rw [← hdw]; exact h1'
        have h2 : nb w (dir t u).neg = some u := hnb_symm.mp hnu
        have hl1 := (hnb_some.mp h1).2
        have hl2 := (hnb_some.mp h2).2
        rw [Dir.toZMod3_neg] at hl2
        exact zmod3_add_neg_dir_ne_add_dir (dir t u) (G.label w).1 (hl2.symm.trans hl1)
      have hssub : S1.image f ⊂ S0 := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.image_subset_iff.mpr hf_mem, fun heq ↦ hu_not_img (heq ▸ hu_mem)⟩
      have hcard_img : (S1.image f).card = S1.card := Finset.card_image_of_injOn hf_inj
      have hlt := Finset.card_lt_card hssub
      rw [hcard_img] at hlt
      exact hlt
    -- Since `B(t)` is non-increasing on `t ≥ 1`, it attains a minimum at some `T₁ ≥ 1`.
    have hex_min : ∃ T₁ ≥ 1, ∀ t ≥ T₁, B t = B T₁ := by
      have hex_val : ∃ b, ∃ t ≥ 1, B t = b := ⟨B 1, 1, le_refl 1, rfl⟩
      let b₀ := @Nat.find (fun b ↦ ∃ t ≥ 1, B t = b) (Classical.decPred _) hex_val
      obtain ⟨T₁, hT₁, hBT₁⟩ :=
        @Nat.find_spec (fun b ↦ ∃ t ≥ 1, B t = b) (Classical.decPred _) hex_val
      have hB_mono : ∀ a b, 1 ≤ a → a ≤ b → B b ≤ B a := by
        intro a b ha hab
        induction b, hab using Nat.le_induction with
        | base => exact le_refl _
        | succ k hk ih => exact le_trans (hB_le_and_merge k (le_trans ha hk)).1 ih
      refine ⟨T₁, hT₁, fun t ht ↦ le_antisymm (hB_mono T₁ t hT₁ ht) ?_⟩
      by_contra hlt
      have hlt' : B t < b₀ := by omega
      exact @Nat.find_min (fun b ↦ ∃ t ≥ 1, B t = b) (Classical.decPred _) hex_val (B t) hlt'
        ⟨t, le_trans hT₁ ht, rfl⟩
    rcases hex_min with ⟨T₁, hT₁, hB_const⟩
    -- After `T₁`, NO merge occurs: every snowball moves strictly forward preserving its direction!
    have hno_merge : ∀ t ≥ T₁, ∀ u w : G.V,
        ball t u = true → nb u (dir t u) = some w →
        dir t w = (dir t u).neg ∧ ball (t + 1) w = true ∧ dir (t + 1) w = dir t u := by
      intro t ht u w hbu hnu
      have ht1 : 1 ≤ t := le_trans hT₁ ht
      have hne_same : dir t w ≠ dir t u := by
        intro hsame
        have hlt := (hB_le_and_merge t ht1).2 u w hbu hnu hsame
        rw [hB_const (t + 1) (by omega), hB_const t ht] at hlt
        omega
      have hdw : dir t w = (dir t u).neg := by
        cases h1 : dir t w <;> cases h2 : dir t u
        · rw [h1, h2] at hne_same; exact (hne_same rfl).elim
        · rfl
        · rfl
        · rw [h1, h2] at hne_same; exact (hne_same rfl).elim
      obtain ⟨w', hnw', _, _, hbw', hdw'⟩ := hthrow_catch t ht1 u hbu
      have hww : w' = w := Option.some.inj (hnw'.symm.trans hnu)
      subst hww
      exact ⟨hdw, hbw', hdw' hdw⟩
    -- Two distinct snowballs at `t ≥ T₁` cannot share the same target!
    have hdisj_target : ∀ t ≥ T₁, ∀ u₁ u₂ w : G.V,
        u₁ ≠ u₂ → ball t u₁ = true → ball t u₂ = true →
        nb u₁ (dir t u₁) = some w → nb u₂ (dir t u₂) = some w → False := by
      intro t ht u₁ u₂ w hne hb₁ hb₂ hn₁ hn₂
      have h1 := (hno_merge t ht u₁ w hb₁ hn₁).1
      have h2 := (hno_merge t ht u₂ w hb₂ hn₂).1
      have hd_eq : dir t u₁ = dir t u₂ := by
        have := congrArg Dir.neg (h1.symm.trans h2)
        simpa using this
      have hwu₁ : nb w (dir t u₁).neg = some u₁ := hnb_symm.mp hn₁
      have hwu₂ : nb w (dir t u₁).neg = some u₂ := by rw [hd_eq]; exact hnb_symm.mp hn₂
      exact hne (Option.some.inj (hwu₁.symm.trans hwu₂))
    -- Now split on whether all snowballs at `T₁` share one direction or both directions occur!
    by_cases hboth : (∃ u_R, ball T₁ u_R = true ∧ dir T₁ u_R = .right) ∧
        (∃ u_L, ball T₁ u_L = true ∧ dir T₁ u_L = .left)
    · -- Case 2: opposing snowballs `u_R` and `u_L` exist at `T₁` → they must collide!
      rcases hboth with ⟨⟨u_R, hR_b, hR_d⟩, ⟨u_L, hL_b, hL_d⟩⟩
      -- Follow any snowball trajectory indefinitely.
      have hstep_ex : ∀ d : Dir, ∀ t ≥ T₁, ∀ u : G.V, ball t u = true → dir t u = d →
          ∃ w : G.V, nb u d = some w ∧ ball (t + 1) w = true ∧ dir (t + 1) w = d := by
        intro d t ht u hbu hdu
        obtain ⟨w, hnw, _, _, _, _⟩ := hthrow_catch t (le_trans hT₁ ht) u hbu
        rw [hdu] at hnw
        obtain ⟨_, hbw', hdw'⟩ := hno_merge t ht u w hbu (by rw [hdu]; exact hnw)
        exact ⟨w, hnw, hbw', by rw [hdw', hdu]⟩
      -- First rule out `G` being a path: a `.right`-moving snowball cannot step forever on a path!
      rcases mod3_locallyValid_dichotomy hvalid with ⟨m, hm, c, e0, hadj0, hlab0⟩ | hcyc
      · let e : Fin m ≃ G.V := e0
        have hadj : ∀ i j : Fin m, G.graph.Adj (e i) (e j) ↔
            i.val + 1 = j.val ∨ j.val + 1 = i.val := hadj0
        have hlab : ∀ i : Fin m, (G.label (e i)).1 = c + (i.val : ZMod 3) := hlab0
        -- Define the `.right` trajectory `posR : ℕ → G.V`.
        have hposR : ∀ k : ℕ, ∃ v : G.V, ball (T₁ + k) v = true ∧ dir (T₁ + k) v = .right ∧
            (e.symm v).val = (e.symm u_R).val + k := by
          intro k
          induction k with
          | zero => exact ⟨u_R, hR_b, hR_d, by omega⟩
          | succ k ih =>
            rcases ih with ⟨v, hbv, hdv, hval⟩
            obtain ⟨w, hnw, hbw', hdw'⟩ := hstep_ex .right (T₁ + k) (by omega) v hbv hdv
            obtain ⟨ha, hl⟩ := hnb_some.mp hnw
            have ha' := (hadj (e.symm v) (e.symm w)).mp
              (by simpa only [Equiv.apply_symm_apply] using ha)
            have hv_lab : (G.label v).1 = c + ((e.symm v).val : ZMod 3) := by
              have := hlab (e.symm v); simpa only [Equiv.apply_symm_apply] using this
            have hw_lab : (G.label w).1 = c + ((e.symm w).val : ZMod 3) := by
              have := hlab (e.symm w); simpa only [Equiv.apply_symm_apply] using this
            have hsucc : (e.symm v).val + 1 = (e.symm w).val := by
              rcases ha' with h | h
              · exact h
              · exfalso
                rw [hv_lab, hw_lab, Dir.toZMod3_right] at hl
                have heq1 : ((e.symm v).val : ZMod 3) = ((e.symm w).val : ZMod 3) + 1 := by
                  rw [← h]; push_cast; rfl
                rw [heq1, add_assoc] at hl
                have h2 : ∀ a : ZMod 3, a ≠ a + (1 + 1) := by decide
                exact h2 (c + ((e.symm w).val : ZMod 3)) (by simpa [add_assoc] using hl)
            exact ⟨w, hbw', hdw', by omega⟩
        obtain ⟨v, _, _, hval⟩ := hposR m
        have := (e.symm v).isLt
        omega
      · -- `G` is a cycle: `nextFun` is a bijection on finite `G.V` with inverse `prevFun`!
        have hnext_ex : ∀ v : G.V, ∃ w : G.V, nb v .right = some w := fun v ↦ by
          obtain ⟨_, ⟨w, ha, hl⟩⟩ := hcyc v
          exact ⟨w, hnb_some.mpr ⟨ha, hl⟩⟩
        let nextFun : G.V → G.V := fun v ↦ (hnext_ex v).choose
        have hnextFun : ∀ v : G.V, nb v .right = some (nextFun v) :=
          fun v ↦ (hnext_ex v).choose_spec
        have hprevFun : ∀ v : G.V, nb (nextFun v) .left = some v := fun v ↦ hnb_symm.mp (hnextFun v)
        have hnext_inj : Function.Injective nextFun := by
          intro a b h
          have h1 := hprevFun a; have h2 := hprevFun b
          rw [h] at h1
          exact Option.some.inj (h1.symm.trans h2)
        have hnext_surj : Function.Surjective nextFun :=
          Finite.injective_iff_surjective.mp hnext_inj
        let nextEquiv : G.V ≃ G.V := Equiv.ofBijective nextFun ⟨hnext_inj, hnext_surj⟩
        have hprev_eq : ∀ v : G.V, nb v .left = some (nextEquiv.symm v) := by
          intro v
          have h1 := hprevFun (nextEquiv.symm v)
          have h2 : nextFun (nextEquiv.symm v) = v := nextEquiv.apply_symm_apply v
          rwa [h2] at h1
        -- `nextEquiv` generates all of `G.V` from `u_R` by connectedness.
        have horb_all : ∀ v : G.V, ∃ r : ℕ, (nextEquiv^[r]) u_R = v := by
          have hsymm_iter : ∀ x : G.V, ∃ k : ℕ, (nextEquiv^[k]) x = nextEquiv.symm x := by
            intro x
            let g : Fin (Fintype.card G.V + 1) → G.V := fun k ↦ (nextEquiv^[k.val]) x
            obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
            wlog hlt : i.val < j.val generalizing i j
            · exact this j i hne.symm heq.symm (by have := Fin.val_ne_of_ne hne; omega)
            have hper : (nextEquiv^[j.val - i.val]) x = x := by
              have h1 : (nextEquiv^[i.val]) ((nextEquiv^[j.val - i.val]) x) =
                (nextEquiv^[i.val]) x := by
                rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
                exact heq.symm
              exact nextEquiv.injective.iterate i.val h1
            refine ⟨j.val - i.val - 1, ?_⟩
            apply nextEquiv.injective
            rw [nextEquiv.apply_symm_apply, ← Function.iterate_succ_apply' nextEquiv,
              Nat.succ_eq_add_one]
            have : j.val - i.val - 1 + 1 = j.val - i.val := by omega
            rw [this, hper]
          intro v
          obtain ⟨p⟩ := G.connected u_R v
          have hwalk : ∀ {a b : G.V}, G.graph.Walk a b →
              (∃ r : ℕ, (nextEquiv^[r]) u_R = a) → ∃ r : ℕ, (nextEquiv^[r]) u_R = b := by
            intro a b p
            induction p with
            | nil => exact id
            | @cons x y z hxy _ ih =>
              rintro ⟨r, rfl⟩
              apply ih
              have hloc := sfMachine_good_local true G (hno_bot 1 ((nextEquiv^[r]) u_R))
              rcases (zmod3_ne_iff_add_or_sub (G.label ((nextEquiv^[r]) u_R)).1 (G.label y).1).mp
                (hloc.1 y hxy).symm with hplus | hminus
              · have hy : y = nextEquiv ((nextEquiv^[r]) u_R) := by
                  have h1 : nb ((nextEquiv^[r]) u_R) .right = some y :=
                    hnb_some.mpr ⟨hxy, hplus⟩
                  exact Option.some.inj (h1.symm.trans (hnextFun _))
                exact ⟨r + 1, by rw [Function.iterate_succ_apply', ← hy]⟩
              · have hy : y = nextEquiv.symm ((nextEquiv^[r]) u_R) := by
                  have h1 : nb ((nextEquiv^[r]) u_R) .left = some y :=
                    hnb_some.mpr ⟨hxy, by simpa [Dir.toZMod3_left, sub_eq_add_neg] using hminus⟩
                  exact Option.some.inj (h1.symm.trans (hprev_eq _))
                obtain ⟨k, hk⟩ := hsymm_iter ((nextEquiv^[r]) u_R)
                exact ⟨k + r, by rw [Function.iterate_add_apply, hk, ← hy]⟩
          exact hwalk p ⟨0, rfl⟩
        obtain ⟨r, hr⟩ := horb_all u_L
        -- `r` must be EVEN by bipartition!
        have hr_even : r % 2 = 0 := by
          have hflip : ∀ k : ℕ, (G.label ((nextEquiv^[k]) u_R)).2.2 =
              xor ((G.label u_R).2.2) (decide (k % 2 = 1)) := by
            intro k
            induction k with
            | zero => simp
            | succ k ih =>
              rw [Function.iterate_succ_apply']
              have hadj_step : G.graph.Adj ((nextEquiv^[k]) u_R) (nextEquiv ((nextEquiv^[k]) u_R))
                :=
                (hnb_some.mp (hnextFun _)).1
              have hne := hbip _ _ hadj_step
              rw [ih] at hne
              have hm : k % 2 = 0 ∨ k % 2 = 1 := Nat.mod_two_eq_zero_or_one k
              rcases hm with hm | hm
              · have h1 : (k + 1) % 2 = 1 := by omega
                rw [hm] at hne; rw [h1]
                cases hu : (G.label u_R).2.2 <;>
                  cases hn : (G.label (nextEquiv ((nextEquiv^[k]) u_R))).2.2 <;>
                  rw [hu, hn] at hne <;> first | rfl | exact (hne (by decide)).elim
              · have h1 : (k + 1) % 2 = 0 := by omega
                rw [hm] at hne; rw [h1]
                cases hu : (G.label u_R).2.2 <;>
                  cases hn : (G.label (nextEquiv ((nextEquiv^[k]) u_R))).2.2 <;>
                  rw [hu, hn] at hne <;> first | rfl | exact (hne (by decide)).elim
          have hsame : (G.label u_L).2.2 = (G.label u_R).2.2 :=
            (hball_bip T₁ hT₁ u_L hL_b).trans (hball_bip T₁ hT₁ u_R hR_b).symm
          have h1 := hflip r
          rw [hr, hsame] at h1
          have hm : r % 2 = 0 ∨ r % 2 = 1 := Nat.mod_two_eq_zero_or_one r
          rcases hm with hm | hm
          · exact hm
          · exfalso; cases hu : (G.label u_R).2.2 <;> simp [hm, hu] at h1
        have hr_pos : 0 < r := by
          by_contra h0
          have hr0 : r = 0 := by omega
          rw [hr0] at hr
          simp only [Function.iterate_zero, id_eq] at hr
          rw [hr, hL_d] at hR_d; cases hR_d
        let s := r / 2
        have hs_pos : 1 ≤ s := by omega
        have hr_eq : r = 2 * s := by omega
        -- Advance both snowballs by `k` steps: `posR k = nextEquiv^[k] u_R`,
        -- `posL k = nextEquiv.symm^[k] u_L`.
        have htrajR : ∀ k : ℕ, ball (T₁ + k) ((nextEquiv^[k]) u_R) = true ∧
            dir (T₁ + k) ((nextEquiv^[k]) u_R) = .right := by
          intro k
          induction k with
          | zero => exact ⟨hR_b, hR_d⟩
          | succ k ih =>
            obtain ⟨w, hnw, hbw', hdw'⟩ := hstep_ex .right (T₁ + k) (by omega) _ ih.1 ih.2
            have hw_eq : w = nextEquiv ((nextEquiv^[k]) u_R) :=
              Option.some.inj (hnw.symm.trans (hnextFun _))
            rw [Function.iterate_succ_apply', ← hw_eq]
            exact ⟨hbw', hdw'⟩
        have htrajL : ∀ k : ℕ, ball (T₁ + k) ((nextEquiv.symm^[k]) u_L) = true ∧
            dir (T₁ + k) ((nextEquiv.symm^[k]) u_L) = .left := by
          intro k
          induction k with
          | zero => exact ⟨hL_b, hL_d⟩
          | succ k ih =>
            obtain ⟨w, hnw, hbw', hdw'⟩ := hstep_ex .left (T₁ + k) (by omega) _ ih.1 ih.2
            have hw_eq : w = nextEquiv.symm ((nextEquiv.symm^[k]) u_L) :=
              Option.some.inj (hnw.symm.trans (hprev_eq _))
            rw [Function.iterate_succ_apply', ← hw_eq]
            exact ⟨hbw', hdw'⟩
        -- At step `k = s - 1`, `posR (s - 1)` and `posL (s - 1)` collide at `nextEquiv^[s] u_R`!
        let k := s - 1
        have hposR_k := htrajR k
        have hposL_k := htrajL k
        have hne_RL : (nextEquiv^[k]) u_R ≠ (nextEquiv.symm^[k]) u_L := by
          intro heq
          have h1 := hposR_k.2
          rw [heq, hposL_k.2] at h1
          cases h1
        have htargetR : nb ((nextEquiv^[k]) u_R) (dir (T₁ + k) ((nextEquiv^[k]) u_R)) =
            some ((nextEquiv^[s]) u_R) := by
          rw [hposR_k.2, hnextFun]
          congr 1
          change nextEquiv ((nextEquiv^[k]) u_R) = (nextEquiv^[s]) u_R
          rw [← Function.iterate_succ_apply' nextEquiv, Nat.succ_eq_add_one]
          have : k + 1 = s := by omega
          rw [this]
        have htargetL : nb ((nextEquiv.symm^[k]) u_L) (dir (T₁ + k) ((nextEquiv.symm^[k]) u_L)) =
            some ((nextEquiv^[s]) u_R) := by
          rw [hposL_k.2, hprev_eq]
          congr 1
          rw [← Function.iterate_succ_apply' nextEquiv.symm, Nat.succ_eq_add_one]
          have hks : k + 1 = s := by omega
          rw [hks, ← hr, hr_eq]
          have hcancel : ∀ a b : ℕ, ∀ x : G.V,
              (nextEquiv.symm^[a]) ((nextEquiv^[a + b]) x) = (nextEquiv^[b]) x := by
            intro a
            induction a with
            | zero => intro b x; simp
            | succ a iha =>
              intro b x
              rw [Function.iterate_succ_apply, show a + 1 + b = (a + b) + 1 by omega,
                Function.iterate_succ_apply', nextEquiv.symm_apply_apply]
              exact iha b x
          rw [show 2 * s = s + s by omega]
          exact hcancel s s u_R
        exact hdisj_target (T₁ + k) (by omega) _ _ _ hne_RL hposR_k.1 hposL_k.1 htargetR htargetL
    · -- Case 1: ALL snowballs at `T₁` share a single direction `d₀`!
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (hB_pos T₁ hT₁)
      have hbu₀ : ball T₁ u₀ = true := (Finset.mem_filter.mp hu₀).2
      let d₀ : Dir := dir T₁ u₀
      have hall_d₀ : ∀ u : G.V, ball T₁ u = true → dir T₁ u = d₀ := by
        intro u hbu
        cases hdu : dir T₁ u <;> cases hd₀ : d₀
        · rfl
        · exfalso; exact hboth ⟨⟨u₀, hbu₀, hd₀⟩, ⟨u, hbu, hdu⟩⟩
        · exfalso; exact hboth ⟨⟨u, hbu, hdu⟩, ⟨u₀, hbu₀, hd₀⟩⟩
        · rfl
      -- By induction on `t ≥ T₁`, EVERY snowball at time `t` STILL has direction `d₀`!
      have hall_d₀_t : ∀ t ≥ T₁, ∀ u : G.V, ball t u = true → dir t u = d₀ := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact hall_d₀
        | succ k hk ih =>
          intro w hbw'
          have hbw : ball k w = false := by
            by_contra hwt
            obtain ⟨_, _, _, hbf, _, _⟩ :=
              hthrow_catch k (le_trans hT₁ hk) w (Bool.eq_true_of_not_eq_false hwt)
            rw [hbw'] at hbf; cases hbf
          rcases hstep_ball_false k (le_trans hT₁ hk) w hbw with
            ⟨⟨u, hnw, hdu, hbu⟩, hdw', _⟩ | ⟨_, _, _, hbf⟩
          · have hnu : nb u (dir k u) = some w := by rw [hdu]; exact hnb_symm.mp hnw
            have hdw_eq := (hno_merge k hk u w hbu hnu).2.2
            rw [hdw_eq, ih u hbu]
          · rw [hbw'] at hbf; cases hbf
      -- At every step `t ≥ T₁`, the set `D(t) = {v | dir t v = d₀}` strictly grows!
      let D (t : ℕ) : Finset G.V := Finset.univ.filter fun v : G.V ↦ dir t v = d₀
      have hD_step : ∀ t ≥ T₁, (D t).card + 1 ≤ (D (t + 1)).card := by
        intro t ht
        have hsub : D t ⊆ D (t + 1) := by
          intro v hv
          have hdv : dir t v = d₀ := (Finset.mem_filter.mp hv).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          cases hbv : ball t v with
          | true =>
            obtain ⟨w, hnw, hthrow⟩ := hstep_ball_true t (le_trans hT₁ ht) v hbv
            have hbw : ball t w = false := by
              obtain ⟨w', hnw', hbw', _, _, _⟩ := hthrow_catch t (le_trans hT₁ ht) v hbv
              have := Option.some.inj (hnw.symm.trans hnw')
              rwa [this]
            rw [(hthrow hbw).1, hdv]
          | false =>
            rcases hstep_ball_false t (le_trans hT₁ ht) v hbv with
              ⟨⟨u, hnw, hdu, hbu⟩, hdw', _⟩ | ⟨_, _, hdw', _⟩
            · have hnu : nb u (dir t u) = some v := by rw [hdu]; exact hnb_symm.mp hnw
              rw [(hno_merge t ht u v hbu hnu).2.2, hall_d₀_t t ht u hbu]
            · rw [hdw', hdv]
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (hB_pos t (le_trans hT₁ ht))
        have hbu : ball t u = true := (Finset.mem_filter.mp hu).2
        obtain ⟨w, hnw, _, _, _, _⟩ := hthrow_catch t (le_trans hT₁ ht) u hbu
        obtain ⟨hdw, _, hdw'⟩ := hno_merge t ht u w hbu hnw
        have hdu : dir t u = d₀ := hall_d₀_t t ht u hbu
        have hw_not_mem : w ∉ D t := by
          rw [Finset.mem_filter]
          rintro ⟨_, h⟩
          rw [hdw, hdu] at h
          cases hd0 : d₀ <;> rw [hd0] at h <;> cases h
        have hw_mem : w ∈ D (t + 1) := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by rw [hdw', hdu]⟩
        have hssub : D t ⊂ D (t + 1) := Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq ↦ hw_not_mem (heq ▸ hw_mem)⟩
        exact Finset.card_lt_card hssub
      have hD_grow : ∀ k : ℕ, k ≤ (D (T₁ + k)).card := by
        intro k
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          have hstep := hD_step (T₁ + k) (by omega)
          rw [show T₁ + (k + 1) = (T₁ + k) + 1 by omega]
          omega
      have h1 := hD_grow (Fintype.card G.V + 1)
      have h2 : (D (T₁ + (Fintype.card G.V + 1))).card ≤ Fintype.card G.V :=
        Finset.card_le_univ _
      omega
  -- Step 2: Take the FIRST time `t₀ ≥ 1` where some `.box` appears!
  let t₀ := @Nat.find (fun t ↦ 1 ≤ t ∧ ∃ v : G.V, syncRun snowballMachine G t v = .box)
    (Classical.decPred _) hex_box
  obtain ⟨ht₀_ge1, v₀, hv₀⟩ :=
    @Nat.find_spec (fun t ↦ 1 ≤ t ∧ ∃ v : G.V, syncRun snowballMachine G t v = .box)
      (Classical.decPred _) hex_box
  change syncRun snowballMachine G t₀ v₀ = .box at hv₀
  have ht₀_min : ∀ t < t₀, 1 ≤ t → ∀ v : G.V, syncRun snowballMachine G t v ≠ .box := by
    intro t ht ht1 v hv
    exact @Nat.find_min (fun t ↦ 1 ≤ t ∧ ∃ v : G.V, syncRun snowballMachine G t v = .box)
      (Classical.decPred _) hex_box t ht ⟨ht1, v, hv⟩
  have ht₀_ge2 : 2 ≤ t₀ := by
    by_contra hlt
    have ht1 : t₀ = 1 := by omega
    rw [ht1] at hv₀
    rw [(hstep1 v₀).1] at hv₀; cases hv₀
  -- Before `t₀`, EVERY vertex is `.active` (no `.bot`, no `.box`, hence no `.check`).
  have hall_act_before : ∀ t, 1 ≤ t → t < t₀ → ∀ v : G.V,
      ∃ d s, syncRun snowballMachine G t v = .active (G.label v).1 d s := by
    intro t ht1
    induction t, ht1 using Nat.le_induction with
    | base => intro _ v; exact ⟨_, _, (hstep1 v).1⟩
    | succ k hk ih =>
      intro hklt v
      obtain ⟨d, s, hv⟩ := ih (by omega) v
      have hne_bot := hno_bot (k + 1) v
      have hne_box := ht₀_min (k + 1) hklt (by omega) v
      rw [syncRun_succ, hv, sfMachine_delta_active] at hne_bot hne_box ⊢
      have hnb_bot : ¬ 0 < (nbhdCount snowballMachine G
          (syncRun snowballMachine G k) v SFState.bot).val := by
        intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
        exact hno_bot k w hw
      have hnb_box : ¬ 0 < (nbhdCount snowballMachine G
          (syncRun snowballMachine G k) v SFState.box).val := by
        intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
        exact ht₀_min k (by omega) hk w hw
      have hnb_chk : ¬ 0 < (nbhdCount snowballMachine G
          (syncRun snowballMachine G k) v SFState.check).val := by
        intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
        obtain ⟨_, _, hw'⟩ := ih (by omega) w; rw [hw'] at hw; cases hw
      simp only [hnb_bot, hnb_box, hnb_chk, ↓reduceIte] at hne_bot hne_box ⊢
      split_ifs at hne_bot hne_box ⊢ <;>
        first | exact ⟨_, _, rfl⟩ | exact (hne_bot rfl).elim | exact (hne_box rfl).elim
  -- At `t₀ - 1`, `v₀` must transition to `.box` via `(E1)`: `v₀` is an origin (`λ = 0`, no
  -- `2`-nbhd)!
  let k₀ := t₀ - 1
  have hk₀_pos : 1 ≤ k₀ := by omega
  have ht₀_eq : t₀ = k₀ + 1 := by omega
  have hv₀_orig : (G.label v₀).1 = 0 ∧ ∀ w : G.V, G.graph.Adj v₀ w → (G.label w).1 ≠ 2 := by
    obtain ⟨d, s, hv_act⟩ := hall_act_before k₀ hk₀_pos (by omega) v₀
    have hstep := hv₀
    rw [ht₀_eq, syncRun_succ, hv_act, sfMachine_delta_active] at hstep
    have hnb_bot : ¬ 0 < (nbhdCount snowballMachine G
        (syncRun snowballMachine G k₀) v₀ SFState.bot).val := by
      intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ v₀ _).mp h; exact hno_bot k₀ w hw
    have hnb_box : ¬ 0 < (nbhdCount snowballMachine G
        (syncRun snowballMachine G k₀) v₀ SFState.box).val := by
      intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ v₀ _).mp h
      exact ht₀_min k₀ (by omega) hk₀_pos w hw
    have hnb_chk : ¬ 0 < (nbhdCount snowballMachine G
        (syncRun snowballMachine G k₀) v₀ SFState.check).val := by
      intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ v₀ _).mp h
      obtain ⟨_, _, hw'⟩ := hall_act_before k₀ hk₀_pos (by omega) w; rw [hw'] at hw; cases hw
    simp only [hnb_bot, hnb_box, hnb_chk, ↓reduceIte] at hstep
    have hcond : (G.label v₀).1 = 0 ∧ d = .left ∧ ¬ sfHasActiveNum (nbhdCount snowballMachine G
        (syncRun snowballMachine G k₀) v₀) 2 := by
      split_ifs at hstep with h1 h2
      exact h2
    refine ⟨hcond.1, fun w hadj hw2 ↦ hcond.2.2 ?_⟩
    rw [sfHasActiveNum_iff]
    obtain ⟨dw, sw, hwa⟩ := hall_act_before k₀ hk₀_pos (by omega) w
    exact ⟨w, hadj, dw, sw, by rw [hwa, hw2]⟩
  -- Therefore `G` is an `SFNLG`!
  have hisSFNLG : IsSFNLG G := by
    rw [isSFNLG_iff]
    exact isNLG_of_locallyMod3Valid_of_origin hvalid ⟨v₀, hv₀_orig.1, hv₀_orig.2⟩
  refine ⟨hisSFNLG, ?_⟩
  -- Step 3: On this `SFNLG` `e : Fin m ≃ G.V`, `box` marches `0 → m - 1` and `check` marches back!
  rcases (isNLG_iff (G.mapLabel Prod.fst)).mp ((isSFNLG_iff G).mp hisSFNLG) with
    ⟨m, hm, e0, hadj0, hlab0⟩
  let e : Fin m ≃ G.V := e0
  have hadj : ∀ i j : Fin m, G.graph.Adj (e i) (e j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := hadj0
  have hlab : ∀ i : Fin m, (G.label (e i)).1 = (i.val : ZMod 3) := hlab0
  have hv₀_eq0 : e ⟨0, hm⟩ = v₀ := by
    by_contra hne
    have hpos : 0 < (e.symm v₀).val := by
      by_contra h0
      have hval0 : (e.symm v₀).val = 0 := by omega
      exact hne (by
        have hfin : (⟨0, hm⟩ : Fin m) = e.symm v₀ := Fin.ext hval0.symm
        rw [hfin, Equiv.apply_symm_apply])
    let u := e ⟨(e.symm v₀).val - 1, by omega⟩
    have hadj_u : G.graph.Adj v₀ u := by
      have h1 : G.graph.Adj (e (e.symm v₀)) u :=
        (hadj _ _).mpr (Or.inr (by dsimp only []; omega))
      simpa only [Equiv.apply_symm_apply] using h1
    have hlab_v0 : ((e.symm v₀).val : ZMod 3) = 0 := by
      have h1 := hlab (e.symm v₀)
      simpa only [Equiv.apply_symm_apply, hv₀_orig.1] using h1.symm
    have hlab_u : (G.label u).1 = 2 := by
      have h1 : (G.label u).1 = (((e.symm v₀).val - 1 : ℕ) : ZMod 3) := hlab _
      rw [h1]
      have hnat : (e.symm v₀).val - 1 + 1 = (e.symm v₀).val := by omega
      have hcast : (((e.symm v₀).val - 1 : ℕ) : ZMod 3) + 1 = 0 := by
        have := congrArg (Nat.cast : ℕ → ZMod 3) hnat
        simpa [hlab_v0] using this
      have := congrArg (fun x : ZMod 3 ↦ x - 1) hcast
      rw [add_sub_cancel_right] at this
      exact this.trans (by decide)
    exact hv₀_orig.2 u hadj_u hlab_u
  -- Step 3: Exact `.box` propagation `0 → m - 1` followed by `.check` propagation `m - 1 → 0`.
  by_cases hm1 : m = 1
  · -- Single-node graph: `e 0 = v₀` is `.box` at `t₀` with no neighbours → `.check` at `t₀ + 1`.
    have hv0_chk : syncRun snowballMachine G (t₀ + 1) v₀ = .check := by
      rw [syncRun_succ, hv₀, sfMachine_delta_box]
      have hno_nb : ∀ q : SFState, (nbhdCount snowballMachine G
          (syncRun snowballMachine G t₀) v₀ q).val = 0 := by
        intro q
        rw [nbhdCount_eq_zero_iff]
        intro w hadj_w _
        have h1 := (hadj (e.symm v₀) (e.symm w)).mp
          (by simpa only [Equiv.apply_symm_apply] using hadj_w)
        have h2 := (e.symm v₀).isLt
        have h3 := (e.symm w).isLt
        omega
      have hnb_bot : ¬ 0 < (nbhdCount snowballMachine G
          (syncRun snowballMachine G t₀) v₀ SFState.bot).val := by rw [hno_nb]; omega
      have hcond : 0 < (nbhdCount snowballMachine G
          (syncRun snowballMachine G t₀) v₀ SFState.check).val ∨
          ∀ r : SFState, (nbhdCount snowballMachine G
            (syncRun snowballMachine G t₀) v₀ r).val = 0 := Or.inr hno_nb
      simp only [hnb_bot, hcond, ↓reduceIte]
    rw [isAcceptingRun_iff]
    refine ⟨t₀ + 1, fun i hi v ↦ ?_⟩
    have hv_eq : v = v₀ := by
      have h1 : (e.symm v).val = 0 := by have := (e.symm v).isLt; omega
      have h2 : (e.symm v₀).val = 0 := by have := (e.symm v₀).isLt; omega
      exact e.symm.injective (Fin.ext (h1.trans h2.symm))
    rw [hv_eq, sfMachine_mem_accept_iff]
    exact sfMachine_check_stay true G hv0_chk i hi
  · -- `m ≥ 2`: every node has at least one neighbour in the path `e 0 - ⋯ - e (m - 1)`.
    have hhas_nb_path : ∀ i : Fin m, ∃ j : Fin m, G.graph.Adj (e i) (e j) := by
      intro i
      by_cases hi0 : i.val = 0
      · exact ⟨⟨1, by omega⟩, (hadj _ _).mpr (Or.inl (by dsimp only []; omega))⟩
      · exact ⟨⟨i.val - 1, by omega⟩, (hadj _ _).mpr (Or.inr (by dsimp only []; omega))⟩
    have hactive_stay_not_box : ∀ (t : ℕ) (i : Fin m), 1 ≤ t → 0 < i.val →
        (∃ d s, syncRun snowballMachine G t (e i) = .active (i.val : ZMod 3) d s) →
        (∃ d s, syncRun snowballMachine G t (e ⟨i.val - 1, by omega⟩) =
          .active ((i.val - 1 : ℕ) : ZMod 3) d s) →
        (∀ w : G.V, G.graph.Adj (e i) w →
          syncRun snowballMachine G t w ≠ .box ∧ syncRun snowballMachine G t w ≠ .check) →
        ∃ d s, syncRun snowballMachine G (t + 1) (e i) = .active (i.val : ZMod 3) d s := by
      intro t i _ hi_pos ⟨d, s, hi_act⟩ ⟨dp, sp, hp_act⟩ hno_bc
      have hne_bot := hno_bot (t + 1) (e i)
      rw [syncRun_succ, hi_act, sfMachine_delta_active] at hne_bot ⊢
      have hnb_bot : ¬ 0 < (nbhdCount snowballMachine G
          (syncRun snowballMachine G t) (e i) SFState.bot).val := by
        intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ _ _).mp h; exact hno_bot t w hw
      have hnb_box : ¬ 0 < (nbhdCount snowballMachine G
          (syncRun snowballMachine G t) (e i) SFState.box).val := by
        intro h; obtain ⟨w, ha, hw⟩ := (nbhdCount_pos_iff _ G _ _ _).mp h; exact (hno_bc w ha).1 hw
      have hnb_chk : ¬ 0 < (nbhdCount snowballMachine G
          (syncRun snowballMachine G t) (e i) SFState.check).val := by
        intro h; obtain ⟨w, ha, hw⟩ := (nbhdCount_pos_iff _ G _ _ _).mp h; exact (hno_bc w ha).2 hw
      have hnot_e1 : ¬ ((i.val : ZMod 3) = 0 ∧ d = .left ∧ ¬ sfHasActiveNum
          (nbhdCount snowballMachine G (syncRun snowballMachine G t) (e i)) 2) := by
        rintro ⟨hi0, _, hno2⟩
        apply hno2
        rw [sfHasActiveNum_iff]
        have hadj_p : G.graph.Adj (e i) (e ⟨i.val - 1, by omega⟩) :=
          (hadj _ _).mpr (Or.inr (by dsimp only []; omega))
        have hcast : ((i.val - 1 : ℕ) : ZMod 3) = 2 := by
          have hnat : i.val - 1 + 1 = i.val := by omega
          have h1 : ((i.val - 1 : ℕ) : ZMod 3) + 1 = 0 := by
            have := congrArg (Nat.cast : ℕ → ZMod 3) hnat
            simpa [hi0] using this
          have := congrArg (fun x : ZMod 3 ↦ x - 1) h1
          rw [add_sub_cancel_right] at this
          exact this.trans (by decide)
        exact ⟨e ⟨i.val - 1, by omega⟩, hadj_p, dp, sp, by rw [hp_act, hcast]⟩
      simp only [hnb_bot, hnb_box, hnb_chk, hnot_e1, ↓reduceIte] at hne_bot ⊢
      split_ifs at hne_bot ⊢ <;>
        first | exact ⟨_, _, rfl⟩ | exact (hne_bot rfl).elim
    -- Wave 1: For `0 ≤ k ≤ m - 2`, at `t₀ + k`, nodes `≤ k` are `.box` and nodes `> k` are
    -- `.active`.
    have hbox_wave : ∀ k : ℕ, k + 1 < m →
        (∀ i : Fin m, i.val ≤ k → syncRun snowballMachine G (t₀ + k) (e i) = .box) ∧
        (∀ i : Fin m, k < i.val →
          ∃ d s, syncRun snowballMachine G (t₀ + k) (e i) = .active (i.val : ZMod 3) d s) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · have hi0 : i = ⟨0, hm⟩ := Fin.ext (by dsimp only []; omega)
          rw [Nat.add_zero, hi0, hv₀_eq0]; exact hv₀
        · rw [Nat.add_zero, ht₀_eq]
          have hi_act : ∃ d s, syncRun snowballMachine G k₀ (e i) =
              .active (i.val : ZMod 3) d s := by
            obtain ⟨d, s, h⟩ := hall_act_before k₀ hk₀_pos (by omega) (e i)
            exact ⟨d, s, by rw [h, hlab i]⟩
          have hp_act : ∃ d s, syncRun snowballMachine G k₀ (e ⟨i.val - 1, by omega⟩) =
              .active ((i.val - 1 : ℕ) : ZMod 3) d s := by
            obtain ⟨d, s, h⟩ := hall_act_before k₀ hk₀_pos (by omega) (e ⟨i.val - 1, by omega⟩)
            exact ⟨d, s, by rw [h, hlab ⟨i.val - 1, by omega⟩]⟩
          refine hactive_stay_not_box k₀ i hk₀_pos hi hi_act hp_act (fun w _ ↦ ?_)
          obtain ⟨dw, sw, hw⟩ := hall_act_before k₀ hk₀_pos (by omega) w
          exact ⟨by rw [hw]; simp, by rw [hw]; simp⟩
      | succ k ih =>
        intro hk1
        obtain ⟨ih_box, ih_act⟩ := ih (by omega)
        have hbox_stay_k : ∀ i : Fin m, i.val ≤ k →
            syncRun snowballMachine G (t₀ + (k + 1)) (e i) = .box := by
          intro i hik
          rw [show t₀ + (k + 1) =
            (t₀ + k) + 1 by omega, syncRun_succ, ih_box i hik, sfMachine_delta_box]
          have hnb_bot : ¬ 0 < (nbhdCount snowballMachine G
              (syncRun snowballMachine G (t₀ + k)) (e i) SFState.bot).val := by
            intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ _ _).mp h; exact hno_bot _ w hw
          have hnb_chk : ¬ 0 < (nbhdCount snowballMachine G
              (syncRun snowballMachine G (t₀ + k)) (e i) SFState.check).val := by
            intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ _ _).mp h
            by_cases hle : (e.symm w).val ≤ k
            · have := ih_box (e.symm w) hle; rw [Equiv.apply_symm_apply] at this
              rw [this] at hw; cases hw
            · obtain ⟨_, _, h1⟩ := ih_act (e.symm w) (by omega)
              rw [Equiv.apply_symm_apply] at h1; rw [h1] at hw; cases hw
          have hne0 : ¬ ∀ r : SFState, (nbhdCount snowballMachine G
              (syncRun snowballMachine G (t₀ + k)) (e i) r).val = 0 := by
            intro hall
            obtain ⟨j, hadj_j⟩ := hhas_nb_path i
            have hp := (nbhdCount_pos_iff snowballMachine G (syncRun snowballMachine G (t₀ + k))
              (e i) (syncRun snowballMachine G (t₀ + k) (e j))).mpr ⟨e j, hadj_j, rfl⟩
            have := hall (syncRun snowballMachine G (t₀ + k) (e j))
            omega
          simp only [hnb_bot, hnb_chk, hne0, or_self, ↓reduceIte]
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · by_cases hik : i.val ≤ k
          · exact hbox_stay_k i hik
          · have hieq : i.val = k + 1 := by omega
            obtain ⟨d, s, hi_act⟩ := ih_act i (by omega)
            rw [show t₀ + (k + 1) =
              (t₀ + k) + 1 by omega, syncRun_succ, hi_act, sfMachine_delta_active]
            have hnb_bot : ¬ 0 < (nbhdCount snowballMachine G
                (syncRun snowballMachine G (t₀ + k)) (e i) SFState.bot).val := by
              intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ _ _).mp h; exact hno_bot _ w hw
            have hadj_prev : G.graph.Adj (e i) (e ⟨k, by omega⟩) :=
              (hadj _ _).mpr (Or.inr (by dsimp only []; omega))
            have hnb_box : 0 < (nbhdCount snowballMachine G
                (syncRun snowballMachine G (t₀ + k)) (e i) SFState.box).val :=
              (nbhdCount_pos_iff _ G _ _ _).mpr
                ⟨e ⟨k, by omega⟩, hadj_prev, ih_box ⟨k, by omega⟩ (le_refl k)⟩
            have hadj_next : G.graph.Adj (e i) (e ⟨k + 2, by omega⟩) :=
              (hadj _ _).mpr (Or.inl (by dsimp only []; omega))
            obtain ⟨dn, sn, hn_act⟩ := ih_act ⟨k + 2, by omega⟩ (by dsimp only []; omega)
            have hhas_next : sfHasActiveNum (nbhdCount snowballMachine G
                (syncRun snowballMachine G (t₀ + k)) (e i)) ((i.val : ZMod 3) + 1) := by
              rw [sfHasActiveNum_iff]
              have hcast : ((k + 2 : ℕ) : ZMod 3) = (i.val : ZMod 3) + 1 := by
                rw [show k + 2 = i.val + 1 by omega, Nat.cast_add, Nat.cast_one]
              exact ⟨e ⟨k + 2, by omega⟩, hadj_next, dn, sn, by rw [hn_act, hcast]⟩
            simp only [hnb_bot, hnb_box, hhas_next, ↓reduceIte]
        · rw [show t₀ + (k + 1) = (t₀ + k) + 1 by omega]
          refine hactive_stay_not_box (t₀ + k) i (by omega) (by omega)
            (ih_act i (by omega)) (ih_act ⟨i.val - 1, by omega⟩ (by dsimp only []; omega))
            (fun w hadj_w ↦ ?_)
          have h1 := (hadj i (e.symm w)).mp (by simpa only [Equiv.apply_symm_apply] using hadj_w)
          obtain ⟨dw, sw, hw⟩ := ih_act (e.symm w) (by omega)
          rw [Equiv.apply_symm_apply] at hw
          exact ⟨by rw [hw]; simp, by rw [hw]; simp⟩
    -- At `t₁ := t₀ + (m - 1)`, nodes `< m - 1` are `.box` and `e (m - 1)` becomes `.check`!
    obtain ⟨hpen_box, hpen_act⟩ := hbox_wave (m - 2) (by omega)
    let t₁ := t₀ + (m - 1)
    have ht₁_eq : t₁ = (t₀ + (m - 2)) + 1 := by omega
    have ht₁_state :
        (∀ i : Fin m, i.val < m - 1 → syncRun snowballMachine G t₁ (e i) = .box) ∧
        syncRun snowballMachine G t₁ (e ⟨m - 1, by omega⟩) = .check := by
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · rw [ht₁_eq, syncRun_succ, hpen_box i (by omega), sfMachine_delta_box]
        have hnb_bot : ¬ 0 < (nbhdCount snowballMachine G
            (syncRun snowballMachine G (t₀ + (m - 2))) (e i) SFState.bot).val := by
          intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ _ _).mp h; exact hno_bot _ w hw
        have hnb_chk : ¬ 0 < (nbhdCount snowballMachine G
            (syncRun snowballMachine G (t₀ + (m - 2))) (e i) SFState.check).val := by
          intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ _ _).mp h
          by_cases hle : (e.symm w).val ≤ m - 2
          · have := hpen_box (e.symm w) hle; rw [Equiv.apply_symm_apply] at this
            rw [this] at hw; cases hw
          · obtain ⟨_, _, h1⟩ := hpen_act (e.symm w) (by omega)
            rw [Equiv.apply_symm_apply] at h1; rw [h1] at hw; cases hw
        have hne0 : ¬ ∀ r : SFState, (nbhdCount snowballMachine G
            (syncRun snowballMachine G (t₀ + (m - 2))) (e i) r).val = 0 := by
          intro hall
          obtain ⟨j, hadj_j⟩ := hhas_nb_path i
          have hp := (nbhdCount_pos_iff snowballMachine G
            (syncRun snowballMachine G (t₀ + (m - 2))) (e i)
            (syncRun snowballMachine G (t₀ + (m - 2)) (e j))).mpr ⟨e j, hadj_j, rfl⟩
          have := hall (syncRun snowballMachine G (t₀ + (m - 2)) (e j))
          omega
        simp only [hnb_bot, hnb_chk, hne0, or_self, ↓reduceIte]
      · obtain ⟨d, s, hlast_act⟩ := hpen_act ⟨m - 1, by omega⟩ (by dsimp only []; omega)
        rw [ht₁_eq, syncRun_succ, hlast_act, sfMachine_delta_active]
        have hnb_bot : ¬ 0 < (nbhdCount snowballMachine G
            (syncRun snowballMachine G (t₀ + (m - 2))) (e ⟨m - 1, by omega⟩) SFState.bot).val := by
          intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ _ _).mp h; exact hno_bot _ w hw
        have hadj_pen : G.graph.Adj (e ⟨m - 1, by omega⟩) (e ⟨m - 2, by omega⟩) :=
          (hadj _ _).mpr (Or.inr (by dsimp only []; omega))
        have hnb_box : 0 < (nbhdCount snowballMachine G
            (syncRun snowballMachine G (t₀ + (m - 2))) (e ⟨m - 1, by omega⟩) SFState.box).val :=
          (nbhdCount_pos_iff _ G _ _ _).mpr
            ⟨e ⟨m - 2, by omega⟩, hadj_pen, hpen_box ⟨m - 2, by omega⟩ (by dsimp only []; omega)⟩
        have hnonext : ¬ sfHasActiveNum (nbhdCount snowballMachine G
            (syncRun snowballMachine G (t₀ + (m - 2))) (e ⟨m - 1, by omega⟩))
              (((m - 1 : ℕ) : ZMod 3) + 1) := by
          rw [sfHasActiveNum_iff]
          rintro ⟨w, hadj_w, _, _, hw_act⟩
          have h1 := (hadj ⟨m - 1, by omega⟩ (e.symm w)).mp
            (by simpa only [Equiv.apply_symm_apply] using hadj_w)
          have h2 := (e.symm w).isLt
          dsimp only [] at h1
          have hbox_w := hpen_box (e.symm w) (by omega)
          rw [Equiv.apply_symm_apply] at hbox_w
          rw [hbox_w] at hw_act; cases hw_act
        simp only [hnb_bot, hnb_box, hnonext, ↓reduceIte]
    -- Wave 2: For `0 ≤ r < m`, at `t₁ + r`, nodes `≥ m - 1 - r` are `.check` and nodes `< m - 1 -
    -- r`
    -- are `.box` or `.check`.
    have hchk_wave : ∀ r : ℕ, r < m →
        (∀ i : Fin m, m - 1 - r ≤ i.val → syncRun snowballMachine G (t₁ + r) (e i) = .check) ∧
        (∀ i : Fin m, syncRun snowballMachine G (t₁ + r) (e i) = .box ∨
          syncRun snowballMachine G (t₁ + r) (e i) = .check) := by
      intro r
      induction r with
      | zero =>
        intro _
        refine ⟨fun i hi ↦ ?_, fun i ↦ ?_⟩
        · have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp only []; omega)
          rw [Nat.add_zero, hi_eq]; exact ht₁_state.2
        · by_cases hlt : i.val < m - 1
          · exact Or.inl (by rw [Nat.add_zero]; exact ht₁_state.1 i hlt)
          · have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp only []; omega)
            exact Or.inr (by rw [Nat.add_zero, hi_eq]; exact ht₁_state.2)
      | succ r ih =>
        intro hr
        obtain ⟨ih_chk, ih_bc⟩ := ih (by omega)
        have hbc_next : ∀ i : Fin m,
            syncRun snowballMachine G (t₁ + (r + 1)) (e i) = .box ∨
            syncRun snowballMachine G (t₁ + (r + 1)) (e i) = .check := by
          intro i
          rcases ih_bc i with hbox | hchk
          · rw [show t₁ + (r + 1) = (t₁ + r) + 1 by omega, syncRun_succ, hbox, sfMachine_delta_box]
            have hnb_bot : ¬ 0 < (nbhdCount snowballMachine G
                (syncRun snowballMachine G (t₁ + r)) (e i) SFState.bot).val := by
              intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ _ _).mp h; exact hno_bot _ w hw
            simp only [hnb_bot, ↓reduceIte]
            split_ifs
            · exact Or.inr rfl
            · exact Or.inl rfl
          · exact Or.inr (sfMachine_check_stay true G hchk _ (by omega))
        refine ⟨fun i hi ↦ ?_, hbc_next⟩
        by_cases hge : m - 1 - r ≤ i.val
        · exact sfMachine_check_stay true G (ih_chk i hge) _ (by omega)
        · have hi_eq : i.val = m - 1 - (r + 1) := by omega
          rcases ih_bc i with hbox | hchk
          · rw [show t₁ + (r + 1) = (t₁ + r) + 1 by omega, syncRun_succ, hbox, sfMachine_delta_box]
            have hnb_bot : ¬ 0 < (nbhdCount snowballMachine G
                (syncRun snowballMachine G (t₁ + r)) (e i) SFState.bot).val := by
              intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ G _ _ _).mp h; exact hno_bot _ w hw
            have hadj_next : G.graph.Adj (e i) (e ⟨i.val + 1, by omega⟩) :=
              (hadj _ _).mpr (Or.inl rfl)
            have hnb_chk : 0 < (nbhdCount snowballMachine G
                (syncRun snowballMachine G (t₁ + r)) (e i) SFState.check).val :=
              (nbhdCount_pos_iff _ G _ _ _).mpr
                ⟨e ⟨i.val + 1, by omega⟩, hadj_next, ih_chk ⟨i.val + 1, by omega⟩
                  (by dsimp only []; omega)⟩
            simp only [hnb_bot, hnb_chk, true_or, ↓reduceIte]
          · exact sfMachine_check_stay true G hchk _ (by omega)
    have hall_chk := (hchk_wave (m - 1) (by omega)).1
    rw [isAcceptingRun_iff]
    refine ⟨t₁ + (m - 1), fun j hj v ↦ ?_⟩
    have hv_chk : syncRun snowballMachine G (t₁ + (m - 1)) v = .check := by
      have := hall_chk (e.symm v) (by omega)
      simpa only [Equiv.apply_symm_apply] using this
    rw [sfMachine_mem_accept_iff]
    exact sfMachine_check_stay true G hv_chk j hj

/-! ### `Da$f` Snowball Automaton -/

/-- `Da$f` distributed automaton built from the repaired Snowball Fight! machine. -/
def snowballAut : DistributedAutomaton.{u} SFLabel where
  Q := ULift.{u} SFState
  machine := snowballMachine.uliftQ.{0, u, 0}
  scheduler := stdScheduler .sync .weak
  consistent := by
    rw [isConsistentOn_sync_iff]
    intro G _
    rw [syncRun_eq_inducedRun, DistributedMachine.uliftQ_isAcceptingRun_iff,
      DistributedMachine.uliftQ_isRejectingRun_iff, ← syncRun_eq_inducedRun]
    by_cases hbot : ∃ i v, syncRun snowballMachine G i v = .bot
    · exact Or.inr (lem_sf_error true G hbot)
    · push Not at hbot
      exact Or.inl (lem_sf_nerror G hbot).2

/-- `snowballAut` is a `Da$f` distributed automaton accepting only `SFNLG` graphs. -/
theorem snowballAut_spec :
    snowballAut.{u}.InClass ⟨.count, .halt, .sync, .weak⟩ ∧
    snowballAut.{u}.language ⊆ { G | IsSFNLG G } := by
  refine ⟨?_, ?_⟩
  · rw [RestrictedAutomaton.inClass_iff]
    dsimp only [snowballAut]
    rw [DistributedMachine.uliftQ_matchesClass_iff]
    exact ⟨sfMachine_matchesClass true, rfl⟩
  · intro G hG
    rw [RestrictedAutomaton.mem_language_iff, RestrictedAutomaton.accepts_iff] at hG
    have hacc : IsAcceptingRun snowballMachine (syncRun snowballMachine G) := by
      rw [syncRun_eq_inducedRun]
      exact (DistributedMachine.uliftQ_isAcceptingRun_iff snowballMachine G _).mp
        (hG.2 (syncSchedule G) (syncSchedule_mem_fair .weak G))
    have hno_bot : ∀ i v, syncRun snowballMachine G i v ≠ .bot := by
      intro i v hbot
      exact not_acceptingRun_and_rejectingRun snowballMachine hacc
        (lem_sf_error true G ⟨i, v, hbot⟩)
    exact (lem_sf_nerror G hno_bot).1

/-- Membership in `snowballAut.language` is equivalent to acceptance of the unique synchronous
run of `snowballMachine`. -/
theorem snowballAut_mem_language_iff (G : LabelledGraph.{u} SFLabel) :
    G ∈ snowballAut.{u}.language ↔
      IsAcceptingRun snowballMachine (syncRun snowballMachine G) := by
  rw [RestrictedAutomaton.mem_language_iff, RestrictedAutomaton.accepts_iff]
  simp only [Set.mem_univ, true_and, snowballAut]
  constructor
  · intro h
    rw [syncRun_eq_inducedRun]
    exact (DistributedMachine.uliftQ_isAcceptingRun_iff snowballMachine G _).mp
      (h (syncSchedule G) (syncSchedule_mem_fair .weak G))
  · intro h σ hσ
    rw [sync_fair_eq_syncSchedule .weak G hσ, DistributedMachine.uliftQ_isAcceptingRun_iff,
      ← syncRun_eq_inducedRun]
    exact h

end Papers.arxiv_2504_07339
