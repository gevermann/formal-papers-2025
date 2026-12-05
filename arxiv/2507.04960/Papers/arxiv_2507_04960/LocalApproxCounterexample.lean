module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marthe Bonamy, Cyril Gavoille, Timothé
   Picavet, Alexandra Wesolek, "Distributed Approximation Algorithms for Minimum Dominating Set
   in Locally Nice Graphs", arXiv:2507.04960, https://arxiv.org/abs/2507.04960. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04960.LocalModel

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexample to Literal Proposition `prop:local_approx` at `f(2k+2) = 0`

This module constructs an explicit counterexample (`counterexample_prop_local_approx_zero_control`)
to the literal radius `f (2 * k + 2) + r` in Proposition `prop:local_approx` (`main.tex:325-327`)
when `f (2 * k + 2) = 0`:

- `ceClassC` is the hereditary class of graphs on at most `5` vertices not isomorphic to `C₅`.
- `ceAlgA` is a `2`-round `LOCAL` `1`-uniform `5`-approximation on `ceClassC`.
- `ceClassD` is the singleton class `{C₇}`, which admits the `6`-dimensional control function
  `f ≡ 0` and is `(0 + 2)`-locally-`ceClassC`.
- On `C₇`, `ceAlgA` outputs `∅`, which fails to dominate `C₇`.

See `LocalToGlobal.lean` for the sharp repaired theorem (`prop_local_approx`,
`prop_local_approx_literal_of_pos`). All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_04960

open SimpleGraph Cslib.Distributed.LocalGraph

/-- Hereditary graph class of graphs on at most `5` vertices not isomorphic to `C₅`. -/
private def ceClassC : GraphClass where
  carrier := {p | p.1 ≤ 5 ∧ IsEmpty (p.2 ≃g cycleGraph 5)}
  iso_closed := by
    intro n m G H e
    have hcard : n = m := by
      have := Fintype.card_congr e.toEquiv
      simpa using this
    constructor
    · rintro ⟨hn, hemp⟩
      exact ⟨hcard ▸ hn, ⟨fun φ => hemp.false (e.trans φ)⟩⟩
    · rintro ⟨hm, hemp⟩
      exact ⟨hcard.symm ▸ hm, ⟨fun φ => hemp.false (e.symm.trans φ)⟩⟩

private theorem isHereditary_ceClassC : IsHereditary ceClassC := by
  rw [isHereditary_iff]
  intro n G s hmem
  obtain ⟨hn, hemp⟩ := (ceClassC.mem_iff).mp hmem
  change n ≤ 5 at hn
  change IsEmpty (G ≃g cycleGraph 5) at hemp
  classical
  let e := Fintype.equivFin (s : Set (Fin n))
  rw [ceClassC.contains_iff]
  refine ⟨Fintype.card (s : Set (Fin n)), e, (ceClassC.mem_iff).mpr ⟨?_, ?_⟩⟩
  · have hle : s.card ≤ n := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ s
    simpa using le_trans hle hn
  · refine ⟨fun φ => ?_⟩
    have hscard : s.card = 5 := by
      have := Fintype.card_congr φ.toEquiv
      simpa using this
    have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s (by
      have hle : s.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ s
      simp; omega)
    let efull : G ≃g (G.induce (s : Set (Fin n))).comap e.symm :=
      { toEquiv :=
          { toFun := fun v => e ⟨v, by simp [hs_univ]⟩
            invFun := fun i => (e.symm i).1
            left_inv := fun v => by simp
            right_inv := fun i => by simp }
        map_rel_iff' := by
          intro a b
          change G.Adj (e.symm (e ⟨a, _⟩)).1 (e.symm (e ⟨b, _⟩)).1 ↔ G.Adj a b
          simp }
    exact hemp.false (efull.trans φ)

/-- The singleton isomorphism class of `C₇`. -/
private def ceClassD : GraphClass where
  carrier := {p | Nonempty (p.2 ≃g cycleGraph 7)}
  iso_closed := by
    intro n m G H e
    exact ⟨fun ⟨φ⟩ => ⟨e.symm.trans φ⟩, fun ⟨φ⟩ => ⟨e.trans φ⟩⟩

/-- 2-round `LOCAL` algorithm outputting `false` iff the 2-ball has 5 vertices, the center has
degree 2, and both neighbors of the center have degree 2 in the gathered graph. -/
private def ceAlgA : LocalMDSAlg where
  State := LabeledBall Unit
  Msg := LabeledBall Unit
  protocol :=
    ballGatherProtocol.mapOutput (fun b =>
      let nbrs := b.verts.filter (fun j => b.toGraph.Adj b.center j)
      let isDeg2 (i : ℕ) : Bool :=
        decide ((b.verts.filter (fun j => b.toGraph.Adj i j)).card = 2)
      !(decide (b.verts.card = 5) && isDeg2 b.center &&
        decide (∀ j ∈ nbrs, isDeg2 j = true)))
  rounds := 2

private theorem edist_cycleGraph7_zero_le_two_iff (z : Fin 7) :
    (cycleGraph 7).edist 0 z ≤ (2 : ℕ∞) ↔ z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 5 ∨ z = 6 := by
  fin_cases z
  · change (cycleGraph 7).edist 0 0 ≤ 2 ↔ _; simp
  · suffices (cycleGraph 7).edist 0 1 ≤ 2 by simpa
    rw [edist_eq_one_iff_adj.mpr (by decide : (cycleGraph 7).Adj 0 1)]; decide
  · suffices (cycleGraph 7).edist 0 2 ≤ 2 by simpa
    calc
      (cycleGraph 7).edist 0 2 ≤
          (cycleGraph 7).edist 0 1 + (cycleGraph 7).edist 1 2 :=
        (cycleGraph 7).edist_triangle
      _ = 1 + 1 := by
        rw [edist_eq_one_iff_adj.mpr (by decide : (cycleGraph 7).Adj 0 1),
          edist_eq_one_iff_adj.mpr (by decide : (cycleGraph 7).Adj 1 2)]
      _ = (2 : ℕ∞) := by decide
  · suffices ¬ (cycleGraph 7).edist 0 3 ≤ 2 by simpa
    intro hle'
    obtain ⟨p, hp⟩ := (cycleGraph 7).exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hle')
    have hlen : p.length ≤ 2 := Nat.cast_le.mp (hp.symm ▸ hle')
    cases p with
    | @cons _ w₁ _ h1 q =>
      cases q with
      | nil => exact (by revert h1; decide : ¬ (cycleGraph 7).Adj 0 3) h1
      | @cons _ w₂ _ h2 q' =>
        cases q' with
        | nil =>
          exact (by revert w₁ h1 h2; decide :
            ¬ ∃ w₁ : Fin 7, (cycleGraph 7).Adj 0 w₁ ∧ (cycleGraph 7).Adj w₁ 3)
            ⟨w₁, h1, h2⟩
        | cons _ _ => simp only [Walk.length_cons] at hlen; omega
  · suffices ¬ (cycleGraph 7).edist 0 4 ≤ 2 by simpa
    intro hle'
    obtain ⟨p, hp⟩ := (cycleGraph 7).exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hle')
    have hlen : p.length ≤ 2 := Nat.cast_le.mp (hp.symm ▸ hle')
    cases p with
    | @cons _ w₁ _ h1 q =>
      cases q with
      | nil => exact (by revert h1; decide : ¬ (cycleGraph 7).Adj 0 4) h1
      | @cons _ w₂ _ h2 q' =>
        cases q' with
        | nil =>
          exact (by revert w₁ h1 h2; decide :
            ¬ ∃ w₁ : Fin 7, (cycleGraph 7).Adj 0 w₁ ∧ (cycleGraph 7).Adj w₁ 4)
            ⟨w₁, h1, h2⟩
        | cons _ _ => simp only [Walk.length_cons] at hlen; omega
  · suffices (cycleGraph 7).edist 0 5 ≤ 2 by simpa
    calc
      (cycleGraph 7).edist 0 5 ≤
          (cycleGraph 7).edist 0 6 + (cycleGraph 7).edist 6 5 :=
        (cycleGraph 7).edist_triangle
      _ = 1 + 1 := by
        rw [edist_eq_one_iff_adj.mpr (by decide : (cycleGraph 7).Adj 0 6),
          edist_eq_one_iff_adj.mpr (by decide : (cycleGraph 7).Adj 6 5)]
      _ = (2 : ℕ∞) := by decide
  · suffices (cycleGraph 7).edist 0 6 ≤ 2 by simpa
    rw [edist_eq_one_iff_adj.mpr (by decide : (cycleGraph 7).Adj 0 6)]; decide

/-- **Counterexample to literal Proposition `prop:local_approx` at `f(2k+2) = 0`**
(`main.tex:325-327`): there exist a hereditary class `C`, a `1`-uniform `5`-approximation `A` on
`C` with `A.rounds = 2 ≥ 1`, and a graph class `D = {C₇}` with `6`-dimensional control function
`f ≡ 0` that is `(f (2 * 1 + 2) + A.rounds)`-locally-`C` (i.e. `2`-locally-`C`), yet `A` is NOT a
`5 * (6 + 1)`-approximation on `D` (in fact `A(C₇) = ∅` fails to dominate `C₇`). -/
theorem counterexample_prop_local_approx_zero_control :
    ∃ (C D : GraphClass) (A : LocalMDSAlg) (k d : ℕ) (α : ℝ) (f : ℕ → ℕ),
      IsHereditary C ∧
      1 ≤ A.rounds ∧
      1 ≤ k ∧
      0 ≤ α ∧
      IsUniformApprox A C k α ∧
      IsControlFunction D d f ∧
      IsLocallyIn D C (f (2 * k + 2) + A.rounds) ∧
      ¬ IsApprox A D (α * (d + 1 : ℝ)) := by
  classical
  refine ⟨ceClassC, ceClassD, ceAlgA, 1, 6, 5, fun _ => 0,
    isHereditary_ceClassC, by decide, le_rfl, by norm_num, ?_, ?_, ?_, ?_⟩
  · -- `IsUniformApprox ceAlgA ceClassC 1 5`
    rw [isUniformApprox_iff]
    intro n G hmem id hid
    obtain ⟨hn, hnotC5⟩ := (ceClassC.mem_iff).mp hmem
    change n ≤ 5 at hn
    change IsEmpty (G ≃g cycleGraph 5) at hnotC5
    have hdom : Dominates G (ceAlgA.outputSet G id) Set.univ := by
      rw [dominates_iff]
      intro v _
      by_cases hv : v ∈ ceAlgA.outputSet G id
      · exact mem_closedNbhdSet_iff.mpr (Or.inl hv)
      · have : DecidableRel G.Adj := Classical.decRel G.Adj
        have hv_run : ceAlgA.protocol.run G id 2 v = false := by
          have h := (ceAlgA.mem_outputSet_iff G id v).not.mp hv
          cases hc : ceAlgA.protocol.run G id 2 v
          · rfl
          · exact absurd hc h
        have hfalse_char : ∀ u : Fin n, ceAlgA.protocol.run G id 2 u = false →
            (Finset.univ.filter (fun w => w ∈ closedBall G 2 u)).card = 5 ∧
            G.degree u = 2 ∧
            ∀ w : Fin n, G.Adj u w → G.degree w = 2 := by
          intro u hu
          dsimp only [ceAlgA] at hu
          rw [BroadcastProtocol.mapOutput_run] at hu
          set b := ballGatherProtocol.run G id 2 u
          have hb_center : b.center = id u := by
            dsimp only [b]
            rw [ballGatherProtocol_run, labeledBallGather_run_eq_state]
            exact labeledBallGather_center G (fun x => (id x, ())) 2 u
          have hb_verts : b.verts =
              (Finset.univ.filter (fun w => w ∈ closedBall G 2 u)).image id := by
            ext i
            dsimp only [b]
            rw [ballGatherProtocol_run, labeledBallGather_run_eq_state,
              labeledBallGather_mem_verts_iff, Finset.mem_image]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hdeg_eq : ∀ w ∈ closedBall G 1 u,
              (b.verts.filter (fun j => b.toGraph.Adj (id w) j)).card = G.degree w := by
            intro w hw
            have himg : b.verts.filter (fun j => b.toGraph.Adj (id w) j) =
                (G.neighborFinset w).image id := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_image, SimpleGraph.mem_neighborFinset]
              constructor
              · intro ⟨hjv, hadj⟩
                rw [hb_verts] at hjv
                obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hjv
                have hGadj : G.Adj w z := by
                  dsimp only [b] at hadj
                  rw [ballGatherProtocol_run] at hadj
                  exact ((labeledBallGather_toGraph_adj_iff G hid (fun _ => ()) 1 u w z).mp hadj).1
                exact ⟨z, hGadj, rfl⟩
              · rintro ⟨z, hwz, rfl⟩
                have hz2 : z ∈ closedBall G 2 u := by
                  rw [mem_closedBall_iff]
                  calc
                    G.edist u z ≤ G.edist u w + G.edist w z := G.edist_triangle
                    _ ≤ 1 + 1 := add_le_add (mem_closedBall_iff.mp hw)
                      (by rw [edist_eq_one_iff_adj.mpr hwz])
                    _ = (2 : ℕ∞) := by decide
                refine ⟨?_, ?_⟩
                · rw [hb_verts]
                  exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2⟩,
                    rfl⟩
                · dsimp only [b]
                  rw [ballGatherProtocol_run]
                  exact (labeledBallGather_toGraph_adj_iff G hid (fun _ => ()) 1 u w z).mpr
                    ⟨hwz, Or.inl hw⟩
            rw [himg, Finset.card_image_of_injective _ hid,
              SimpleGraph.card_neighborFinset_eq_degree]
          simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at hu
          obtain ⟨⟨hcard5, hdegU⟩, hdegN⟩ := hu
          rw [hb_verts, Finset.card_image_of_injective _ hid] at hcard5
          rw [hb_center, hdeg_eq u (self_mem_closedBall G 1 u)] at hdegU
          refine ⟨hcard5, hdegU, fun w huw => ?_⟩
          have hw1 : w ∈ closedBall G 1 u := by
            rw [mem_closedBall_iff, edist_eq_one_iff_adj.mpr huw]; rfl
          have hw_in : id w ∈ b.verts.filter (fun j => b.toGraph.Adj b.center j) := by
            rw [Finset.mem_filter, hb_center]
            refine ⟨?_, ?_⟩
            · rw [hb_verts]
              exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, closedBall_mono (by decide) u hw1⟩, rfl⟩
            · dsimp only [b]
              rw [ballGatherProtocol_run]
              exact (labeledBallGather_toGraph_adj_iff G hid (fun _ => ()) 1 u u w).mpr
                ⟨huw, Or.inl (self_mem_closedBall G 1 u)⟩
          have h := hdegN (id w) hw_in
          rwa [hdeg_eq w hw1] at h
        obtain ⟨hv_ball5, hv_deg2, _⟩ := hfalse_char v hv_run
        have hcard_nb : (G.neighborFinset v).card = 2 := by
          rwa [SimpleGraph.card_neighborFinset_eq_degree]
        obtain ⟨x, y, hxy, hnb_eq⟩ := Finset.card_eq_two.mp hcard_nb
        have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp (by rw [hnb_eq]; simp)
        have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp (by rw [hnb_eq]; simp)
        by_contra hnot_dom
        have hx_not : x ∉ ceAlgA.outputSet G id := fun hx =>
          hnot_dom (mem_closedNbhdSet_iff.mpr (Or.inr ⟨x, hx, hvx.symm⟩))
        have hy_not : y ∉ ceAlgA.outputSet G id := fun hy =>
          hnot_dom (mem_closedNbhdSet_iff.mpr (Or.inr ⟨y, hy, hvy.symm⟩))
        have hx_run : ceAlgA.protocol.run G id 2 x = false := by
          have h := (ceAlgA.mem_outputSet_iff G id x).not.mp hx_not
          cases hc : ceAlgA.protocol.run G id 2 x
          · rfl
          · exact absurd hc h
        have hy_run : ceAlgA.protocol.run G id 2 y = false := by
          have h := (ceAlgA.mem_outputSet_iff G id y).not.mp hy_not
          cases hc : ceAlgA.protocol.run G id 2 y
          · rfl
          · exact absurd hc h
        obtain ⟨_, hx_deg2, hx_nbr_deg2⟩ := hfalse_char x hx_run
        obtain ⟨_, hy_deg2, _⟩ := hfalse_char y hy_run
        have hn5 : n = 5 := by
          have hle : (Finset.univ.filter (fun w => w ∈ closedBall G 2 v)).card ≤ n := by
            simpa only [Fintype.card_fin] using
              Finset.card_le_univ (Finset.univ.filter (fun w => w ∈ closedBall G 2 v))
          omega
        have hx_nb_card : (G.neighborFinset x).card = 2 := by
          rwa [SimpleGraph.card_neighborFinset_eq_degree]
        have hv_in_x : v ∈ G.neighborFinset x := (G.mem_neighborFinset x v).mpr hvx.symm
        obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp (by
          rw [Finset.card_erase_of_mem hv_in_x, hx_nb_card])
        have hxa : G.Adj x a := by
          have : a ∈ (G.neighborFinset x).erase v := by rw [ha_eq]; simp
          exact (G.mem_neighborFinset x a).mp (Finset.mem_of_mem_erase this)
        have hav : a ≠ v := by
          have : a ∈ (G.neighborFinset x).erase v := by rw [ha_eq]; simp
          exact Finset.ne_of_mem_erase this
        have hax : a ≠ x := hxa.ne.symm
        have hy_nb_card : (G.neighborFinset y).card = 2 := by
          rwa [SimpleGraph.card_neighborFinset_eq_degree]
        have hv_in_y : v ∈ G.neighborFinset y := (G.mem_neighborFinset y v).mpr hvy.symm
        obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp (by
          rw [Finset.card_erase_of_mem hv_in_y, hy_nb_card])
        have hyb : G.Adj y b := by
          have : b ∈ (G.neighborFinset y).erase v := by rw [hb_eq]; simp
          exact (G.mem_neighborFinset y b).mp (Finset.mem_of_mem_erase this)
        have hbv : b ≠ v := by
          have : b ∈ (G.neighborFinset y).erase v := by rw [hb_eq]; simp
          exact Finset.ne_of_mem_erase this
        have hby : b ≠ y := hyb.ne.symm
        have hball_sub : Finset.univ.filter (fun w => w ∈ closedBall G 2 v) ⊆ {v, x, y, a, b} := by
          intro w hw
          have hw2 := mem_closedBall_iff.mp (Finset.mem_filter.mp hw).2
          have hne : G.edist v w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hw2
          obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne
          have hplen : p.length ≤ 2 := Nat.cast_le.mp (hp.symm ▸ hw2)
          cases p with
          | nil => simp
          | @cons _ u₁ _ hvu₁ q =>
            have hu₁ : u₁ = x ∨ u₁ = y := by
              have : u₁ ∈ G.neighborFinset v := (G.mem_neighborFinset v u₁).mpr hvu₁
              rw [hnb_eq] at this; simpa using this
            cases q with
            | nil => rcases hu₁ with rfl | rfl <;> simp
            | @cons _ u₂ _ hu₁₂ q' =>
              cases q' with
              | nil =>
                rcases hu₁ with hu₁x | hu₁y
                · rw [hu₁x] at hu₁₂
                  by_cases hwv : w = v
                  · subst hwv; simp
                  · have : w ∈ (G.neighborFinset x).erase v :=
                      Finset.mem_erase.mpr ⟨hwv, (G.mem_neighborFinset x w).mpr hu₁₂⟩
                    rw [ha_eq, Finset.mem_singleton] at this
                    subst this; simp
                · rw [hu₁y] at hu₁₂
                  by_cases hwv : w = v
                  · subst hwv; simp
                  · have : w ∈ (G.neighborFinset y).erase v :=
                      Finset.mem_erase.mpr ⟨hwv, (G.mem_neighborFinset y w).mpr hu₁₂⟩
                    rw [hb_eq, Finset.mem_singleton] at this
                    subst this; simp
              | cons _ _ => simp only [Walk.length_cons] at hplen; omega
        have hcard5_set : ({v, x, y, a, b} : Finset (Fin n)).card = 5 := by
          have hge : 5 ≤ ({v, x, y, a, b} : Finset (Fin n)).card :=
            hv_ball5 ▸ Finset.card_le_card hball_sub
          have hle : ({v, x, y, a, b} : Finset (Fin n)).card ≤ 5 := by
            calc
              ({v, x, y, a, b} : Finset (Fin n)).card ≤ n := by
                simpa only [Fintype.card_fin] using
                  Finset.card_le_univ ({v, x, y, a, b} : Finset (Fin n))
              _ = 5 := hn5
          omega
        have hdistinct : v ≠ x ∧ v ≠ y ∧ v ≠ a ∧ v ≠ b ∧ x ≠ y ∧ x ≠ a ∧ x ≠ b ∧
            y ≠ a ∧ y ≠ b ∧ a ≠ b := by
          have h5 := hcard5_set
          refine ⟨hvx.ne, hvy.ne, hav.symm, hbv.symm, hxy, hax.symm, ?_, ?_, hby.symm, ?_⟩
          · intro hxb; subst hxb
            have hle : ({v, x, y, a, x} : Finset (Fin n)).card ≤ 4 := by
              rw [show ({v, x, y, a, x} : Finset (Fin n)) = {v, x, y, a} by ext z; simp; tauto]
              exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans
                (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans
                  (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))))
            omega
          · intro hya; subst hya
            have hle : ({v, x, y, y, b} : Finset (Fin n)).card ≤ 4 := by
              rw [show ({v, x, y, y, b} : Finset (Fin n)) = {v, x, y, b} by ext z; simp]
              exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans
                (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans
                  (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))))
            omega
          · intro hab; subst hab
            have hle : ({v, x, y, a, a} : Finset (Fin n)).card ≤ 4 := by
              rw [show ({v, x, y, a, a} : Finset (Fin n)) = {v, x, y, a} by ext z; simp]
              exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans
                (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans
                  (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))))
            omega
        obtain ⟨hvx', hvy', hva', hvb', hxy', hxa', hxb', hya', hyb', hab'⟩ := hdistinct
        have ha_deg2 : G.degree a = 2 := hx_nbr_deg2 a hxa
        have hx_in_a : x ∈ G.neighborFinset a := (G.mem_neighborFinset a x).mpr hxa.symm
        obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp (by
          rw [Finset.card_erase_of_mem hx_in_a, SimpleGraph.card_neighborFinset_eq_degree, ha_deg2])
        have hac : G.Adj a c := (G.mem_neighborFinset a c).mp
          (Finset.mem_of_mem_erase (by rw [hc_eq]; simp))
        have hcx : c ≠ x := Finset.ne_of_mem_erase (by rw [hc_eq]; simp)
        have hca : c ≠ a := hac.ne.symm
        have hcv : c ≠ v := by
          intro h
          rw [h] at hac
          have : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).mpr hac.symm
          rw [hnb_eq] at this
          simp [hxa'.symm, hya'.symm] at this
        have hcy : c ≠ y := by
          intro h
          rw [h] at hac
          have : a ∈ (G.neighborFinset y).erase v :=
            Finset.mem_erase.mpr ⟨hva'.symm, (G.mem_neighborFinset y a).mpr hac.symm⟩
          rw [hb_eq, Finset.mem_singleton] at this
          exact hab' this
        have hfull : ({v, x, y, a, b} : Finset (Fin n)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simp [hcard5_set, hn5])
        have hcb : c = b := by
          have : c ∈ ({v, x, y, a, b} : Finset (Fin n)) := by rw [hfull]; exact Finset.mem_univ c
          simpa [hcv, hcx, hcy, hca] using this
        have hab_adj : G.Adj a b := hcb ▸ hac
        let f5 : Fin 5 → Fin n
          | 0 => v
          | 1 => x
          | 2 => a
          | 3 => b
          | 4 => y
        have hf5_inj : Function.Injective f5 := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp only [f5] at hij ⊢
          all_goals
            first
            | exact absurd hij hvx'
            | exact absurd hij hva'
            | exact absurd hij hvb'
            | exact absurd hij hvy'
            | exact absurd hij hxy'
            | exact absurd hij hxa'
            | exact absurd hij hxb'
            | exact absurd hij hya'
            | exact absurd hij hyb'
            | exact absurd hij hab'
            | exact absurd hij hvx'.symm
            | exact absurd hij hva'.symm
            | exact absurd hij hvb'.symm
            | exact absurd hij hvy'.symm
            | exact absurd hij hxy'.symm
            | exact absurd hij hxa'.symm
            | exact absurd hij hxb'.symm
            | exact absurd hij hya'.symm
            | exact absurd hij hyb'.symm
            | exact absurd hij hab'.symm
        have hf5_bij : Function.Bijective f5 :=
          (Fintype.bijective_iff_injective_and_card f5).mpr ⟨hf5_inj, by simp [hn5]⟩
        have hnot_va : ¬ G.Adj v a := fun h => by
          have : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).mpr h
          rw [hnb_eq] at this; simp [hxa'.symm, hya'.symm] at this
        have hnot_vb : ¬ G.Adj v b := fun h => by
          have : b ∈ G.neighborFinset v := (G.mem_neighborFinset v b).mpr h
          rw [hnb_eq] at this; simp [hxb'.symm, hyb'.symm] at this
        have hnot_xb : ¬ G.Adj x b := fun h => by
          have : b ∈ (G.neighborFinset x).erase v :=
            Finset.mem_erase.mpr ⟨hvb'.symm, (G.mem_neighborFinset x b).mpr h⟩
          rw [ha_eq, Finset.mem_singleton] at this; exact hab'.symm this
        have hnot_xy : ¬ G.Adj x y := fun h => by
          have : y ∈ (G.neighborFinset x).erase v :=
            Finset.mem_erase.mpr ⟨hvy'.symm, (G.mem_neighborFinset x y).mpr h⟩
          rw [ha_eq, Finset.mem_singleton] at this; exact hya' this
        have hnot_ay : ¬ G.Adj a y := fun h => by
          have : a ∈ (G.neighborFinset y).erase v :=
            Finset.mem_erase.mpr ⟨hva'.symm, (G.mem_neighborFinset y a).mpr h.symm⟩
          rw [hb_eq, Finset.mem_singleton] at this; exact hab' this
        let φ : cycleGraph 5 ≃g G :=
          { toEquiv := Equiv.ofBijective f5 hf5_bij
            map_rel_iff' := by
              intro i j
              fin_cases i <;> fin_cases j <;> simp only [Equiv.ofBijective_apply, f5]
              all_goals
                first
                | exact iff_of_true hvx (by decide)
                | exact iff_of_true hvx.symm (by decide)
                | exact iff_of_true hvy (by decide)
                | exact iff_of_true hvy.symm (by decide)
                | exact iff_of_true hxa (by decide)
                | exact iff_of_true hxa.symm (by decide)
                | exact iff_of_true hab_adj (by decide)
                | exact iff_of_true hab_adj.symm (by decide)
                | exact iff_of_true hyb (by decide)
                | exact iff_of_true hyb.symm (by decide)
                | exact iff_of_false G.irrefl (by decide)
                | exact iff_of_false hnot_va (by decide)
                | exact iff_of_false (fun h => hnot_va h.symm) (by decide)
                | exact iff_of_false hnot_vb (by decide)
                | exact iff_of_false (fun h => hnot_vb h.symm) (by decide)
                | exact iff_of_false hnot_xb (by decide)
                | exact iff_of_false (fun h => hnot_xb h.symm) (by decide)
                | exact iff_of_false hnot_xy (by decide)
                | exact iff_of_false (fun h => hnot_xy h.symm) (by decide)
                | exact iff_of_false hnot_ay (by decide)
                | exact iff_of_false (fun h => hnot_ay h.symm) (by decide) }
        exact hnotC5.false φ.symm
    refine ⟨hdom, fun W => ?_⟩
    by_cases hW : W.Nonempty
    · have h1 : 1 ≤ mds G (closedBallSet G 1 W) :=
        one_le_mds_of_nonempty G (hW.mono (subset_closedBallSet G 1 W))
      have hcard : (ceAlgA.outputSet G id ∩ W).ncard ≤ 5 := by
        have hle : (ceAlgA.outputSet G id ∩ W).ncard ≤ n := by
          calc
            (ceAlgA.outputSet G id ∩ W).ncard
                ≤ (Set.univ : Set (Fin n)).ncard :=
              Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
            _ = n := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
        exact le_trans hle hn
      have h1r : (1 : ℝ) ≤ mds G (closedBallSet G 1 W) := by exact_mod_cast h1
      have hcr : ((ceAlgA.outputSet G id ∩ W).ncard : ℝ) ≤ 5 := by exact_mod_cast hcard
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hW
      subst hW
      simp
  · -- `IsControlFunction ceClassD 6 (fun _ => 0)`
    rw [isControlFunction_iff]
    intro n G hmem r _
    obtain ⟨φ⟩ := (ceClassD.mem_iff).mp hmem
    rw [isColorableBounded_iff]
    refine ⟨fun v => φ v, fun i u v _ => ?_⟩
    have huv : u = v := Subtype.ext (φ.injective (u.2.trans v.2.symm))
    subst huv
    simp
  · -- `IsLocallyIn ceClassD ceClassC (0 + 2)`
    rw [isLocallyIn_iff]
    intro n G hmem u
    obtain ⟨φ⟩ := (ceClassD.mem_iff).mp hmem
    have hiso : G.induce (closedBall G 2 u) ≃g
        (cycleGraph 7).induce (closedBall (cycleGraph 7) 2 (φ u)) :=
      { toEquiv :=
          { toFun := fun x => ⟨φ x.1, (iso_mem_closedBall_iff φ).mpr x.2⟩
            invFun := fun y => ⟨φ.symm y.1, by
              have hy := y.2
              rw [← φ.apply_symm_apply y.1] at hy
              exact (iso_mem_closedBall_iff φ).mp hy⟩
            left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
            right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1) }
        map_rel_iff' := by
          intro a b
          change (cycleGraph 7).Adj (φ a.1) (φ b.1) ↔ G.Adj a.1 b.1
          exact φ.map_rel_iff }
    change ceClassC.Contains (G.induce (closedBall G 2 u))
    rw [GraphClass.iso_contains_iff ceClassC hiso]
    let rot : cycleGraph 7 ≃g cycleGraph 7 :=
      { toEquiv := Equiv.subRight (φ u)
        map_rel_iff' := by
          intro a b
          simp [cycleGraph_adj] }
    have hiso0 : (cycleGraph 7).induce (closedBall (cycleGraph 7) 2 (φ u)) ≃g
        (cycleGraph 7).induce (closedBall (cycleGraph 7) 2 (0 : Fin 7)) :=
      { toEquiv :=
          { toFun := fun x => ⟨rot x.1, by
              have h0 : rot (φ u) = 0 := by simp [rot]
              rw [← h0]
              exact (iso_mem_closedBall_iff rot).mpr x.2⟩
            invFun := fun y => ⟨rot.symm y.1, by
              have h0 : rot (φ u) = 0 := by simp [rot]
              have hiff := iso_mem_closedBall_iff rot (r := 2) (v := φ u) (u := rot.symm y.1)
              rw [h0, rot.apply_symm_apply] at hiff
              exact hiff.mp y.2⟩
            left_inv := fun x => Subtype.ext (rot.symm_apply_apply x.1)
            right_inv := fun y => Subtype.ext (rot.apply_symm_apply y.1) }
        map_rel_iff' := by
          intro a b
          change (cycleGraph 7).Adj (rot a.1) (rot b.1) ↔ (cycleGraph 7).Adj a.1 b.1
          exact rot.map_rel_iff }
    rw [GraphClass.iso_contains_iff ceClassC hiso0]
    have hball7 : closedBall (cycleGraph 7) 2 (0 : Fin 7) =
        (({0, 1, 2, 5, 6} : Finset (Fin 7)) : Set (Fin 7)) := by
      ext x
      rw [mem_closedBall_iff, Nat.cast_ofNat, edist_cycleGraph7_zero_le_two_iff]
      simp
    let e := Fintype.equivFin (closedBall (cycleGraph 7) 2 (0 : Fin 7))
    rw [ceClassC.contains_iff]
    refine ⟨Fintype.card (closedBall (cycleGraph 7) 2 (0 : Fin 7)), e,
      (ceClassC.mem_iff).mpr ⟨?_, ?_⟩⟩
    · have hcard : Fintype.card (closedBall (cycleGraph 7) 2 (0 : Fin 7)) = 5 := by
        rw [Fintype.card_of_subtype ({0, 1, 2, 5, 6} : Finset (Fin 7))
          (fun z => by rw [hball7]; simp)]
        decide
      change Fintype.card (closedBall (cycleGraph 7) 2 (0 : Fin 7)) ≤ 5
      omega
    · refine ⟨fun ψ => ?_⟩
      let x2 : closedBall (cycleGraph 7) 2 (0 : Fin 7) := ⟨2, by rw [hball7]; decide⟩
      let y2 : Fin 5 := ψ (e x2)
      have hadj_plus : (cycleGraph 5).Adj y2 (y2 + 1) :=
        (by decide : ∀ x : Fin 5, (cycleGraph 5).Adj x (x + 1)) y2
      have hadj_minus : (cycleGraph 5).Adj y2 (y2 - 1) :=
        (by decide : ∀ x : Fin 5, (cycleGraph 5).Adj x (x - 1)) y2
      have hne_pm : y2 + 1 ≠ y2 - 1 :=
        (by decide : ∀ x : Fin 5, x + 1 ≠ x - 1) y2
      let w₁ := e.symm (ψ.symm (y2 + 1))
      let w₂ := e.symm (ψ.symm (y2 - 1))
      have hw₁_adj : (cycleGraph 7).Adj 2 w₁.1 := by
        have h := ψ.symm.map_rel_iff.mpr hadj_plus
        change (cycleGraph 7).Adj (e.symm (ψ.symm y2)).1 w₁.1 at h
        rw [show ψ.symm y2 = e x2 from ψ.symm_apply_apply (e x2), e.symm_apply_apply] at h
        exact h
      have hw₂_adj : (cycleGraph 7).Adj 2 w₂.1 := by
        have h := ψ.symm.map_rel_iff.mpr hadj_minus
        change (cycleGraph 7).Adj (e.symm (ψ.symm y2)).1 w₂.1 at h
        rw [show ψ.symm y2 = e x2 from ψ.symm_apply_apply (e x2), e.symm_apply_apply] at h
        exact h
      have hw₁_eq : w₁.1 = 1 := by
        have hmem : w₁.1 ∈ ({0, 1, 2, 5, 6} : Finset (Fin 7)) :=
          Finset.mem_coe.mp ((Set.ext_iff.mp hball7 w₁.1).mp w₁.2)
        exact (by decide : ∀ z : Fin 7, (cycleGraph 7).Adj 2 z →
          z ∈ ({0, 1, 2, 5, 6} : Finset (Fin 7)) → z = 1) w₁.1 hw₁_adj hmem
      have hw₂_eq : w₂.1 = 1 := by
        have hmem : w₂.1 ∈ ({0, 1, 2, 5, 6} : Finset (Fin 7)) :=
          Finset.mem_coe.mp ((Set.ext_iff.mp hball7 w₂.1).mp w₂.2)
        exact (by decide : ∀ z : Fin 7, (cycleGraph 7).Adj 2 z →
          z ∈ ({0, 1, 2, 5, 6} : Finset (Fin 7)) → z = 1) w₂.1 hw₂_adj hmem
      have : w₁ = w₂ := Subtype.ext (hw₁_eq.trans hw₂_eq.symm)
      exact hne_pm (ψ.symm.injective (e.symm.injective this))
  · -- `¬ IsApprox ceAlgA ceClassD (5 * (6 + 1))`: on `C₇`, `ceAlgA` outputs `∅`!
    intro happrox
    obtain ⟨hdom, _⟩ := (isApprox_iff.mp happrox) (cycleGraph 7)
      ((ceClassD.mem_iff).mpr ⟨Iso.refl⟩) Fin.val Fin.val_injective
    have hemp : ceAlgA.outputSet (cycleGraph 7) Fin.val = ∅ := by
      ext v
      simp only [Set.mem_empty_iff_false, iff_false]
      rw [ceAlgA.mem_outputSet_iff (cycleGraph 7) Fin.val v]
      dsimp only [ceAlgA]
      rw [BroadcastProtocol.mapOutput_run]
      set b := ballGatherProtocol.run (cycleGraph 7) Fin.val 2 v
      have hb_center : b.center = v.val := by
        dsimp only [b]
        rw [ballGatherProtocol_run, labeledBallGather_run_eq_state]
        exact labeledBallGather_center (cycleGraph 7) (fun x => (x.val, ())) 2 v
      have hball_v : ∀ w : Fin 7, w ∈ closedBall (cycleGraph 7) 2 v ↔
          w = v ∨ w = v + 1 ∨ w = v + 2 ∨ w = v - 2 ∨ w = v - 1 := by
        intro w
        let rot : cycleGraph 7 ≃g cycleGraph 7 :=
          { toEquiv := Equiv.subRight v
            map_rel_iff' := by intro a b; simp [cycleGraph_adj] }
        have h0 : rot v = 0 := by simp [rot]
        have hiff := iso_mem_closedBall_iff rot (r := 2) (v := v) (u := w)
        rw [h0] at hiff
        rw [← hiff, mem_closedBall_iff, Nat.cast_ofNat, edist_cycleGraph7_zero_le_two_iff]
        dsimp only [rot, Equiv.subRight_apply]
        have hdec : ∀ a b : Fin 7, (b - a = 0 ∨ b - a = 1 ∨ b - a = 2 ∨ b - a = 5 ∨ b - a = 6) ↔
            b = a ∨ b = a + 1 ∨ b = a + 2 ∨ b = a - 2 ∨ b = a - 1 := by decide
        exact hdec v w
      have hb_verts : b.verts =
          ({v, v + 1, v + 2, v - 2, v - 1} : Finset (Fin 7)).image Fin.val := by
        ext i
        dsimp only [b]
        rw [ballGatherProtocol_run, labeledBallGather_run_eq_state,
          labeledBallGather_mem_verts_iff, Finset.mem_image]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨w, hw, h⟩ => ⟨w, (hball_v w).mp hw, h⟩,
          fun ⟨w, hw, h⟩ => ⟨w, (hball_v w).mpr hw, h⟩⟩
      have hcard5 : b.verts.card = 5 := by
        rw [hb_verts, Finset.card_image_of_injective _ Fin.val_injective]
        have h5 : ∀ x : Fin 7, ({x, x + 1, x + 2, x - 2, x - 1} : Finset (Fin 7)).card = 5 := by
          decide
        exact h5 v
      have hdeg2 : ∀ w ∈ closedBall (cycleGraph 7) 1 v,
          (b.verts.filter (fun j => b.toGraph.Adj w.val j)).card = 2 := by
        intro w hw
        have himg : b.verts.filter (fun j => b.toGraph.Adj w.val j) =
            ((cycleGraph 7).neighborFinset w).image Fin.val := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_image, SimpleGraph.mem_neighborFinset]
          constructor
          · intro ⟨hjv, hadj⟩
            rw [hb_verts] at hjv
            obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hjv
            dsimp only [b] at hadj
            rw [ballGatherProtocol_run] at hadj
            exact ⟨z, ((labeledBallGather_toGraph_adj_iff (cycleGraph 7) Fin.val_injective
              (fun _ => ()) 1 v w z).mp hadj).1, rfl⟩
          · rintro ⟨z, hwz, rfl⟩
            have hz2 : z ∈ closedBall (cycleGraph 7) 2 v := by
              rw [mem_closedBall_iff]
              calc
                (cycleGraph 7).edist v z ≤
                    (cycleGraph 7).edist v w + (cycleGraph 7).edist w z :=
                  (cycleGraph 7).edist_triangle
                _ ≤ 1 + 1 := add_le_add (mem_closedBall_iff.mp hw)
                  (by rw [edist_eq_one_iff_adj.mpr hwz])
                _ = (2 : ℕ∞) := by decide
            refine ⟨?_, ?_⟩
            · rw [hb_verts]
              exact Finset.mem_image.mpr ⟨z, by
                have := (hball_v z).mp hz2
                simpa using this, rfl⟩
            · dsimp only [b]
              rw [ballGatherProtocol_run]
              exact (labeledBallGather_toGraph_adj_iff (cycleGraph 7) Fin.val_injective
                (fun _ => ()) 1 v w z).mpr ⟨hwz, Or.inl hw⟩
        rw [himg, Finset.card_image_of_injective _ Fin.val_injective,
          SimpleGraph.card_neighborFinset_eq_degree]
        have hdegC7 : ∀ x : Fin 7, (cycleGraph 7).degree x = 2 := by decide
        exact hdegC7 w
      rw [Bool.not_eq_true', Bool.eq_false_iff, not_not, Bool.and_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, hb_center]
      refine ⟨⟨hcard5, hdeg2 v (self_mem_closedBall (cycleGraph 7) 1 v)⟩, fun j hj => ?_⟩
      obtain ⟨hjv, hadj⟩ := Finset.mem_filter.mp hj
      rw [hb_verts] at hjv
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hjv
      have hvw : (cycleGraph 7).Adj v w := by
        dsimp only [b] at hadj
        rw [ballGatherProtocol_run] at hadj
        exact ((labeledBallGather_toGraph_adj_iff (cycleGraph 7) Fin.val_injective
          (fun _ => ()) 1 v v w).mp hadj).1
      exact decide_eq_true
        (hdeg2 w (mem_closedBall_iff.mpr (by rw [edist_eq_one_iff_adj.mpr hvw]; rfl)))
    have h0 := ((dominates_iff (cycleGraph 7)).mp hdom) (Set.mem_univ (0 : Fin 7))
    rw [hemp, closedNbhdSet_eq] at h0
    obtain ⟨x, hx, _⟩ := mem_closedBallSet_iff.mp h0
    exact Set.notMem_empty x hx

end Papers.arxiv_2507_04960
