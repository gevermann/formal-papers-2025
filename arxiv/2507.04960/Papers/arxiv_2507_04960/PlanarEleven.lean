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

public import Papers.arxiv_2507_04960.PlanarElevenPrep
import Mathlib.Tactic

/-!
# Constant-Round `7`-Uniform `(11 + ε)`-Approximation on Planar Graphs (`obs:localplanar`)

This module realizes the bounded-degree planar covering LP and `1`-round exact-`11` rounding from
`PlanarElevenPrep.lean` and `CoveringLP.lean` as a deterministic `C(ε)`-round `LOCAL` algorithm
(`planarElevenAlg`) via `ballGatherProtocol`, proving Observation `obs:localplanar`
(`main.tex:389-391`): for every `ε > 0`, there is a constant-round `7`-uniform
`(11 + ε)`-approximation `LOCAL` algorithm for minimum dominating set on planar graphs.
-/

namespace Papers.arxiv_2507_04960

open SimpleGraph Cslib.Distributed.LocalGraph

public section

/-- Number of ball-gathering radius hops `T` needed so that the local ball simulation agrees with
the global LP output on `closedBall G 1 v`. -/
noncomputable def planarElevenRadius (δ : ℝ) : ℕ :=
  13 + 2 * (lpNumPhases (p11Dcol δ) δ * lpSubsteps (p11Drow δ))

/-- Local decision predicate for `planarElevenAlg` evaluated directly on the gathered finite ball
graph `Gb = b.toGraph.induce (b.verts : Set ℕ)` with vertex IDs `Subtype.val`. -/
private noncomputable def planarElevenDecide (δ : ℝ) (b : LabeledBall Unit) : Prop :=
  if h : b.center ∈ b.verts then
    let Gb : SimpleGraph (b.verts : Set ℕ) := b.toGraph.induce (b.verts : Set ℕ)
    let c := p11C δ
    let M := p11M δ
    let K_S := p11KS δ
    let K_H := p11KH δ
    let x := lpSolve (planarLPMem Gb Subtype.val c M K_S K_H) (p11Dcol δ) (p11Drow δ) δ
    let v₀ : (b.verts : Set ℕ) := ⟨b.center, h⟩
    isPreDom Gb c M K_S K_H v₀ ∨ (1 : ℝ) / 11 ≤ x v₀ ∨
      ∀ w : (b.verts : Set ℕ), Gb.Adj v₀ w → ¬ isPreDom Gb c M K_S K_H w ∧ ¬ (1 : ℝ) / 11 ≤ x w
  else False

/-- Deterministic `C(δ)`-round `LOCAL` algorithm achieving a `2`-uniform (hence `7`-uniform)
`(11 + 28 * δ)`-approximation on planar graphs. -/
noncomputable def planarElevenAlg (δ : ℝ) : LocalMDSAlg where
  State := LabeledBall Unit
  Msg := LabeledBall Unit
  protocol :=
    ballGatherProtocol.mapOutput fun b =>
      let _ := Classical.dec (planarElevenDecide δ b)
      decide (planarElevenDecide δ b)
  rounds := planarElevenRadius δ + 1

/-- Levels 1–8 of the local-ball agreement ladder between `Gb` and `G`. -/
private theorem planarElevenBall_hierarchy {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] {id : V → ℕ} (hid : Function.Injective id)
    (T : ℕ) (v : V) (c M K_S K_H : ℕ) (hMpos : 1 ≤ M) :
    let b := ballGatherProtocol.run G id (T + 1) v
    let Bv := (b.verts : Set ℕ)
    let Gb : SimpleGraph Bv := b.toGraph.induce Bv
    let htoB : ∀ {a : V}, a ∈ closedBall G (T + 1) v → id a ∈ b.verts := fun {a} ha => by
      dsimp only [b]
      rw [ballGatherProtocol_run, labeledBallGather_run_eq_state, labeledBallGather_mem_verts_iff]
      exact ⟨a, ha, rfl⟩
    let φ : (a : V) → a ∈ closedBall G (T + 1) v → Bv := fun a ha => ⟨id a, htoB ha⟩
    (∀ {r : ℕ} (hr : r + 6 ≤ T) (a : V) (ha : a ∈ closedBall G r v),
      isPreDom Gb c M K_S K_H (φ a (closedBall_mono (by omega) v ha)) ↔
        isPreDom G c M K_S K_H a) ∧
    (∀ {r : ℕ} (hr : r + 7 ≤ T) (u : V) (hu : u ∈ closedBall G r v),
      isRemLight Gb c M K_S K_H (φ u (closedBall_mono (by omega) v hu)) ↔
        isRemLight G c M K_S K_H u) ∧
    (∀ {r : ℕ} (hr : r + 8 ≤ T) (a b' : V) (ha : a ∈ closedBall G r v)
      (hb' : b' ∈ closedBall G (T + 1) v),
      isRemHeavyEdge Gb c M K_S K_H (φ a (closedBall_mono (by omega) v ha)) (φ b' hb') ↔
        isRemHeavyEdge G c M K_S K_H a b') ∧
    (∀ {r : ℕ} (hr : r + 10 ≤ T) (a : V) (ha : a ∈ closedBall G r v),
      isLPVar Gb Subtype.val c M K_S K_H (φ a (closedBall_mono (by omega) v ha)) ↔
        isLPVar G id c M K_S K_H a) := by
  classical
  intro b Bv Gb htoB φ
  have hb_eq : b = (labeledBallGatherProtocol Unit).run G (fun w => (id w, ())) (T + 1) v :=
    ballGatherProtocol_run G id (T + 1) v
  have hmem_v : ∀ i : ℕ, i ∈ b.verts ↔ ∃ w ∈ closedBall G (T + 1) v, id w = i := fun i => by
    rw [hb_eq, labeledBallGather_run_eq_state, labeledBallGather_mem_verts_iff]
  have hadj_iff : ∀ a d : V, b.toGraph.Adj (id a) (id d) ↔
      G.Adj a d ∧ (a ∈ closedBall G T v ∨ d ∈ closedBall G T v) := fun a d => by
    rw [hb_eq]
    exact labeledBallGather_toGraph_adj_iff G hid (fun _ => ()) T v a d
  have hpull_id : ∀ y : Bv, ∃ a : V, a ∈ closedBall G (T + 1) v ∧ id a = y.1 := fun y =>
    (hmem_v y.1).mp y.2
  have hpull : ∀ y : Bv, ∃ (a : V) (ha : a ∈ closedBall G (T + 1) v), φ a ha = y := fun y =>
    let ⟨a, ha, h⟩ := hpull_id y; ⟨a, ha, Subtype.ext h⟩
  let ψV : Bv → V := fun y => Classical.choose (hpull_id y)
  have hψV_mem : ∀ y : Bv, ψV y ∈ closedBall G (T + 1) v := fun y =>
    (Classical.choose_spec (hpull_id y)).1
  have hψV_eq : ∀ y : Bv, φ (ψV y) (hψV_mem y) = y := fun y =>
    Subtype.ext (Classical.choose_spec (hpull_id y)).2
  have hψV_φ : ∀ (a : V) (ha : a ∈ closedBall G (T + 1) v), ψV (φ a ha) = a := fun a ha =>
    hid (congrArg Subtype.val (hψV_eq (φ a ha)))
  have hψV_inj : Function.Injective ψV := fun y₁ y₂ heq => by
    rw [← hψV_eq y₁, ← hψV_eq y₂]
    exact Subtype.ext (congrArg id heq)
  have hhe_dist : ∀ {a b' : V}, isHeavyEdge G c M a b' → ∃ u₀ : V, G.Adj a u₀ ∧ G.Adj b' u₀ := by
    intro a b' hab
    have hM' : M ≤ (Finset.univ.filter fun u : V => G.Adj a u ∧ G.Adj b' u ∧
        isUncov1 G c u).card := by convert hab.2.2.2
    obtain ⟨u₀, hu0⟩ := Finset.card_pos.mp (lt_of_lt_of_le hMpos hM')
    obtain ⟨h1, h2, _⟩ := (Finset.mem_filter.mp hu0).2
    exact ⟨u₀, h1, h2⟩
  have hadj_step : ∀ {r : ℕ} {a d : V}, a ∈ closedBall G r v → G.Adj a d →
      d ∈ closedBall G (r + 1) v := by
    intro r a d ha had
    rw [mem_closedBall_iff]
    calc
      G.edist v d ≤ G.edist v a + G.edist a d := G.edist_triangle
      _ ≤ (r : ℕ∞) + 1 := add_le_add (mem_closedBall_iff.mp ha)
          (by rw [edist_eq_one_iff_adj.mpr had])
      _ = ((r + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one]
  have hGb_adj : ∀ {a d : V} (ha : a ∈ closedBall G (T + 1) v) (hd : d ∈ closedBall G (T + 1) v),
      (a ∈ closedBall G T v ∨ d ∈ closedBall G T v) →
        (Gb.Adj (φ a ha) (φ d hd) ↔ G.Adj a d) := by
    intro a d ha hd hball
    change b.toGraph.Adj (id a) (id d) ↔ G.Adj a d
    rw [hadj_iff a d]
    exact ⟨fun h => h.1, fun h => ⟨h, hball⟩⟩
  -- Level 1 (`r + 1 ≤ T`): `isPhase1Dom`.
  have hp1 : ∀ {r : ℕ} (hr : r + 1 ≤ T) (a : V) (ha : a ∈ closedBall G r v),
      isPhase1Dom Gb c (φ a (closedBall_mono (by omega) v ha)) ↔ isPhase1Dom G c a := by
    intro r hr a ha
    have haT : a ∈ closedBall G T v := closedBall_mono (by omega) v ha
    have ha1 : a ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v ha
    rw [isPhase1Dom_iff, isPhase1Dom_iff]
    apply not_congr
    constructor
    · rintro ⟨Y, haY, hYcard, hYdom⟩
      let Yv : Finset V := Finset.univ.filter fun z : V =>
        ∃ hz : z ∈ closedBall G (T + 1) v, φ z hz ∈ Y
      have hcard_le : Yv.card ≤ Y.card := by
        have hsub : Yv.image id ⊆ Y.image Subtype.val := by
          intro i hi
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨hzb, hzY⟩ := (Finset.mem_filter.mp hz).2
          exact Finset.mem_image.mpr ⟨φ z hzb, hzY, rfl⟩
        rw [← Finset.card_image_of_injective Yv hid,
          ← Finset.card_image_of_injective Y Subtype.val_injective]
        exact Finset.card_le_card hsub
      refine ⟨Yv, fun h => haY (by obtain ⟨_, h'⟩ := (Finset.mem_filter.mp h).2; exact h'),
        hcard_le.trans hYcard, fun u hau => ?_⟩
      have huT : u ∈ closedBall G T v := closedBall_mono hr v (hadj_step ha hau)
      have hu1 : u ∈ closedBall G (T + 1) v := closedBall_mono (Nat.le_succ T) v huT
      have hadjB : Gb.Adj (φ a ha1) (φ u hu1) := (hGb_adj ha1 hu1 (Or.inl haT)).mpr hau
      rcases hYdom (φ u hu1) hadjB with huY | ⟨y, hyY, hyu⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1, huY⟩)
      · obtain ⟨z, hz1, rfl⟩ := hpull y
        exact Or.inr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1, hyY⟩,
          (hGb_adj hz1 hu1 (Or.inr huT)).mp hyu⟩
    · rintro ⟨Y, haY, hYcard, hYdom⟩
      let Yb : Finset (b.verts : Set ℕ) :=
        Finset.univ.filter fun y : (b.verts : Set ℕ) => ∃ z ∈ Y, id z = y.1
      have hcard_le : Yb.card ≤ Y.card := by
        have hsub : Yb.image Subtype.val ⊆ Y.image id := by
          intro i hi
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨z, hzY, hzy⟩ := (Finset.mem_filter.mp hy).2
          exact Finset.mem_image.mpr ⟨z, hzY, hzy⟩
        rw [← Finset.card_image_of_injective Yb Subtype.val_injective,
          ← Finset.card_image_of_injective Y hid]
        exact Finset.card_le_card hsub
      refine ⟨Yb, fun h => by
        obtain ⟨z, hzY, hza⟩ := (Finset.mem_filter.mp h).2; exact haY (hid hza ▸ hzY),
        hcard_le.trans hYcard, fun ub haub => ?_⟩
      obtain ⟨u, hu1, rfl⟩ := hpull ub
      have hau : G.Adj a u := (hGb_adj ha1 hu1 (Or.inl haT)).mp haub
      have huT : u ∈ closedBall G T v := closedBall_mono hr v (hadj_step ha hau)
      rcases hYdom u hau with huY | ⟨z, hzY, hzu⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huY, rfl⟩)
      · have hz1 : z ∈ closedBall G (T + 1) v := hadj_step huT hzu.symm
        exact Or.inr ⟨φ z hz1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzY, rfl⟩,
          (hGb_adj hz1 hu1 (Or.inr huT)).mpr hzu⟩
  -- Level 2 (`r + 2 ≤ T`): `isUncov1`.
  have hu1 : ∀ {r : ℕ} (hr : r + 2 ≤ T) (u : V) (hu : u ∈ closedBall G r v),
      isUncov1 Gb c (φ u (closedBall_mono (by omega) v hu)) ↔ isUncov1 G c u := by
    intro r hr u hu
    have huT : u ∈ closedBall G T v := closedBall_mono (by omega) v hu
    have hu1 : u ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v hu
    rw [isUncov1_iff, isUncov1_iff]
    rw [hp1 (by omega) u hu]
    refine and_congr Iff.rfl ⟨fun h w huw => ?_, fun h wb huwb => ?_⟩
    · have hw : w ∈ closedBall G (r + 1) v := hadj_step hu huw
      have hw1 : w ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v hw
      exact (hp1 (by omega) w hw).mpr.mt (h (φ w hw1) ((hGb_adj hu1 hw1 (Or.inl huT)).mpr huw))
    · obtain ⟨w, hw1, rfl⟩ := hpull wb
      have huw : G.Adj u w := (hGb_adj hu1 hw1 (Or.inl huT)).mp huwb
      have hw : w ∈ closedBall G (r + 1) v := hadj_step hu huw
      rw [hp1 (by omega) w hw]
      exact h w huw
  -- Level 3 (`r + 3 ≤ T`): `isHeavyEdge` and `inHeavyVert`.
  have hhe : ∀ {r : ℕ} (hr : r + 3 ≤ T) (a b' : V)
      (ha : a ∈ closedBall G r v) (hb' : b' ∈ closedBall G (T + 1) v),
      isHeavyEdge Gb c M (φ a (closedBall_mono (by omega) v ha)) (φ b' hb') ↔
        isHeavyEdge G c M a b' := by
    intro r hr a b' ha hb'
    have haT : a ∈ closedBall G T v := closedBall_mono (by omega) v ha
    have ha1 : a ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v ha
    have hcard_eq : (Finset.univ.filter fun ub : (b.verts : Set ℕ) =>
          Gb.Adj (φ a ha1) ub ∧ Gb.Adj (φ b' hb') ub ∧ isUncov1 Gb c ub).card =
        (Finset.univ.filter fun u : V => G.Adj a u ∧ G.Adj b' u ∧ isUncov1 G c u).card := by
      refine Finset.card_bij (fun ub _ => ψV ub) ?_ ?_ ?_
      · intro ub hub
        obtain ⟨hauB, hbuB, hu1B⟩ := (Finset.mem_filter.mp hub).2
        have hu1v := hψV_mem ub
        have hφu := hψV_eq ub
        rw [← hφu] at hauB hbuB hu1B
        have hau : G.Adj a (ψV ub) := (hGb_adj ha1 hu1v (Or.inl haT)).mp hauB
        have hu_r1 : ψV ub ∈ closedBall G (r + 1) v := hadj_step ha hau
        have huT : ψV ub ∈ closedBall G T v := closedBall_mono (by omega) v hu_r1
        have hbu : G.Adj b' (ψV ub) := (hGb_adj hb' hu1v (Or.inr huT)).mp hbuB
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hau, hbu,
          (hu1 (by omega) (ψV ub) hu_r1).mp hu1B⟩
      · intro ub₁ _ ub₂ _ heq
        exact hψV_inj heq
      · intro u hu
        obtain ⟨hau, hbu, hu1G⟩ := (Finset.mem_filter.mp hu).2
        have hu_r1 : u ∈ closedBall G (r + 1) v := hadj_step ha hau
        have huT : u ∈ closedBall G T v := closedBall_mono (by omega) v hu_r1
        have hu1v : u ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v hu_r1
        exact ⟨φ u hu1v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hGb_adj ha1 hu1v (Or.inl haT)).mpr hau,
          (hGb_adj hb' hu1v (Or.inr huT)).mpr hbu,
          (hu1 (by omega) u hu_r1).mpr hu1G⟩, hψV_φ u hu1v⟩
    rw [isHeavyEdge_iff, isHeavyEdge_iff]
    constructor
    · rintro ⟨hneB, hnaB, hnbB, hMcard⟩
      have hM' : M ≤ (Finset.univ.filter fun u : V => G.Adj a u ∧ G.Adj b' u ∧
        isUncov1 G c u).card := by
        rw [← hcard_eq]; convert hMcard
      obtain ⟨u₀, hu0⟩ := Finset.card_pos.mp (lt_of_lt_of_le hMpos hM')
      obtain ⟨hau0, hbu0, _⟩ := (Finset.mem_filter.mp hu0).2
      have hb_r2 : b' ∈ closedBall G (r + 2) v := hadj_step (hadj_step ha hau0) hbu0.symm
      refine ⟨fun h => hneB (Subtype.ext (congrArg id h)),
        (hp1 (by omega) a ha).mpr.mt hnaB, (hp1 (by omega) b' hb_r2).mpr.mt hnbB, by convert hM'⟩
    · rintro ⟨hne, hna, hnb, hMcard⟩
      have hM' : M ≤ (Finset.univ.filter fun u : V => G.Adj a u ∧ G.Adj b' u ∧
        isUncov1 G c u).card := by
        convert hMcard
      obtain ⟨u₀, hu0⟩ := Finset.card_pos.mp (lt_of_lt_of_le hMpos hM')
      obtain ⟨hau0, hbu0, _⟩ := (Finset.mem_filter.mp hu0).2
      have hb_r2 : b' ∈ closedBall G (r + 2) v := hadj_step (hadj_step ha hau0) hbu0.symm
      refine ⟨fun h => hne (hid (congrArg Subtype.val h)),
        (hp1 (by omega) a ha).mp.mt hna, (hp1 (by omega) b' hb_r2).mp.mt hnb, ?_⟩
      have hM'' : M ≤ (Finset.univ.filter fun ub : (b.verts : Set ℕ) =>
          Gb.Adj (φ a ha1) ub ∧ Gb.Adj (φ b' hb') ub ∧ isUncov1 Gb c ub).card := by
        rwa [hcard_eq]
      convert hM''
  have hhv : ∀ {r : ℕ} (hr : r + 3 ≤ T) (a : V) (ha : a ∈ closedBall G r v),
      inHeavyVert Gb c M (φ a (closedBall_mono (by omega) v ha)) ↔ inHeavyVert G c M a := by
    intro r hr a ha
    constructor
    · rintro ⟨yb, hyb⟩
      obtain ⟨b', hb'1, rfl⟩ := hpull yb
      exact ⟨b', (hhe hr a b' ha hb'1).mp hyb⟩
    · rintro ⟨b', hab'⟩
      obtain ⟨u₀, hau0, hbu0⟩ := hhe_dist hab'
      have hb'1 : b' ∈ closedBall G (T + 1) v :=
        closedBall_mono (by omega) v (hadj_step (hadj_step ha hau0) hbu0.symm)
      exact ⟨φ b' hb'1, (hhe hr a b' ha hb'1).mpr hab'⟩
  -- Level 4 (`r + 4 ≤ T`): `isLightUncov` and `isBigHeavy`.
  have hlu : ∀ {r : ℕ} (hr : r + 4 ≤ T) (u : V) (hu : u ∈ closedBall G r v),
      isLightUncov Gb c M (φ u (closedBall_mono (by omega) v hu)) ↔ isLightUncov G c M u := by
    intro r hr u hu
    have huT : u ∈ closedBall G T v := closedBall_mono (by omega) v hu
    have hu1v : u ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v hu
    rw [isLightUncov_iff, isLightUncov_iff]
    rw [hu1 (by omega) u hu]
    apply and_congr Iff.rfl; apply not_congr
    constructor
    · rintro ⟨ab, bb, hab, haub, hbub⟩
      obtain ⟨a, ha1, rfl⟩ := hpull ab
      obtain ⟨b', hb'1, rfl⟩ := hpull bb
      have hau : G.Adj a u := (hGb_adj ha1 hu1v (Or.inr huT)).mp haub
      have hbu : G.Adj b' u := (hGb_adj hb'1 hu1v (Or.inr huT)).mp hbub
      have ha_r1 : a ∈ closedBall G (r + 1) v := hadj_step hu hau.symm
      exact ⟨a, b', (hhe (by omega) a b' ha_r1 hb'1).mp hab, hau, hbu⟩
    · rintro ⟨a, b', hab, hau, hbu⟩
      have ha_r1 : a ∈ closedBall G (r + 1) v := hadj_step hu hau.symm
      have ha1 : a ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v ha_r1
      have hb'1 : b' ∈ closedBall G (T + 1) v :=
        closedBall_mono (by omega) v (hadj_step hu hbu.symm)
      exact ⟨φ a ha1, φ b' hb'1, (hhe (by omega) a b' ha_r1 hb'1).mpr hab,
        (hGb_adj ha1 hu1v (Or.inr huT)).mpr hau, (hGb_adj hb'1 hu1v (Or.inr huT)).mpr hbu⟩
  have hbh : ∀ {r : ℕ} (hr : r + 4 ≤ T) (u : V) (hu : u ∈ closedBall G r v),
      isBigHeavy Gb c M K_H (φ u (closedBall_mono (by omega) v hu)) ↔ isBigHeavy G c M K_H u := by
    intro r hr u hu
    have huT : u ∈ closedBall G T v := closedBall_mono (by omega) v hu
    have hu1v : u ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v hu
    rw [isBigHeavy_iff, isBigHeavy_iff]
    rw [hlu hr u hu]
    refine and_congr Iff.rfl ?_
    have hcard : (Finset.univ.filter fun ab : Bv =>
          Gb.Adj (φ u hu1v) ab ∧ inHeavyVert Gb c M ab).card =
        (Finset.univ.filter fun a : V => G.Adj u a ∧ inHeavyVert G c M a).card := by
      refine Finset.card_bij (fun ab _ => ψV ab) ?_ ?_ ?_
      · intro ab hab
        obtain ⟨huab, haH⟩ := (Finset.mem_filter.mp hab).2
        have ha1 := hψV_mem ab
        have hφa := hψV_eq ab
        rw [← hφa] at huab haH
        have hua : G.Adj u (ψV ab) := (hGb_adj hu1v ha1 (Or.inl huT)).mp huab
        have ha_r1 : ψV ab ∈ closedBall G (r + 1) v := hadj_step hu hua
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua, (hhv (by omega) (ψV ab) ha_r1).mp haH⟩
      · intro ab₁ _ ab₂ _ heq
        exact hψV_inj heq
      · intro a ha
        obtain ⟨hua, haH⟩ := (Finset.mem_filter.mp ha).2
        have ha_r1 : a ∈ closedBall G (r + 1) v := hadj_step hu hua
        have ha1 : a ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v ha_r1
        exact ⟨φ a ha1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hGb_adj hu1v ha1 (Or.inl huT)).mpr hua, (hhv (by omega) a ha_r1).mpr haH⟩,
          hψV_φ a ha1⟩
    constructor
    · intro hK
      have hK' : K_H ≤ (Finset.univ.filter fun ab : Bv =>
          Gb.Adj (φ u hu1v) ab ∧ inHeavyVert Gb c M ab).card := by convert hK
      have hK'' : K_H ≤ (Finset.univ.filter fun a : V => G.Adj u a ∧ inHeavyVert G c M a).card :=
        hcard ▸ hK'
      convert hK''
    · intro hK
      have hK' : K_H ≤ (Finset.univ.filter fun a : V => G.Adj u a ∧ inHeavyVert G c M a).card := by
        convert hK
      have hK'' : K_H ≤ (Finset.univ.filter fun ab : Bv =>
          Gb.Adj (φ u hu1v) ab ∧ inHeavyVert Gb c M ab).card := hcard.symm ▸ hK'
      convert hK''
  -- Level 5 (`r + 6 ≤ T`): `isBigLight` and `isPreDom`.
  have hbl : ∀ {r : ℕ} (hr : r + 6 ≤ T) (u : V) (hu : u ∈ closedBall G r v),
      isBigLight Gb c M K_S (φ u (closedBall_mono (by omega) v hu)) ↔ isBigLight G c M K_S u := by
    intro r hr u hu
    have huT : u ∈ closedBall G T v := closedBall_mono (by omega) v hu
    have hu1v : u ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v hu
    rw [isBigLight_iff, isBigLight_iff]
    rw [hlu (by omega) u hu]
    refine and_congr Iff.rfl ?_
    have hcard : (lightTwoHop Gb c M (φ u hu1v)).card = (lightTwoHop G c M u).card := by
      have hEq1 : lightTwoHop Gb c M (φ u hu1v) =
          Finset.univ.filter fun z : Bv =>
            z ≠ φ u hu1v ∧ isLightUncov Gb c M z ∧
              ∃ wb : Bv, Gb.Adj (φ u hu1v) wb ∧ ¬ isPhase1Dom Gb c wb ∧
                (z = wb ∨ Gb.Adj wb z) := by
        ext z; rw [mem_lightTwoHop_iff, Finset.mem_filter]
        exact (and_iff_right (Finset.mem_univ _)).symm
      have hEq2 : lightTwoHop G c M u =
          Finset.univ.filter fun z : V =>
            z ≠ u ∧ isLightUncov G c M z ∧
              ∃ w : V, G.Adj u w ∧ ¬ isPhase1Dom G c w ∧ (z = w ∨ G.Adj w z) := by
        ext z; rw [mem_lightTwoHop_iff, Finset.mem_filter]
        exact (and_iff_right (Finset.mem_univ _)).symm
      rw [hEq1, hEq2]
      refine Finset.card_bij (fun zb _ => ψV zb) ?_ ?_ ?_
      · intro zb hzb
        obtain ⟨hne, hzL, vb, huvB, hvnp1, hzvB⟩ := (Finset.mem_filter.mp hzb).2
        have hz1 := hψV_mem zb
        have hφz := hψV_eq zb
        obtain ⟨w, hw1, rfl⟩ := hpull vb
        rw [← hφz] at hne hzL hzvB
        have huw : G.Adj u w := (hGb_adj hu1v hw1 (Or.inl huT)).mp huvB
        have hw_r1 : w ∈ closedBall G (r + 1) v := hadj_step hu huw
        have hwT : w ∈ closedBall G T v := closedBall_mono (by omega) v hw_r1
        have hzw : ψV zb = w ∨ G.Adj w (ψV zb) := by
          rcases hzvB with h | h
          · exact Or.inl (hid (congrArg Subtype.val h))
          · exact Or.inr ((hGb_adj hw1 hz1 (Or.inl hwT)).mp h)
        have hz_r2 : ψV zb ∈ closedBall G (r + 2) v := by
          rcases hzw with h | hwz
          · rw [h]; exact closedBall_mono (by omega) v hw_r1
          · exact hadj_step hw_r1 hwz
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => hne (Subtype.ext (congrArg id h)),
          (hlu (by omega) (ψV zb) hz_r2).mp hzL,
          w, huw, (hp1 (by omega) w hw_r1).mpr.mt hvnp1, hzw⟩
      · intro zb₁ _ zb₂ _ heq
        exact hψV_inj heq
      · intro z hz
        obtain ⟨hne, hzL, w, huw, hwnp1, hzw⟩ := (Finset.mem_filter.mp hz).2
        have hw_r1 : w ∈ closedBall G (r + 1) v := hadj_step hu huw
        have hwT : w ∈ closedBall G T v := closedBall_mono (by omega) v hw_r1
        have hw1 : w ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v hw_r1
        have hz_r2 : z ∈ closedBall G (r + 2) v := by
          rcases hzw with rfl | hwz
          · exact closedBall_mono (by omega) v hw_r1
          · exact hadj_step hw_r1 hwz
        have hz1 : z ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v hz_r2
        refine ⟨φ z hz1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => hne (hid (congrArg Subtype.val h)),
          (hlu (by omega) z hz_r2).mpr hzL,
          φ w hw1, (hGb_adj hu1v hw1 (Or.inl huT)).mpr huw,
          (hp1 (by omega) w hw_r1).mp.mt hwnp1, ?_⟩, hψV_φ z hz1⟩
        rcases hzw with rfl | hwz
        · exact Or.inl rfl
        · exact Or.inr ((hGb_adj hw1 hz1 (Or.inl hwT)).mpr hwz)
    rw [hcard]
  have hpre : ∀ {r : ℕ} (hr : r + 6 ≤ T) (a : V) (ha : a ∈ closedBall G r v),
      isPreDom Gb c M K_S K_H (φ a (closedBall_mono (by omega) v ha)) ↔
        isPreDom G c M K_S K_H a := by
    intro r hr a ha
    rw [isPreDom_iff, isPreDom_iff]
    rw [hp1 (by omega) a ha, hbl hr a ha, hbh (by omega) a ha]
  -- Level 6 (`r + 7 ≤ T`): `isRemLight`.
  have hrl : ∀ {r : ℕ} (hr : r + 7 ≤ T) (u : V) (hu : u ∈ closedBall G r v),
      isRemLight Gb c M K_S K_H (φ u (closedBall_mono (by omega) v hu)) ↔
        isRemLight G c M K_S K_H u := by
    intro r hr u hu
    have huT : u ∈ closedBall G T v := closedBall_mono (by omega) v hu
    have hu1v : u ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v hu
    rw [isRemLight_iff, isRemLight_iff]
    rw [hlu (by omega) u hu, hpre (by omega) u hu]
    refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h w huw => ?_, fun h wb huwb => ?_⟩)
    · have hw : w ∈ closedBall G (r + 1) v := hadj_step hu huw
      have hw1 : w ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v hw
      exact (hpre (by omega) w hw).mpr.mt (h (φ w hw1) ((hGb_adj hu1v hw1 (Or.inl huT)).mpr huw))
    · obtain ⟨w, hw1, rfl⟩ := hpull wb
      have huw : G.Adj u w := (hGb_adj hu1v hw1 (Or.inl huT)).mp huwb
      have hw : w ∈ closedBall G (r + 1) v := hadj_step hu huw
      rw [hpre (by omega) w hw]
      exact h w huw
  -- Level 7 (`r + 8 ≤ T`): `isRemHeavyEdge` and `inRemHeavyVert`.
  have hrhe : ∀ {r : ℕ} (hr : r + 8 ≤ T) (a b' : V)
      (ha : a ∈ closedBall G r v) (hb' : b' ∈ closedBall G (T + 1) v),
      isRemHeavyEdge Gb c M K_S K_H (φ a (closedBall_mono (by omega) v ha)) (φ b' hb') ↔
        isRemHeavyEdge G c M K_S K_H a b' := by
    intro r hr a b' ha hb'
    rw [isRemHeavyEdge_iff, isRemHeavyEdge_iff]
    constructor
    · rintro ⟨hH, hna, hnb⟩
      have hHG : isHeavyEdge G c M a b' := (hhe (by omega) a b' ha hb').mp hH
      obtain ⟨u₀, hau0, hbu0⟩ := hhe_dist hHG
      have hb_r2 : b' ∈ closedBall G (r + 2) v := hadj_step (hadj_step ha hau0) hbu0.symm
      exact ⟨hHG, (hpre (by omega) a ha).mpr.mt hna, (hpre (by omega) b' hb_r2).mpr.mt hnb⟩
    · rintro ⟨hHG, hna, hnb⟩
      obtain ⟨u₀, hau0, hbu0⟩ := hhe_dist hHG
      have hb_r2 : b' ∈ closedBall G (r + 2) v := hadj_step (hadj_step ha hau0) hbu0.symm
      exact ⟨(hhe (by omega) a b' ha hb').mpr hHG,
        (hpre (by omega) a ha).mp.mt hna, (hpre (by omega) b' hb_r2).mp.mt hnb⟩
  have hrhv : ∀ {r : ℕ} (hr : r + 8 ≤ T) (a : V) (ha : a ∈ closedBall G r v),
      inRemHeavyVert Gb c M K_S K_H (φ a (closedBall_mono (by omega) v ha)) ↔
        inRemHeavyVert G c M K_S K_H a := by
    intro r hr a ha
    constructor
    · rintro ⟨yb, hyb⟩
      obtain ⟨b', hb'1, rfl⟩ := hpull yb
      exact ⟨b', (hrhe hr a b' ha hb'1).mp hyb⟩
    · rintro ⟨b', hab'⟩
      obtain ⟨u₀, hau0, hbu0⟩ := hhe_dist hab'.1
      have hb'1 : b' ∈ closedBall G (T + 1) v :=
        closedBall_mono (by omega) v (hadj_step (hadj_step ha hau0) hbu0.symm)
      exact ⟨φ b' hb'1, (hrhe hr a b' ha hb'1).mpr hab'⟩
  -- Level 8 (`r + 10 ≤ T`): `isCanonVar` and `isLPVar`.
  have hcanon' : ∀ {r : ℕ} (hr : r + 10 ≤ T) (a : V) (ha : a ∈ closedBall G r v),
      isCanonVar Gb Subtype.val c M K_S K_H (φ a (closedBall_mono (by omega) v ha)) ↔
        isCanonVar G id c M K_S K_H a := by
    intro r hr a ha
    have haT : a ∈ closedBall G T v := closedBall_mono (by omega) v ha
    have ha1 : a ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v ha
    have hnb_eq : ∀ {r' : ℕ} (hr' : r' + 8 ≤ T) (x : V) (hx : x ∈ closedBall G r' v)
        (x' : V) (hx' : x' ∈ closedBall G r' v),
        (∀ ub : (b.verts : Set ℕ), isRemLight Gb c M K_S K_H ub →
          ((ub = φ x' (closedBall_mono (by omega) v hx') ∨
              Gb.Adj (φ x' (closedBall_mono (by omega) v hx')) ub) ↔
            (ub = φ x (closedBall_mono (by omega) v hx) ∨
              Gb.Adj (φ x (closedBall_mono (by omega) v hx)) ub))) ↔
        (∀ u : V, isRemLight G c M K_S K_H u →
          ((u = x' ∨ G.Adj x' u) ↔ (u = x ∨ G.Adj x u))) := by
      intro r' hr' x hx x' hx'
      have hxT : x ∈ closedBall G T v := closedBall_mono (by omega) v hx
      have hx'T : x' ∈ closedBall G T v := closedBall_mono (by omega) v hx'
      have hx1 : x ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v hx
      have hx'1 : x' ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v hx'
      constructor
      · intro h u huR
        constructor
        · intro hu'
          have hu_r1 : u ∈ closedBall G (r' + 1) v := by
            rcases hu' with rfl | hadj
            · exact closedBall_mono (by omega) v hx'
            · exact hadj_step hx' hadj
          have hu1v : u ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v hu_r1
          have hL : φ u hu1v = φ x' hx'1 ∨ Gb.Adj (φ x' hx'1) (φ u hu1v) := by
            rcases hu' with rfl | hadj
            · exact Or.inl rfl
            · exact Or.inr ((hGb_adj hx'1 hu1v (Or.inl hx'T)).mpr hadj)
          rcases (h (φ u hu1v) ((hrl (by omega) u hu_r1).mpr huR)).mp hL with heq | hadj
          · exact Or.inl (hid (congrArg Subtype.val heq))
          · exact Or.inr ((hGb_adj hx1 hu1v (Or.inl hxT)).mp hadj)
        · intro hu_x
          have hu_r1 : u ∈ closedBall G (r' + 1) v := by
            rcases hu_x with rfl | hadj
            · exact closedBall_mono (by omega) v hx
            · exact hadj_step hx hadj
          have hu1v : u ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v hu_r1
          have hR : φ u hu1v = φ x hx1 ∨ Gb.Adj (φ x hx1) (φ u hu1v) := by
            rcases hu_x with rfl | hadj
            · exact Or.inl rfl
            · exact Or.inr ((hGb_adj hx1 hu1v (Or.inl hxT)).mpr hadj)
          rcases (h (φ u hu1v) ((hrl (by omega) u hu_r1).mpr huR)).mpr hR with heq | hadj
          · exact Or.inl (hid (congrArg Subtype.val heq))
          · exact Or.inr ((hGb_adj hx'1 hu1v (Or.inl hx'T)).mp hadj)
      · intro h ub hubR
        obtain ⟨u, hu1v, rfl⟩ := hpull ub
        constructor
        · intro hL
          have hu' : u = x' ∨ G.Adj x' u := by
            rcases hL with heq | hadj
            · exact Or.inl (hid (congrArg Subtype.val heq))
            · exact Or.inr ((hGb_adj hx'1 hu1v (Or.inl hx'T)).mp hadj)
          have hu_r1 : u ∈ closedBall G (r' + 1) v := by
            rcases hu' with rfl | hadj
            · exact closedBall_mono (by omega) v hx'
            · exact hadj_step hx' hadj
          rcases (h u ((hrl (by omega) u hu_r1).mp hubR)).mp hu' with rfl | hadj
          · exact Or.inl rfl
          · exact Or.inr ((hGb_adj hx1 hu1v (Or.inl hxT)).mpr hadj)
        · intro hR
          have hu_x : u = x ∨ G.Adj x u := by
            rcases hR with heq | hadj
            · exact Or.inl (hid (congrArg Subtype.val heq))
            · exact Or.inr ((hGb_adj hx1 hu1v (Or.inl hxT)).mp hadj)
          have hu_r1 : u ∈ closedBall G (r' + 1) v := by
            rcases hu_x with rfl | hadj
            · exact closedBall_mono (by omega) v hx
            · exact hadj_step hx hadj
          rcases (h u ((hrl (by omega) u hu_r1).mp hubR)).mpr hu_x with rfl | hadj
          · exact Or.inl rfl
          · exact Or.inr ((hGb_adj hx'1 hu1v (Or.inl hx'T)).mpr hadj)
    constructor
    · rintro ⟨hnaB, ⟨ub, haub, hubR⟩, hminB⟩
      obtain ⟨u, hu1v, rfl⟩ := hpull ub
      have hau : u = a ∨ G.Adj a u := by
        rcases haub with h | h
        · exact Or.inl (hid (congrArg Subtype.val h))
        · exact Or.inr ((hGb_adj ha1 hu1v (Or.inl haT)).mp h)
      have hu_r1 : u ∈ closedBall G (r + 1) v := by
        rcases hau with rfl | hadj
        · exact closedBall_mono (by omega) v ha
        · exact hadj_step ha hadj
      have huR : isRemLight G c M K_S K_H u := (hrl (by omega) u hu_r1).mp hubR
      refine ⟨(hpre (by omega) a ha).mpr.mt hnaB, ⟨u, hau, huR⟩, fun a' ha' hiff => ?_⟩
      have ha'u : u = a' ∨ G.Adj a' u := (hiff u huR).mpr hau
      have ha'_r2 : a' ∈ closedBall G (r + 2) v := by
        rcases ha'u with rfl | hadj
        · exact closedBall_mono (by omega) v hu_r1
        · exact hadj_step hu_r1 hadj.symm
      have ha_r2 : a ∈ closedBall G (r + 2) v := closedBall_mono (by omega) v ha
      have ha'1 : a' ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v ha'_r2
      exact hminB (φ a' ha'1) ((hpre (by omega) a' ha'_r2).mp.mt ha')
        ((hnb_eq (by omega) a ha_r2 a' ha'_r2).mpr hiff)
    · rintro ⟨hna, ⟨u, hau, huR⟩, hmin⟩
      have hu_r1 : u ∈ closedBall G (r + 1) v := by
        rcases hau with rfl | hadj
        · exact closedBall_mono (by omega) v ha
        · exact hadj_step ha hadj
      have huT : u ∈ closedBall G T v := closedBall_mono (by omega) v hu_r1
      have hu1v : u ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v hu_r1
      have haub : φ u hu1v = φ a ha1 ∨ Gb.Adj (φ a ha1) (φ u hu1v) := by
        rcases hau with rfl | hadj
        · exact Or.inl rfl
        · exact Or.inr ((hGb_adj ha1 hu1v (Or.inl haT)).mpr hadj)
      have hubR : isRemLight Gb c M K_S K_H (φ u hu1v) := (hrl (by omega) u hu_r1).mpr huR
      refine ⟨(hpre (by omega) a ha).mp.mt hna, ⟨φ u hu1v, haub, hubR⟩, fun ab' hab' hiffB => ?_⟩
      obtain ⟨a', ha'1, rfl⟩ := hpull ab'
      have ha'uB : φ u hu1v = φ a' ha'1 ∨ Gb.Adj (φ a' ha'1) (φ u hu1v) :=
        (hiffB (φ u hu1v) hubR).mpr haub
      have ha'u : u = a' ∨ G.Adj a' u := by
        rcases ha'uB with h | h
        · exact Or.inl (hid (congrArg Subtype.val h))
        · exact Or.inr ((hGb_adj ha'1 hu1v (Or.inr huT)).mp h)
      have ha'_r2 : a' ∈ closedBall G (r + 2) v := by
        rcases ha'u with rfl | hadj
        · exact closedBall_mono (by omega) v hu_r1
        · exact hadj_step hu_r1 hadj.symm
      have ha_r2 : a ∈ closedBall G (r + 2) v := closedBall_mono (by omega) v ha
      exact hmin a' ((hpre (by omega) a' ha'_r2).mpr.mt hab')
        ((hnb_eq (by omega) a ha_r2 a' ha'_r2).mp hiffB)
  have hlpVar : ∀ {r : ℕ} (hr : r + 10 ≤ T) (a : V) (ha : a ∈ closedBall G r v),
      isLPVar Gb Subtype.val c M K_S K_H (φ a (closedBall_mono (by omega) v ha)) ↔
        isLPVar G id c M K_S K_H a := by
    intro r hr a ha
    rw [isLPVar_iff, isLPVar_iff]
    rw [hcanon' hr a ha, hrhv (by omega) a ha]
  exact ⟨hpre, hrl, hrhe, hlpVar⟩

/-- Exact output characterization of `planarElevenAlg`: on any finite graph `G` with injective
vertex IDs, `planarElevenAlg δ` outputs the exact global set `D_pre ∪ D_hi ∪ U_fin` from
`planarEleven_global_approx_bound`. -/
theorem planarElevenAlg_mem_outputSet_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) {id : V → ℕ} (hid : Function.Injective id)
    (δ : ℝ) (v : V) :
    let c := p11C δ
    let M := p11M δ
    let K_S := p11KS δ
    let K_H := p11KH δ
    let x := lpSolve (planarLPMem G id c M K_S K_H) (p11Dcol δ) (p11Drow δ) δ
    let D_pre : Set V := {u | isPreDom G c M K_S K_H u}
    let D_hi : Set V := {u | (1 : ℝ) / 11 ≤ x u}
    let U_fin : Set V := {u | u ∉ closedNbhdSet G (D_pre ∪ D_hi)}
    v ∈ (planarElevenAlg δ).outputSet G id ↔ v ∈ D_pre ∪ D_hi ∪ U_fin := by
  classical
  intro c M K_S K_H x D_pre D_hi U_fin
  set T := planarElevenRadius δ
  have hMpos : 1 ≤ M := le_trans (by omega : 1 ≤ 3 * c + 1) (p11M_ge_three_c δ)
  rw [(planarElevenAlg δ).mem_outputSet_iff]
  change (ballGatherProtocol.mapOutput fun b =>
    let _ := Classical.dec (planarElevenDecide δ b); decide (planarElevenDecide δ b)).run G id
      (T + 1) v = true ↔ _
  rw [BroadcastProtocol.mapOutput_run, decide_eq_true_iff]
  set b := ballGatherProtocol.run G id (T + 1) v
  have hb_eq : b = (labeledBallGatherProtocol Unit).run G (fun w => (id w, ())) (T + 1) v :=
    ballGatherProtocol_run G id (T + 1) v
  have hcenter : b.center = id v := by
    rw [hb_eq, labeledBallGather_run_eq_state, labeledBallGather_center]
  have hmem_v : ∀ i : ℕ, i ∈ b.verts ↔ ∃ w ∈ closedBall G (T + 1) v, id w = i := fun i => by
    rw [hb_eq, labeledBallGather_run_eq_state, labeledBallGather_mem_verts_iff]
  have hadj_iff : ∀ a d : V, b.toGraph.Adj (id a) (id d) ↔
      G.Adj a d ∧ (a ∈ closedBall G T v ∨ d ∈ closedBall G T v) := fun a d => by
    rw [hb_eq]
    exact labeledBallGather_toGraph_adj_iff G hid (fun _ => ()) T v a d
  let Bv := (b.verts : Set ℕ)
  let Gb : SimpleGraph Bv := b.toGraph.induce Bv
  have htoB : ∀ {a : V}, a ∈ closedBall G (T + 1) v → id a ∈ b.verts := fun {a} ha =>
    (hmem_v (id a)).mpr ⟨a, ha, rfl⟩
  let φ (a : V) (ha : a ∈ closedBall G (T + 1) v) : Bv := ⟨id a, htoB ha⟩
  have hpull_id : ∀ y : Bv, ∃ a : V, a ∈ closedBall G (T + 1) v ∧ id a = y.1 := fun y =>
    (hmem_v y.1).mp y.2
  have hpull : ∀ y : Bv, ∃ (a : V) (ha : a ∈ closedBall G (T + 1) v), φ a ha = y := fun y =>
    let ⟨a, ha, h⟩ := hpull_id y; ⟨a, ha, Subtype.ext h⟩
  let ψV : Bv → V := fun y => Classical.choose (hpull_id y)
  have hψV_mem : ∀ y : Bv, ψV y ∈ closedBall G (T + 1) v := fun y =>
    (Classical.choose_spec (hpull_id y)).1
  have hψV_eq : ∀ y : Bv, φ (ψV y) (hψV_mem y) = y := fun y =>
    Subtype.ext (Classical.choose_spec (hpull_id y)).2
  have hψV_φ : ∀ (a : V) (ha : a ∈ closedBall G (T + 1) v), ψV (φ a ha) = a := fun a ha =>
    hid (congrArg Subtype.val (hψV_eq (φ a ha)))
  have hψV_inj : Function.Injective ψV := fun y₁ y₂ heq => by
    rw [← hψV_eq y₁, ← hψV_eq y₂]
    exact Subtype.ext (congrArg id heq)
  have hhe_dist : ∀ {a b' : V}, isHeavyEdge G c M a b' → ∃ u₀ : V, G.Adj a u₀ ∧ G.Adj b' u₀ := by
    intro a b' hab
    have hM' : M ≤ (Finset.univ.filter fun u : V => G.Adj a u ∧ G.Adj b' u ∧
        isUncov1 G c u).card := by convert hab.2.2.2
    obtain ⟨u₀, hu0⟩ := Finset.card_pos.mp (lt_of_lt_of_le hMpos hM')
    obtain ⟨h1, h2, _⟩ := (Finset.mem_filter.mp hu0).2
    exact ⟨u₀, h1, h2⟩
  have hadj_step : ∀ {r : ℕ} {a d : V}, a ∈ closedBall G r v → G.Adj a d →
      d ∈ closedBall G (r + 1) v := by
    intro r a d ha had
    rw [mem_closedBall_iff]
    calc
      G.edist v d ≤ G.edist v a + G.edist a d := G.edist_triangle
      _ ≤ (r : ℕ∞) + 1 := add_le_add (mem_closedBall_iff.mp ha)
          (by rw [edist_eq_one_iff_adj.mpr had])
      _ = ((r + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one]
  have hGb_adj : ∀ {a d : V} (ha : a ∈ closedBall G (T + 1) v) (hd : d ∈ closedBall G (T + 1) v),
      (a ∈ closedBall G T v ∨ d ∈ closedBall G T v) → (Gb.Adj (φ a ha) (φ d hd) ↔ G.Adj a d) := by
    intro a d ha hd hball
    change b.toGraph.Adj (id a) (id d) ↔ G.Adj a d
    rw [hadj_iff a d]
    exact ⟨fun h => h.1, fun h => ⟨h, hball⟩⟩
  obtain ⟨hpre, hrl, hrhe, hlpVar⟩ := planarElevenBall_hierarchy G hid T v c M K_S K_H hMpos
  -- Level 9: Local LP congruence across all phases and substeps via `lpOneStep_congr`!
  let memG := planarLPMem G id c M K_S K_H
  let memB := planarLPMem Gb Subtype.val c M K_S K_H
  let ψE : Bv ⊕ Sym2 Bv → V ⊕ Sym2 V
    | Sum.inl y => Sum.inl (ψV y)
    | Sum.inr pair => Sum.inr (pair.map ψV)
  have hψE_inj : Function.Injective ψE := by
    rintro (y₁ | p₁) (y₂ | p₂) h
    · exact congrArg Sum.inl (hψV_inj (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sym2.map.injective hψV_inj (Sum.inr.inj h))
  -- Single-step congruence on balls shrinking by `2` hops per step:
  have hstep_congr : ∀ {β stepSize τ : ℝ} {xB : Bv → ℝ} {xG : V → ℝ}
      {r : ℕ} (hr : r + 12 ≤ T),
      (∀ (w : V) (hw : w ∈ closedBall G (r + 2) v),
        xB (φ w (closedBall_mono (by omega) v hw)) = xG w) →
      ∀ (a : V) (ha : a ∈ closedBall G r v),
        lpOneStep memB β stepSize τ xB (φ a (closedBall_mono (by omega) v ha)) =
          lpOneStep memG β stepSize τ xG a := by
    intro β stepSize τ xB xG r hr hx_agree a ha
    have haT : a ∈ closedBall G T v := closedBall_mono (by omega) v ha
    have ha1 : a ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v ha
    have hmem_iff : ∀ (eb : Bv ⊕ Sym2 Bv), memB (φ a ha1) eb ↔ memG a (ψE eb) := by
      rintro (ub | pair)
      · obtain ⟨u, hu1v, rfl⟩ := hpull ub
        change memB (φ a ha1) (Sum.inl (φ u hu1v)) ↔ memG a (Sum.inl (ψV (φ u hu1v)))
        rw [hψV_φ u hu1v]
        dsimp only [memB, memG]
        rw [planarLPMem_inl_iff, planarLPMem_inl_iff]
        rw [hlpVar (by omega) a ha]
        refine and_congr Iff.rfl ?_
        constructor
        · rintro ⟨huRB, hauB⟩
          have hau : u = a ∨ G.Adj a u := by
            rcases hauB with h | h
            · exact Or.inl (hid (congrArg Subtype.val h))
            · exact Or.inr ((hGb_adj ha1 hu1v (Or.inl haT)).mp h)
          have hu_r1 : u ∈ closedBall G (r + 1) v := by
            rcases hau with rfl | hadj
            · exact closedBall_mono (by omega) v ha
            · exact hadj_step ha hadj
          exact ⟨(hrl (by omega) u hu_r1).mp huRB, hau⟩
        · rintro ⟨huR, hau⟩
          have hu_r1 : u ∈ closedBall G (r + 1) v := by
            rcases hau with rfl | hadj
            · exact closedBall_mono (by omega) v ha
            · exact hadj_step ha hadj
          refine ⟨(hrl (by omega) u hu_r1).mpr huR, ?_⟩
          rcases hau with rfl | hadj
          · exact Or.inl rfl
          · exact Or.inr ((hGb_adj ha1 hu1v (Or.inl haT)).mpr hadj)
      · induction pair using Sym2.ind with
        | _ x₁ x₂ =>
          obtain ⟨u₁, hu1v, rfl⟩ := hpull x₁
          obtain ⟨u₂, hu2v, rfl⟩ := hpull x₂
          change memB (φ a ha1) (Sum.inr s(φ u₁ hu1v, φ u₂ hu2v)) ↔
            memG a (Sum.inr s(ψV (φ u₁ hu1v), ψV (φ u₂ hu2v)))
          rw [hψV_φ u₁ hu1v, hψV_φ u₂ hu2v]
          dsimp only [memB, memG]
          rw [planarLPMem_inr_iff, planarLPMem_inr_iff]
          rw [hlpVar (by omega) a ha]
          refine and_congr Iff.rfl ?_
          constructor
          · rintro ⟨a₁b, a₂b, hremB, hpair, haeq⟩
            obtain ⟨a₁, ha1v, rfl⟩ := hpull a₁b
            obtain ⟨a₂, ha2v, rfl⟩ := hpull a₂b
            have hpeq : s(u₁, u₂) = s(a₁, a₂) := by
              rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [hid (congrArg Subtype.val h1), hid (congrArg Subtype.val h2)]
              · rw [hid (congrArg Subtype.val h1), hid (congrArg Subtype.val h2), Sym2.eq_swap]
            rcases haeq with heq | heq
            · have ha1a : a = a₁ := hid (congrArg Subtype.val heq)
              subst ha1a
              exact ⟨a, a₂, (hrhe (by omega) a a₂ ha ha2v).mp hremB, hpeq, Or.inl rfl⟩
            · have ha2a : a = a₂ := hid (congrArg Subtype.val heq)
              subst ha2a
              have hremB' : isRemHeavyEdge Gb c M K_S K_H (φ a ha1) (φ a₁ ha1v) :=
                ⟨⟨hremB.1.1.symm, hremB.1.2.2.1, hremB.1.2.1, by
                  have h1 : M ≤ (Finset.univ.filter fun u : Bv =>
                      Gb.Adj (φ a₁ ha1v) u ∧ Gb.Adj (φ a ha2v) u ∧ isUncov1 Gb c u).card := by
                    convert hremB.1.2.2.2
                  have h2 : M ≤ (Finset.univ.filter fun u : Bv =>
                      Gb.Adj (φ a ha1) u ∧ Gb.Adj (φ a₁ ha1v) u ∧ isUncov1 Gb c u).card :=
                    le_trans h1 (Finset.card_le_card fun u hu => by
                      obtain ⟨ha1u, hau, hu1⟩ := (Finset.mem_filter.mp hu).2
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hau, ha1u, hu1⟩)
                  convert h2⟩,
                  hremB.2.2, hremB.2.1⟩
              exact ⟨a, a₁, (hrhe (by omega) a a₁ ha ha1v).mp hremB',
                hpeq.trans Sym2.eq_swap, Or.inl rfl⟩
          · rintro ⟨a₁, a₂, hremG, hpair, rfl | rfl⟩
            · obtain ⟨u₀, h1, h2⟩ := hhe_dist hremG.1
              have ha2_1 : a₂ ∈ closedBall G (T + 1) v :=
                closedBall_mono (by omega) v (hadj_step (hadj_step ha h1) h2.symm)
              have hpeqB : s(φ u₁ hu1v, φ u₂ hu2v) = s(φ a ha1, φ a₂ ha2_1) := by
                rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rfl
                · exact Sym2.eq_swap
              exact ⟨φ a ha1, φ a₂ ha2_1, (hrhe (by omega) a a₂ ha ha2_1).mpr hremG,
                hpeqB, Or.inl rfl⟩
            · obtain ⟨u₀, h1, h2⟩ := hhe_dist hremG.1
              have ha1_1 : a₁ ∈ closedBall G (T + 1) v :=
                closedBall_mono (by omega) v (hadj_step (hadj_step ha h2) h1.symm)
              have hremG' : isRemHeavyEdge G c M K_S K_H a a₁ :=
                ⟨⟨hremG.1.1.symm, hremG.1.2.2.1, hremG.1.2.1, by
                  have h := hremG.1.2.2.2
                  convert h using 1; apply congrArg Finset.card
                  ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto⟩,
                  hremG.2.2, hremG.2.1⟩
              have hpeqB : s(φ u₁ hu1v, φ u₂ hu2v) = s(φ a ha1, φ a₁ ha1_1) := by
                rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Sym2.eq_swap
                · rfl
              exact ⟨φ a ha1, φ a₁ ha1_1, (hrhe (by omega) a a₁ ha ha1_1).mpr hremG',
                hpeqB, Or.inl rfl⟩
    have hE_surj : ∀ eG : V ⊕ Sym2 V, memG a eG →
        ∃ eB : Bv ⊕ Sym2 Bv, memB (φ a ha1) eB ∧ ψE eB = eG := by
      rintro (u | pair) heG
      · have hau : u = a ∨ G.Adj a u := heG.2.2
        have hu1v : u ∈ closedBall G (T + 1) v := by
          rcases hau with rfl | hadj
          · exact ha1
          · exact closedBall_mono (by omega) v (hadj_step ha hadj)
        have hψ : ψE (Sum.inl (φ u hu1v)) = Sum.inl u := congrArg Sum.inl (hψV_φ u hu1v)
        exact ⟨Sum.inl (φ u hu1v), (hmem_iff _).mpr (hψ.symm ▸ heG), hψ⟩
      · obtain ⟨a₁, a₂, hremG, rfl, rfl | rfl⟩ := heG.2
        · obtain ⟨u₀, h1, h2⟩ := hhe_dist hremG.1
          have ha2_1 : a₂ ∈ closedBall G (T + 1) v :=
            closedBall_mono (by omega) v (hadj_step (hadj_step ha h1) h2.symm)
          have hψ : ψE (Sum.inr s(φ a ha1, φ a₂ ha2_1)) = Sum.inr s(a, a₂) := by
            change Sum.inr s(ψV (φ a ha1), ψV (φ a₂ ha2_1)) = _
            rw [hψV_φ a ha1, hψV_φ a₂ ha2_1]
          exact ⟨Sum.inr s(φ a ha1, φ a₂ ha2_1), (hmem_iff _).mpr (hψ.symm ▸ heG), hψ⟩
        · obtain ⟨u₀, h1, h2⟩ := hhe_dist hremG.1
          have ha1_1 : a₁ ∈ closedBall G (T + 1) v :=
            closedBall_mono (by omega) v (hadj_step (hadj_step ha h2) h1.symm)
          have hψ : ψE (Sum.inr s(φ a₁ ha1_1, φ a ha1)) = Sum.inr s(a₁, a) := by
            change Sum.inr s(ψV (φ a₁ ha1_1), ψV (φ a ha1)) = _
            rw [hψV_φ a₁ ha1_1, hψV_φ a ha1]
          exact ⟨Sum.inr s(φ a₁ ha1_1, φ a ha1), (hmem_iff _).mpr (hψ.symm ▸ heG), hψ⟩
    -- Helper: any `w` sharing an incident constraint `eb` with `a` lies in `closedBall G (r + 2)
    -- v`!
    have hw_ball : ∀ (eb : Bv ⊕ Sym2 Bv),
        memB (φ a ha1) eb → ∀ w : V, memG w (ψE eb) → w ∈ closedBall G (r + 2) v := by
      intro eb heb w hwG
      have haG : memG a (ψE eb) := (hmem_iff eb).mp heb
      cases eb with
      | inl ub =>
        have hu := haG.2.2
        have hw := hwG.2.2
        have hu_r1 : ψV ub ∈ closedBall G (r + 1) v := by
          rcases hu with h | h
          · rw [h]; exact closedBall_mono (by omega) v ha
          · exact hadj_step ha h
        rcases hw with h | h
        · rw [← h]; exact closedBall_mono (by omega) v hu_r1
        · exact hadj_step hu_r1 h.symm
      | inr pair =>
        obtain ⟨a₁, a₂, hrem, hpair, haeq⟩ := haG.2
        obtain ⟨b₁, b₂, _, hpair2, hweq⟩ := hwG.2
        obtain ⟨u₀, h1, h2⟩ := hhe_dist hrem.1
        have hpeq : s(a₁, a₂) = s(b₁, b₂) := hpair.symm.trans hpair2
        have hw_in : w = a₁ ∨ w = a₂ := by
          rcases Sym2.eq_iff.mp hpeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hweq
          · exact hweq.symm
        rcases haeq with rfl | rfl
        · rcases hw_in with rfl | rfl
          · exact closedBall_mono (by omega) v ha
          · exact hadj_step (hadj_step ha h1) h2.symm
        · rcases hw_in with rfl | rfl
          · exact hadj_step (hadj_step ha h2) h1.symm
          · exact closedBall_mono (by omega) v ha
    have hw_mem_iff : ∀ (eb : (b.verts : Set ℕ) ⊕ Sym2 (b.verts : Set ℕ)),
        memB (φ a ha1) eb → ∀ wb : (b.verts : Set ℕ),
          memB wb eb ↔ memG (ψV wb) (ψE eb) := by
      intro eb heb wb
      obtain ⟨w, hw1, rfl⟩ := hpull wb
      rw [hψV_φ w hw1]
      have haG : memG a (ψE eb) := (hmem_iff eb).mp heb
      cases eb with
      | inl ub =>
        obtain ⟨u, hu1v, rfl⟩ := hpull ub
        change memB (φ w hw1) (Sum.inl (φ u hu1v)) ↔ memG w (Sum.inl (ψV (φ u hu1v)))
        rw [hψV_φ u hu1v]
        have hu_r1 : u ∈ closedBall G (r + 1) v := by
          have hau : u = a ∨ G.Adj a u := by
            have := haG.2.2; rwa [show ψV (φ u hu1v) = u from hψV_φ u hu1v] at this
          rcases hau with rfl | hadj
          · exact closedBall_mono (by omega) v ha
          · exact hadj_step ha hadj
        have huT : u ∈ closedBall G T v := closedBall_mono (by omega) v hu_r1
        dsimp only [memB, memG]
        rw [planarLPMem_inl_iff, planarLPMem_inl_iff]
        constructor
        · rintro ⟨hwLP, huRB, hwuB⟩
          have hwu : u = w ∨ G.Adj w u := by
            rcases hwuB with h | h
            · exact Or.inl (hid (congrArg Subtype.val h))
            · exact Or.inr ((hGb_adj hw1 hu1v (Or.inr huT)).mp h)
          have hw_r2 : w ∈ closedBall G (r + 2) v := by
            rcases hwu with rfl | hadj
            · exact closedBall_mono (by omega) v hu_r1
            · exact hadj_step hu_r1 hadj.symm
          exact ⟨(hlpVar (by omega) w hw_r2).mp hwLP, (hrl (by omega) u hu_r1).mp huRB, hwu⟩
        · rintro ⟨hwLP, huR, hwu⟩
          have hw_r2 : w ∈ closedBall G (r + 2) v := by
            rcases hwu with rfl | hadj
            · exact closedBall_mono (by omega) v hu_r1
            · exact hadj_step hu_r1 hadj.symm
          refine ⟨(hlpVar (by omega) w hw_r2).mpr hwLP, (hrl (by omega) u hu_r1).mpr huR, ?_⟩
          rcases hwu with rfl | hadj
          · exact Or.inl rfl
          · exact Or.inr ((hGb_adj hw1 hu1v (Or.inr huT)).mpr hadj)
      | inr pair =>
        induction pair using Sym2.ind with
        | _ x₁ x₂ =>
          obtain ⟨u₁, hu1v, rfl⟩ := hpull x₁
          obtain ⟨u₂, hu2v, rfl⟩ := hpull x₂
          change memB (φ w hw1) (Sum.inr s(φ u₁ hu1v, φ u₂ hu2v)) ↔
            memG w (Sum.inr s(ψV (φ u₁ hu1v), ψV (φ u₂ hu2v)))
          rw [hψV_φ u₁ hu1v, hψV_φ u₂ hu2v]
          have hpairG : ∃ a₁ a₂ : V, isRemHeavyEdge G c M K_S K_H a₁ a₂ ∧
              s(u₁, u₂) = s(a₁, a₂) ∧ (a = a₁ ∨ a = a₂) := by
            have := haG.2
            change ∃ a₁ a₂, isRemHeavyEdge G c M K_S K_H a₁ a₂ ∧
              s(ψV (φ u₁ hu1v), ψV (φ u₂ hu2v)) = s(a₁, a₂) ∧ (a = a₁ ∨ a = a₂) at this
            rwa [hψV_φ u₁ hu1v, hψV_φ u₂ hu2v] at this
          obtain ⟨a₁, a₂, hremG, hpeq, haeq⟩ := hpairG
          have hpairB : ∃ a₁b a₂b, isRemHeavyEdge Gb c M K_S K_H a₁b a₂b ∧
              s(φ u₁ hu1v, φ u₂ hu2v) = s(a₁b, a₂b) := by
            obtain ⟨x, y, hr', hp', _⟩ := heb.2; exact ⟨x, y, hr', hp'⟩
          -- `w` belongs to `{u₁, u₂}` in both directions, and both endpoints are in `closedBall (r
          -- + 2)`!
          constructor
          · rintro ⟨hwLP, b₁, b₂, _, hpb, hweq⟩
            have hwin : w = a₁ ∨ w = a₂ := by
              have hu12 : w = u₁ ∨ w = u₂ := by
                rcases hweq with h | h <;>
                  rcases Sym2.eq_iff.mp hpb with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · left; exact hid (congrArg Subtype.val (h.trans h1.symm))
                · right; exact hid (congrArg Subtype.val (h.trans h2.symm))
                · right; exact hid (congrArg Subtype.val (h.trans h2.symm))
                · left; exact hid (congrArg Subtype.val (h.trans h1.symm))
              rcases Sym2.eq_iff.mp hpeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hu12
              · exact hu12.symm
            have hw_r2 : w ∈ closedBall G (r + 2) v := by
              obtain ⟨u₀, h1, h2⟩ := hhe_dist hremG.1
              rcases haeq with rfl | rfl <;> rcases hwin with rfl | rfl
              · exact closedBall_mono (by omega) v ha
              · exact hadj_step (hadj_step ha h1) h2.symm
              · exact hadj_step (hadj_step ha h2) h1.symm
              · exact closedBall_mono (by omega) v ha
            exact ⟨(hlpVar (by omega) w hw_r2).mp hwLP, a₁, a₂, hremG, hpeq, hwin⟩
          · rintro ⟨hwLP, b₁, b₂, _, hpb, hweq⟩
            have hw_r2 : w ∈ closedBall G (r + 2) v := by
              have hwG' : memG w (ψE (Sum.inr s(φ u₁ hu1v, φ u₂ hu2v))) := by
                change memG w (Sum.inr s(ψV (φ u₁ hu1v), ψV (φ u₂ hu2v)))
                rw [hψV_φ u₁ hu1v, hψV_φ u₂ hu2v]
                exact ⟨hwLP, b₁, b₂, ‹_›, hpb, hweq⟩
              exact hw_ball (Sum.inr s(φ u₁ hu1v, φ u₂ hu2v)) heb w hwG'
            obtain ⟨x, y, hrB, hpB⟩ := hpairB
            have hwinB : φ w hw1 = x ∨ φ w hw1 = y := by
              have hu12 : w = u₁ ∨ w = u₂ := by
                rcases Sym2.eq_iff.mp hpb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hweq
                · exact hweq.symm
              rcases hu12 with rfl | rfl <;>
                rcases Sym2.eq_iff.mp hpB with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl h1
              · exact Or.inr h1
              · exact Or.inr h2
              · exact Or.inl h2
            exact ⟨(hlpVar (by omega) w hw_r2).mpr hwLP, x, y, hrB, hpB, hwinB⟩
    have hcongr := lpOneStep_congr (mem₁ := memB) (mem₂ := memG) (β := β) (stepSize := stepSize)
      (τ := τ) (x₁ := xB) (x₂ := xG) ψV ψE (φ a ha1)
      (fun _ _ _ _ h => hψE_inj h)
      (fun e he => by rw [hψV_φ a ha1]; exact (hmem_iff e).mp he)
      (fun e₂ he₂ => hE_surj e₂ (by rwa [hψV_φ a ha1] at he₂))
      (fun _ _ _ _ _ _ h => hψV_inj h)
      (fun e he w hw => (hw_mem_iff e he w).mp hw)
      (fun e he w₂ hw₂ => by
        have hw_r2 := hw_ball e he w₂ hw₂
        have hw1 : w₂ ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v hw_r2
        exact ⟨φ w₂ hw1, (hw_mem_iff e he (φ w₂ hw1)).mpr (by rwa [hψV_φ w₂ hw1]), hψV_φ w₂ hw1⟩)
      (by rw [hψV_φ a ha1]; exact hx_agree a (closedBall_mono (by omega) v ha))
      (fun e he wb hwb => by
        have hw_r2 := hw_ball e he (ψV wb) ((hw_mem_iff e he wb).mp hwb)
        have hEq : φ (ψV wb) (closedBall_mono (by omega) v hw_r2) = wb := hψV_eq wb
        conv_lhs => rw [← hEq]
        exact hx_agree (ψV wb) hw_r2)
    rwa [hψV_φ a ha1] at hcongr
  -- Induction across phases `k ≤ K` and substeps `s ≤ S`!
  have hphase_eq : ∀ (k : ℕ) (r : ℕ) (hr : r + 2 * (k * lpSubsteps (p11Drow δ)) + 12 ≤ T)
      (a : V) (ha : a ∈ closedBall G r v),
        lpRunPhases memB (p11Dcol δ) (p11Drow δ) δ k (φ a (closedBall_mono (by omega) v ha)) =
          lpRunPhases memG (p11Dcol δ) (p11Drow δ) δ k a := by
    intro k
    induction k with
    | zero => intro _ _ _ _; rw [lpRunPhases_zero, lpRunPhases_zero]
    | succ k ih =>
      intro r hr
      set S := lpSubsteps (p11Drow δ)
      rw [lpRunPhases_succ, lpRunPhases_succ]
      suffices hs : ∀ (s : ℕ) (r' : ℕ) (_ : s ≤ S)
          (hr' : r' + 2 * (k * S + s) + 12 ≤ T)
          (a : V) (ha : a ∈ closedBall G r' v),
            ((lpOneStep memB (lpBetaNat (p11Dcol δ) δ : ℝ)
                (lpEta (p11Dcol δ) δ / (p11Drow δ : ℝ)) (lpTau (p11Dcol δ) δ (k + 1)))^[s]
              (lpRunPhases memB (p11Dcol δ) (p11Drow δ) δ k))
              (φ a (closedBall_mono (by omega) v ha)) =
            ((lpOneStep memG (lpBetaNat (p11Dcol δ) δ : ℝ)
                (lpEta (p11Dcol δ) δ / (p11Drow δ : ℝ)) (lpTau (p11Dcol δ) δ (k + 1)))^[s]
              (lpRunPhases memG (p11Dcol δ) (p11Drow δ) δ k)) a by
        have hmul : (k + 1) * S = k * S + S := by ring
        rw [hmul] at hr
        exact hs S r le_rfl hr
      intro s
      induction s with
      | zero => intro r' _ hr' a ha; exact ih r' (by omega) a ha
      | succ s ihs =>
        intro r' hsle hr' a ha
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hstep_congr (by omega) (fun w hw => ihs (r' + 2) (by omega) (by omega) w hw) a ha
  have hx_eq : ∀ (a : V) (ha : a ∈ closedBall G 1 v),
      lpSolve memB (p11Dcol δ) (p11Drow δ) δ (φ a (closedBall_mono (by omega) v ha)) = x a := by
    intro a ha
    dsimp only [x]
    rw [lpSolve_eq, lpSolve_eq]
    exact hphase_eq (lpNumPhases (p11Dcol δ) δ) 1
      (by dsimp only [T, planarElevenRadius]; omega) a ha
  -- Finally match `planarElevenDecide δ b` with `v ∈ D_pre ∪ D_hi ∪ U_fin`!
  have hv1 : v ∈ closedBall G 1 v := self_mem_closedBall G 1 v
  have hvT : v ∈ closedBall G T v := self_mem_closedBall G T v
  have hv1v : v ∈ closedBall G (T + 1) v := self_mem_closedBall G (T + 1) v
  have hcb : b.center ∈ b.verts := hcenter ▸ htoB hv1v
  unfold planarElevenDecide
  simp only [hcb, ↓reduceDIte]
  have hcenter_eq : (⟨b.center, hcb⟩ : (b.verts : Set ℕ)) = φ v hv1v := Subtype.ext hcenter
  rw [hcenter_eq]
  have hpv : isPreDom Gb c M K_S K_H (φ v hv1v) ↔ isPreDom G c M K_S K_H v :=
    hpre (by dsimp only [T, planarElevenRadius]; omega) v (self_mem_closedBall G 0 v)
  have hxv : lpSolve memB (p11Dcol δ) (p11Drow δ) δ (φ v hv1v) = x v := hx_eq v hv1
  have hall_iff : (∀ wb : (b.verts : Set ℕ), Gb.Adj (φ v hv1v) wb →
        ¬ isPreDom Gb c M K_S K_H wb ∧
          ¬ (1 : ℝ) / 11 ≤ lpSolve memB (p11Dcol δ) (p11Drow δ) δ wb) ↔
      ∀ w : V, G.Adj v w → ¬ isPreDom G c M K_S K_H w ∧ ¬ (1 : ℝ) / 11 ≤ x w := by
    constructor
    · intro h w hvw
      have hw1 : w ∈ closedBall G 1 v := mem_closedBall_iff.mpr
        (by rw [edist_eq_one_iff_adj.mpr hvw, Nat.cast_one])
      have hw1v : w ∈ closedBall G (T + 1) v := closedBall_mono (by omega) v hw1
      have hres := h (φ w hw1v) ((hGb_adj hv1v hw1v (Or.inl hvT)).mpr hvw)
      rwa [hpre (by dsimp only [T, planarElevenRadius]; omega) w hw1, hx_eq w hw1] at hres
    · intro h wb hvwB
      obtain ⟨w, hw1v, rfl⟩ := hpull wb
      have hvw : G.Adj v w := (hGb_adj hv1v hw1v (Or.inl hvT)).mp hvwB
      have hw1 : w ∈ closedBall G 1 v := mem_closedBall_iff.mpr
        (by rw [edist_eq_one_iff_adj.mpr hvw, Nat.cast_one])
      rw [hpre (by dsimp only [T, planarElevenRadius]; omega) w hw1, hx_eq w hw1]
      exact h w hvw
  have hUfin_iff : v ∈ U_fin ↔
      ¬ isPreDom G c M K_S K_H v ∧ ¬ (1 : ℝ) / 11 ≤ x v ∧
        ∀ w : V, G.Adj v w → ¬ isPreDom G c M K_S K_H w ∧ ¬ (1 : ℝ) / 11 ≤ x w := by
    change v ∉ closedNbhdSet G (D_pre ∪ D_hi) ↔ _
    rw [mem_closedNbhdSet_iff]
    simp only [Set.mem_union, not_or, not_exists, not_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, hall⟩
      exact ⟨h1, h2, fun w hvw =>
        ⟨fun hw1 => hall w (Or.inl hw1) hvw.symm, fun hw2 => hall w (Or.inr hw2) hvw.symm⟩⟩
    · rintro ⟨h1, h2, hall⟩
      refine ⟨⟨h1, h2⟩, fun w hw hwv => ?_⟩
      rcases hw with hw1 | hw2
      · exact (hall w hwv.symm).1 hw1
      · exact (hall w hwv.symm).2 hw2
  change (isPreDom Gb c M K_S K_H (φ v hv1v) ∨
      (1 : ℝ) / 11 ≤ lpSolve memB (p11Dcol δ) (p11Drow δ) δ (φ v hv1v) ∨
      ∀ wb : (b.verts : Set ℕ), Gb.Adj (φ v hv1v) wb →
        ¬ isPreDom Gb c M K_S K_H wb ∧
          ¬ (1 : ℝ) / 11 ≤ lpSolve memB (p11Dcol δ) (p11Drow δ) δ wb) ↔
    (v ∈ D_pre ∨ v ∈ D_hi) ∨ v ∈ U_fin
  rw [hpv, hxv, hall_iff, hUfin_iff]
  change (isPreDom G c M K_S K_H v ∨ (1 : ℝ) / 11 ≤ x v ∨
      ∀ w : V, G.Adj v w → ¬ isPreDom G c M K_S K_H w ∧ ¬ (1 : ℝ) / 11 ≤ x w) ↔
    (isPreDom G c M K_S K_H v ∨ (1 : ℝ) / 11 ≤ x v) ∨
      (¬ isPreDom G c M K_S K_H v ∧ ¬ (1 : ℝ) / 11 ≤ x v ∧
        ∀ w : V, G.Adj v w → ¬ isPreDom G c M K_S K_H w ∧ ¬ (1 : ℝ) / 11 ≤ x w)
  tauto

/-- **Core `(11 + 28 * δ)` uniform approximation theorem on planar graphs**: given any planar graph
`G`, injective `id : V → ℕ`, and `δ ∈ (0, 1 / 4]`, let `x := lpSolve (planarLPMem G id ...)`,
`D_pre := {v | isPreDom ... v}`, `D_hi := {v | 1 / 11 ≤ x v}`, and
`U_fin := {u | u ∉ closedNbhdSet G (D_pre ∪ D_hi)}`. Then `D_pre ∪ D_hi ∪ U_fin` dominates `G`
and is a `2`-uniform `(11 + 28 * δ)`-approximation. -/
theorem planarEleven_global_approx_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : HasEulerGenusLe G 0) {id : V → ℕ} (hid : Function.Injective id)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    let c := p11C δ
    let M := p11M δ
    let K_S := p11KS δ
    let K_H := p11KH δ
    let x := lpSolve (planarLPMem G id c M K_S K_H) (p11Dcol δ) (p11Drow δ) δ
    let D_pre : Set V := {v | isPreDom G c M K_S K_H v}
    let D_hi : Set V := {v | (1 : ℝ) / 11 ≤ x v}
    let U_fin : Set V := {u | u ∉ closedNbhdSet G (D_pre ∪ D_hi)}
    Dominates G (D_pre ∪ D_hi ∪ U_fin) Set.univ ∧
      ∀ W : Set V,
        (((D_pre ∪ D_hi ∪ U_fin) ∩ W).ncard : ℝ) ≤
          (11 + 28 * δ) * (mds G (closedBallSet G 2 W) : ℝ) := by
  classical
  intro c M K_S K_H x D_pre D_hi U_fin
  have hc2 : 2 ≤ c := p11C_ge_two δ
  have hM3c : 3 * c + 1 ≤ M := p11M_ge_three_c δ
  have hM7 : 7 ≤ M := by omega
  have hcol1 : 1 ≤ p11Dcol δ := by rw [p11Dcol_eq]; omega
  have hrow1 : 1 ≤ p11Drow δ := by rw [p11Drow_eq]; exact le_trans (by decide) (le_max_left 2 _)
  have hdeg : ∀ v : V, (let _ := Classical.propDecidable;
      (Finset.univ.filter fun e : V ⊕ Sym2 V => planarLPMem G id c M K_S K_H v e).card) ≤
        p11Dcol δ := fun v => by
    rw [p11Dcol_eq]
    exact planarLPMem_col_bound hG id (K_S := K_S) (K_H := K_H) hM3c v
  have hrow : ∀ e : V ⊕ Sym2 V, (let _ := Classical.propDecidable;
      (Finset.univ.filter fun v : V => planarLPMem G id c M K_S K_H v e).card) ≤
        p11Drow δ := fun e => by
    rw [p11Drow_eq]
    exact planarLPMem_row_bound (G := G) hid (c := c) (M := M) (K_S := K_S) (K_H := K_H) e
  have hx_nn : ∀ v, 0 ≤ x v := fun v => lpSolve_nonneg _ hδ0 v
  have hx_cov : ∀ u : V, u ∉ closedNbhdSet G D_pre →
      1 ≤ ∑ v : V, (let _ := Classical.propDecidable; if v ∈ closedNbhd G u then x v else 0) := by
    intro u hu
    have hu_notPre : ¬ isPreDom G c M K_S K_H u := fun h =>
      hu (mem_closedNbhdSet_iff.mpr (Or.inl h))
    have hu_notPreN : ∀ w, G.Adj u w → ¬ isPreDom G c M K_S K_H w := fun w huw hw =>
      hu (mem_closedNbhdSet_iff.mpr (Or.inr ⟨w, hw, huw.symm⟩))
    have hu1 : isUncov1 G c u := ⟨fun h => hu_notPre (Or.inl h),
      fun w huw h => hu_notPreN w huw (Or.inl h)⟩
    by_cases huL : isLightUncov G c M u
    · have huRem : isRemLight G c M K_S K_H u := ⟨huL, hu_notPre, hu_notPreN⟩
      let sameProf : Finset V := Finset.univ.filter fun v' : V =>
        ¬ isPreDom G c M K_S K_H v' ∧
          ∀ z : V, isRemLight G c M K_S K_H z → ((z = v' ∨ G.Adj v' z) ↔ (z = u ∨ G.Adj u z))
      have hu_same : u ∈ sameProf := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hu_notPre, fun _ _ => Iff.rfl⟩
      obtain ⟨v₀, hv0_mem, hv0_min⟩ := sameProf.exists_min_image id ⟨u, hu_same⟩
      obtain ⟨hv0_notPre, hv0_iff⟩ := (Finset.mem_filter.mp hv0_mem).2
      have hv0_u : u = v₀ ∨ G.Adj v₀ u := (hv0_iff u huRem).mpr (Or.inl rfl)
      have hv0_canon : isCanonVar G id c M K_S K_H v₀ := by
        refine ⟨hv0_notPre, ⟨u, hv0_u, huRem⟩, fun v' hv' hiff' => ?_⟩
        have hv'_mem : v' ∈ sameProf := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hv', fun z hz => (hiff' z hz).trans (hv0_iff z hz)⟩
        exact hv0_min v' hv'_mem
      have hfeas := lpSolve_feasible (planarLPMem G id c M K_S K_H) hcol1 hrow1 hδ0 hdeg
        (Sum.inl u) ⟨v₀, Or.inl hv0_canon, huRem, hv0_u⟩
      calc
        1 ≤ ∑ v : V, (let _ := Classical.propDecidable;
              if planarLPMem G id c M K_S K_H v (Sum.inl u) then x v else 0) := hfeas
        _ ≤ ∑ v : V, (let _ := Classical.propDecidable;
              if v ∈ closedNbhd G u then x v else 0) := by
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            rcases h1.2.2 with rfl | hvu
            · exact mem_closedNbhd_iff.mpr (Or.inl rfl)
            · exact mem_closedNbhd_iff.mpr (Or.inr hvu.symm)
          · exact hx_nn v
          · exact le_rfl
    · rw [isLightUncov_iff] at huL; push Not at huL
      obtain ⟨a, b, hab, hau, hbu⟩ := huL hu1
      have ha_notPre : ¬ isPreDom G c M K_S K_H a := hu_notPreN a hau.symm
      have hb_notPre : ¬ isPreDom G c M K_S K_H b := hu_notPreN b hbu.symm
      have hrem : isRemHeavyEdge G c M K_S K_H a b := ⟨hab, ha_notPre, hb_notPre⟩
      have ha_LP : isLPVar G id c M K_S K_H a := Or.inr ⟨b, hrem⟩
      have hfeas := lpSolve_feasible (planarLPMem G id c M K_S K_H) hcol1 hrow1 hδ0 hdeg
        (Sum.inr s(a, b)) ⟨a, ha_LP, a, b, hrem, rfl, Or.inl rfl⟩
      calc
        1 ≤ ∑ v : V, (let _ := Classical.propDecidable;
              if planarLPMem G id c M K_S K_H v (Sum.inr s(a, b)) then x v else 0) := hfeas
        _ ≤ ∑ v : V, (let _ := Classical.propDecidable;
              if v ∈ closedNbhd G u then x v else 0) := by
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            obtain ⟨a', b', _, hpair, rfl | rfl⟩ := h1.2
            · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact mem_closedNbhd_iff.mpr (Or.inr hau.symm)
              · exact mem_closedNbhd_iff.mpr (Or.inr hbu.symm)
            · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact mem_closedNbhd_iff.mpr (Or.inr hbu.symm)
              · exact mem_closedNbhd_iff.mpr (Or.inr hau.symm)
          · exact hx_nn v
          · exact le_rfl
  obtain ⟨hdom, hround⟩ := planar_lp_rounding_bound hG D_pre x hx_nn hx_cov
  refine ⟨hdom, fun W => ?_⟩
  obtain ⟨Dstar, hDdom2, hDcard⟩ := exists_dominates_card_eq_mds G (closedBallSet G 2 W)
  have hDdom1 : Dominates G (Dstar : Set V) (closedNbhdSet G W) := by
    rw [closedNbhdSet_eq, dominates_iff]
    exact fun u hu => (dominates_iff G).mp hDdom2 (closedBallSet_mono (by omega) Set.Subset.rfl hu)
  let D1s : Finset V := Finset.univ.filter fun v => isPhase1Dom G c v ∧ v ∈ W ∧ v ∉ Dstar
  let BLs : Finset V := Finset.univ.filter fun v => isBigLight G c M K_S v ∧ v ∈ W ∧ v ∉ Dstar
  let BHs : Finset V := Finset.univ.filter fun v => isBigHeavy G c M K_H v ∧ v ∈ W
  let AHs : Finset V := Finset.univ.filter fun a =>
    a ∈ closedNbhdSet G W ∧ a ∉ Dstar ∧ ∃ b : V, b ∉ Dstar ∧ isHeavyEdge G c M a b
  have hD1_le : (D1s.card : ℝ) ≤ δ * (Dstar.card : ℝ) := by
    have h1 := card_phase1Dom_sdiff_le hG hc2 W Dstar hDdom1
    have h2 : (c - 1) * D1s.card ≤ 12 * Dstar.card := by convert h1
    have h2r : ((c - 1 : ℕ) : ℝ) * (D1s.card : ℝ) ≤ 12 * (Dstar.card : ℝ) := by exact_mod_cast h2
    have hc_ge : 12 / δ ≤ ((c - 1 : ℕ) : ℝ) := p11C_sub_one_ge
    have hmul : 12 ≤ ((c - 1 : ℕ) : ℝ) * δ := (div_le_iff₀ hδ0).mp hc_ge
    have hpos : (0 : ℝ) < ((c - 1 : ℕ) : ℝ) := by
      have : 1 ≤ c - 1 := by omega
      exact_mod_cast (by omega : 0 < c - 1)
    nlinarith
  have hAH_le : (AHs.card : ℝ) ≤ δ * (Dstar.card : ℝ) := by
    have h1 := card_heavyUncov_le hG (c := c) hM7 W Dstar hDdom2
    have h2 : (M - 6) * AHs.card ≤ 36 * Dstar.card := by convert h1
    have h2r : ((M - 6 : ℕ) : ℝ) * (AHs.card : ℝ) ≤ 36 * (Dstar.card : ℝ) := by exact_mod_cast h2
    have hM_ge : 36 / δ ≤ ((M - 6 : ℕ) : ℝ) := p11M_sub_six_ge
    have hmul : 36 ≤ ((M - 6 : ℕ) : ℝ) * δ := (div_le_iff₀ hδ0).mp hM_ge
    nlinarith
  have hBL_le : (BLs.card : ℝ) ≤ δ * (Dstar.card : ℝ) := by
    have h1 := card_bigLight_sdiff_le hG (c := c) (M := M) (K_S := K_S) (by omega) W Dstar hDdom2
    refine p11KS_bound hδ0 ?_
    dsimp only
    rw [p11Dc_eq δ]
    convert h1; ext u; simp [BLs]
  have hBH_le : (BHs.card : ℝ) ≤ δ * (Dstar.card : ℝ) := by
    obtain ⟨hVH, hBH⟩ := card_bigHeavy_le hG (K_H := K_H) hM3c W Dstar
    have hAH_le1 : AHs.card ≤ Dstar.card := by
      have : (AHs.card : ℝ) ≤ (Dstar.card : ℝ) := hAH_le.trans (by nlinarith)
      exact_mod_cast this
    have hVH_le : (Finset.univ.filter fun a : V => a ∈ closedNbhdSet G W ∧
        inHeavyVert G c M a).card ≤ (c + 2) * Dstar.card := by
      have h1 : (Finset.univ.filter fun a : V =>
          a ∈ closedNbhdSet G W ∧ inHeavyVert G c M a).card ≤
          (c + 1) * Dstar.card + AHs.card := by
        convert hVH; ext a; simp [AHs]
      have hmul : (c + 2) * Dstar.card = (c + 1) * Dstar.card + Dstar.card := by ring
      omega
    have hBH' : (K_H - 6) * BHs.card ≤ 6 * ((c + 2) * Dstar.card) := by
      have h1 : (K_H - 6) * BHs.card ≤
          6 * (Finset.univ.filter fun a : V => a ∈ closedNbhdSet G W ∧
            inHeavyVert G c M a).card := by
        convert hBH; ext u; simp [BHs]
      exact h1.trans (Nat.mul_le_mul_left 6 hVH_le)
    exact p11KH_bound hδ0 hBH'
  let Dstar_inPre : Finset V := Dstar.filter fun d => isPreDom G c M K_S K_H d
  let Dstar_outPre : Finset V := Dstar.filter fun d => ¬ isPreDom G c M K_S K_H d
  have hDstar_split : Dstar_inPre.card + Dstar_outPre.card = Dstar.card :=
    Finset.card_filter_add_card_filter_not _
  let repStar (d : V) : V :=
    if isLPVar G id c M K_S K_H d then d
    else if h : ¬ isPreDom G c M K_S K_H d ∧
        (∃ u : V, (u = d ∨ G.Adj d u) ∧ isRemLight G c M K_S K_H u) then
      let S := Finset.univ.filter fun v' : V =>
        ¬ isPreDom G c M K_S K_H v' ∧
          ∀ u : V, isRemLight G c M K_S K_H u → ((u = v' ∨ G.Adj v' u) ↔ (u = d ∨ G.Adj d u))
      have hdS : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, fun _ _ => Iff.rfl⟩
      Classical.choose (S.exists_min_image id ⟨d, hdS⟩)
    else d
  have hrepStar_light : ∀ d ∈ Dstar_outPre, ∀ u : V, isRemLight G c M K_S K_H u →
      (u = d ∨ G.Adj d u) → planarLPMem G id c M K_S K_H (repStar d) (Sum.inl u) := by
    intro d hd u hu hud
    have hd_np : ¬ isPreDom G c M K_S K_H d := (Finset.mem_filter.mp hd).2
    by_cases hdLP : isLPVar G id c M K_S K_H d
    · have hEq : repStar d = d := by simp [repStar, hdLP]
      rw [hEq]; exact ⟨hdLP, hu, hud⟩
    · have hex : ¬ isPreDom G c M K_S K_H d ∧
          ∃ u' : V, (u' = d ∨ G.Adj d u') ∧ isRemLight G c M K_S K_H u' := ⟨hd_np, u, hud, hu⟩
      let S := Finset.univ.filter fun v' : V =>
        ¬ isPreDom G c M K_S K_H v' ∧
          ∀ z : V, isRemLight G c M K_S K_H z → ((z = v' ∨ G.Adj v' z) ↔ (z = d ∨ G.Adj d z))
      have hdS : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_np, fun _ _ => Iff.rfl⟩
      have hEq : repStar d = Classical.choose (S.exists_min_image id ⟨d, hdS⟩) := by
        simp only [repStar, hdLP, ↓reduceIte]
        split_ifs
        rfl
      rw [hEq]
      obtain ⟨hr_mem, hr_min⟩ := Classical.choose_spec (S.exists_min_image id ⟨d, hdS⟩)
      obtain ⟨hr_np, hr_iff⟩ := (Finset.mem_filter.mp hr_mem).2
      have hru : u = Classical.choose (S.exists_min_image id ⟨d, hdS⟩) ∨
          G.Adj (Classical.choose (S.exists_min_image id ⟨d, hdS⟩)) u := (hr_iff u hu).mpr hud
      have hcanon : isCanonVar G id c M K_S K_H
          (Classical.choose (S.exists_min_image id ⟨d, hdS⟩)) := by
        refine ⟨hr_np, ⟨u, hru, hu⟩, fun v' hv' hiff' => ?_⟩
        exact hr_min v' (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hv', fun z hz => (hiff' z hz).trans (hr_iff z hz)⟩)
      exact ⟨Or.inl hcanon, hu, hru⟩
  let Xstar : Finset V := Dstar_outPre.image repStar ∪ AHs
  let xStar : V → ℝ := fun w => if w ∈ Xstar then 1 else 0
  have hxStar_nn : ∀ w, 0 ≤ xStar w := fun w => by dsimp only [xStar]; split_ifs <;> norm_num
  have hxStar_sum : ∑ w : V, xStar w = (Xstar.card : ℝ) := by
    dsimp only [xStar]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext w; simp
  let NW : Finset V := Finset.univ.filter fun v => v ∈ closedNbhdSet G W
  have hxStar_cov : ∀ e : V ⊕ Sym2 V, (∃ v ∈ NW, planarLPMem G id c M K_S K_H v e) →
      1 ≤ ∑ w : V, (let _ := Classical.propDecidable;
        if planarLPMem G id c M K_S K_H w e then xStar w else 0) := by
    rintro (u | pair) ⟨v, hvNW, hvmem⟩
    · have huRem : isRemLight G c M K_S K_H u := hvmem.2.1
      have huv : u = v ∨ G.Adj v u := hvmem.2.2
      have hu2 : u ∈ closedBallSet G 2 W := by
        have hv1 : v ∈ closedBallSet G 1 W := by
          rw [← closedNbhdSet_eq]; exact (Finset.mem_filter.mp hvNW).2
        obtain ⟨w, hwW, hvw⟩ := mem_closedBallSet_iff.mp hv1
        refine mem_closedBallSet_iff.mpr ⟨w, hwW, ?_⟩
        rcases huv with rfl | hvu
        · exact hvw.trans (by norm_num)
        · calc
            G.edist w u ≤ G.edist w v + G.edist v u := G.edist_triangle
            _ ≤ 1 + 1 := add_le_add hvw (by rw [edist_eq_one_iff_adj.mpr hvu])
            _ = (2 : ℕ∞) := by norm_num
      rcases mem_closedNbhdSet_iff.mp ((dominates_iff G).mp hDdom2 hu2) with huD | ⟨d, hdD, hdu⟩
      · have hu_out : u ∈ Dstar_outPre := Finset.mem_filter.mpr ⟨huD, huRem.2.1⟩
        have hmem_rep := hrepStar_light u hu_out u huRem (Or.inl rfl)
        have hrep_in : repStar u ∈ Xstar :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hu_out, rfl⟩)
        have h1 := Finset.single_le_sum (f := fun w : V =>
          let _ := Classical.propDecidable
          if planarLPMem G id c M K_S K_H w (Sum.inl u) then xStar w else 0)
          (fun w _ => by split_ifs <;> [exact hxStar_nn w; exact le_rfl])
          (Finset.mem_univ (repStar u))
        simpa [hmem_rep, xStar, hrep_in] using h1
      · have hd_out : d ∈ Dstar_outPre := Finset.mem_filter.mpr ⟨hdD, huRem.2.2 d hdu.symm⟩
        have hmem_rep := hrepStar_light d hd_out u huRem (Or.inr hdu)
        have hrep_in : repStar d ∈ Xstar :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d, hd_out, rfl⟩)
        have h1 := Finset.single_le_sum (f := fun w : V =>
          let _ := Classical.propDecidable
          if planarLPMem G id c M K_S K_H w (Sum.inl u) then xStar w else 0)
          (fun w _ => by split_ifs <;> [exact hxStar_nn w; exact le_rfl])
          (Finset.mem_univ (repStar d))
        simpa [hmem_rep, xStar, hrep_in] using h1
    · obtain ⟨a, b, hab, rfl, hveq⟩ := hvmem.2
      have haLP : isLPVar G id c M K_S K_H a := Or.inr ⟨b, hab⟩
      have hbLP : isLPVar G id c M K_S K_H b := Or.inr ⟨a,
        ⟨⟨hab.1.1.symm, hab.1.2.2.1, hab.1.2.1, by
          have h := hab.1.2.2.2
          convert h using 1; apply congrArg Finset.card
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto⟩,
          hab.2.2, hab.2.1⟩⟩
      by_cases haD : a ∈ Dstar
      · have ha_out : a ∈ Dstar_outPre := Finset.mem_filter.mpr ⟨haD, hab.2.1⟩
        have hrep_a : repStar a = a := by simp [repStar, haLP]
        have ha_in : a ∈ Xstar :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha_out, hrep_a⟩)
        have hmem_a : planarLPMem G id c M K_S K_H a (Sum.inr s(a, b)) :=
          ⟨haLP, a, b, hab, rfl, Or.inl rfl⟩
        have h1 := Finset.single_le_sum (f := fun w : V =>
          let _ := Classical.propDecidable
          if planarLPMem G id c M K_S K_H w (Sum.inr s(a, b)) then xStar w else 0)
          (fun w _ => by split_ifs <;> [exact hxStar_nn w; exact le_rfl]) (Finset.mem_univ a)
        simpa [hmem_a, xStar, ha_in] using h1
      · by_cases hbD : b ∈ Dstar
        · have hb_out : b ∈ Dstar_outPre := Finset.mem_filter.mpr ⟨hbD, hab.2.2⟩
          have hrep_b : repStar b = b := by simp [repStar, hbLP]
          have hb_in : b ∈ Xstar :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b, hb_out, hrep_b⟩)
          have hmem_b : planarLPMem G id c M K_S K_H b (Sum.inr s(a, b)) :=
            ⟨hbLP, a, b, hab, rfl, Or.inr rfl⟩
          have h1 := Finset.single_le_sum (f := fun w : V =>
            let _ := Classical.propDecidable
            if planarLPMem G id c M K_S K_H w (Sum.inr s(a, b)) then xStar w else 0)
            (fun w _ => by split_ifs <;> [exact hxStar_nn w; exact le_rfl]) (Finset.mem_univ b)
          simpa [hmem_b, xStar, hb_in] using h1
        · have hv_in : v ∈ Xstar := by
            apply Finset.mem_union_right
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hvNW).2, ?_⟩
            rcases hveq with rfl | rfl
            · exact ⟨haD, b, hbD, hab.1⟩
            · refine ⟨hbD, a, haD, hab.1.1.symm, hab.1.2.2.1, hab.1.2.1, ?_⟩
              have h := hab.1.2.2.2
              convert h using 1; apply congrArg Finset.card
              ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          have h1 := Finset.single_le_sum (f := fun w : V =>
            let _ := Classical.propDecidable
            if planarLPMem G id c M K_S K_H w (Sum.inr s(a, b)) then xStar w else 0)
            (fun w _ => by split_ifs <;> [exact hxStar_nn w; exact le_rfl]) (Finset.mem_univ v)
          simpa [hvmem, xStar, hv_in] using h1
  have hLP_bound := lpSolve_local_bound (planarLPMem G id c M K_S K_H) hcol1 hrow1 hδ0 hδ1
    hdeg hrow NW xStar hxStar_nn hxStar_cov
  rw [hxStar_sum] at hLP_bound
  have hPre_card : (D_pre ∩ W).ncard ≤ Dstar_inPre.card + D1s.card + BLs.card + BHs.card := by
    let PreW : Finset V := Finset.univ.filter fun v => v ∈ D_pre ∧ v ∈ W
    have hcoe : (PreW : Set V) = D_pre ∩ W := by ext v; simp [PreW]
    rw [← hcoe, Set.ncard_coe_finset]
    have hsub : PreW ⊆ Dstar_inPre ∪ D1s ∪ BLs ∪ BHs := by
      intro v hv
      obtain ⟨hvP, hvW⟩ := (Finset.mem_filter.mp hv).2
      by_cases hvD : v ∈ Dstar
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hvD, hvP⟩)))
      · rcases hvP with h1 | h2 | h3
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hvW, hvD⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hvW, hvD⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, hvW⟩)
    calc
      PreW.card ≤ (Dstar_inPre ∪ D1s ∪ BLs ∪ BHs).card := Finset.card_le_card hsub
      _ ≤ (Dstar_inPre ∪ D1s ∪ BLs).card + BHs.card := Finset.card_union_le _ _
      _ ≤ (Dstar_inPre ∪ D1s).card + BLs.card + BHs.card := by
        have := Finset.card_union_le (Dstar_inPre ∪ D1s) BLs; omega
      _ ≤ Dstar_inPre.card + D1s.card + BLs.card + BHs.card := by
        have := Finset.card_union_le Dstar_inPre D1s; omega
  have hXstar_card : Xstar.card ≤ Dstar_outPre.card + AHs.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
  have htot_nc : ((D_pre ∪ D_hi ∪ U_fin) ∩ W).ncard ≤
      (D_pre ∩ W).ncard + ((D_hi ∪ U_fin) ∩ W).ncard := by
    have hEq : (D_pre ∪ D_hi ∪ U_fin) ∩ W = (D_pre ∩ W) ∪ ((D_hi ∪ U_fin) ∩ W) := by
      ext v; simp; tauto
    rw [hEq]
    exact Set.ncard_union_le _ _
  have hNW_sum : (∑ v : V,
        (let _ := Classical.propDecidable; if v ∈ closedNbhdSet G W then x v else 0)) =
      ∑ v ∈ NW, x v := by
    rw [← Finset.sum_filter]
  have hroundW := hround W
  rw [hNW_sum] at hroundW
  have htot_r : (((D_pre ∪ D_hi ∪ U_fin) ∩ W).ncard : ℝ) ≤
      ((D_pre ∩ W).ncard : ℝ) + (((D_hi ∪ U_fin) ∩ W).ncard : ℝ) := by exact_mod_cast htot_nc
  have hPre_r : ((D_pre ∩ W).ncard : ℝ) ≤
      (Dstar_inPre.card : ℝ) + (D1s.card : ℝ) + (BLs.card : ℝ) + (BHs.card : ℝ) := by
    exact_mod_cast hPre_card
  have hXstar_r : (Xstar.card : ℝ) ≤ (Dstar_outPre.card : ℝ) + (AHs.card : ℝ) := by
    exact_mod_cast hXstar_card
  have hsplit_r : (Dstar_inPre.card : ℝ) + (Dstar_outPre.card : ℝ) = (Dstar.card : ℝ) := by
    exact_mod_cast hDstar_split
  rw [← hDcard]
  nlinarith

/-- **Observation 1 (`obs:localplanar`, `main.tex:389-391`)**: for every `ε > 0`, there is a
constant-round `7`-uniform `(11 + ε)`-approximation `LOCAL` algorithm for minimum dominating set
in planar graphs. -/
theorem obs_localplanar (ε : ℝ) (hε : 0 < ε) :
    ∃ A : LocalMDSAlg, IsUniformApprox A planarClass 7 (11 + ε) := by
  let δ : ℝ := min (ε / 28) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
  have h28 : 11 + 28 * δ ≤ 11 + ε := by
    have : δ ≤ ε / 28 := min_le_left _ _
    linarith
  have h2unif : IsUniformApprox (planarElevenAlg δ) planarClass 2 (11 + 28 * δ) := by
    rw [isUniformApprox_iff]
    intro n G hG id hid
    have hGp : HasEulerGenusLe G 0 :=
      (planarClass_contains_iff G).mp ((planarClass.contains_fin_iff G).mpr hG)
    have hEq : (planarElevenAlg δ).outputSet G id =
        {u | isPreDom G (p11C δ) (p11M δ) (p11KS δ) (p11KH δ) u} ∪
        {u | (1 : ℝ) / 11 ≤ lpSolve (planarLPMem G id (p11C δ) (p11M δ) (p11KS δ) (p11KH δ))
          (p11Dcol δ) (p11Drow δ) δ u} ∪
        {u | u ∉ closedNbhdSet G
          ({u | isPreDom G (p11C δ) (p11M δ) (p11KS δ) (p11KH δ) u} ∪
            {u | (1 : ℝ) / 11 ≤ lpSolve (planarLPMem G id (p11C δ) (p11M δ) (p11KS δ) (p11KH δ))
              (p11Dcol δ) (p11Drow δ) δ u})} := by
      ext v
      exact planarElevenAlg_mem_outputSet_iff G hid δ v
    rw [hEq]
    exact planarEleven_global_approx_bound hGp hid hδ0 hδ1
  exact ⟨planarElevenAlg δ,
    (h2unif.mono_k (by omega) (by linarith)).mono_alpha h28⟩

end

end Papers.arxiv_2507_04960
