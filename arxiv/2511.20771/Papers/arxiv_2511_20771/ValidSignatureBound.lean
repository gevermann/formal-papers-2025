module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bruchhold, Mathias Weller,
   "Exploiting Low Scanwidth to Resolve Soft Polytomies", arXiv:2511.20771,
   https://arxiv.org/abs/2511.20771, DOI: https://doi.org/10.1007/978-3-032-17801-5_25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20771.SoftPseudoEmbeddingForward
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Valid Signature Bound (Lemma 2, `lem:vsigbound`)

Unconditional proof under standard Lean axioms of Lemma 2 (`lem:vsigbound`, `main.tex:773-777`):
for every arc set `B ⊆ A(N)`, there are at most `(4 * |B|) ^ (Δ⁺(T) * |B|)` valid signatures of
the form `[B, S, ψ]`, proved via a Kraft-inequality weighting on top-arc sets of `T*`.
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

variable {V : Type*} [DecidableEq V]

/-! ### Lemma 2 (`lem:vsigbound`): Bounding the Number of Valid Signatures -/

/-- For any valid signature `[B, S, ψ]`, every fiber `ψ⁻¹(b)` consists of arcs sharing a common
tail in `T`, so `|S| ≤ Δ⁺(T) * |B|`. -/
theorem IsValidSignature.card_topArcs_le (setup : BinNetSetup V) {B S : Finset (V × V)}
    {ψ : S → B} (hv : IsValidSignature setup.N setup.T B S ψ) :
    S.card ≤ setup.T.maxOutDeg * B.card := by
  classical
  obtain ⟨φ, hφ, hfirst⟩ := hv.exists_witness
  have hT_ot : setup.T.IsOutTree :=
    setup.TStar.addRoot_isOutTree setup.TStar_tree.isOutTree setup.rhoT setup.rhoT_notMem
  have hsubS : S ⊆ setup.T.arcs := ((isTopArcSetFor_iff hT_ot).mp hv.isSignature.topArcSet).1
  have hfiber : ∀ b : B, (S.attach.filter fun a => ψ a = b).card ≤ setup.T.maxOutDeg := by
    intro b
    set Fb := S.attach.filter fun a => ψ a = b
    by_cases hne : Fb.Nonempty
    · obtain ⟨a0, ha0⟩ := hne
      have ha0_eq : ψ a0 = b := (Finset.mem_filter.mp ha0).2
      have hsame_tail : ∀ a ∈ Fb, a.1.1 = a0.1.1 := by
        intro a ha
        have ha_eq : ψ a = b := (Finset.mem_filter.mp ha).2
        by_contra hdiff
        have haF : a.1 ∈ (forestBelow setup.T S).arcs :=
          mem_forestBelow_arcs.mpr ⟨hsubS a.2, Or.inl a.2⟩
        have ha0F : a0.1 ∈ (forestBelow setup.T S).arcs :=
          mem_forestBelow_arcs.mpr ⟨hsubS a0.2, Or.inl a0.2⟩
        have hdisj := hφ.arcDisjoint ⟨a.1, haF⟩ ⟨a0.1, ha0F⟩ hdiff
        have h1 : b.1 ∈ (φ ⟨a.1, haF⟩).arcSet := by
          rw [← ha_eq, ← hfirst a haF]; exact (φ ⟨a.1, haF⟩).firstArc_mem_arcSet
        have h2 : b.1 ∈ (φ ⟨a0.1, ha0F⟩).arcSet := by
          rw [← ha0_eq, ← hfirst a0 ha0F]; exact (φ ⟨a0.1, ha0F⟩).firstArc_mem_arcSet
        exact Finset.disjoint_left.mp hdisj h1 h2
      -- Map `Fb` injectively into `setup.T.outNeighbors a0.1.1`.
      have hcard_le : Fb.card ≤ (setup.T.outNeighbors a0.1.1).card := by
        refine Finset.card_le_card_of_injOn (fun a => a.1.2) ?_ ?_
        · intro a ha
          have ht := hsame_tail a ha
          exact mem_outNeighbors.mpr (ht ▸ hsubS a.2)
        · intro a1 ha1 a2 ha2 heq
          have ht1 := hsame_tail a1 ha1
          have ht2 := hsame_tail a2 ha2
          exact Subtype.ext (Prod.ext (ht1.trans ht2.symm) heq)
      exact hcard_le.trans (outDeg_le_maxOutDeg (setup.T.fst_mem_verts (hsubS a0.2)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  calc
    S.card = S.attach.card := (Finset.card_attach).symm
    _ = ∑ b ∈ B.attach, (S.attach.filter fun a => ψ a = b).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext a; simp
        · intro b1 _ b2 _ hne
          exact Finset.disjoint_left.mpr fun a h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    _ ≤ ∑ _b ∈ B.attach, setup.T.maxOutDeg := Finset.sum_le_sum fun b _ => hfiber b
    _ = B.card * setup.T.maxOutDeg := by simp
    _ = setup.T.maxOutDeg * B.card := Nat.mul_comm _ _

private theorem sum_pow_le_prod_sum {α : Type*} {ι : Type*}
    (I : Finset ι) (F : ι → Finset (Finset α)) (S : Finset (Finset α))
    (proj : Finset α → ∀ i ∈ I, Finset α)
    (hmem : ∀ Y ∈ S, ∀ i (hi : i ∈ I), proj Y i hi ∈ F i)
    (hcard : ∀ Y ∈ S, Y.card = ∑ i ∈ I.attach, (proj Y i.1 i.2).card)
    (hinj : ∀ Y1 ∈ S, ∀ Y2 ∈ S, proj Y1 = proj Y2 → Y1 = Y2)
    (c : ℚ) (hc : 0 ≤ c) :
    (∑ Y ∈ S, c ^ Y.card) ≤ ∏ i ∈ I, ∑ Y' ∈ F i, c ^ Y'.card := by
  classical
  have hsub : S.image proj ⊆ I.pi F := by
    intro f hf
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_pi.mpr fun i hi => hmem Y hY i hi
  have hpi : ∏ i ∈ I, ∑ Y' ∈ F i, c ^ Y'.card =
      ∑ f ∈ I.pi F, ∏ i ∈ I.attach, c ^ (f i.1 i.2).card :=
    Finset.prod_sum I F (fun _ Y' => c ^ Y'.card)
  rw [hpi]
  calc
    ∑ Y ∈ S, c ^ Y.card
        = ∑ Y ∈ S, ∏ i ∈ I.attach, c ^ (proj Y i.1 i.2).card := by
      refine Finset.sum_congr rfl fun Y hY => ?_
      rw [hcard Y hY, ← Finset.prod_pow_eq_pow_sum]
    _ = ∑ f ∈ S.image proj, ∏ i ∈ I.attach, c ^ (f i.1 i.2).card :=
      (Finset.sum_image (f := fun f => ∏ i ∈ I.attach, c ^ (f i.1 i.2).card)
        fun Y1 hY1 Y2 hY2 h => hinj Y1 hY1 Y2 hY2 h).symm
    _ ≤ ∑ f ∈ I.pi F, ∏ i ∈ I.attach, c ^ (f i.1 i.2).card :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        Finset.prod_nonneg fun _ _ => pow_nonneg hc _

private theorem prod_le_pow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℚ) (b : ℚ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfb : ∀ i ∈ s, f i ≤ b) :
    ∏ i ∈ s, f i ≤ b ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self _ _)
    have hab : f a ≤ b := hfb a (Finset.mem_insert_self _ _)
    have hprod0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hs : ∏ i ∈ s, f i ≤ b ^ s.card :=
      ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfb i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hab hs hprod0 (ha0.trans hab)

/-- **Top-Arc-Set Bound**: For any leaf set `L₀ ⊆ L(T)` and any `k : ℕ`, there are at most `4 ^ k`
top-arc sets `S` for `L₀` in `T` with `|S| ≤ k`. Proved via a Kraft-inequality weighting on
antichain cuts of `T*` (where every internal vertex has `outDeg ≥ 2`). -/
theorem card_topArcSets_le (setup : BinNetSetup V) (L₀ : Finset V) (k : ℕ) :
    (@Finset.filter _ (fun S => IsTopArcSetFor setup.T S L₀ ∧ S.card ≤ k) (Classical.decPred _)
      setup.T.arcs.powerset).card ≤ 4 ^ k := by
  classical
  have hT_ot : setup.T.IsOutTree :=
    setup.TStar.addRoot_isOutTree setup.TStar_tree.isOutTree setup.rhoT setup.rhoT_notMem
  have hT_root_eq : setup.T.root hT_ot.isRooted = setup.rhoT :=
    setup.TStar.addRoot_root_eq setup.rhoT setup.rhoT_notMem setup.TStar_tree.isNetwork.isRooted
  let TStar := setup.TStar
  have hTS := setup.TStar_tree.isOutTree
  have hT_leaves : setup.T.leaves = TStar.leaves :=
    setup.TStar.addRoot_leaves setup.rhoT setup.rhoT_notMem setup.TStar_tree.isNetwork.isRooted
  -- Define full cuts of `TStar` for a leaf set `L`: antichains `Y ⊆ V(TStar)` covering `L`.
  let isFullCut (Y : Finset V) (L : Finset V) : Prop :=
    Y ⊆ TStar.verts ∧
    (∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ¬ TStar.Reaches u v) ∧
    Y.biUnion (fun u => (TStar.subtree u).leaves) = L
  -- Every vertex `v ∈ TStar.verts` satisfies `∑_{Y ∈ fullCuts v} (1/4 : ℚ)^|Y| ≤ 1/2`.
  let fullCuts (v : V) : Finset (Finset V) :=
    (TStar.subtree v).verts.powerset.filter fun Y => isFullCut Y (TStar.subtree v).leaves
  have hkraft_v : ∀ v ∈ TStar.verts,
      (∑ Y ∈ fullCuts v, ((1 : ℚ) / 4) ^ Y.card) ≤ (1 : ℚ) / 2 := by
    intro v
    induction v using hTS.isDAG.wf_strictReaches_rev.induction with
    | h v ih =>
      intro hv
      by_cases hlv : v ∈ TStar.leaves
      · -- Leaf case: only `{v}` is a full cut of `TStar.subtree v`.
        have hsub : fullCuts v ⊆ {{v}} := by
          intro Y hY
          obtain ⟨hYv, hYsub, _, hYL⟩ := Finset.mem_filter.mp hY
          have hvL : v ∈ (TStar.subtree v).leaves :=
            mem_subtree_leaves.mpr ⟨hlv, reaches_refl hv⟩
          have hv_in_Y : v ∈ Y := by
            rw [← hYL, Finset.mem_biUnion] at hvL
            obtain ⟨u, huY, hv_u⟩ := hvL
            have hvu : TStar.Reaches v u := mem_subtree_verts.mp (Finset.mem_powerset.mp hYv huY)
            have huv : TStar.Reaches u v := (mem_subtree_leaves.mp hv_u).2
            rwa [← hTS.isDAG.antisymm_reaches hvu huv] at huY
          have hYeq : Y = {v} := by
            ext u
            rw [Finset.mem_singleton]
            refine ⟨fun hu => ?_, fun h => h ▸ hv_in_Y⟩
            by_contra hne
            have hvu : TStar.Reaches v u := mem_subtree_verts.mp (Finset.mem_powerset.mp hYv hu)
            obtain ⟨c, hvc, _⟩ :=
              (strictReaches_iff_exists_arc_reaches hTS.isDAG).mp ⟨hvu, Ne.symm hne⟩
            exact (outDeg_eq_zero_iff.mp (mem_leaves.mp hlv).2) c hvc
          exact Finset.mem_singleton.mpr hYeq
        calc
          ∑ Y ∈ fullCuts v, ((1 : ℚ) / 4) ^ Y.card
              ≤ ∑ Y ∈ ({{v}} : Finset (Finset V)), ((1 : ℚ) / 4) ^ Y.card :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ = 1 / 4 := by simp
          _ ≤ 1 / 2 := by norm_num
      · -- Internal vertex: `2 ≤ (TStar.outNeighbors v).card`.
        let C := TStar.outNeighbors v
        have hC2 : 2 ≤ C.card := setup.TStar_tree.two_le_outDeg_of_not_leaf hv hlv
        -- Split `fullCuts v` into `{v}` and `rest = (fullCuts v).erase {v}`.
        let rest := (fullCuts v).erase {v}
        have hsum_split : ∑ Y ∈ fullCuts v, ((1 : ℚ) / 4) ^ Y.card ≤
            (1 : ℚ) / 4 + ∑ Y ∈ rest, ((1 : ℚ) / 4) ^ Y.card := by
          by_cases hmem : {v} ∈ fullCuts v
          · rw [← Finset.add_sum_erase _ _ hmem]; simp [rest]
          · have : rest = fullCuts v := Finset.erase_eq_of_notMem hmem
            rw [this]; linarith
        -- Every `Y ∈ rest` does not contain `v`, and splits uniquely into `c ↦ Y ∩ V(TStar_c)`.
        let proj : Finset V → ∀ c ∈ C, Finset V := fun Y c _ => Y ∩ (TStar.subtree c).verts
        have hproj_mem : ∀ Y ∈ rest, ∀ c (hc : c ∈ C), proj Y c hc ∈ fullCuts c := by
          intro Y hY c hc
          obtain ⟨hne_v, hYfc⟩ := Finset.mem_erase.mp hY
          obtain ⟨hYv, hYsub, hYanti, hYL⟩ := Finset.mem_filter.mp hYfc
          have hv_not : v ∉ Y := by
            intro hvY
            apply hne_v
            ext u
            rw [Finset.mem_singleton]
            refine ⟨fun hu => ?_, fun h => h ▸ hvY⟩
            by_contra hne
            exact hYanti v hvY u hu (Ne.symm hne)
              (mem_subtree_verts.mp (Finset.mem_powerset.mp hYv hu))
          have hvc : (v, c) ∈ TStar.arcs := mem_outNeighbors.mp hc
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
            Finset.inter_subset_left.trans hYsub,
            fun a ha b hb hne =>
              hYanti a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1 hne,
            ?_⟩
          ext ℓ
          rw [Finset.mem_biUnion]
          constructor
          · rintro ⟨u, hu, hℓu⟩
            have hcu := mem_subtree_verts.mp (Finset.mem_inter.mp hu).2
            exact mem_subtree_leaves.mpr ⟨(mem_subtree_leaves.mp hℓu).1,
              reaches_trans hcu (mem_subtree_leaves.mp hℓu).2⟩
          · intro hℓc
            have hℓv : ℓ ∈ (TStar.subtree v).leaves := mem_subtree_leaves.mpr
              ⟨(mem_subtree_leaves.mp hℓc).1,
               reaches_trans (reaches_of_arc hvc) (mem_subtree_leaves.mp hℓc).2⟩
            rw [← hYL, Finset.mem_biUnion] at hℓv
            obtain ⟨u, huY, hℓu⟩ := hℓv
            have hvu := mem_subtree_verts.mp (Finset.mem_powerset.mp hYv huY)
            have huv_ne : u ≠ v := fun h => hv_not (h ▸ huY)
            obtain ⟨c', hvc', hc'u⟩ := (strictReaches_iff_exists_arc_reaches hTS.isDAG).mp
              ⟨hvu, Ne.symm huv_ne⟩
            have hc'eq : c' = c := by
              by_contra hne
              exact hTS.disjoint_reaches_of_ne_children hvc' hvc hne
                (reaches_trans hc'u (mem_subtree_leaves.mp hℓu).2) (mem_subtree_leaves.mp hℓc).2
            exact ⟨u, Finset.mem_inter.mpr ⟨huY, mem_subtree_verts.mpr (hc'eq ▸ hc'u)⟩, hℓu⟩
        have hY_eq_union : ∀ Y ∈ rest,
            Y = C.attach.biUnion fun c => proj Y c.1 c.2 := by
          intro Y hY
          obtain ⟨hne_v, hYfc⟩ := Finset.mem_erase.mp hY
          obtain ⟨hYv, _, hYanti, _⟩ := Finset.mem_filter.mp hYfc
          have hv_not : v ∉ Y := by
            intro hvY; apply hne_v; ext u; rw [Finset.mem_singleton]
            refine ⟨fun hu => ?_, fun h => h ▸ hvY⟩
            by_contra hne
            exact hYanti v hvY u hu (Ne.symm hne)
              (mem_subtree_verts.mp (Finset.mem_powerset.mp hYv hu))
          ext u
          rw [Finset.mem_biUnion]
          constructor
          · intro hu
            have hvu := mem_subtree_verts.mp (Finset.mem_powerset.mp hYv hu)
            have huv_ne : u ≠ v := fun h => hv_not (h ▸ hu)
            obtain ⟨c, hvc, hcu⟩ := (strictReaches_iff_exists_arc_reaches hTS.isDAG).mp
              ⟨hvu, Ne.symm huv_ne⟩
            exact ⟨⟨c, mem_outNeighbors.mpr hvc⟩, Finset.mem_attach _ _,
              Finset.mem_inter.mpr ⟨hu, mem_subtree_verts.mpr hcu⟩⟩
          · rintro ⟨c, _, hcu⟩; exact (Finset.mem_inter.mp hcu).1
        have hproj_card : ∀ Y ∈ rest,
            Y.card = ∑ c ∈ C.attach, (proj Y c.1 c.2).card := by
          intro Y hY
          conv_lhs => rw [hY_eq_union Y hY]
          rw [Finset.card_biUnion]
          intro c1 _ c2 _ hne
          exact Finset.disjoint_left.mpr fun u hu1 hu2 =>
            hTS.disjoint_reaches_of_ne_children (mem_outNeighbors.mp c1.2)
              (mem_outNeighbors.mp c2.2) (fun h => hne (Subtype.ext h))
              (mem_subtree_verts.mp (Finset.mem_inter.mp hu1).2)
              (mem_subtree_verts.mp (Finset.mem_inter.mp hu2).2)
        have hsum_rest : ∑ Y ∈ rest, ((1 : ℚ) / 4) ^ Y.card ≤
            ∏ c ∈ C, ∑ Yc ∈ fullCuts c, ((1 : ℚ) / 4) ^ Yc.card :=
          sum_pow_le_prod_sum C fullCuts rest proj hproj_mem hproj_card
            (fun Y1 hY1 Y2 hY2 heq => by
              rw [hY_eq_union Y1 hY1, hY_eq_union Y2 hY2, heq])
            ((1 : ℚ) / 4) (by norm_num)
        have hprod_le : ∏ c ∈ C, ∑ Yc ∈ fullCuts c, ((1 : ℚ) / 4) ^ Yc.card ≤
            ((1 : ℚ) / 2) ^ C.card :=
          prod_le_pow_of_nonneg C (fun c => ∑ Yc ∈ fullCuts c, ((1 : ℚ) / 4) ^ Yc.card)
            ((1 : ℚ) / 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
            (fun c hc => ih c (strictReaches_of_arc (mem_outNeighbors.mp hc))
              (TStar.snd_mem_verts (mem_outNeighbors.mp hc)))
        have hpow_le : ((1 : ℚ) / 2) ^ C.card ≤ (1 : ℚ) / 4 := by
          have : ((1 : ℚ) / 2) ^ C.card ≤ ((1 : ℚ) / 2) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hC2
          linarith
        linarith
  -- Now bound ALL full cuts `Y` for `L₀` via maximal pure vertices `M`.
  let pure := TStar.verts.filter fun v => (TStar.subtree v).leaves ⊆ L₀
  let M := pure.filter fun v => ∀ u ∈ pure, ¬ TStar.StrictReaches u v
  let allCuts := TStar.verts.powerset.filter fun Y => isFullCut Y L₀
  have hM_disj : ∀ m1 ∈ M, ∀ m2 ∈ M, m1 ≠ m2 →
      Disjoint (TStar.subtree m1).verts (TStar.subtree m2).verts := by
    intro m1 hm1 m2 hm2 hne
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have h1 := mem_subtree_verts.mp hz1
    have h2 := mem_subtree_verts.mp hz2
    rcases hTS.ancestors_linear h1 h2 with h12 | h21
    · exact (Finset.mem_filter.mp hm2).2 m1 (Finset.mem_filter.mp hm1).1 ⟨h12, hne⟩
    · exact (Finset.mem_filter.mp hm1).2 m2 (Finset.mem_filter.mp hm2).1 ⟨h21, Ne.symm hne⟩
  have hpure_anc_M : ∀ u ∈ pure, ∃ m ∈ M, TStar.Reaches m u := by
    intro u hu
    let anc := pure.filter fun w => TStar.Reaches w u
    have hne : anc.Nonempty :=
      ⟨u, Finset.mem_filter.mpr ⟨hu, reaches_refl (Finset.mem_filter.mp hu).1⟩⟩
    obtain ⟨m, hm, hmin⟩ := hTS.isDAG.wf_strictReaches.has_min (anc : Set V) hne
    obtain ⟨hm_p, hmu⟩ := Finset.mem_filter.mp hm
    refine ⟨m, Finset.mem_filter.mpr ⟨hm_p, fun w hw hwm => ?_⟩, hmu⟩
    exact hmin w (Finset.mem_filter.mpr ⟨hw, reaches_trans hwm.1 hmu⟩) hwm
  let projM : Finset V → ∀ m ∈ M, Finset V := fun Y m _ => Y ∩ (TStar.subtree m).verts
  have hprojM_mem : ∀ Y ∈ allCuts, ∀ m (hm : m ∈ M), projM Y m hm ∈ fullCuts m := by
    intro Y hY m hm
    obtain ⟨_, hYsub, hYanti, hYL⟩ := Finset.mem_filter.mp hY
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.inter_subset_left.trans hYsub,
      fun a ha b hb hne =>
        hYanti a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1 hne,
      ?_⟩
    ext ℓ
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨u, hu, hℓu⟩
      have hmu := mem_subtree_verts.mp (Finset.mem_inter.mp hu).2
      exact mem_subtree_leaves.mpr ⟨(mem_subtree_leaves.mp hℓu).1,
        reaches_trans hmu (mem_subtree_leaves.mp hℓu).2⟩
    · intro hℓm
      have hm_pure := (Finset.mem_filter.mp hm).1
      have hℓL : ℓ ∈ L₀ := (Finset.mem_filter.mp hm_pure).2 hℓm
      rw [← hYL, Finset.mem_biUnion] at hℓL
      obtain ⟨u, huY, hℓu⟩ := hℓL
      have hu_pure : u ∈ pure := Finset.mem_filter.mpr ⟨hYsub huY, fun z hz => by
        rw [← hYL, Finset.mem_biUnion]; exact ⟨u, huY, hz⟩⟩
      rcases hTS.ancestors_linear (mem_subtree_leaves.mp hℓm).2 (mem_subtree_leaves.mp hℓu).2 with
        hmu | hum
      · exact ⟨u, Finset.mem_inter.mpr ⟨huY, mem_subtree_verts.mpr hmu⟩, hℓu⟩
      · by_cases heq : u = m
        · exact ⟨u, Finset.mem_inter.mpr
            ⟨huY, mem_subtree_verts.mpr (heq ▸ reaches_refl (hYsub huY))⟩, hℓu⟩
        · exfalso; exact (Finset.mem_filter.mp hm).2 u hu_pure ⟨hum, heq⟩
  have hY_eq_biUnion : ∀ Y ∈ allCuts,
      Y = M.attach.biUnion fun m => projM Y m.1 m.2 := by
    intro Y hY
    obtain ⟨_, hYsub, _, hYL⟩ := Finset.mem_filter.mp hY
    ext u
    rw [Finset.mem_biUnion]
    constructor
    · intro hu
      have hu_pure : u ∈ pure := Finset.mem_filter.mpr ⟨hYsub hu, fun z hz => by
        rw [← hYL, Finset.mem_biUnion]; exact ⟨u, hu, hz⟩⟩
      obtain ⟨m, hm, hmu⟩ := hpure_anc_M u hu_pure
      exact ⟨⟨m, hm⟩, Finset.mem_attach _ _,
        Finset.mem_inter.mpr ⟨hu, mem_subtree_verts.mpr hmu⟩⟩
    · rintro ⟨m, _, hum⟩; exact (Finset.mem_inter.mp hum).1
  have hkraft_all : (∑ Y ∈ allCuts, ((1 : ℚ) / 4) ^ Y.card) ≤ 1 := by
    have hcardM : ∀ Y ∈ allCuts,
        Y.card = ∑ m ∈ M.attach, (projM Y m.1 m.2).card := by
      intro Y hY
      conv_lhs => rw [hY_eq_biUnion Y hY]
      rw [Finset.card_biUnion]
      intro m1 _ m2 _ hne
      exact (hM_disj m1.1 m1.2 m2.1 m2.2 (fun h => hne (Subtype.ext h))).mono
        Finset.inter_subset_right Finset.inter_subset_right
    calc
      ∑ Y ∈ allCuts, ((1 : ℚ) / 4) ^ Y.card
          ≤ ∏ m ∈ M, ∑ Ym ∈ fullCuts m, ((1 : ℚ) / 4) ^ Ym.card :=
        sum_pow_le_prod_sum M fullCuts allCuts projM hprojM_mem hcardM
          (fun Y1 hY1 Y2 hY2 heq => by
            rw [hY_eq_biUnion Y1 hY1, hY_eq_biUnion Y2 hY2, heq])
          ((1 : ℚ) / 4) (by norm_num)
      _ ≤ (1 : ℚ) ^ M.card :=
        prod_le_pow_of_nonneg M (fun m => ∑ Ym ∈ fullCuts m, ((1 : ℚ) / 4) ^ Ym.card) 1
          (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
          (fun m hm => (hkraft_v m (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).trans
            (by norm_num))
      _ = 1 := one_pow _
  -- Map top-arc sets `S` injectively into `allCuts.filter (·.card ≤ k)` via `S ↦ S.image Prod.snd`.
  have hsub_T : TStar.IsSubdigraph setup.T :=
    ⟨by rw [BinNetSetup.T_eq_addRoot, addRoot_verts]; exact Finset.subset_insert _ _,
     by rw [BinNetSetup.T_eq_addRoot, addRoot_arcs]; exact Finset.subset_insert _ _⟩
  let topSets := setup.T.arcs.powerset.filter fun S => IsTopArcSetFor setup.T S L₀ ∧ S.card ≤ k
  let smallCuts := allCuts.filter fun Y => Y.card ≤ k
  have hmap_card : topSets.card ≤ smallCuts.card := by
    refine Finset.card_le_card_of_injOn (fun S => S.image Prod.snd) ?_ ?_
    · intro S hS
      obtain ⟨_, htop, hle⟩ := Finset.mem_filter.mp hS
      obtain ⟨hsub, hanti, hL⟩ := (isTopArcSetFor_iff hT_ot).mp htop
      have hsnd_sub : S.image Prod.snd ⊆ TStar.verts := by
        intro v hv
        obtain ⟨e, heS, rfl⟩ := Finset.mem_image.mp hv
        have heT := hsub heS
        simp only [BinNetSetup.T_eq_addRoot, addRoot_arcs, Finset.mem_insert] at heT
        rcases heT with h1 | h2
        · rw [congrArg Prod.snd h1]; exact TStar.root_mem_verts _
        · exact TStar.snd_mem_verts h2
      have hsub_leaves : ∀ v ∈ TStar.verts,
          (setup.T.subtree v).leaves = (TStar.subtree v).leaves := by
        intro v hv
        have hlift : ∀ w, Relation.ReflTransGen setup.T.toDigraph.Adj v w →
            Relation.ReflTransGen TStar.toDigraph.Adj v w := by
          intro w hp
          induction hp with
          | refl => exact .refl
          | @tail a b hva hab ih =>
            have habS : (a, b) ∈ TStar.arcs := by
              change (a, b) ∈ setup.T.arcs at hab
              simp only [BinNetSetup.T_eq_addRoot, addRoot_arcs, Finset.mem_insert] at hab
              rcases hab with h1 | h2
              · exfalso
                have har : a = setup.rhoT := congrArg Prod.fst h1
                have hra : setup.T.Reaches v setup.rhoT :=
                  ⟨hsub_T.verts_subset hv, hT_root_eq ▸ setup.T.root_mem_verts hT_ot.isRooted,
                    har ▸ hva⟩
                have hrv : setup.T.Reaches setup.rhoT v := by
                  rw [← hT_root_eq]
                  exact hT_ot.isDAG.root_reaches hT_ot.isRooted (hsub_T.verts_subset hv)
                exact setup.rhoT_notMem (hT_ot.isDAG.antisymm_reaches hrv hra ▸ hv)
              · exact h2
            exact ih.tail habS
        ext ℓ
        rw [mem_subtree_leaves, mem_subtree_leaves, hT_leaves]
        exact ⟨fun ⟨hℓ, hvℓ⟩ => ⟨hℓ, ⟨hv, (mem_leaves.mp hℓ).1, hlift ℓ hvℓ.path⟩⟩,
          fun ⟨hℓ, hvℓ⟩ => ⟨hℓ, hsub_T.reaches hvℓ⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsnd_sub,
          hsnd_sub, ?_, ?_⟩, (Finset.card_image_le).trans hle⟩
      · intro u hu v hv hne huv
        obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.mp hv
        have hb2_ne_r : b.2 ≠ setup.T.root hT_ot.isRooted := by
          rw [hT_root_eq]; exact fun h => setup.rhoT_notMem (h ▸ hsnd_sub hv)
        have huvT : setup.T.Reaches a.2 b.2 := hsub_T.reaches huv
        have h1 := (hT_ot.strictReaches_iff_reaches_parent (setup.T.snd_mem_verts (hsub hbS))
          hb2_ne_r).mp ⟨huvT, hne⟩
        rw [← hT_ot.eq_parent (setup.T.snd_mem_verts (hsub hbS)) hb2_ne_r (hsub hbS)] at h1
        exact hanti a haS b hbS h1
      · ext ℓ
        rw [← hL]
        simp only [Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨u, ⟨a, haS, rfl⟩, hℓu⟩
          exact ⟨a, haS, (hsub_leaves a.2 (hsnd_sub (Finset.mem_image_of_mem _ haS))).symm ▸ hℓu⟩
        · rintro ⟨a, haS, hℓa⟩
          exact ⟨a.2, ⟨a, haS, rfl⟩,
            (hsub_leaves a.2 (hsnd_sub (Finset.mem_image_of_mem _ haS))) ▸ hℓa⟩
    · intro S1 hS1 S2 hS2 heq
      dsimp only at heq
      have hsub1 : S1 ⊆ setup.T.arcs :=
        ((isTopArcSetFor_iff hT_ot).mp (Finset.mem_filter.mp hS1).2.1).1
      have hsub2 : S2 ⊆ setup.T.arcs :=
        ((isTopArcSetFor_iff hT_ot).mp (Finset.mem_filter.mp hS2).2.1).1
      ext ⟨x, y⟩
      constructor
      · intro hxy
        have hy : y ∈ S2.image Prod.snd := heq ▸ Finset.mem_image_of_mem Prod.snd hxy
        obtain ⟨⟨x', y'⟩, hxy', rfl⟩ := Finset.mem_image.mp hy
        have hy_ne_r : y' ≠ setup.T.root hT_ot.isRooted := fun hr =>
          (inDeg_eq_zero_iff.mp (setup.T.inDeg_root hT_ot.isRooted)) x (hr ▸ hsub1 hxy)
        have hxx' : x = x' :=
          (hT_ot.eq_parent (setup.T.snd_mem_verts (hsub1 hxy)) hy_ne_r (hsub1 hxy)).trans
            (hT_ot.eq_parent (setup.T.snd_mem_verts (hsub1 hxy)) hy_ne_r (hsub2 hxy')).symm
        exact hxx' ▸ hxy'
      · intro hxy
        have hy : y ∈ S1.image Prod.snd := heq.symm ▸ Finset.mem_image_of_mem Prod.snd hxy
        obtain ⟨⟨x', y'⟩, hxy', rfl⟩ := Finset.mem_image.mp hy
        have hy_ne_r : y' ≠ setup.T.root hT_ot.isRooted := fun hr =>
          (inDeg_eq_zero_iff.mp (setup.T.inDeg_root hT_ot.isRooted)) x (hr ▸ hsub2 hxy)
        have hxx' : x = x' :=
          (hT_ot.eq_parent (setup.T.snd_mem_verts (hsub2 hxy)) hy_ne_r (hsub2 hxy)).trans
            (hT_ot.eq_parent (setup.T.snd_mem_verts (hsub2 hxy)) hy_ne_r (hsub1 hxy')).symm
        exact hxx' ▸ hxy'
  have hsmall_le : (smallCuts.card : ℚ) * ((1 : ℚ) / 4) ^ k ≤ 1 := by
    calc
      (smallCuts.card : ℚ) * ((1 : ℚ) / 4) ^ k
          = ∑ _Y ∈ smallCuts, ((1 : ℚ) / 4) ^ k := by simp
      _ ≤ ∑ Y ∈ smallCuts, ((1 : ℚ) / 4) ^ Y.card := by
        refine Finset.sum_le_sum fun Y hY =>
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_filter.mp hY).2
      _ ≤ ∑ Y ∈ allCuts, ((1 : ℚ) / 4) ^ Y.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ 1 := hkraft_all
  have hsmall_nat : smallCuts.card ≤ 4 ^ k := by
    have h4pos : (0 : ℚ) < (4 : ℚ) ^ k := by positivity
    have hmul : (smallCuts.card : ℚ) ≤ (4 : ℚ) ^ k := by
      have h1 : ((1 : ℚ) / 4) ^ k * (4 : ℚ) ^ k = 1 := by
        rw [← mul_pow]; norm_num
      nlinarith [hsmall_le, h4pos, h1]
    exact_mod_cast hmul
  convert hmap_card.trans hsmall_nat

/-- **Lemma 2 (`lem:vsigbound`, `main.tex:773-777`)**: For every arc set `B ⊆ A(N)`, there are at
most `(4 * |B|) ^ (Δ⁺(T) * |B|)` valid signatures of the form `[B, S, ψ]`. -/
theorem card_validSignatures_le (setup : BinNetSetup V) (B : Finset (V × V)) :
    Nat.card { p : Σ S : Finset (V × V), (S → B) //
      IsValidSignature setup.N setup.T B p.1 p.2 } ≤
      (4 * B.card) ^ (setup.T.maxOutDeg * B.card) := by
  classical
  set k := setup.T.maxOutDeg * B.card
  set L₀ := leavesReachableFrom setup.N B
  set topSets := setup.T.arcs.powerset.filter fun S => IsTopArcSetFor setup.T S L₀ ∧ S.card ≤ k
  have hT_ot : setup.T.IsOutTree :=
    setup.TStar.addRoot_isOutTree setup.TStar_tree.isOutTree setup.rhoT setup.rhoT_notMem
  -- Embed the subtype of valid signatures injectively into `Σ S : topSets, (S.1 → B)`.
  let f : { p : Σ S : Finset (V × V), (S → B) //
      IsValidSignature setup.N setup.T B p.1 p.2 } →
      (Σ S : topSets, (S.1 → B)) := fun ⟨⟨S, ψ⟩, hv⟩ =>
    ⟨⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        ((isTopArcSetFor_iff hT_ot).mp hv.isSignature.topArcSet).1,
        hv.isSignature.topArcSet, hv.card_topArcs_le setup⟩⟩, ψ⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨S1, ψ1⟩, hv1⟩ ⟨⟨S2, ψ2⟩, hv2⟩ hEq
    have hS : S1 = S2 := congrArg (fun x => x.1.1) hEq
    subst hS
    have hψ : ψ1 = ψ2 := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
    subst hψ; rfl
  have hle1 : Nat.card { p : Σ S : Finset (V × V), (S → B) //
      IsValidSignature setup.N setup.T B p.1 p.2 } ≤
      Fintype.card (Σ S : topSets, (S.1 → B)) := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective f hf_inj
  have hcard_sigma : Fintype.card (Σ S : topSets, (S.1 → B)) =
      ∑ S ∈ topSets, B.card ^ S.card := by
    rw [Fintype.card_sigma, ← Finset.sum_attach topSets]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp
  have hle2 : ∑ S ∈ topSets, B.card ^ S.card ≤ topSets.card * B.card ^ k := by
    calc
      ∑ S ∈ topSets, B.card ^ S.card
          ≤ ∑ _S ∈ topSets, B.card ^ k := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hSk : S.card ≤ k := (Finset.mem_filter.mp hS).2.2
        by_cases hB0 : B.card = 0
        · have hk0 : k = 0 := by simp [k, hB0]
          have hS0 : S.card = 0 := by omega
          simp [hS0, hk0]
        · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hB0) hSk
      _ = topSets.card * B.card ^ k := by simp
  have hle3 : topSets.card ≤ 4 ^ k := by convert card_topArcSets_le setup L₀ k
  calc
    Nat.card { p : Σ S : Finset (V × V), (S → B) //
        IsValidSignature setup.N setup.T B p.1 p.2 }
        ≤ Fintype.card (Σ S : topSets, (S.1 → B)) := hle1
    _ = ∑ S ∈ topSets, B.card ^ S.card := hcard_sigma
    _ ≤ topSets.card * B.card ^ k := hle2
    _ ≤ 4 ^ k * B.card ^ k := Nat.mul_le_mul_right _ hle3
    _ = (4 * B.card) ^ k := (Nat.mul_pow 4 B.card k).symm

end Papers.arxiv_2511_20771
