module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gómez Aíza, "The Ising model and
   random fields of scales", arXiv:2507.00071 (v1), https://arxiv.org/abs/2507.00071v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00071.ScaleEquilibria

/-!
# Network Kernels, `FigGauss`, `FigScale`, and Interpolation Equilibria (Example 7)

Formalization of `arXiv:2507.00071v1` (`RFS.tex`, `FigGauss`, `FigScale`, and §4 Example 7,
lines 715–768 and 2053–2132), proved under standard Lean axioms:
- Exact 12-TET scale and mode-class histograms (`bellOfScales_counts_12`, `FigGauss`) and
  Ionian interpolation/trichord counts (`card_interpRegion_ionian_and_trichords_12`, `FigScale`).
- Graph kernels (`IsGraphKernel`, equivalence with `Maximal G.IsIndepSet`), connectedness of
  `hypercubeGraph` and `interpolationNetwork`, and `parityKernel` on `interpolationNetwork n`.
- Example 7 (`ex:interpolationSingle`): magnetic-field Dirac equilibrium (`mag = true`),
  downward/upward equalizer equilibria (`J⁺ = {1}` vs. `J⁻ = {1}`) and stage-by-stage `S_k`/`F_k`
  equilibria, `β → +∞` asymmetric all-`On` vs. equal-slider `1/2`-tie discrepancy, and `β → -∞`
  uniform concentration onto graph kernels (`Maximal (hypercubeGraph (n - 1)).IsIndepSet`).

## Source correspondence
- `RFS.tex`, `FigGauss` (L715–725), `FigScale` (L753–768), and §4 Example 7 (L2053–2132).
-/

public section
namespace Papers.arxiv_2507_00071
open ProbabilityTheory

/-! ### `FigGauss` and `FigScale` 12-TET Combinatorial Counts -/

/-- Exact 12-TET bell-of-scales histogram (`FigGauss`, L715–725): number of scales `[1, 11, 55,
165, 330, 462, 462, 330, 165, 55, 11, 1]` and number of mode classes `[1, 6, 19, 43, 66, 80, 66,
43, 19, 6, 1, 1]` across lengths `1, ..., 12`. -/
theorem bellOfScales_counts_12 :
    List.ofFn (fun k : Fin 12 ↦ (compositionsOfLength 12 (k.1 + 1)).card) =
      [1, 11, 55, 165, 330, 462, 462, 330, 165, 55, 11, 1] ∧
    List.ofFn (fun k : Fin 12 ↦ transversalDim (compositionsOfLength 12 (k.1 + 1))) =
      [1, 6, 19, 43, 66, 80, 66, 43, 19, 6, 1, 1] := by
  have h1 : (fun k : Fin 12 ↦ (compositionsOfLength 12 (k.1 + 1)).card) =
      fun k : Fin 12 ↦ Nat.choose 11 k.1 := funext fun k ↦ by
    rw [card_compositionsOfLength (by omega) (by omega) (by omega), Nat.add_sub_cancel]
  have h2 : (fun k : Fin 12 ↦ transversalDim (compositionsOfLength 12 (k.1 + 1))) =
      fun k : Fin 12 ↦
        ((Finset.range (k.1 + 1)).sum fun r ↦
          if ((k.1 + 1) / Nat.gcd (k.1 + 1) r) ∣ 12 then
            (12 / ((k.1 + 1) / Nat.gcd (k.1 + 1) r) - 1).choose (Nat.gcd (k.1 + 1) r - 1)
          else 0) / (k.1 + 1) := funext fun k ↦ by
    rw [← mul_transversalDim_compositionsOfLength (n := 12) (k := k.1 + 1)
      (by omega) (by omega) (by omega), Nat.mul_div_cancel_left _ (by omega)]
  rw [h1, h2]
  exact ⟨by decide, by decide⟩

private lemma pitchClassSet_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (@pitchClassSet n) := fun s t h ↦
  (compHypercubeEquiv n hn).injective (funext fun i ↦ by
    rw [compHypercubeEquiv_apply, compHypercubeEquiv_apply, h])

private lemma exists_comp_pitchClassSet_eq {n : ℕ} (hn : 1 ≤ n) (A : Finset (Fin (n - 1))) :
    ∃ s : Composition n, pitchClassSet s = A := by
  let f : Fin (n - 1) → Bool := fun i ↦ decide (i ∈ A)
  refine ⟨(compHypercubeEquiv n hn).symm f, ?_⟩
  ext i
  have h := congrFun ((compHypercubeEquiv n hn).apply_symm_apply f) i
  rw [compHypercubeEquiv_apply] at h
  exact decide_eq_decide.mp h

private lemma ssubset_pitchClassSet_iff {n : ℕ} (hn : 1 ≤ n) {s t : Composition n} :
    pitchClassSet s ⊂ pitchClassSet t ↔ s ≠ t ∧ pitchClassSet s ⊆ pitchClassSet t := by
  refine ⟨fun ⟨hsub, hnsub⟩ ↦ ⟨fun h ↦ hnsub (h ▸ le_rfl), hsub⟩, fun ⟨hne, hsub⟩ ↦ ⟨hsub, ?_⟩⟩
  intro hsup
  exact hne (pitchClassSet_injective hn (Finset.Subset.antisymm hsub hsup))

/-- Characterization of the full bidirectional interpolation neighborhood
`interpRegion X (Icc 1 (n - 1)) (Icc 1 (n - 1)) s₀` via pitch-class set inclusion. -/
theorem mem_interpRegion_Icc_iff_subset {n : ℕ} (hn : 1 ≤ n) (X : Finset (Composition n))
    (s₀ : Composition n) (y : X) :
    y ∈ interpRegion X (Finset.Icc 1 (n - 1)) (Finset.Icc 1 (n - 1)) s₀ ↔
      y.1 ≠ s₀ ∧ (pitchClassSet s₀ ⊆ pitchClassSet y.1 ∨ pitchClassSet y.1 ⊆ pitchClassSet s₀) := by
  rw [mem_interpRegion_iff]
  constructor
  · rintro (⟨j, _, hj⟩ | ⟨j, _, hj⟩)
    · obtain ⟨hj1, hsub, hlen⟩ := interpStepPlus_iff.mp hj
      exact ⟨fun h ↦ by subst h; omega, .inl hsub⟩
    · obtain ⟨hj1, hsub, hlen⟩ := interpStepPlus_iff.mp (interpStepMinus_iff.mp hj)
      exact ⟨fun h ↦ by subst h; omega, .inr hsub⟩
  · rintro ⟨hne, hsub | hsub⟩
    · have hss := (ssubset_pitchClassSet_iff hn).mpr ⟨hne.symm, hsub⟩
      have hcard := Finset.card_lt_card hss
      rw [card_pitchClassSet hn, card_pitchClassSet hn] at hcard
      have hs0 := s₀.length_pos_iff.mpr hn
      have hyle := y.1.length_le
      refine .inl ⟨y.1.length - s₀.length, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        interpStepPlus_iff.mpr ⟨by omega, hsub, by omega⟩⟩
    · have hss := (ssubset_pitchClassSet_iff hn).mpr ⟨hne, hsub⟩
      have hcard := Finset.card_lt_card hss
      rw [card_pitchClassSet hn, card_pitchClassSet hn] at hcard
      have hsy := y.1.length_pos_iff.mpr hn
      have hs0 := s₀.length_le
      refine .inr ⟨s₀.length - y.1.length, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        interpStepMinus_iff.mpr (interpStepPlus_iff.mpr ⟨by omega, hsub, by omega⟩)⟩

/-- In 12-TET (`FigScale`, L758–767), `94` scales strictly interpolate with `ionianScale`
(`95` including `ionianScale`), and `15` trichords interpolate into `ionianScale`. -/
theorem card_interpRegion_ionian_and_trichords_12 :
    (interpRegion Finset.univ (Finset.Icc 1 11) (Finset.Icc 1 11) ionianScale).card = 94 ∧
    (insert (⟨ionianScale, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (Composition 12)))
      (interpRegion Finset.univ (Finset.Icc 1 11) (Finset.Icc 1 11) ionianScale)).card = 95 ∧
    ((compositionsOfLength 12 3).filter fun s ↦
      pitchClassSet s ⊆ pitchClassSet ionianScale).card = 15 := by
  let P := pitchClassSet ionianScale
  have hP_card : P.card = 6 := by
    rw [card_pitchClassSet (by omega)]; rfl
  have hPc_card : Pᶜ.card = 5 := by
    rw [Finset.card_compl, Fintype.card_fin, hP_card]
  let S : Finset (Finset (Fin 11)) := P.powerset ∪ Pᶜ.powerset.image (· ∪ P)
  have hS_iff : ∀ A : Finset (Fin 11), A ∈ S ↔ P ⊆ A ∨ A ⊆ P := fun A ↦ by
    simp only [S, Finset.mem_union, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro (hsub | ⟨B, _, rfl⟩)
      · exact .inr hsub
      · exact .inl Finset.subset_union_right
    · rintro (hsup | hsub)
      · refine .inr ⟨A \ P, Finset.subset_compl_iff_disjoint_right.mpr disjoint_sdiff_self_left, ?_⟩
        exact Finset.sdiff_union_of_subset hsup
      · exact .inl hsub
  have hinter : P.powerset ∩ Pᶜ.powerset.image (· ∪ P) = {P} := by
    ext A; simp only [Finset.mem_inter, Finset.mem_powerset, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, ⟨B, _, rfl⟩⟩; exact Finset.Subset.antisymm h1 Finset.subset_union_right
    · rintro rfl; refine ⟨le_rfl, ∅, Finset.empty_subset _, Finset.empty_union P⟩
  have hS_card : S.card = 95 := by
    have hu := Finset.card_union_add_card_inter P.powerset (Pᶜ.powerset.image (· ∪ P))
    have hinj : ∀ B₁ ∈ Pᶜ.powerset, ∀ B₂ ∈ Pᶜ.powerset, B₁ ∪ P = B₂ ∪ P → B₁ = B₂ := by
      intro B₁ hB₁ B₂ hB₂ heq
      have hd1 : Disjoint B₁ P :=
        Finset.subset_compl_iff_disjoint_right.mp (Finset.mem_powerset.mp hB₁)
      have hd2 : Disjoint B₂ P :=
        Finset.subset_compl_iff_disjoint_right.mp (Finset.mem_powerset.mp hB₂)
      ext x; by_cases hx : x ∈ P
      · exact iff_of_false (Finset.disjoint_right.mp hd1 hx) (Finset.disjoint_right.mp hd2 hx)
      · have := congrArg (x ∈ ·) heq; simp only [Finset.mem_union, hx, or_false] at this
        exact eq_iff_iff.mp this
    rw [hinter, Finset.card_singleton, Finset.card_image_of_injOn hinj, Finset.card_powerset,
      Finset.card_powerset, hP_card, hPc_card] at hu
    dsimp only [S]; norm_num at hu; omega
  let R := interpRegion (Finset.univ : Finset (Composition 12)) (Finset.Icc 1 11) (Finset.Icc 1 11)
    ionianScale
  let i₀ : ↥(Finset.univ : Finset (Composition 12)) := ⟨ionianScale, Finset.mem_univ _⟩
  have hi₀ : i₀ ∉ R := by
    intro h
    exact ((mem_interpRegion_Icc_iff_subset (by omega) _ ionianScale i₀).mp h).1 rfl
  have hbij95 : (insert i₀ R).card = S.card := by
    refine Finset.card_bij (fun y _ ↦ pitchClassSet y.1)
      (fun y hy ↦ by
        rw [hS_iff]
        rcases Finset.mem_insert.mp hy with rfl | hyR
        · exact .inl le_rfl
        · exact ((mem_interpRegion_Icc_iff_subset (by omega) _ ionianScale y).mp hyR).2)
      (fun y₁ _ y₂ _ heq ↦ Subtype.ext (pitchClassSet_injective (by omega) heq))
      (fun A hA ↦ by
        obtain ⟨s, rfl⟩ := exists_comp_pitchClassSet_eq (by omega : 1 ≤ 12) A
        refine ⟨⟨s, Finset.mem_univ s⟩, Finset.mem_insert.mpr ?_, rfl⟩
        by_cases hs : s = ionianScale
        · exact .inl (Subtype.ext hs)
        · exact .inr ((mem_interpRegion_Icc_iff_subset (by omega) _ ionianScale _).mpr
            ⟨hs, (hS_iff _).mp hA⟩))
  have h95 : (insert i₀ R).card = 95 := hbij95.trans hS_card
  have h94 : R.card = 94 := by rw [Finset.card_insert_of_notMem hi₀] at h95; omega
  have htri : ((compositionsOfLength 12 3).filter fun s ↦
      pitchClassSet s ⊆ pitchClassSet ionianScale).card = (P.powersetCard 2).card := by
    refine Finset.card_bij (fun s _ ↦ pitchClassSet s)
      (fun s hs ↦ by
        rcases Finset.mem_filter.mp hs with ⟨hlen, hsub⟩
        rw [Finset.mem_powersetCard]; refine ⟨hsub, ?_⟩
        rw [card_pitchClassSet (by omega), mem_compositionsOfLength.mp hlen])
      (fun s₁ _ s₂ _ heq ↦ pitchClassSet_injective (by omega) heq)
      (fun A hA ↦ by
        rcases Finset.mem_powersetCard.mp hA with ⟨hsub, hcard⟩
        obtain ⟨s, rfl⟩ := exists_comp_pitchClassSet_eq (by omega : 1 ≤ 12) A
        have hs_pos : 0 < s.length := s.length_pos_iff.mpr (by omega)
        have hlen : s.length = 3 := by rw [card_pitchClassSet (by omega)] at hcard; omega
        exact ⟨s, Finset.mem_filter.mpr ⟨mem_compositionsOfLength.mpr hlen, hsub⟩, rfl⟩)
  rw [Finset.card_powersetCard, hP_card] at htri
  exact ⟨h94, h95, htri.trans (by decide)⟩

/-! ### Graph Kernels, Hypercube Connectedness, and Parity Kernels -/

/-- A subset `K ⊆ V` is a kernel in `G : SimpleGraph V` if it is independent and absorbing
(`∀ u ∉ K, ∃ v ∈ K, G.Adj u v`). -/
def IsGraphKernel {V : Type*} (G : SimpleGraph V) (K : Set V) : Prop :=
  G.IsIndepSet K ∧ ∀ u : V, u ∉ K → ∃ v ∈ K, G.Adj u v

theorem isGraphKernel_iff {V : Type*} {G : SimpleGraph V} {K : Set V} :
    IsGraphKernel G K ↔ G.IsIndepSet K ∧ ∀ u : V, u ∉ K → ∃ v ∈ K, G.Adj u v := by rfl

/-- Classical decidability of `IsGraphKernel`. -/
noncomputable local instance instDecidableIsGraphKernel {V : Type*} (G : SimpleGraph V)
    (K : Set V) : Decidable (IsGraphKernel G K) := Classical.propDecidable _

/-- A subset `K` is a graph kernel in `G` if and only if it is a maximal independent set. -/
theorem isGraphKernel_iff_maximal_isIndepSet {V : Type*} {G : SimpleGraph V} {K : Set V} :
    IsGraphKernel G K ↔ Maximal G.IsIndepSet K := by
  rw [isGraphKernel_iff, Maximal]
  constructor
  · rintro ⟨hind, habs⟩
    refine ⟨hind, fun K' hK' hKK' u hu ↦ ?_⟩
    by_contra huK
    obtain ⟨v, hv, hadj⟩ := habs u huK
    exact (SimpleGraph.isIndepSet_iff G).mp hK' hu (hKK' hv) (G.ne_of_adj hadj) hadj
  · rintro ⟨hind, hmax⟩
    refine ⟨hind, fun u huK ↦ ?_⟩
    have hni : ¬ G.IsIndepSet (insert u K) := fun h ↦
      huK (hmax h (Set.subset_insert u K) (Set.mem_insert u K))
    rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hni; push Not at hni
    obtain ⟨a, ha, b, hb, _, hadj⟩ := hni
    rcases Set.mem_insert_iff.mp ha with rfl | haK <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hbK
    · exact False.elim (G.ne_of_adj hadj rfl)
    · exact ⟨b, hbK, hadj⟩
    · exact ⟨a, haK, hadj.symm⟩
    · exact False.elim ((SimpleGraph.isIndepSet_iff G).mp hind haK hbK (G.ne_of_adj hadj) hadj)

/-- Graph kernels are preserved under graph isomorphisms. -/
theorem isGraphKernel_map_of_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G ≃g G') {K : Set V} : IsGraphKernel G K ↔ IsGraphKernel G' (f '' K) := by
  simp only [isGraphKernel_iff, SimpleGraph.isIndepSet_iff]
  constructor
  · rintro ⟨hind, habs⟩
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv hadj
      rw [f.map_adj_iff] at hadj
      exact hind hu hv (fun h ↦ huv (congrArg f h)) hadj
    · have hinv : f.symm w ∉ K := fun h ↦ hw ⟨f.symm w, h, f.apply_symm_apply w⟩
      obtain ⟨v, hv, hadj⟩ := habs (f.symm w) hinv
      refine ⟨f v, ⟨v, hv, rfl⟩, ?_⟩
      rw [← f.apply_symm_apply w, f.map_adj_iff]; simpa using hadj
  · rintro ⟨hind, habs⟩
    refine ⟨?_, fun u hu ↦ ?_⟩
    · intro x hx y hy hxy hadj
      exact hind ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (f.injective.ne hxy) (f.map_adj_iff.mpr hadj)
    · have hfu : f u ∉ f '' K := fun ⟨x, hx, hfx⟩ ↦ hu (f.injective hfx ▸ hx)
      obtain ⟨w, ⟨v, hv, rfl⟩, hadj⟩ := habs (f u) hfu
      exact ⟨v, hv, f.map_adj_iff.mp hadj⟩

/-- Every `y : univ` lies in `interpRegion univ {1} {1} s.1` iff `s.1` and `y.1` are adjacent in
`interpolationNetwork n` (`1 ≤ n`). -/
theorem mem_interpRegion_one_one_iff_adj {n : ℕ} (hn : 1 ≤ n)
    (s y : ↥(Finset.univ : Finset (Composition n))) :
    y ∈ interpRegion Finset.univ {1} {1} s.1 ↔ (interpolationNetwork n).Adj s.1 y.1 := by
  rw [mem_interpRegion_iff, SimpleGraph.adj_comm, interpolationNetwork_adj_iff_interpStep_one hn]
  simp only [Finset.mem_singleton, exists_eq_left]

/-- For `1 ≤ n`, `interpolationNetwork n` is connected. -/
theorem connected_interpolationNetwork {n : ℕ} (hn : 1 ≤ n) :
    (interpolationNetwork n).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Composition.single n hn, fun s ↦ ?_⟩
  let f := interpolationNetworkIsoHypercube n hn
  obtain ⟨w⟩ := SimpleGraph.preconnected_hypercubeGraph (n - 1)
    (f (Composition.single n hn)) (f s)
  have hmap : ∀ {a b}, (SimpleGraph.hypercubeGraph (n - 1)).Walk a b →
      (interpolationNetwork n).Reachable (f.symm a) (f.symm b) := fun {a b} w ↦ by
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (f.symm.map_adj_iff.mpr hadj).reachable.trans ih
  have hr' := hmap w
  rwa [f.symm_apply_apply, f.symm_apply_apply] at hr'

/-- Even-parity pitch-class set `{s | (pitchClassSet s).card % 2 = 0}`, which is always a graph
kernel in `interpolationNetwork n` for `1 ≤ n`. -/
def parityKernel (n : ℕ) : Set (Composition n) :=
  {s : Composition n | (pitchClassSet s).card % 2 = 0}

theorem isGraphKernel_parityKernel {n : ℕ} (hn : 1 ≤ n) :
    IsGraphKernel (interpolationNetwork n) (parityKernel n) := by
  rw [isGraphKernel_iff, SimpleGraph.isIndepSet_iff]
  refine ⟨fun u hu v hv _ hadj ↦ ?_, fun u hu ↦ ?_⟩
  · have hstep := (interpolationNetwork_adj_iff_interpStep_one hn u v).mp hadj
    have hdiff : (pitchClassSet u).card = (pitchClassSet v).card + 1 ∨
        (pitchClassSet v).card = (pitchClassSet u).card + 1 := by
      have hu_pos : 0 < u.length := u.length_pos_iff.mpr hn
      have hv_pos : 0 < v.length := v.length_pos_iff.mpr hn
      rcases hstep with h | h
      · obtain ⟨_, _, hlen⟩ := interpStepPlus_iff.mp h
        left; rw [card_pitchClassSet hn, card_pitchClassSet hn]; omega
      · obtain ⟨_, _, hlen⟩ := interpStepPlus_iff.mp (interpStepMinus_iff.mp h)
        right; rw [card_pitchClassSet hn, card_pitchClassSet hn]; omega
    simp only [parityKernel, Set.mem_ofPred_eq] at hu hv
    omega
  · simp only [parityKernel, Set.mem_ofPred_eq] at hu
    have hpos : 0 < (pitchClassSet u).card := by omega
    have hn2 : 2 ≤ n := by
      have hle : (pitchClassSet u).card ≤ n - 1 :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin (n - 1))
      omega
    let i₀ : Fin (n - 1) := ⟨0, by omega⟩
    let e := interpolationNetworkIsoHypercube n hn
    let v := e.symm (Function.update (e u) i₀ (!(e u i₀)))
    have hadj : (interpolationNetwork n).Adj u v := by
      rw [← e.map_adj_iff, e.apply_symm_apply]
      exact SimpleGraph.adj_hypercubeGraph_update (e u) i₀ (by simp)
    refine ⟨v, ?_, hadj⟩
    have hstep := (interpolationNetwork_adj_iff_interpStep_one hn u v).mp hadj
    have hu_pos : 0 < u.length := u.length_pos_iff.mpr hn
    have hv_pos : 0 < v.length := v.length_pos_iff.mpr hn
    simp only [parityKernel, Set.mem_ofPred_eq]
    rcases hstep with h | h
    · obtain ⟨_, _, hlen⟩ := interpStepPlus_iff.mp h
      rw [card_pitchClassSet hn] at hu ⊢; omega
    · obtain ⟨_, _, hlen⟩ := interpStepPlus_iff.mp (interpStepMinus_iff.mp h)
      rw [card_pitchClassSet hn] at hu ⊢; omega

/-! ### Auxiliary Negative-Temperature Degenerate Limit and Example 7 (`ex:interpolationSingle`) -/

private lemma tendsto_boltzmannDist_neg_atBot_of_set {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (E : Ω → ℝ) (ω : Ω) :
    let m : ℝ := (Finset.univ : Finset Ω).inf' Finset.univ_nonempty E
    Filter.Tendsto (fun β ↦ boltzmannDist (-E) β ω) Filter.atBot
      (nhds (if E ω = m then (Set.ncard {ω' : Ω | E ω' = m} : ℝ)⁻¹ else 0)) := by
  have ht := (tendsto_boltzmannDist_atTop_of_set E ω).comp Filter.tendsto_neg_atBot_atTop
  refine ht.congr fun β ↦ ?_
  simp only [Function.comp_apply, boltzmannDist_apply, partitionFunction_def, Pi.neg_apply]
  exact congrArg₂ (· / ·) (by ring_nf) (Finset.sum_congr rfl fun _ _ ↦ by ring_nf)

private lemma tendsto_restrictedBoltzmann_neg_atTop_of_max_set {S : Type*}
    [DecidableEq S] (X F : Finset S) (E : (X → Bool) → ℝ) (W : ℝ)
    (M : Set {ω : X → Bool // ω ∈ restrictedConfigs X F})
    (hle : ∀ ω : {ω : X → Bool // ω ∈ restrictedConfigs X F}, -W ≤ -E ω.1)
    (hmax_iff : ∀ ω : {ω : X → Bool // ω ∈ restrictedConfigs X F}, E ω.1 = W ↔ ω ∈ M)
    {ω_ex : {ω : X → Bool // ω ∈ restrictedConfigs X F}} (hω_ex : ω_ex ∈ M)
    (ω : {ω : X → Bool // ω ∈ restrictedConfigs X F}) [Decidable (ω ∈ M)] :
    Filter.Tendsto (fun β ↦ restrictedBoltzmann X F (-E) β ω) Filter.atTop
      (nhds (if ω ∈ M then (Set.ncard M : ℝ)⁻¹ else 0)) := by
  have hinf : (Finset.univ : Finset {ω : X → Bool // ω ∈ restrictedConfigs X F}).inf'
      Finset.univ_nonempty (restrictedEnergy (-E)) = -W :=
    le_antisymm ((Finset.inf'_le _ (Finset.mem_univ ω_ex)).trans_eq
      (by rw [restrictedEnergy_apply, Pi.neg_apply, (hmax_iff ω_ex).mpr hω_ex]))
      (Finset.le_inf' _ _ fun ω' _ ↦ by
        rw [restrictedEnergy_apply, Pi.neg_apply]; exact hle ω')
  have hset : {ω' : {ω : X → Bool // ω ∈ restrictedConfigs X F} |
      restrictedEnergy (-E) ω' = -W} = M := by
    ext ω'; simp only [Set.mem_ofPred_eq, restrictedEnergy_apply, Pi.neg_apply, neg_inj]
    exact hmax_iff ω'
  have ht := tendsto_boltzmannDist_atTop_of_set (restrictedEnergy (F := F) (-E)) ω
  dsimp only at ht; rw [hinf, hset] at ht
  have hcond : (restrictedEnergy (F := F) (-E) ω = -W) ↔ ω ∈ M := by
    simp only [restrictedEnergy_apply, Pi.neg_apply, neg_inj]; exact hmax_iff ω
  simpa only [restrictedBoltzmann_def, hcond] using ht

private lemma ncard_set_eq_two_pow_filter {S : Type*} [DecidableEq S]
    (X F : Finset S) (P : X → Prop) [DecidablePred P]
    (M : Set {ω : X → Bool // ω ∈ restrictedConfigs X F})
    (huniq : ∀ ω₁ ∈ M, ∀ ω₂ ∈ M, ∀ s : X, ¬ P s → ω₁.1 s = ω₂.1 s)
    (hex : ∀ f : {s : X // P s} → Bool, ∃ ω ∈ M, ∀ g : {s : X // P s}, ω.1 g.1 = f g) :
    Set.ncard M = 2 ^ (Finset.univ.filter P).card := by
  classical
  let G := {s : X // P s}
  rw [Set.ncard_eq_toFinset_card' M]
  have hbij : M.toFinset.card = Fintype.card (G → Bool) := by
    refine Finset.card_bij (fun ω _ g ↦ ω.1 g.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun ω₁ h₁ ω₂ h₂ heq ↦ Subtype.ext <| funext fun s ↦ ?_)
      (fun f _ ↦ ?_)
    · by_cases hs : P s
      · exact congrFun heq ⟨s, hs⟩
      · exact huniq ω₁ (Set.mem_toFinset.mp h₁) ω₂ (Set.mem_toFinset.mp h₂) s hs
    · obtain ⟨ω, hωM, hωf⟩ := hex f
      exact ⟨ω, Set.mem_toFinset.mpr hωM, funext hωf⟩
  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype]

private lemma interactionHamiltonian_interpTrack_false_eq {n : ℕ} (hn : 1 ≤ n)
    (X F : Finset (Composition n)) (JPlus JMinus : Finset ℕ) (βVol βPlus βMinus : ℝ)
    (eqWeights : Fin n → ℝ) (ω' : X → Bool) :
    interactionHamiltonian
        (interpTrackInteraction false X F JPlus JMinus βVol βPlus βMinus eqWeights) ω' =
      ∑ s : X, isingSpin (ω' s) * (βVol * eqWeights
        ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
        (if 0 < onCount (interpRegion X JPlus JMinus s.1) ω' then βPlus else -βMinus)) := by
  rw [interactionHamiltonian_interpTrack hn]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [effectiveOnCount_false]
  by_cases hon : 0 < onCount (interpRegion X JPlus JMinus s.1) ω'
  · rw [iverson_true _ hon, iverson_false _ hon.ne']; simp [hon]
  · have h0 : onCount (interpRegion X JPlus JMinus s.1) ω' = 0 :=
      le_antisymm (not_lt.mp hon) (by
        rw [onCount_def]; exact Finset.sum_nonneg fun _ _ ↦ iverson_nonneg _)
    rw [iverson_false _ hon, iverson_true _ h0]; simp [hon]

/-- Example 7, Item 1 (`ex:interpolationSingle`, `L2073–2081`): with magnetic field active
(`mag = true`), freezing `F = {s₀}` concentrates `restrictedBoltzmann` as `β → +∞` onto the Dirac
point mass on `s₀` together with all scales whose interpolation region contains `s₀`. For
`J⁺ = J⁻ = Icc 1 (n - 1)` in `Composition 12` (`s₀ = ionianScale`), this selects `95` scales. -/
theorem tendsto_interpTrack_mag_singleton_atTop {n : ℕ} (hn : 1 ≤ n)
    (X : Finset (Composition n)) {s₀ : Composition n} (hs₀ : s₀ ∈ X) (JPlus JMinus : Finset ℕ)
    {βVol βPlus βMinus : ℝ} (hVol : 0 < βVol) (hPlus : 0 < βPlus) (hMinus : 0 < βMinus)
    {eqWeights : Fin n → ℝ} (hw : ∀ k, 0 < eqWeights k)
    (ω : {ω : X → Bool // ω ∈ restrictedConfigs X {s₀}}) :
    let track := interpTrackInteraction true X {s₀} JPlus JMinus βVol βPlus βMinus eqWeights
    let ω₀ : {ω : X → Bool // ω ∈ restrictedConfigs X {s₀}} :=
      ⟨fun s ↦ decide (s.1 = s₀ ∨ ⟨s₀, hs₀⟩ ∈ interpRegion X JPlus JMinus s.1), by
        rw [mem_restrictedConfigs_iff]; intro s hs
        rw [Finset.mem_singleton.mp hs]; simp⟩
    Filter.Tendsto (fun β ↦ restrictedBoltzmann X {s₀} (-interactionHamiltonian track) β ω)
      Filter.atTop (nhds (if ω = ω₀ then 1 else 0)) := by
  intro track ω₀
  let w : X → ℝ := fun s ↦ βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
    (if ⟨s₀, hs₀⟩ ∈ interpRegion X JPlus JMinus s.1 then βPlus else -βMinus)
  have hE : ∀ ω' : X → Bool, interactionHamiltonian track ω' = spinLinearEnergy w ω' := fun ω' ↦ by
    rw [interactionHamiltonian_interpTrack hn, spinLinearEnergy_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hpos_iff : 0 < effectiveOnCount true ({s₀} : Finset (Composition n))
        (interpRegion X JPlus JMinus s.1) ω' ↔
        ⟨s₀, hs₀⟩ ∈ interpRegion X JPlus JMinus s.1 := by
      rw [effectiveOnCount_true, Nat.cast_pos, Finset.card_pos]
      exact ⟨fun ⟨y, hy⟩ ↦ by
        obtain ⟨hyR, hys⟩ := Finset.mem_filter.mp hy
        have hy_eq : y = ⟨s₀, hs₀⟩ := Subtype.ext (Finset.mem_singleton.mp hys)
        exact hy_eq ▸ hyR,
        fun h ↦ ⟨⟨s₀, hs₀⟩, Finset.mem_filter.mpr ⟨h, Finset.mem_singleton_self _⟩⟩⟩
    have hzero_iff : effectiveOnCount true ({s₀} : Finset (Composition n))
        (interpRegion X JPlus JMinus s.1) ω' = 0 ↔
        ⟨s₀, hs₀⟩ ∉ interpRegion X JPlus JMinus s.1 := by
      have := hpos_iff
      have hnn : 0 ≤ effectiveOnCount true ({s₀} : Finset (Composition n))
          (interpRegion X JPlus JMinus s.1) ω' := by
        rw [effectiveOnCount_true]; exact Nat.cast_nonneg _
      constructor
      · intro h0 hmem; exact absurd (h0 ▸ this.mpr hmem) (lt_irrefl 0)
      · intro hnmem; exact le_antisymm (not_lt.mp (mt this.mp hnmem)) hnn
    by_cases hmem : ⟨s₀, hs₀⟩ ∈ interpRegion X JPlus JMinus s.1
    · rw [iverson_true _ (hpos_iff.mpr hmem), iverson_false _ (mt hzero_iff.mp (not_not.mpr hmem))]
      simp only [w, hmem, ↓reduceIte]; ring
    · rw [iverson_false _ (mt hpos_iff.mp hmem), iverson_true _ (hzero_iff.mpr hmem)]
      simp only [w, hmem, ↓reduceIte]; ring
  have hne : ∀ s : X, w s ≠ 0 := fun s ↦ by
    dsimp only [w]; split_ifs
    · exact (mul_pos (mul_pos hVol (hw _)) hPlus).ne'
    · exact mul_ne_zero (mul_ne_zero hVol.ne' (hw _).ne') (neg_ne_zero.mpr hMinus.ne')
  have hω₀_sign : ∀ s : X, s.1 ≠ s₀ →
      (0 < w s → ω₀.1 s = true) ∧ (w s < 0 → ω₀.1 s = false) := fun s hs_ne ↦ by
    dsimp only [w, ω₀]; by_cases hmem : ⟨s₀, hs₀⟩ ∈ interpRegion X JPlus JMinus s.1
    · have hpos : 0 < βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
          βPlus := mul_pos (mul_pos hVol (hw _)) hPlus
      simp only [hmem, ↓reduceIte, hs_ne, false_or]
      exact ⟨fun _ ↦ decide_eq_true trivial, fun hlt ↦ absurd hlt (not_lt_of_gt hpos)⟩
    · have hneg : βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
          (-βMinus) < 0 := mul_neg_of_pos_of_neg (mul_pos hVol (hw _)) (neg_lt_zero.mpr hMinus)
      simp only [hmem, ↓reduceIte, hs_ne, false_or]
      exact ⟨fun hgt ↦ absurd hgt (not_lt_of_gt hneg), fun _ ↦ decide_eq_false not_false⟩
  refine tendsto_restrictedBoltzmann_neg_atTop_of_unique_max X {s₀} _ (fun ω' hne' ↦ ?_) ω
  rw [hE ω'.1, hE ω₀.1]
  have hdiff : ∃ s : X, ω'.1 s ≠ ω₀.1 s := by
    by_contra hno; push Not at hno; exact hne' (Subtype.ext (funext hno))
  have hsum : ∀ u : {ω : X → Bool // ω ∈ restrictedConfigs X {s₀}},
      spinLinearEnergy w u.1 = isingSpin (ω₀.1 ⟨s₀, hs₀⟩) * w ⟨s₀, hs₀⟩ +
        ∑ s ∈ Finset.univ.erase (⟨s₀, hs₀⟩ : X), isingSpin (u.1 s) * w s := fun u ↦ by
    rw [spinLinearEnergy_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨s₀, hs₀⟩ : X))]
    have hu : u.1 ⟨s₀, hs₀⟩ = true :=
      mem_restrictedConfigs_iff.mp u.2 ⟨s₀, hs₀⟩ (Finset.mem_singleton_self s₀)
    have h0 : ω₀.1 ⟨s₀, hs₀⟩ = true :=
      mem_restrictedConfigs_iff.mp ω₀.2 ⟨s₀, hs₀⟩ (Finset.mem_singleton_self s₀)
    rw [hu, h0]
  rw [hsum ω', hsum ω₀, add_lt_add_iff_left]
  refine Finset.sum_lt_sum (fun s hs ↦ ?_) ?_
  · have hs_ne : s.1 ≠ s₀ := fun h ↦ (Finset.mem_erase.mp hs).1 (Subtype.ext h)
    rcases lt_or_gt_of_ne (hne s) with hn' | hp'
    · rw [(hω₀_sign s hs_ne).2 hn', isingSpin_false, neg_mul]
      cases ω'.1 s <;> [rw [isingSpin_false]; rw [isingSpin_true]] <;> linarith
    · rw [(hω₀_sign s hs_ne).1 hp', isingSpin_true, one_mul]
      cases ω'.1 s <;> [rw [isingSpin_false]; rw [isingSpin_true]] <;> linarith
  · obtain ⟨s, hs⟩ := hdiff
    have hs_ne : s ≠ ⟨s₀, hs₀⟩ := fun h ↦ by
      have h1 := mem_restrictedConfigs_iff.mp ω'.2 ⟨s₀, hs₀⟩ (Finset.mem_singleton_self s₀)
      have h2 := mem_restrictedConfigs_iff.mp ω₀.2 ⟨s₀, hs₀⟩ (Finset.mem_singleton_self s₀)
      rw [h] at hs; exact hs (h1.trans h2.symm)
    have hs_v : s.1 ≠ s₀ := fun h ↦ hs_ne (Subtype.ext h)
    refine ⟨s, Finset.mem_erase.mpr ⟨hs_ne, Finset.mem_univ s⟩, ?_⟩
    rcases lt_or_gt_of_ne (hne s) with hn' | hp'
    · have h0 := (hω₀_sign s hs_v).2 hn'
      have h1 : ω'.1 s = true := by cases h : ω'.1 s <;> simp_all
      rw [h0, h1, isingSpin_true, isingSpin_false]; linarith
    · have h0 := (hω₀_sign s hs_v).1 hp'
      have h1 : ω'.1 s = false := by cases h : ω'.1 s <;> simp_all
      rw [h0, h1, isingSpin_true, isingSpin_false]; linarith

/-- Example 7, Item 2a downward (`ex:interpolationSingle`, `L2092–2095`): with `mag = false`,
`F = {s₀}`, `sliceByLength X s₀.length = {s₀}`, and equal track parameters `βPlus = βMinus > 0`,
activating `J⁺ = {1}, J⁻ = ∅` on lengths `< s₀.length` (when `X` contains all compositions of
length `< s₀.length`) concentrates `restrictedBoltzmann` as `β → +∞` uniformly over states whose
active sites of length `< s₀.length` are precisely the sub-scales `pitchClassSet s ⊆ pitchClassSet
s₀`. -/
theorem tendsto_interpTrack_downward_eqWeights_atTop {n : ℕ} (hn : 1 ≤ n)
    (X : Finset (Composition n)) {s₀ : Composition n} (hs₀ : s₀ ∈ X)
    (hslice : sliceByLength X s₀.length = {s₀}) {βVol βP : ℝ} (hVol : 0 < βVol) (hP : 0 < βP)
    (eqWeights : Fin n → ℝ) :
    (∀ k : Fin n, (k.1 + 1 < s₀.length → 0 < eqWeights k) ∧
        (s₀.length ≤ k.1 + 1 → eqWeights k = 0)) →
      (∀ s : Composition n, s.length < s₀.length → s ∈ X) →
      let track := interpTrackInteraction false X {s₀} {1} ∅ βVol βP βP eqWeights
      let M : Set {ω : X → Bool // ω ∈ restrictedConfigs X {s₀}} :=
        {ω | ∀ s : X, s.1.length < s₀.length →
          (ω.1 s = true ↔ pitchClassSet s.1 ⊆ pitchClassSet s₀)}
      (∀ ω : {ω : X → Bool // ω ∈ restrictedConfigs X {s₀}},
        Filter.Tendsto (fun β ↦ restrictedBoltzmann X {s₀} (-interactionHamiltonian track) β ω)
          Filter.atTop (nhds (if ω ∈ M then (Set.ncard M : ℝ)⁻¹ else 0))) ∧
      Set.ncard M = 2 ^ (Finset.univ.filter fun s : X ↦ s₀.length < s.1.length).card := by
  classical
  intro hw hXfull track M
  let W : ℝ := ∑ s : X with s.1.length < s₀.length,
    βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ * βP
  have hw_pos : ∀ s : X, s.1.length < s₀.length →
      0 < βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ * βP := fun s hs ↦
    mul_pos (mul_pos hVol ((hw _).1 (by
      dsimp only; have := s.1.length_pos_iff.mpr hn; omega))) hP
  have hw_zero : ∀ s : X, s₀.length ≤ s.1.length →
      eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ = 0 := fun s hs ↦
    (hw _).2 (by dsimp only; have := s.1.length_pos_iff.mpr hn; omega)
  have hE_eq : ∀ ω : {ω : X → Bool // ω ∈ restrictedConfigs X {s₀}},
      interactionHamiltonian track ω.1 = ∑ s : X with s.1.length < s₀.length,
        isingSpin (ω.1 s) * (βVol * eqWeights ⟨s.1.length - 1,
          by have := s.1.length_le; omega⟩ * βP) *
          (if 0 < onCount (interpRegion X {1} ∅ s.1) ω.1 then (1 : ℝ) else -1) := fun ω ↦ by
    rw [interactionHamiltonian_interpTrack hn,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : X ↦ s.1.length < s₀.length),
      add_comm, Finset.sum_eq_zero (fun s hs ↦ by
        rw [hw_zero s (not_lt.mp (Finset.mem_filter.mp hs).2)]; simp), zero_add]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [effectiveOnCount_false]
    by_cases hon : 0 < onCount (interpRegion X {1} ∅ s.1) ω.1
    · rw [iverson_true _ hon, iverson_false _ hon.ne']; simp only [hon, ↓reduceIte]; ring
    · have h0 : onCount (interpRegion X {1} ∅ s.1) ω.1 = 0 :=
        le_antisymm (not_lt.mp hon) (by
          rw [onCount_def]; exact Finset.sum_nonneg fun _ _ ↦ iverson_nonneg _)
      rw [iverson_false _ hon, iverson_true _ h0]; simp only [hon, ↓reduceIte]; ring
  have hle : ∀ ω : {ω : X → Bool // ω ∈ restrictedConfigs X {s₀}},
      -W ≤ -interactionHamiltonian track ω.1 := fun ω ↦ by
    rw [neg_le_neg_iff, hE_eq ω]; refine Finset.sum_le_sum fun s hs ↦ ?_
    have hwp := hw_pos s (Finset.mem_filter.mp hs).2
    by_cases hon : 0 < onCount (interpRegion X {1} ∅ s.1) ω.1 <;> cases ω.1 s <;>
      simp [hon, hwp.le]
  have hstep_sub : ∀ s : Composition n, s.length < s₀.length →
      pitchClassSet s ⊆ pitchClassSet s₀ →
      ∃ t : Composition n, t ∈ X ∧ t.length = s.length + 1 ∧
        pitchClassSet s ⊆ pitchClassSet t ∧ pitchClassSet t ⊆ pitchClassSet s₀ := by
    intro s hsl hsub
    have hss : pitchClassSet s ⊂ pitchClassSet s₀ := by
      refine ⟨hsub, fun hsup ↦ ?_⟩
      have heq := Finset.Subset.antisymm hsub hsup
      have hc := congrArg Finset.card heq
      rw [card_pitchClassSet hn, card_pitchClassSet hn] at hc
      have := s.length_pos_iff.mpr hn; omega
    obtain ⟨i, hi0, his⟩ := Finset.exists_of_ssubset hss
    obtain ⟨t, ht⟩ := exists_comp_pitchClassSet_eq hn (insert i (pitchClassSet s))
    have ht_pos : 0 < t.length := t.length_pos_iff.mpr hn
    have hs_pos : 0 < s.length := s.length_pos_iff.mpr hn
    have htc : t.length = s.length + 1 := by
      have hc := congrArg Finset.card ht
      rw [card_pitchClassSet hn, Finset.card_insert_of_notMem his, card_pitchClassSet hn] at hc
      omega
    have htX : t ∈ X := by
      rcases lt_or_eq_of_le (by omega : t.length ≤ s₀.length) with hlt | heq
      · exact hXfull t hlt
      · have heqs : t = s₀ := pitchClassSet_injective hn (Finset.eq_of_subset_of_card_le
          (ht ▸ Finset.insert_subset hi0 hsub) (by
            rw [card_pitchClassSet hn, card_pitchClassSet hn, heq]))
        exact heqs ▸ hs₀
    exact ⟨t, htX, htc, ht ▸ Finset.subset_insert _ _, ht ▸ Finset.insert_subset hi0 hsub⟩
  have hmax_iff : ∀ ω : {ω : X → Bool // ω ∈ restrictedConfigs X {s₀}},
      interactionHamiltonian track ω.1 = W ↔ ω ∈ M := fun ω ↦ by
    rw [hE_eq ω]
    have hterm_le : ∀ s ∈ Finset.univ.filter (fun s : X ↦ s.1.length < s₀.length),
        isingSpin (ω.1 s) * (βVol * eqWeights ⟨s.1.length - 1,
          by have := s.1.length_le; omega⟩ * βP) *
          (if 0 < onCount (interpRegion X {1} ∅ s.1) ω.1 then (1 : ℝ) else -1) ≤
        βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ * βP := by
      intro s hs; have hwp := hw_pos s (Finset.mem_filter.mp hs).2
      split_ifs <;> cases ω.1 s <;> simp [hwp.le]
    rw [Finset.sum_eq_sum_iff_of_le hterm_le]
    have hlocal : (∀ s : X, s.1.length < s₀.length →
        ((0 < onCount (interpRegion X {1} ∅ s.1) ω.1 → ω.1 s = true) ∧
          (¬ 0 < onCount (interpRegion X {1} ∅ s.1) ω.1 → ω.1 s = false))) ↔ ω ∈ M := by
      constructor
      · intro hloc
        have hind : ∀ d (s : X), s₀.length - s.1.length ≤ d → s.1.length < s₀.length →
            (ω.1 s = true ↔ pitchClassSet s.1 ⊆ pitchClassSet s₀) := by
          intro d; induction d with
          | zero => intro s hd hs; omega
          | succ d ih =>
              intro s hd hs
              have hl := hloc s hs
              by_cases hsub : pitchClassSet s.1 ⊆ pitchClassSet s₀
              · obtain ⟨t, htX, htc, hst, hts₀⟩ := hstep_sub s.1 hs hsub
                have ht_on : ω.1 ⟨t, htX⟩ = true := by
                  rcases lt_or_eq_of_le (by omega : t.length ≤ s₀.length) with hlt | heq
                  · exact (ih ⟨t, htX⟩ (by dsimp only; omega) hlt).mpr hts₀
                  · have hmem : t ∈ sliceByLength X s₀.length := mem_sliceByLength.mpr ⟨htX, heq⟩
                    rw [hslice, Finset.mem_singleton] at hmem
                    exact mem_restrictedConfigs_iff.mp ω.2 ⟨t, htX⟩ (Finset.mem_singleton.mpr hmem)
                have hreg : (⟨t, htX⟩ : X) ∈ interpRegion X {1} ∅ s.1 := by
                  rw [mem_interpRegion_iff]; refine .inl ⟨1, Finset.mem_singleton_self 1, ?_⟩
                  exact interpStepPlus_iff.mpr ⟨le_rfl, hst, htc⟩
                have hon : 0 < onCount (interpRegion X {1} ∅ s.1) ω.1 := by
                  rw [onCount_eq_card_filter, Nat.cast_pos, Finset.card_pos]
                  exact ⟨⟨t, htX⟩, Finset.mem_filter.mpr ⟨hreg, ht_on⟩⟩
                exact iff_of_true (hl.1 hon) hsub
              · have hno : ¬ 0 < onCount (interpRegion X {1} ∅ s.1) ω.1 := by
                  intro hpos; rw [onCount_eq_card_filter, Nat.cast_pos, Finset.card_pos] at hpos
                  obtain ⟨y, hy⟩ := hpos; obtain ⟨hyR, hy_on⟩ := Finset.mem_filter.mp hy
                  rw [mem_interpRegion_iff] at hyR
                  rcases hyR with ⟨j, hj, hstep⟩ | ⟨j, hj, _⟩
                  · rw [Finset.mem_singleton.mp hj] at hstep
                    obtain ⟨_, hsy, hlen⟩ := interpStepPlus_iff.mp hstep
                    have hys₀ : ¬ pitchClassSet y.1 ⊆ pitchClassSet s₀ := fun h ↦ hsub (hsy.trans h)
                    rcases lt_or_eq_of_le (by omega : y.1.length ≤ s₀.length) with hlt | heq
                    · exact hys₀ ((ih y (by omega) hlt).mp hy_on)
                    · have hmem : y.1 ∈ sliceByLength X s₀.length :=
                        mem_sliceByLength.mpr ⟨y.2, heq⟩
                      rw [hslice, Finset.mem_singleton] at hmem
                      exact hys₀ (hmem ▸ le_rfl)
                  · simp at hj
                exact iff_of_false (by rw [hl.2 hno]; decide) hsub
        exact fun s hs ↦ hind s₀.length s (Nat.sub_le _ _) hs
      · intro hM s hs
        by_cases hsub : pitchClassSet s.1 ⊆ pitchClassSet s₀
        · obtain ⟨t, htX, htc, hst, hts₀⟩ := hstep_sub s.1 hs hsub
          have ht_on : ω.1 ⟨t, htX⟩ = true := by
            rcases lt_or_eq_of_le (by omega : t.length ≤ s₀.length) with hlt | heq
            · exact (hM ⟨t, htX⟩ hlt).mpr hts₀
            · have hmem : t ∈ sliceByLength X s₀.length := mem_sliceByLength.mpr ⟨htX, heq⟩
              rw [hslice, Finset.mem_singleton] at hmem
              exact mem_restrictedConfigs_iff.mp ω.2 ⟨t, htX⟩ (Finset.mem_singleton.mpr hmem)
          have hon : 0 < onCount (interpRegion X {1} ∅ s.1) ω.1 := by
            rw [onCount_eq_card_filter, Nat.cast_pos, Finset.card_pos]
            exact ⟨⟨t, htX⟩, Finset.mem_filter.mpr ⟨mem_interpRegion_iff.mpr
              (.inl ⟨1, Finset.mem_singleton_self 1, interpStepPlus_iff.mpr ⟨le_rfl, hst, htc⟩⟩),
              ht_on⟩⟩
          exact ⟨fun _ ↦ (hM s hs).mpr hsub, fun hno ↦ absurd hon hno⟩
        · have hno : ¬ 0 < onCount (interpRegion X {1} ∅ s.1) ω.1 := by
            intro hpos; rw [onCount_eq_card_filter, Nat.cast_pos, Finset.card_pos] at hpos
            obtain ⟨y, hy⟩ := hpos; obtain ⟨hyR, hy_on⟩ := Finset.mem_filter.mp hy
            rw [mem_interpRegion_iff] at hyR
            rcases hyR with ⟨j, hj, hstep⟩ | ⟨j, hj, _⟩
            · rw [Finset.mem_singleton.mp hj] at hstep
              obtain ⟨_, hsy, hlen⟩ := interpStepPlus_iff.mp hstep
              have hys₀ : ¬ pitchClassSet y.1 ⊆ pitchClassSet s₀ := fun h ↦ hsub (hsy.trans h)
              rcases lt_or_eq_of_le (by omega : y.1.length ≤ s₀.length) with hlt | heq
              · exact hys₀ ((hM y hlt).mp hy_on)
              · have hmem : y.1 ∈ sliceByLength X s₀.length := mem_sliceByLength.mpr ⟨y.2, heq⟩
                rw [hslice, Finset.mem_singleton] at hmem; exact hys₀ (hmem ▸ le_rfl)
            · simp at hj
          exact ⟨fun hon ↦ absurd hon hno, fun _ ↦ Bool.eq_false_iff.mpr (mt (hM s hs).mp hsub)⟩
    rw [← hlocal]; constructor
    · intro hall s hs
      have heq := hall s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)
      have hwp := hw_pos s hs
      by_cases hon : 0 < onCount (interpRegion X {1} ∅ s.1) ω.1
      · refine ⟨fun _ ↦ by cases hb : ω.1 s <;> [
          (simp only [hon, ↓reduceIte, hb, isingSpin_false] at heq; linarith); rfl],
          fun hno ↦ absurd hon hno⟩
      · refine ⟨fun h ↦ absurd h hon, fun _ ↦ by cases hb : ω.1 s <;> [rfl;
          (simp only [hon, ↓reduceIte, hb, isingSpin_true] at heq; linarith)]⟩
    · intro hall s hs; have hs' := (Finset.mem_filter.mp hs).2; have hl := hall s hs'
      by_cases hon : 0 < onCount (interpRegion X {1} ∅ s.1) ω.1 <;>
        [simp [hon, hl.1 hon]; simp [hon, hl.2 hon]]
  let ω_ex : {ω : X → Bool // ω ∈ restrictedConfigs X {s₀}} :=
    ⟨fun s ↦ decide (s.1 = s₀ ∨ (s.1.length < s₀.length ∧ pitchClassSet s.1 ⊆ pitchClassSet s₀)),
      by rw [mem_restrictedConfigs_iff]; intro s hs; rw [Finset.mem_singleton.mp hs]; simp⟩
  have hω_ex_M : ω_ex ∈ M := fun s hs ↦ by
    dsimp [ω_ex]; simp only [decide_eq_true_eq, hs, true_and]
    exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ le_rfl) id, Or.inr⟩
  refine ⟨fun ω ↦ (by
      convert tendsto_restrictedBoltzmann_neg_atTop_of_max_set X {s₀}
        (interactionHamiltonian track) W M hle hmax_iff hω_ex_M ω), ?_⟩
  refine ncard_set_eq_two_pow_filter X {s₀} _ M (fun ω₁ hM₁ ω₂ hM₂ s hs ↦ ?_) (fun f ↦ ?_)
  · rcases lt_or_eq_of_le (not_lt.mp hs) with hlt | heq_l
    · exact Bool.eq_iff_iff.mpr ((hM₁ s hlt).trans (hM₂ s hlt).symm)
    · have hs_mem : s.1 ∈ sliceByLength X s₀.length := mem_sliceByLength.mpr ⟨s.2, heq_l⟩
      rw [hslice, Finset.mem_singleton] at hs_mem
      rw [mem_restrictedConfigs_iff.mp ω₁.2 s (Finset.mem_singleton.mpr hs_mem),
        mem_restrictedConfigs_iff.mp ω₂.2 s (Finset.mem_singleton.mpr hs_mem)]
  · let ωf : X → Bool := fun s ↦
      if hs_gt : s₀.length < s.1.length then f ⟨s, hs_gt⟩
      else decide (s.1 = s₀ ∨ (s.1.length < s₀.length ∧ pitchClassSet s.1 ⊆ pitchClassSet s₀))
    refine ⟨⟨ωf, by
      rw [mem_restrictedConfigs_iff]; intro s hs; dsimp only [ωf]
      rw [dite_eq_right (by rw [Finset.mem_singleton.mp hs]; exact lt_irrefl _)]
      simp [Finset.mem_singleton.mp hs]⟩, fun s hs ↦ ?_, fun ⟨s, hs⟩ ↦ by simp [ωf, hs]⟩
    dsimp [ωf]; have hngt : ¬ s₀.length < s.1.length := not_lt_of_gt hs
    simp [hngt, hs, show s.1 ≠ s₀ from fun h ↦ by subst h; omega]

/-- Example 7, Item 2a upward (`ex:interpolationSingle`, `L2103–2104`): symmetric to the downward
equalizer regime, with `mag = false`, `F = {s₀}`, `sliceByLength X s₀.length = {s₀}`, and equal
track parameters `βPlus = βMinus > 0`, activating `J⁺ = ∅, J⁻ = {1}` on lengths `> s₀.length`
(when `X` contains all compositions of length `> s₀.length`) concentrates `restrictedBoltzmann`
as `β → +∞` uniformly over states whose active sites of length `> s₀.length` are precisely the
super-scales `pitchClassSet s₀ ⊆ pitchClassSet s`. -/
theorem tendsto_interpTrack_upward_eqWeights_atTop {n : ℕ} (hn : 1 ≤ n)
    (X : Finset (Composition n)) {s₀ : Composition n} (hs₀ : s₀ ∈ X)
    (hslice : sliceByLength X s₀.length = {s₀}) {βVol βP : ℝ} (hVol : 0 < βVol) (hP : 0 < βP)
    (eqWeights : Fin n → ℝ) :
    (∀ k : Fin n, (s₀.length < k.1 + 1 → 0 < eqWeights k) ∧
        (k.1 + 1 ≤ s₀.length → eqWeights k = 0)) →
      (∀ s : Composition n, s₀.length < s.length → s ∈ X) →
      let track := interpTrackInteraction false X {s₀} ∅ {1} βVol βP βP eqWeights
      let M : Set {ω : X → Bool // ω ∈ restrictedConfigs X {s₀}} :=
        {ω | ∀ s : X, s₀.length < s.1.length →
          (ω.1 s = true ↔ pitchClassSet s₀ ⊆ pitchClassSet s.1)}
      (∀ ω : {ω : X → Bool // ω ∈ restrictedConfigs X {s₀}},
        Filter.Tendsto (fun β ↦ restrictedBoltzmann X {s₀} (-interactionHamiltonian track) β ω)
          Filter.atTop (nhds (if ω ∈ M then (Set.ncard M : ℝ)⁻¹ else 0))) ∧
      Set.ncard M = 2 ^ (Finset.univ.filter fun s : X ↦ s.1.length < s₀.length).card := by
  classical
  intro hw hXfull track M
  let W : ℝ := ∑ s : X with s₀.length < s.1.length,
    βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ * βP
  have hw_pos : ∀ s : X, s₀.length < s.1.length →
      0 < βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ * βP := fun s hs ↦
    mul_pos (mul_pos hVol ((hw _).1 (by
      dsimp only; have := s.1.length_pos_iff.mpr hn; omega))) hP
  have hw_zero : ∀ s : X, s.1.length ≤ s₀.length →
      eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ = 0 := fun s hs ↦
    (hw _).2 (by dsimp only; have := s.1.length_pos_iff.mpr hn; omega)
  have hE_eq : ∀ ω : {ω : X → Bool // ω ∈ restrictedConfigs X {s₀}},
      interactionHamiltonian track ω.1 = ∑ s : X with s₀.length < s.1.length,
        isingSpin (ω.1 s) * (βVol * eqWeights ⟨s.1.length - 1,
          by have := s.1.length_le; omega⟩ * βP) *
          (if 0 < onCount (interpRegion X ∅ {1} s.1) ω.1 then (1 : ℝ) else -1) := fun ω ↦ by
    rw [interactionHamiltonian_interpTrack hn,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : X ↦ s₀.length < s.1.length),
      add_comm, Finset.sum_eq_zero (fun s hs ↦ by
        rw [hw_zero s (not_lt.mp (Finset.mem_filter.mp hs).2)]; simp), zero_add]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [effectiveOnCount_false]
    by_cases hon : 0 < onCount (interpRegion X ∅ {1} s.1) ω.1
    · rw [iverson_true _ hon, iverson_false _ hon.ne']; simp only [hon, ↓reduceIte]; ring
    · have h0 : onCount (interpRegion X ∅ {1} s.1) ω.1 = 0 :=
        le_antisymm (not_lt.mp hon) (by
          rw [onCount_def]; exact Finset.sum_nonneg fun _ _ ↦ iverson_nonneg _)
      rw [iverson_false _ hon, iverson_true _ h0]; simp only [hon, ↓reduceIte]; ring
  have hle : ∀ ω : {ω : X → Bool // ω ∈ restrictedConfigs X {s₀}},
      -W ≤ -interactionHamiltonian track ω.1 := fun ω ↦ by
    rw [neg_le_neg_iff, hE_eq ω]; refine Finset.sum_le_sum fun s hs ↦ ?_
    have hwp := hw_pos s (Finset.mem_filter.mp hs).2
    by_cases hon : 0 < onCount (interpRegion X ∅ {1} s.1) ω.1 <;> cases ω.1 s <;>
      simp [hon, hwp.le]
  have hstep_sup : ∀ s : Composition n, s₀.length < s.length →
      pitchClassSet s₀ ⊆ pitchClassSet s →
      ∃ t : Composition n, t ∈ X ∧ s.length = t.length + 1 ∧
        pitchClassSet s₀ ⊆ pitchClassSet t ∧ pitchClassSet t ⊆ pitchClassSet s := by
    intro s hsl hsub
    have hss : pitchClassSet s₀ ⊂ pitchClassSet s := by
      refine ⟨hsub, fun hsup ↦ ?_⟩
      have heq := Finset.Subset.antisymm hsub hsup
      have hc := congrArg Finset.card heq
      rw [card_pitchClassSet hn, card_pitchClassSet hn] at hc
      have := s₀.length_pos_iff.mpr hn; omega
    obtain ⟨i, his, hi0⟩ := Finset.exists_of_ssubset hss
    obtain ⟨t, ht⟩ := exists_comp_pitchClassSet_eq hn ((pitchClassSet s).erase i)
    have ht_pos : 0 < t.length := t.length_pos_iff.mpr hn
    have hs_pos : 0 < s.length := s.length_pos_iff.mpr hn
    have ht_len : s.length = t.length + 1 := by
      have hc := congrArg Finset.card ht
      rw [card_pitchClassSet hn, Finset.card_erase_of_mem his, card_pitchClassSet hn] at hc
      have hcard_pos : 0 < (pitchClassSet s).card := Finset.card_pos.mpr ⟨i, his⟩
      rw [card_pitchClassSet hn] at hcard_pos
      omega
    have ht_sup : pitchClassSet s₀ ⊆ pitchClassSet t := fun j hj ↦ by
      rw [ht, Finset.mem_erase]
      exact ⟨fun heq ↦ hi0 (heq ▸ hj), hsub hj⟩
    have htX : t ∈ X := by
      rcases lt_or_eq_of_le (by omega : s₀.length ≤ t.length) with hlt | heq
      · exact hXfull t hlt
      · have heqs : t = s₀ := pitchClassSet_injective hn (Finset.eq_of_subset_of_card_le
          ht_sup (by rw [card_pitchClassSet hn, card_pitchClassSet hn, heq])).symm
        exact heqs ▸ hs₀
    exact ⟨t, htX, ht_len, ht_sup, ht ▸ Finset.erase_subset _ _⟩
  have hmax_iff : ∀ ω : {ω : X → Bool // ω ∈ restrictedConfigs X {s₀}},
      interactionHamiltonian track ω.1 = W ↔ ω ∈ M := fun ω ↦ by
    rw [hE_eq ω]
    have hterm_le : ∀ s ∈ Finset.univ.filter (fun s : X ↦ s₀.length < s.1.length),
        isingSpin (ω.1 s) * (βVol * eqWeights ⟨s.1.length - 1,
          by have := s.1.length_le; omega⟩ * βP) *
          (if 0 < onCount (interpRegion X ∅ {1} s.1) ω.1 then (1 : ℝ) else -1) ≤
        βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ * βP := by
      intro s hs; have hwp := hw_pos s (Finset.mem_filter.mp hs).2
      split_ifs <;> cases ω.1 s <;> simp [hwp.le]
    rw [Finset.sum_eq_sum_iff_of_le hterm_le]
    have hlocal : (∀ s : X, s₀.length < s.1.length →
        ((0 < onCount (interpRegion X ∅ {1} s.1) ω.1 → ω.1 s = true) ∧
          (¬ 0 < onCount (interpRegion X ∅ {1} s.1) ω.1 → ω.1 s = false))) ↔ ω ∈ M := by
      constructor
      · intro hloc
        have hind : ∀ d (s : X), s.1.length - s₀.length ≤ d → s₀.length < s.1.length →
            (ω.1 s = true ↔ pitchClassSet s₀ ⊆ pitchClassSet s.1) := by
          intro d; induction d with
          | zero => intro s hd hs; omega
          | succ d ih =>
              intro s hd hs
              have hl := hloc s hs
              by_cases hsub : pitchClassSet s₀ ⊆ pitchClassSet s.1
              · obtain ⟨t, htX, htc, hts₀, hts⟩ := hstep_sup s.1 hs hsub
                have ht_on : ω.1 ⟨t, htX⟩ = true := by
                  rcases lt_or_eq_of_le (by omega : s₀.length ≤ t.length) with hlt | heq
                  · exact (ih ⟨t, htX⟩ (by dsimp only; omega) hlt).mpr hts₀
                  · have hmem : t ∈ sliceByLength X s₀.length :=
                      mem_sliceByLength.mpr ⟨htX, heq.symm⟩
                    rw [hslice, Finset.mem_singleton] at hmem
                    exact mem_restrictedConfigs_iff.mp ω.2 ⟨t, htX⟩
                      (Finset.mem_singleton.mpr hmem)
                have hreg : (⟨t, htX⟩ : X) ∈ interpRegion X ∅ {1} s.1 := by
                  rw [mem_interpRegion_iff]; refine .inr ⟨1, Finset.mem_singleton_self 1, ?_⟩
                  exact interpStepMinus_iff.mpr (interpStepPlus_iff.mpr ⟨le_rfl, hts, htc⟩)
                have hon : 0 < onCount (interpRegion X ∅ {1} s.1) ω.1 := by
                  rw [onCount_eq_card_filter, Nat.cast_pos, Finset.card_pos]
                  exact ⟨⟨t, htX⟩, Finset.mem_filter.mpr ⟨hreg, ht_on⟩⟩
                exact iff_of_true (hl.1 hon) hsub
              · have hno : ¬ 0 < onCount (interpRegion X ∅ {1} s.1) ω.1 := by
                  intro hpos; rw [onCount_eq_card_filter, Nat.cast_pos, Finset.card_pos] at hpos
                  obtain ⟨y, hy⟩ := hpos; obtain ⟨hyR, hy_on⟩ := Finset.mem_filter.mp hy
                  rw [mem_interpRegion_iff] at hyR
                  rcases hyR with ⟨j, hj, _⟩ | ⟨j, hj, hstep⟩
                  · simp at hj
                  · rw [Finset.mem_singleton.mp hj] at hstep
                    obtain ⟨_, hys, hlen⟩ := interpStepPlus_iff.mp (interpStepMinus_iff.mp hstep)
                    have hs₀y : ¬ pitchClassSet s₀ ⊆ pitchClassSet y.1 := fun h ↦ hsub (h.trans hys)
                    rcases lt_or_eq_of_le (by omega : s₀.length ≤ y.1.length) with hlt | heq
                    · exact hs₀y ((ih y (by omega) hlt).mp hy_on)
                    · have hmem : y.1 ∈ sliceByLength X s₀.length :=
                        mem_sliceByLength.mpr ⟨y.2, heq.symm⟩
                      rw [hslice, Finset.mem_singleton] at hmem
                      exact hs₀y (hmem ▸ le_rfl)
                exact iff_of_false (by rw [hl.2 hno]; decide) hsub
        exact fun s hs ↦ hind n s (by have := s.1.length_le; omega) hs
      · intro hM s hs
        by_cases hsub : pitchClassSet s₀ ⊆ pitchClassSet s.1
        · obtain ⟨t, htX, htc, hts₀, hts⟩ := hstep_sup s.1 hs hsub
          have ht_on : ω.1 ⟨t, htX⟩ = true := by
            rcases lt_or_eq_of_le (by omega : s₀.length ≤ t.length) with hlt | heq
            · exact (hM ⟨t, htX⟩ hlt).mpr hts₀
            · have hmem : t ∈ sliceByLength X s₀.length := mem_sliceByLength.mpr ⟨htX, heq.symm⟩
              rw [hslice, Finset.mem_singleton] at hmem
              exact mem_restrictedConfigs_iff.mp ω.2 ⟨t, htX⟩ (Finset.mem_singleton.mpr hmem)
          have hon : 0 < onCount (interpRegion X ∅ {1} s.1) ω.1 := by
            rw [onCount_eq_card_filter, Nat.cast_pos, Finset.card_pos]
            exact ⟨⟨t, htX⟩, Finset.mem_filter.mpr ⟨mem_interpRegion_iff.mpr
              (.inr ⟨1, Finset.mem_singleton_self 1,
                interpStepMinus_iff.mpr (interpStepPlus_iff.mpr ⟨le_rfl, hts, htc⟩)⟩), ht_on⟩⟩
          exact ⟨fun _ ↦ (hM s hs).mpr hsub, fun hno ↦ absurd hon hno⟩
        · have hno : ¬ 0 < onCount (interpRegion X ∅ {1} s.1) ω.1 := by
            intro hpos; rw [onCount_eq_card_filter, Nat.cast_pos, Finset.card_pos] at hpos
            obtain ⟨y, hy⟩ := hpos; obtain ⟨hyR, hy_on⟩ := Finset.mem_filter.mp hy
            rw [mem_interpRegion_iff] at hyR
            rcases hyR with ⟨j, hj, _⟩ | ⟨j, hj, hstep⟩
            · simp at hj
            · rw [Finset.mem_singleton.mp hj] at hstep
              obtain ⟨_, hys, hlen⟩ := interpStepPlus_iff.mp (interpStepMinus_iff.mp hstep)
              have hs₀y : ¬ pitchClassSet s₀ ⊆ pitchClassSet y.1 := fun h ↦ hsub (h.trans hys)
              rcases lt_or_eq_of_le (by omega : s₀.length ≤ y.1.length) with hlt | heq
              · exact hs₀y ((hM y hlt).mp hy_on)
              · have hmem : y.1 ∈ sliceByLength X s₀.length := mem_sliceByLength.mpr ⟨y.2, heq.symm⟩
                rw [hslice, Finset.mem_singleton] at hmem; exact hs₀y (hmem ▸ le_rfl)
          exact ⟨fun hon ↦ absurd hon hno, fun _ ↦ Bool.eq_false_iff.mpr (mt (hM s hs).mp hsub)⟩
    rw [← hlocal]; constructor
    · intro hall s hs
      have heq := hall s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)
      have hwp := hw_pos s hs
      by_cases hon : 0 < onCount (interpRegion X ∅ {1} s.1) ω.1
      · refine ⟨fun _ ↦ ?_, fun hno ↦ absurd hon hno⟩
        by_contra hne
        have hf : ω.1 s = false := Bool.eq_false_iff.mpr hne
        simp only [hon, ↓reduceIte, hf, isingSpin_false] at heq
        linarith
      · refine ⟨fun h ↦ absurd h hon, fun _ ↦ ?_⟩
        by_contra hne
        have ht : ω.1 s = true := Bool.eq_true_of_not_eq_false hne
        simp only [hon, ↓reduceIte, ht, isingSpin_true] at heq
        linarith
    · intro hall s hs; have hs' := (Finset.mem_filter.mp hs).2; have hl := hall s hs'
      by_cases hon : 0 < onCount (interpRegion X ∅ {1} s.1) ω.1 <;>
        [simp [hon, hl.1 hon]; simp [hon, hl.2 hon]]
  let ω_ex : {ω : X → Bool // ω ∈ restrictedConfigs X {s₀}} :=
    ⟨fun s ↦ decide (s.1 = s₀ ∨ (s₀.length < s.1.length ∧ pitchClassSet s₀ ⊆ pitchClassSet s.1)),
      by rw [mem_restrictedConfigs_iff]; intro s hs; rw [Finset.mem_singleton.mp hs]; simp⟩
  have hω_ex_M : ω_ex ∈ M := fun s hs ↦ by
    dsimp [ω_ex]; simp only [decide_eq_true_eq, hs, true_and]
    exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ le_rfl) id, Or.inr⟩
  refine ⟨fun ω ↦ by
      convert tendsto_restrictedBoltzmann_neg_atTop_of_max_set X {s₀}
        (interactionHamiltonian track) W M hle hmax_iff hω_ex_M ω,
    ncard_set_eq_two_pow_filter X {s₀} _ M ?_ ?_⟩
  · intro ω₁ hM₁ ω₂ hM₂ s hs
    rcases lt_or_eq_of_le (not_lt.mp hs) with hgt | heq_l
    · exact Bool.eq_iff_iff.mpr ((hM₁ s hgt).trans (hM₂ s hgt).symm)
    · have hs_mem : s.1 ∈ sliceByLength X s₀.length := mem_sliceByLength.mpr ⟨s.2, heq_l.symm⟩
      rw [hslice, Finset.mem_singleton] at hs_mem
      have hss : s.1 ∈ ({s₀} : Finset (Composition n)) := Finset.mem_singleton.mpr hs_mem
      rw [mem_restrictedConfigs_iff.mp ω₁.2 s hss, mem_restrictedConfigs_iff.mp ω₂.2 s hss]
  · intro f
    let ωf : X → Bool := fun s ↦
      if hs_lt : s.1.length < s₀.length then f ⟨s, hs_lt⟩
      else decide (s.1 = s₀ ∨ (s₀.length < s.1.length ∧ pitchClassSet s₀ ⊆ pitchClassSet s.1))
    have hωf_r : ωf ∈ restrictedConfigs X {s₀} := by
      rw [mem_restrictedConfigs_iff]; intro s hs; dsimp only [ωf]
      rw [dite_eq_right (by rw [Finset.mem_singleton.mp hs]; exact lt_irrefl _)]
      simp [Finset.mem_singleton.mp hs]
    refine ⟨⟨ωf, hωf_r⟩, fun s hs ↦ ?_, fun ⟨s, hs⟩ ↦ by simp [ωf, hs]⟩
    dsimp [ωf]; have hnlt : ¬ s.1.length < s₀.length := not_lt_of_gt hs
    simp [hnlt, hs, show s.1 ≠ s₀ from fun h ↦ by subst h; omega]

/-- Example 7, Item 2b (`ex:interpolationSingle`, `L2096–2105`): at a single stage length `k`
where `eqWeights` is positive only on `k - 1`, all active neighbor-layer sites (`k + 1` for
downward `J⁺ = {1}`, or `k - 1` for upward `J⁻ = {1}`) are frozen (`⊆ F`), and no frozen
length-`k` site lacks neighbors in `interpRegion`, `restrictedBoltzmann` concentrates as `β → +∞`
onto configurations whose length-`k` sites are active iff their interpolation neighborhood in `X`
is nonempty (`subspaceLocalStep` and `freezeLocalStep` select precisely these). -/
theorem interpTrack_stage_step_equilibrium {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (isDown : Bool) (X F : Finset (Composition n)) {βVol βPlus βMinus : ℝ}
    (hVol : 0 < βVol) (hPlus : 0 < βPlus) (hMinus : 0 < βMinus) (eqWeights : Fin n → ℝ)
    (hw_k : 0 < eqWeights ⟨k - 1, by omega⟩)
    (hw_ne : ∀ j : Fin n, j.1 + 1 ≠ k → eqWeights j = 0)
    (hFrozenNbr : ∀ y : X, y.1.length = (if isDown then k + 1 else k - 1) → y.1 ∈ F)
    (hNoDeadFreeze : ∀ s : X, s.1.length = k → s.1 ∈ F →
      (interpRegion X (if isDown then {1} else ∅) (if isDown then ∅ else {1}) s.1).Nonempty) :
    let JPlus : Finset ℕ := if isDown then {1} else ∅
    let JMinus : Finset ℕ := if isDown then ∅ else {1}
    let track := interpTrackInteraction false X F JPlus JMinus βVol βPlus βMinus eqWeights
    let M : Set {ω : X → Bool // ω ∈ restrictedConfigs X F} :=
      {ω | ∀ s : X, s.1.length = k →
        (ω.1 s = true ↔ (interpRegion X JPlus JMinus s.1).Nonempty)}
    (∀ ω : {ω : X → Bool // ω ∈ restrictedConfigs X F},
      Filter.Tendsto (fun β ↦ restrictedBoltzmann X F (-interactionHamiltonian track) β ω)
        Filter.atTop (nhds (if ω ∈ M then (Set.ncard M : ℝ)⁻¹ else 0))) ∧
    Set.ncard M = 2 ^ (Finset.univ.filter fun s : X ↦ s.1.length ≠ k ∧ s.1 ∉ F).card := by
  classical
  intro JPlus JMinus track M
  have hsubF : ∀ (s : X) (y : X), s.1.length = k → y ∈ interpRegion X JPlus JMinus s.1 →
      y.1 ∈ F := by
    intro s y hsl hy
    rw [mem_interpRegion_iff] at hy
    refine hFrozenNbr y ?_
    cases isDown
    · rcases hy with ⟨j, hj, _⟩ | ⟨j, hj, hstep⟩
      · simp [JPlus] at hj
      · simp only [JMinus, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hj; subst hj
        obtain ⟨_, _, hlen⟩ := interpStepPlus_iff.mp (interpStepMinus_iff.mp hstep)
        simp; omega
    · rcases hy with ⟨j, hj, hstep⟩ | ⟨j, hj, _⟩
      · simp only [JPlus, ↓reduceIte, Finset.mem_singleton] at hj; subst hj
        obtain ⟨_, _, hlen⟩ := interpStepPlus_iff.mp hstep
        simp; omega
      · simp [JMinus] at hj
  let W : ℝ := ∑ s : X with s.1.length = k,
    βVol * eqWeights ⟨k - 1, by omega⟩ *
      (if (interpRegion X JPlus JMinus s.1).Nonempty then βPlus else βMinus)
  have hE : ∀ ω' : {ω : X → Bool // ω ∈ restrictedConfigs X F},
      interactionHamiltonian track ω'.1 = ∑ s : X with s.1.length = k,
        isingSpin (ω'.1 s) * (βVol * eqWeights ⟨k - 1, by omega⟩ *
          (if (interpRegion X JPlus JMinus s.1).Nonempty then βPlus else -βMinus)) := fun ω' ↦ by
    rw [interactionHamiltonian_interpTrack hn,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : X ↦ s.1.length = k), add_comm,
      Finset.sum_eq_zero (fun s hs ↦ by
        have hspos := s.1.length_pos_iff.mpr hn
        have hsne : s.1.length ≠ k := (Finset.mem_filter.mp hs).2
        have hne : (⟨s.1.length - 1, by have := s.1.length_le; omega⟩ : Fin n).1 + 1 ≠ k := by
          change s.1.length - 1 + 1 ≠ k; omega
        rw [hw_ne _ hne]; simp), zero_add]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsl : s.1.length = k := (Finset.mem_filter.mp hs).2
    have hidx : (⟨s.1.length - 1, by have := s.1.length_le; omega⟩ : Fin n) =
        ⟨k - 1, by omega⟩ := Fin.ext (by simp [hsl])
    rw [hidx, effectiveOnCount_false]
    have hon_iff : 0 < onCount (interpRegion X JPlus JMinus s.1) ω'.1 ↔
        (interpRegion X JPlus JMinus s.1).Nonempty := by
      rw [onCount_eq_card_filter, Nat.cast_pos, Finset.card_pos]
      refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, (Finset.mem_filter.mp hy).1⟩, fun ⟨y, hy⟩ ↦ ⟨y,
        Finset.mem_filter.mpr ⟨hy, mem_restrictedConfigs_iff.mp ω'.2 y (hsubF s y hsl hy)⟩⟩⟩
    have hzero_iff : onCount (interpRegion X JPlus JMinus s.1) ω'.1 = 0 ↔
        ¬ (interpRegion X JPlus JMinus s.1).Nonempty := by
      have hnn : 0 ≤ onCount (interpRegion X JPlus JMinus s.1) ω'.1 := by
        rw [onCount_def]; exact Finset.sum_nonneg fun _ _ ↦ iverson_nonneg _
      exact ⟨fun h0 hn ↦ absurd (h0 ▸ hon_iff.mpr hn) (lt_irrefl 0),
        fun hne ↦ le_antisymm (not_lt.mp (mt hon_iff.mp hne)) hnn⟩
    by_cases hne : (interpRegion X JPlus JMinus s.1).Nonempty
    · rw [iverson_true _ (hon_iff.mpr hne), iverson_false _ (mt hzero_iff.mp (not_not.mpr hne))]
      simp [hne]
    · rw [iverson_false _ (mt hon_iff.mp hne), iverson_true _ (hzero_iff.mpr hne)]
      simp [hne]
  have hle : ∀ ω' : {ω : X → Bool // ω ∈ restrictedConfigs X F},
      -W ≤ -interactionHamiltonian track ω'.1 := fun ω' ↦ by
    rw [neg_le_neg_iff, hE ω']; refine Finset.sum_le_sum fun s _ ↦ ?_
    by_cases hne : (interpRegion X JPlus JMinus s.1).Nonempty
    · have hp : 0 < βVol * eqWeights ⟨k - 1, by omega⟩ * βPlus :=
        mul_pos (mul_pos hVol hw_k) hPlus
      simp only [hne, ↓reduceIte]; cases ω'.1 s <;> [simp; simp]; linarith
    · have hp : 0 < βVol * eqWeights ⟨k - 1, by omega⟩ * βMinus :=
        mul_pos (mul_pos hVol hw_k) hMinus
      simp only [hne, ↓reduceIte]; cases ω'.1 s <;> [simp; simp]; linarith
  have hmax_iff : ∀ ω' : {ω : X → Bool // ω ∈ restrictedConfigs X F},
      interactionHamiltonian track ω'.1 = W ↔ ω' ∈ M := fun ω' ↦ by
    rw [hE ω']
    have hterm_le : ∀ s ∈ Finset.univ.filter (fun s : X ↦ s.1.length = k),
        isingSpin (ω'.1 s) * (βVol * eqWeights ⟨k - 1, by omega⟩ *
          (if (interpRegion X JPlus JMinus s.1).Nonempty then βPlus else -βMinus)) ≤
        βVol * eqWeights ⟨k - 1, by omega⟩ *
          (if (interpRegion X JPlus JMinus s.1).Nonempty then βPlus else βMinus) := by
      intro s _
      by_cases hne : (interpRegion X JPlus JMinus s.1).Nonempty
      · have hp : 0 < βVol * eqWeights ⟨k - 1, by omega⟩ * βPlus :=
          mul_pos (mul_pos hVol hw_k) hPlus
        simp only [hne, ↓reduceIte]; cases ω'.1 s <;> [simp; simp]; linarith
      · have hp : 0 < βVol * eqWeights ⟨k - 1, by omega⟩ * βMinus :=
          mul_pos (mul_pos hVol hw_k) hMinus
        simp only [hne, ↓reduceIte]; cases ω'.1 s <;> [simp; simp]; linarith
    rw [Finset.sum_eq_sum_iff_of_le hterm_le]
    refine ⟨fun h s hsl ↦ ?_, fun h s hs ↦ ?_⟩
    · have heq := h s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsl⟩)
      by_cases hne : (interpRegion X JPlus JMinus s.1).Nonempty
      · have hp : 0 < βVol * eqWeights ⟨k - 1, by omega⟩ * βPlus :=
          mul_pos (mul_pos hVol hw_k) hPlus
        simp only [hne, ↓reduceIte] at heq
        refine iff_of_true ?_ hne
        cases hb : ω'.1 s <;> [(rw [hb, isingSpin_false] at heq; linarith); rfl]
      · have hp : 0 < βVol * eqWeights ⟨k - 1, by omega⟩ * βMinus :=
          mul_pos (mul_pos hVol hw_k) hMinus
        simp only [hne, ↓reduceIte] at heq
        refine iff_of_false ?_ hne
        cases hb : ω'.1 s <;> [decide; (rw [hb, isingSpin_true] at heq; linarith)]
    · have hne_iff := h s (Finset.mem_filter.mp hs).2
      by_cases hne : (interpRegion X JPlus JMinus s.1).Nonempty
      · simp [hne, hne_iff.mpr hne]
      · simp [hne, Bool.eq_false_iff.mpr (mt hne_iff.mp hne)]
  let ω_ex : {ω : X → Bool // ω ∈ restrictedConfigs X F} :=
    ⟨fun s ↦ if s.1 ∈ F then true else decide ((interpRegion X JPlus JMinus s.1).Nonempty),
      by rw [mem_restrictedConfigs_iff]; intro s hs; simp [hs]⟩
  have hω_ex_M : ω_ex ∈ M := fun s hsl ↦ by
    dsimp [ω_ex]; split_ifs with hsF
    · exact iff_of_true rfl (hNoDeadFreeze s hsl hsF)
    · exact decide_eq_true_iff
  refine ⟨fun ω ↦ by
      convert tendsto_restrictedBoltzmann_neg_atTop_of_max_set X F
        (interactionHamiltonian track) W M hle hmax_iff hω_ex_M ω,
    ncard_set_eq_two_pow_filter X F _ M ?_ ?_⟩
  · intro ω₁ hM₁ ω₂ hM₂ s hs
    by_cases hsF : s.1 ∈ F
    · rw [mem_restrictedConfigs_iff.mp ω₁.2 s hsF, mem_restrictedConfigs_iff.mp ω₂.2 s hsF]
    · have hsl : s.1.length = k := by by_contra hne; exact hs ⟨hne, hsF⟩
      exact Bool.eq_iff_iff.mpr ((hM₁ s hsl).trans (hM₂ s hsl).symm)
  · intro f
    let ωf : X → Bool := fun s ↦
      if hsF : s.1 ∈ F then true
      else if hsl : s.1.length = k then decide ((interpRegion X JPlus JMinus s.1).Nonempty)
      else f ⟨s, hsl, hsF⟩
    have hωf_r : ωf ∈ restrictedConfigs X F := by
      rw [mem_restrictedConfigs_iff]; intro s hs; simp [ωf, hs]
    refine ⟨⟨ωf, hωf_r⟩, fun s hsl ↦ ?_, fun ⟨s, hs⟩ ↦ by simp [ωf, hs.1, hs.2]⟩
    dsimp [ωf]; split_ifs with hsF
    · exact iff_of_true rfl (hNoDeadFreeze s hsl hsF)
    · exact decide_eq_true_iff

/-- Example 7, Item 3 asymmetric (`ex:interpolationSingle`, `L2106–2112`): for `2 ≤ n`,
`X = Finset.univ`, `F = ∅`, and `J⁺ = J⁻ = {1}` with `0 < βMinus < βPlus`, every scale has an
adjacent neighbor in `interpolationNetwork n` and `boltzmannDist (-interactionHamiltonian track) β`
converges as `β → +∞` to the Dirac point mass on `all On`. -/
theorem tendsto_interpTrack_one_one_atTop_of_asym {n : ℕ} (hn : 2 ≤ n)
    {βVol βPlus βMinus : ℝ} (hVol : 0 < βVol) (hMinus : 0 < βMinus) (hlt : βMinus < βPlus)
    {eqWeights : Fin n → ℝ} (hw : ∀ k, 0 < eqWeights k)
    (ω : ↥(Finset.univ : Finset (Composition n)) → Bool) :
    let X : Finset (Composition n) := Finset.univ
    let track := interpTrackInteraction false X ∅ {1} {1} βVol βPlus βMinus eqWeights
    Filter.Tendsto (fun β ↦ boltzmannDist (-interactionHamiltonian track) β ω)
      Filter.atTop (nhds (if ω = fun _ ↦ true then 1 else 0)) := by
  intro X track
  have hn1 : 1 ≤ n := by omega
  let ω₀ : X → Bool := fun _ ↦ true
  have hnbr : ∀ s : X, (interpRegion X {1} {1} s.1).Nonempty := fun s ↦ by
    let e := interpolationNetworkIsoHypercube n hn1
    let i₀ : Fin (n - 1) := ⟨0, by omega⟩
    let y : Composition n := e.symm (Function.update (e s.1) i₀ (!(e s.1 i₀)))
    have hadj : (interpolationNetwork n).Adj s.1 y := by
      rw [← e.map_adj_iff, e.apply_symm_apply]
      exact SimpleGraph.adj_hypercubeGraph_update (e s.1) i₀ (by simp)
    exact ⟨⟨y, Finset.mem_univ y⟩,
      (mem_interpRegion_one_one_iff_adj hn1 s ⟨y, Finset.mem_univ y⟩).mpr hadj⟩
  have hE : ∀ ω' : X → Bool, interactionHamiltonian track ω' = ∑ s : X,
      isingSpin (ω' s) * (βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
        (if 0 < onCount (interpRegion X {1} {1} s.1) ω' then βPlus else -βMinus)) := fun ω' ↦
    interactionHamiltonian_interpTrack_false_eq hn1 X ∅ {1} {1} βVol βPlus βMinus eqWeights ω'
  refine tendsto_boltzmannDist_neg_atTop_of_unique_max (interactionHamiltonian track)
    (fun ω' hne ↦ ?_) ω
  rw [hE ω', hE ω₀]
  have hterm_le : ∀ s ∈ (Finset.univ : Finset X),
      isingSpin (ω' s) * (βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
        (if 0 < onCount (interpRegion X {1} {1} s.1) ω' then βPlus else -βMinus)) ≤
      isingSpin (ω₀ s) * (βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
        (if 0 < onCount (interpRegion X {1} {1} s.1) ω₀ then βPlus else -βMinus)) := fun s _ ↦ by
    have hon₀ : 0 < onCount (interpRegion X {1} {1} s.1) ω₀ := by
      obtain ⟨y, hy⟩ := hnbr s
      rw [onCount_eq_card_filter, Nat.cast_pos, Finset.card_pos]
      exact ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
    have hwp : 0 < βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ :=
      mul_pos hVol (hw _)
    simp only [ω₀, isingSpin_true, one_mul, hon₀, ↓reduceIte]
    split_ifs <;> cases ω' s <;> simp <;> nlinarith
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : X, ω' s₀ ≠ ω₀ s₀ := by
    by_contra hno; push Not at hno; exact hne (funext hno)
  refine Finset.sum_lt_sum hterm_le ⟨s₀, Finset.mem_univ s₀, ?_⟩
  have hf : ω' s₀ = false := by cases h : ω' s₀ <;> simp_all [ω₀]
  have hon₀ : 0 < onCount (interpRegion X {1} {1} s₀.1) ω₀ := by
    obtain ⟨y, hy⟩ := hnbr s₀
    rw [onCount_eq_card_filter, Nat.cast_pos, Finset.card_pos]
    exact ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
  have hwp : 0 < βVol * eqWeights ⟨s₀.1.length - 1, by have := s₀.1.length_le; omega⟩ :=
    mul_pos hVol (hw _)
  simp only [ω₀, hf, isingSpin_false, isingSpin_true, one_mul, hon₀, ↓reduceIte]
  split_ifs <;> nlinarith

/-- Example 7, Item 3 equal-slider discrepancy (`ex:interpolationSingle`, `L2107–2112`): when
`βPlus = βMinus = βP > 0` ("all sliders all the way up"), `all On` and `all Off` achieve the exact
same maximal energy, and connectedness of `interpolationNetwork n` (`2 ≤ n`) forces
`boltzmannDist (-interactionHamiltonian track) β` to split `1 / 2` on `all On` and `1 / 2` on
`all Off` rather than converging to `all On`. -/
theorem tendsto_interpTrack_one_one_atTop_eq_tie {n : ℕ} (hn : 2 ≤ n)
    {βVol βP : ℝ} (hVol : 0 < βVol) (hP : 0 < βP)
    {eqWeights : Fin n → ℝ} (hw : ∀ k, 0 < eqWeights k)
    (ω : ↥(Finset.univ : Finset (Composition n)) → Bool) :
    let X : Finset (Composition n) := Finset.univ
    let track := interpTrackInteraction false X ∅ {1} {1} βVol βP βP eqWeights
    Filter.Tendsto (fun β ↦ boltzmannDist (-interactionHamiltonian track) β ω)
      Filter.atTop (nhds (if ω = (fun _ ↦ true) ∨ ω = (fun _ ↦ false) then 1 / 2 else 0)) := by
  classical
  intro X track
  have hn1 : 1 ≤ n := by omega
  have hnbr : ∀ s : X, (interpRegion X {1} {1} s.1).Nonempty := fun s ↦ by
    let e := interpolationNetworkIsoHypercube n hn1
    let i₀ : Fin (n - 1) := ⟨0, by omega⟩
    let y : Composition n := e.symm (Function.update (e s.1) i₀ (!(e s.1 i₀)))
    have hadj : (interpolationNetwork n).Adj s.1 y := by
      rw [← e.map_adj_iff, e.apply_symm_apply]
      exact SimpleGraph.adj_hypercubeGraph_update (e s.1) i₀ (by simp)
    exact ⟨⟨y, Finset.mem_univ y⟩,
      (mem_interpRegion_one_one_iff_adj hn1 s ⟨y, Finset.mem_univ y⟩).mpr hadj⟩
  let W : ℝ :=
    ∑ s : X, βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ * βP
  have hE : ∀ ω' : X → Bool, interactionHamiltonian track ω' = ∑ s : X,
      isingSpin (ω' s) *
        (βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ * βP) *
        (if 0 < onCount (interpRegion X {1} {1} s.1) ω' then (1 : ℝ) else -1) := fun ω' ↦ by
    rw [interactionHamiltonian_interpTrack_false_eq hn1]
    exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
  have hterm_le : ∀ (ω' : X → Bool) (s : X),
      isingSpin (ω' s) *
        (βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ * βP) *
        (if 0 < onCount (interpRegion X {1} {1} s.1) ω' then (1 : ℝ) else -1) ≤
      βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ * βP := fun ω' s ↦ by
    have hwp : 0 < βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ * βP :=
      mul_pos (mul_pos hVol (hw _)) hP
    split_ifs <;> cases ω' s <;> simp [hwp.le]
  have hle : ∀ ω' : X → Bool, -W ≤ -interactionHamiltonian track ω' := fun ω' ↦ by
    rw [neg_le_neg_iff, hE ω']; exact Finset.sum_le_sum fun s _ ↦ hterm_le ω' s
  have hmax_iff : ∀ ω' : X → Bool,
      interactionHamiltonian track ω' = W ↔
        ω' = (fun _ ↦ true) ∨ ω' = (fun _ ↦ false) := fun ω' ↦ by
    rw [hE ω', Finset.sum_eq_sum_iff_of_le (fun s _ ↦ hterm_le ω' s)]
    constructor
    · intro h
      have hadj_eq : ∀ u v : X, (interpolationNetwork n).Adj u.1 v.1 → ω' u = ω' v := by
        intro u v huv
        have hstep : ∀ s : X,
            (ω' s = true → 0 < onCount (interpRegion X {1} {1} s.1) ω') ∧
            (ω' s = false → ¬ 0 < onCount (interpRegion X {1} {1} s.1) ω') := by
          intro s
          have hs := h s (Finset.mem_univ s)
          have hws : 0 < βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ * βP :=
            mul_pos (mul_pos hVol (hw _)) hP
          constructor
          · intro ht; by_contra hnot
            rw [ht, isingSpin_true] at hs
            simp only [hnot, ↓reduceIte] at hs; linarith
          · intro hf hpos; rw [hf, isingSpin_false] at hs
            simp only [hpos, ↓reduceIte] at hs; linarith
        cases hu : ω' u <;> cases hv : ω' v
        · rfl
        · exfalso
          have hreg : v ∈ interpRegion X {1} {1} u.1 :=
            (mem_interpRegion_one_one_iff_adj hn1 u v).mpr huv
          have hpos : 0 < onCount (interpRegion X {1} {1} u.1) ω' := by
            rw [onCount_eq_card_filter, Nat.cast_pos, Finset.card_pos]
            exact ⟨v, Finset.mem_filter.mpr ⟨hreg, hv⟩⟩
          exact (hstep u).2 hu hpos
        · exfalso
          have hreg : u ∈ interpRegion X {1} {1} v.1 :=
            (mem_interpRegion_one_one_iff_adj hn1 v u).mpr huv.symm
          have hpos : 0 < onCount (interpRegion X {1} {1} v.1) ω' := by
            rw [onCount_eq_card_filter, Nat.cast_pos, Finset.card_pos]
            exact ⟨u, Finset.mem_filter.mpr ⟨hreg, hu⟩⟩
          exact (hstep v).2 hv hpos
        · rfl
      have hreach : ∀ u v : Composition n, (interpolationNetwork n).Reachable u v →
          ω' ⟨u, Finset.mem_univ u⟩ = ω' ⟨v, Finset.mem_univ v⟩ := fun u v hrv ↦ by
        obtain ⟨w⟩ := hrv
        induction w with
        | nil => rfl
        | cons hadj _ ih =>
            exact (hadj_eq ⟨_, Finset.mem_univ _⟩ ⟨_, Finset.mem_univ _⟩ hadj).trans ih
      let s₀ : Composition n := Composition.single n hn1
      cases hval : ω' ⟨s₀, Finset.mem_univ s₀⟩
      · right; ext s; rw [← hval]
        exact hreach s.1 s₀ ((connected_interpolationNetwork hn1).preconnected s.1 s₀)
      · left; ext s; rw [← hval]
        exact hreach s.1 s₀ ((connected_interpolationNetwork hn1).preconnected s.1 s₀)
    · rintro (rfl | rfl) s _
      · have hon : 0 < onCount (interpRegion X {1} {1} s.1) (fun _ : X ↦ true) := by
          obtain ⟨y, hy⟩ := hnbr s
          rw [onCount_eq_card_filter, Nat.cast_pos, Finset.card_pos]
          exact ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
        simp [hon]
      · have hzero : ¬ 0 < onCount (interpRegion X {1} {1} s.1) (fun _ : X ↦ false) := by
          rw [onCount_eq_card_filter, Nat.cast_pos, Finset.card_pos]; rintro ⟨y, hy⟩
          simp at hy
        simp [hzero]
  let ω_true : X → Bool := fun _ ↦ true
  let ω_false : X → Bool := fun _ ↦ false
  have hne_tf : ω_true ≠ ω_false := fun h ↦ by
    have := congrFun h ⟨Composition.single n hn1, Finset.mem_univ _⟩
    simp [ω_true, ω_false] at this
  have hinf : (Finset.univ : Finset (X → Bool)).inf' Finset.univ_nonempty
      (-interactionHamiltonian track) = -W := le_antisymm
    ((Finset.inf'_le _ (Finset.mem_univ ω_true)).trans_eq
      (by simp [(hmax_iff ω_true).mpr (.inl rfl)]))
    (Finset.le_inf' _ _ fun ω' _ ↦ hle ω')
  let M : Set (X → Bool) := {ω_true, ω_false}
  have hset : {ω' : X → Bool | (-interactionHamiltonian track) ω' = -W} = M := by
    ext ω'; simp only [Pi.neg_apply, neg_inj, Set.mem_ofPred_eq, hmax_iff ω']; rfl
  have hncard : Set.ncard M = 2 := Set.ncard_pair hne_tf
  have ht := tendsto_boltzmannDist_atTop_of_set (-interactionHamiltonian track) ω
  dsimp only at ht
  rw [hinf, hset, hncard] at ht
  have hcond : ((-interactionHamiltonian track) ω = -W) ↔
      (ω = (fun _ ↦ true) ∨ ω = (fun _ ↦ false)) := by
    simp only [Pi.neg_apply, neg_inj]; exact hmax_iff ω
  simpa only [hcond, one_div, Nat.cast_ofNat] using ht

/-- Example 7, Item 3 negative-temperature kernel equilibrium (`ex:interpolationSingle`,
`L2114–2120`): for `1 ≤ n`, `X = Finset.univ`, `F = ∅`, `J⁺ = J⁻ = {1}`, and `βPlus = βMinus > 0`,
`boltzmannDist (-interactionHamiltonian track) β` concentrates as `β → -∞` uniformly onto the
nonempty set of configurations whose `On` set is a graph kernel in `interpolationNetwork n`
(equivalently, a maximal independent set of `hypercubeGraph (n - 1)`, witnessed by
`parityKernel n`). -/
theorem tendsto_interpTrack_one_one_kernel_atBot {n : ℕ} (hn : 1 ≤ n)
    {βVol βP : ℝ} (hVol : 0 < βVol) (hP : 0 < βP)
    {eqWeights : Fin n → ℝ} (hw : ∀ k, 0 < eqWeights k)
    (ω : ↥(Finset.univ : Finset (Composition n)) → Bool) :
    let X : Finset (Composition n) := Finset.univ
    let track := interpTrackInteraction false X ∅ {1} {1} βVol βP βP eqWeights
    let M : Set (X → Bool) :=
      {ω' | IsGraphKernel (interpolationNetwork n) {s : Composition n | ∃ h, ω' ⟨s, h⟩ = true}}
    M.Nonempty ∧
    (∀ ω', ω' ∈ M ↔ Maximal (SimpleGraph.hypercubeGraph (n - 1)).IsIndepSet
      (interpolationNetworkIsoHypercube n hn '' {s : Composition n | ∃ h, ω' ⟨s, h⟩ = true})) ∧
    Filter.Tendsto (fun β ↦ boltzmannDist (-interactionHamiltonian track) β ω)
      Filter.atBot (nhds (if ω ∈ M then (Set.ncard M : ℝ)⁻¹ else 0)) := by
  classical
  intro X track M
  let m : ℝ :=
    -(∑ s : X, βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ * βP)
  have hE : ∀ ω' : X → Bool, interactionHamiltonian track ω' = ∑ s : X,
      isingSpin (ω' s) *
        (βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ * βP) *
        (if 0 < onCount (interpRegion X {1} {1} s.1) ω' then (1 : ℝ) else -1) := fun ω' ↦ by
    rw [interactionHamiltonian_interpTrack_false_eq hn]
    exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
  have hterm_ge : ∀ (ω' : X → Bool) (s : X),
      -(βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ * βP) ≤
      isingSpin (ω' s) *
        (βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ * βP) *
        (if 0 < onCount (interpRegion X {1} {1} s.1) ω' then (1 : ℝ) else -1) := fun ω' s ↦ by
    have hwp : 0 < βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ * βP :=
      mul_pos (mul_pos hVol (hw _)) hP
    split_ifs <;> cases ω' s <;> simp <;> linarith
  have hge : ∀ ω' : X → Bool, m ≤ interactionHamiltonian track ω' := fun ω' ↦ by
    rw [hE ω']; dsimp [m]; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun s _ ↦ hterm_ge ω' s
  have hmin_iff : ∀ ω' : X → Bool, interactionHamiltonian track ω' = m ↔ ω' ∈ M := fun ω' ↦ by
    rw [hE ω']; dsimp [m]; rw [← Finset.sum_neg_distrib, eq_comm,
      Finset.sum_eq_sum_iff_of_le (fun s _ ↦ hterm_ge ω' s)]
    let K := {s : Composition n | ∃ h, ω' ⟨s, h⟩ = true}
    have hK_mem : ∀ s : Composition n, s ∈ K ↔ ω' ⟨s, Finset.mem_univ s⟩ = true := fun s ↦ by
      simp [K, X]
    have hon_iff : ∀ s : X, 0 < onCount (interpRegion X {1} {1} s.1) ω' ↔
        ∃ v ∈ K, (interpolationNetwork n).Adj s.1 v := fun s ↦ by
      rw [onCount_eq_card_filter, Nat.cast_pos, Finset.card_pos]
      exact ⟨fun ⟨y, hy⟩ ↦ let ⟨hyR, hy_on⟩ := Finset.mem_filter.mp hy
          ⟨y.1, (hK_mem y.1).mpr hy_on, (mem_interpRegion_one_one_iff_adj hn s y).mp hyR⟩,
        fun ⟨v, hvK, hadj⟩ ↦ ⟨⟨v, Finset.mem_univ v⟩, Finset.mem_filter.mpr
          ⟨(mem_interpRegion_one_one_iff_adj hn s ⟨v, Finset.mem_univ v⟩).mpr hadj,
            (hK_mem v).mp hvK⟩⟩⟩
    constructor
    · intro h
      refine (isGraphKernel_iff).mpr ⟨(SimpleGraph.isIndepSet_iff _).mpr ?_, ?_⟩
      · intro u hu v hv _ hadj
        have hs := (h ⟨u, Finset.mem_univ u⟩ (Finset.mem_univ _)).symm
        have hws : 0 < βVol * eqWeights ⟨u.length - 1, by have := u.length_le; omega⟩ * βP :=
          mul_pos (mul_pos hVol (hw _)) hP
        have hpos : 0 < onCount (interpRegion X {1} {1} u) ω' :=
          (hon_iff ⟨u, Finset.mem_univ u⟩).mpr ⟨v, hv, hadj⟩
        rw [(hK_mem u).mp hu, isingSpin_true] at hs
        simp only [hpos, ↓reduceIte] at hs; linarith
      · intro u hu
        have hs := (h ⟨u, Finset.mem_univ u⟩ (Finset.mem_univ _)).symm
        have hws : 0 < βVol * eqWeights ⟨u.length - 1, by have := u.length_le; omega⟩ * βP :=
          mul_pos (mul_pos hVol (hw _)) hP
        have hf : ω' ⟨u, Finset.mem_univ u⟩ = false := Bool.eq_false_iff.mpr (mt (hK_mem u).mpr hu)
        rw [hf, isingSpin_false] at hs
        by_contra hno
        have hn' : ¬ 0 < onCount (interpRegion X {1} {1} u) ω' :=
          mt (hon_iff ⟨u, Finset.mem_univ u⟩).mp hno
        simp only [hn', ↓reduceIte] at hs; linarith
    · intro hK s _
      obtain ⟨hind, habs⟩ := isGraphKernel_iff.mp hK
      cases hval : ω' s
      · obtain ⟨v, hvK, hadj⟩ := habs s.1 (mt (hK_mem s.1).mp (by simp [hval]))
        have hpos : 0 < onCount (interpRegion X {1} {1} s.1) ω' :=
          (hon_iff s).mpr ⟨v, hvK, hadj⟩
        simp [hpos]
      · have hno : ¬ 0 < onCount (interpRegion X {1} {1} s.1) ω' := by
          rw [hon_iff]; rintro ⟨v, hvK, hadj⟩
          exact (SimpleGraph.isIndepSet_iff _).mp hind ((hK_mem s.1).mpr hval) hvK
            ((interpolationNetwork n).ne_of_adj hadj) hadj
        simp [hno]
  let ω_par : X → Bool := fun s ↦ decide (s.1 ∈ parityKernel n)
  have hpar_M : ω_par ∈ M := by
    have hKeq : {s : Composition n | ∃ h, ω_par ⟨s, h⟩ = true} = parityKernel n := by
      ext s; simp [ω_par, X]
    simpa [M, hKeq] using isGraphKernel_parityKernel hn
  have hinf : (Finset.univ : Finset (X → Bool)).inf' Finset.univ_nonempty
      (interactionHamiltonian track) = m :=
    le_antisymm ((Finset.inf'_le _ (Finset.mem_univ ω_par)).trans_eq ((hmin_iff ω_par).mpr hpar_M))
      (Finset.le_inf' _ _ fun ω' _ ↦ hge ω')
  have hset : {ω' : X → Bool | interactionHamiltonian track ω' = m} = M := by
    ext ω'; simp only [Set.mem_ofPred_eq, hmin_iff ω']
  refine ⟨⟨ω_par, hpar_M⟩, fun ω' ↦ ?_, ?_⟩
  · exact (isGraphKernel_map_of_iso (interpolationNetworkIsoHypercube n hn)).trans
      isGraphKernel_iff_maximal_isIndepSet
  · have ht := tendsto_boltzmannDist_neg_atBot_of_set (interactionHamiltonian track) ω
    dsimp only at ht; rw [hinf, hset] at ht
    by_cases h : ω ∈ M
    · simp only [ite_eq_left h, ite_eq_left ((hmin_iff ω).mpr h)] at ht ⊢; exact ht
    · simp only [ite_eq_right h, ite_eq_right (mt (hmin_iff ω).mp h)] at ht ⊢; exact ht

/-- `FigHistograms` (`RFS.tex`, L768–774): in 12-TET, all `2047` scales other than `[12]` lie
in the upward interpolation neighborhood `⋃_{j=1}^{11} N_{𝔉^{j+}}([12])` (with `11` bichord
`1^+` neighbors), and all `2047` scales other than `[1,...,1]` lie in the downward interpolation
neighborhood `⋃_{j=1}^{11} N_{𝔉^{j-}}([1,...,1])` (with `11` eleventh-chord `1^-`
neighbors). -/
theorem figHistograms_all_interp_12 :
    (interpRegion Finset.univ (Finset.Icc 1 11) ∅ (Composition.single 12 (by omega))).card =
      2047 ∧
    (interpRegion Finset.univ {1} ∅ (Composition.single 12 (by omega))).card = 11 ∧
    (interpRegion Finset.univ ∅ (Finset.Icc 1 11) (Composition.ones 12)).card = 2047 ∧
    (interpRegion Finset.univ ∅ {1} (Composition.ones 12)).card = 11 := by
  classical
  let X12 : Finset (Composition 12) := Finset.univ
  let s₀ : Composition 12 := Composition.single 12 (by omega)
  let s₁ : Composition 12 := Composition.ones 12
  have hs₀_len : s₀.length = 1 := by simp [s₀, Composition.length]
  have hs₁_len : s₁.length = 12 := by simp [s₁, Composition.length]
  have hp₀ : pitchClassSet s₀ = ∅ :=
    Finset.card_eq_zero.mp (by rw [card_pitchClassSet (by omega), hs₀_len])
  have hp₁ : pitchClassSet s₁ = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [card_pitchClassSet (by omega), hs₁_len]; rfl)
  have hcard12 : Fintype.card X12 = 2048 := by
    rw [Fintype.card_coe, Finset.card_univ, composition_card]; decide
  have hlen_card : ∀ k ≤ 12,
      (Finset.univ.filter fun y : X12 ↦ y.1.length = k).card = (compositionsOfLength 12 k).card :=
    fun k _ ↦ Finset.card_bij (fun y _ ↦ y.1)
      (fun y hy ↦ mem_compositionsOfLength.mpr (Finset.mem_filter.mp hy).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun s hs ↦ ⟨⟨s, Finset.mem_univ s⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_compositionsOfLength.mp hs⟩, rfl⟩)
  have hup_all : interpRegion X12 (Finset.Icc 1 11) ∅ s₀ =
      Finset.univ.filter fun y : X12 ↦ y.1 ≠ s₀ := by
    ext y
    have hy1 : 1 ≤ y.1.length := y.1.length_pos_iff.mpr (by omega)
    have hy12 : y.1.length ≤ 12 := y.1.length_le
    simp only [mem_interpRegion_iff, Finset.mem_Icc, Finset.notMem_empty, false_and, exists_false,
      or_false, interpStepPlus_iff, hp₀, hs₀_len, Finset.empty_subset, true_and,
      Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨j, hj, hlen⟩ heq; rw [heq, hs₀_len] at hlen; omega
    · intro hne
      have hpne : pitchClassSet y.1 ≠ ∅ := fun h ↦
        hne (pitchClassSet_injective (by omega) (h.trans hp₀.symm))
      have hpos : 0 < (pitchClassSet y.1).card := Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr hpne)
      rw [card_pitchClassSet (by omega)] at hpos
      exact ⟨y.1.length - 1, ⟨by omega, by omega⟩, by omega⟩
  have hup_one : interpRegion X12 {1} ∅ s₀ =
      Finset.univ.filter fun y : X12 ↦ y.1.length = 2 := by
    ext y
    simp only [mem_interpRegion_iff, Finset.mem_singleton, exists_eq_left,
      Finset.notMem_empty, false_and, exists_false, or_false, interpStepPlus_iff, hp₀, hs₀_len,
      Finset.empty_subset, le_refl, true_and, Finset.mem_filter, Finset.mem_univ]
  have hdn_all : interpRegion X12 ∅ (Finset.Icc 1 11) s₁ =
      Finset.univ.filter fun y : X12 ↦ y.1 ≠ s₁ := by
    ext y
    have hy1 : 1 ≤ y.1.length := y.1.length_pos_iff.mpr (by omega)
    have hy12 : y.1.length ≤ 12 := y.1.length_le
    simp only [mem_interpRegion_iff, Finset.notMem_empty, false_and, exists_false,
      Finset.mem_Icc, false_or, interpStepMinus_iff, interpStepPlus_iff, hp₁, hs₁_len,
      Finset.subset_univ, true_and, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨j, hj, hlen⟩ heq; rw [heq, hs₁_len] at hlen; omega
    · intro hne
      have hpne : pitchClassSet y.1 ≠ Finset.univ := fun h ↦
        hne (pitchClassSet_injective (by omega) (h.trans hp₁.symm))
      have hlt : (pitchClassSet y.1).card < (Finset.univ : Finset (Fin 11)).card :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hpne)
      rw [card_pitchClassSet (by omega), Finset.card_fin] at hlt
      exact ⟨12 - y.1.length, ⟨by omega, by omega⟩, by omega⟩
  have hdn_one : interpRegion X12 ∅ {1} s₁ =
      Finset.univ.filter fun y : X12 ↦ y.1.length = 11 := by
    ext y
    simp only [mem_interpRegion_iff, Finset.notMem_empty, false_and, exists_false,
      Finset.mem_singleton, exists_eq_left, false_or, interpStepMinus_iff, interpStepPlus_iff,
      hp₁, hs₁_len, Finset.subset_univ, le_refl, true_and, Finset.mem_filter, Finset.mem_univ]
    omega
  have hne_card : ∀ a : X12, (Finset.univ.filter fun y : X12 ↦ y.1 ≠ a.1).card = 2047 := fun a ↦ by
    have hfilt : (Finset.univ.filter fun y : X12 ↦ y.1 ≠ a.1) = Finset.univ.erase a := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        and_true]
      exact ⟨fun h hya ↦ h (congrArg Subtype.val hya), fun h hy ↦ h (Subtype.ext hy)⟩
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard12]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (interpRegion X12 (Finset.Icc 1 11) ∅ s₀).card = 2047
    rw [hup_all]; exact hne_card ⟨s₀, Finset.mem_univ s₀⟩
  · change (interpRegion X12 {1} ∅ s₀).card = 11
    rw [hup_one, hlen_card 2 (by omega), card_compositionsOfLength (by omega) (by omega) (by omega)]
    decide
  · change (interpRegion X12 ∅ (Finset.Icc 1 11) s₁).card = 2047
    rw [hdn_all]; exact hne_card ⟨s₁, Finset.mem_univ s₁⟩
  · change (interpRegion X12 ∅ {1} s₁).card = 11
    rw [hdn_one, hlen_card 11 (by omega),
      card_compositionsOfLength (by omega) (by omega) (by omega)]
    decide

/-- Non-vacuity witness for `interpTrack_stage_step_equilibrium` in 12-TET at stage `k = 7`
(`isDown = true`, `F = sliceByLength Finset.univ 8`): all hypotheses hold unconditionally and
the limiting equilibrium set `M` is nonempty. -/
theorem exists_nonvacuous_interpTrack_stage_step_12 :
    let X : Finset (Composition 12) := Finset.univ
    let F : Finset (Composition 12) := sliceByLength X 8
    let eqWeights : Fin 12 → ℝ := fun j ↦ if j.1 + 1 = 7 then 1 else 0
    0 < eqWeights ⟨7 - 1, by omega⟩ ∧
    (∀ j : Fin 12, j.1 + 1 ≠ 7 → eqWeights j = 0) ∧
    (∀ y : X, y.1.length = 8 → y.1 ∈ F) ∧
    (∀ s : X, s.1.length = 7 → s.1 ∈ F → (interpRegion X {1} ∅ s.1).Nonempty) ∧
    ∃ M : Set {ω : X → Bool // ω ∈ restrictedConfigs X F},
      M.Nonempty ∧
      ∀ (ω : {ω : X → Bool // ω ∈ restrictedConfigs X F}) [Decidable (ω ∈ M)],
        Filter.Tendsto
          (fun β ↦ restrictedBoltzmann X F
            (-interactionHamiltonian
              (interpTrackInteraction false X F {1} ∅ 1 1 1 eqWeights)) β ω)
          Filter.atTop (nhds (if ω ∈ M then (Set.ncard M : ℝ)⁻¹ else 0)) := by
  intro X F eqWeights
  have hw_k : 0 < eqWeights ⟨7 - 1, by omega⟩ := by simp [eqWeights]
  have hw_ne : ∀ j : Fin 12, j.1 + 1 ≠ 7 → eqWeights j = 0 :=
    fun _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj
  have hFrozenNbr : ∀ y : X, y.1.length = 8 → y.1 ∈ F := fun y hy ↦ mem_sliceByLength.mpr ⟨y.2, hy⟩
  have hNoDeadFreeze : ∀ s : X, s.1.length = 7 → s.1 ∈ F → (interpRegion X {1} ∅ s.1).Nonempty :=
    fun s _ hsF ↦ absurd (mem_sliceByLength.mp hsF).2 (by omega)
  obtain ⟨htend, hcard⟩ := interpTrack_stage_step_equilibrium (by omega : 1 ≤ 12) 7
    (by omega) (by omega) true X F zero_lt_one zero_lt_one zero_lt_one eqWeights
    hw_k hw_ne hFrozenNbr hNoDeadFreeze
  simp only [↓reduceIte] at htend hcard
  let M : Set {ω : X → Bool // ω ∈ restrictedConfigs X F} :=
    {ω | ∀ s : X, s.1.length = 7 → (ω.1 s = true ↔ (interpRegion X {1} ∅ s.1).Nonempty)}
  refine ⟨hw_k, hw_ne, hFrozenNbr, hNoDeadFreeze, M, ?_, fun ω _ ↦ ?_⟩
  · rw [← Set.ncard_pos (Set.toFinite M), hcard]; exact pow_pos (by norm_num) _
  · convert htend ω

end Papers.arxiv_2507_00071

