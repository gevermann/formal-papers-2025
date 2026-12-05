module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, Alexander Holroyd, Sangchul
   Lee, David Sivakoff, "Polluted Modified Bootstrap Percolation", arXiv:2503.15746,
   https://arxiv.org/abs/2503.15746, DOI: https://doi.org/10.1214/25-ecp713. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.DependentPercolation
public import Papers.arxiv_2503_15746.GoodBoxes
public import Papers.arxiv_2503_15746.InfectingOrigin

/-!
# Polluted Modified Bootstrap Percolation: Lower Bound (Theorem 1.2)

This module proves Theorem 1.2 (`main.tex:259-269`, and
proof `main.tex:759-765`) and its monotonicity corollary for the vertical-pair augmented dynamics
(`main.tex:518`) under standard Lean axioms:

- `exists_infinite_gridGraphZ2_connected_goodBoxes_of_orientedInfEvent`: an infinite open oriented
  path from `(0, 0)` in the first quadrant of good boxes yields an infinite `gridGraphZ2`-connected
  cluster of good boxes containing `(0, 0)`.
- `originOccProb_ge_one_sub`: uniform $(\varepsilon, p_0)$ lower bound for `originOccProb p q`
  when $q \le p^2 / (\log(1/p) \cdot (\log\log(1/p))^4)$.
- `tendsto_originOccProb_one`: `Filter.Tendsto` form of Theorem 1.2 as $p \to 0^+$.
- `tendsto_originVertAugOccProb_one`: monotonicity corollary for `originVertAugOccProb`
  (`main.tex:518`).
- `exists_lowerBound_regime_witness`: joint non-vacuity witness inside the Theorem 1.2 parameter
  regime.
-/

public section

namespace Papers.arxiv_2503_15746

open MeasureTheory ProbabilityTheory Filter Topology Combinatorics.Grid

open scoped Papers.arxiv_2503_15746

/-! ### Good-box indicator on $\mathbb{N}^2$ and connected cluster bridge -/

/-- Boolean indicator of whether box $B_{(w_1, w_2)}$ is good for configuration $\xi$. -/
noncomputable def goodBoxIndicator (n p : ℝ) (ξ : (ℤ × ℤ) → SiteState) (w : ℕ × ℕ) : Bool :=
  decide (IsGoodBox n p ((w.1 : ℤ), (w.2 : ℤ)) ξ)

lemma goodBoxIndicator_def (n p : ℝ) (ξ : (ℤ × ℤ) → SiteState) (w : ℕ × ℕ) :
    goodBoxIndicator n p ξ w = decide (IsGoodBox n p ((w.1 : ℤ), (w.2 : ℤ)) ξ) := by rfl

@[simp] lemma goodBoxIndicator_eq_true_iff {n p : ℝ} {ξ : (ℤ × ℤ) → SiteState} {w : ℕ × ℕ} :
    goodBoxIndicator n p ξ w = true ↔ IsGoodBox n p ((w.1 : ℤ), (w.2 : ℤ)) ξ := by
  rw [goodBoxIndicator_def, decide_eq_true_eq]

@[simp] lemma goodBoxIndicator_eq_false_iff {n p : ℝ} {ξ : (ℤ × ℤ) → SiteState} {w : ℕ × ℕ} :
    goodBoxIndicator n p ξ w = false ↔ ¬ IsGoodBox n p ((w.1 : ℤ), (w.2 : ℤ)) ξ := by
  rw [goodBoxIndicator_def, decide_eq_false_iff_not]

private lemma measurable_goodBoxIndicator_eval (n p : ℝ) (w : ℕ × ℕ) :
    Measurable fun ξ : (ℤ × ℤ) → SiteState ↦ goodBoxIndicator n p ξ w :=
  (measurable_blockSigma_decide_isGoodBox n p ((w.1 : ℤ), (w.2 : ℤ))).mono
    (TauCeti.Probability.blockSigma_le _ fun i _ ↦ measurable_pi_apply i) le_rfl

private lemma measurable_goodBoxIndicator (n p : ℝ) :
    Measurable (goodBoxIndicator n p) :=
  Measurable.of_eval (measurable_goodBoxIndicator_eval n p)

private lemma gridGraphZ2_adj_of_orientedQuadStep {u v : ℕ × ℕ} (h : OrientedQuadStep u v) :
    gridGraphZ2.Adj ((u.1 : ℤ), (u.2 : ℤ)) ((v.1 : ℤ), (v.2 : ℤ)) := by
  rw [orientedQuadStep_iff] at h
  rw [gridGraphZ2_adj]
  rcases h with rfl | rfl <;> simp

/-- If the good-box indicator `goodBoxIndicator n p ξ` lies in `orientedInfEvent`, then
$\mathcal{C} = \{(w_1, w_2) \mid (w_1, w_2) \in \mathrm{orientedWetCluster}\,(X)\}$ is an infinite
`gridGraphZ2`-connected set of good boxes containing `(0, 0)` (`main.tex:760-762`). -/
theorem exists_infinite_gridGraphZ2_connected_goodBoxes_of_orientedInfEvent {n p : ℝ}
    {ξ : (ℤ × ℤ) → SiteState} (hinf : goodBoxIndicator n p ξ ∈ orientedInfEvent) :
    ∃ C : Set (ℤ × ℤ),
      C.Infinite ∧ (0, 0) ∈ C ∧ (∀ z ∈ C, IsGoodBox n p z ξ) ∧
      (gridGraphZ2.induce C).Connected := by
  let f : ℕ × ℕ → ℤ × ℤ := fun w ↦ ((w.1 : ℤ), (w.2 : ℤ))
  have hf_inj : Function.Injective f := fun w₁ w₂ heq ↦ by
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    exact Prod.ext (Int.ofNat.inj h1) (Int.ofNat.inj h2)
  let C : Set (ℤ × ℤ) := f '' orientedWetCluster (goodBoxIndicator n p ξ)
  have hmem0 : (0, 0) ∈ orientedWetCluster (goodBoxIndicator n p ξ) := by
    rw [mem_orientedInfEvent_iff] at hinf
    rcases hinf.nonempty with ⟨w, hw⟩
    rw [mem_orientedWetCluster_iff] at hw
    rw [origin_mem_orientedWetCluster_iff]
    exact hw.start_true
  have h0C : (0, 0) ∈ C := ⟨(0, 0), hmem0, rfl⟩
  have isGood_of_path : ∀ {u v : ℕ × ℕ},
      HasOpenOrientedPath (goodBoxIndicator n p ξ) u v →
      IsGoodBox n p (f v) ξ := by
    intro u v hpath
    induction hpath with
    | refl hu => exact goodBoxIndicator_eq_true_iff.mp hu
    | step _ _ _ ih => exact ih
  have reach_of_path : ∀ {u v : ℕ × ℕ},
      HasOpenOrientedPath (goodBoxIndicator n p ξ) (0, 0) u →
      HasOpenOrientedPath (goodBoxIndicator n p ξ) u v →
      ∀ (hu : f u ∈ C) (hv : f v ∈ C),
        (gridGraphZ2.induce C).Reachable ⟨f u, hu⟩ ⟨f v, hv⟩ := by
    intro u v h0u huv
    induction huv with
    | refl _ =>
      intro hu hv
      exact SimpleGraph.Reachable.refl _
    | @step a b c ha hstep hbc ih =>
      intro haC hcC
      have h0b : HasOpenOrientedPath (goodBoxIndicator n p ξ) (0, 0) b :=
        h0u.trans (.step ha hstep (.refl hbc.start_true))
      have hbC : f b ∈ C := ⟨b, mem_orientedWetCluster_iff.mpr h0b, rfl⟩
      have hadj : (gridGraphZ2.induce C).Adj ⟨f a, haC⟩ ⟨f b, hbC⟩ :=
        gridGraphZ2_adj_of_orientedQuadStep hstep
      exact hadj.reachable.trans (ih h0b hbC hcC)
  refine ⟨C, (mem_orientedInfEvent_iff.mp hinf).image hf_inj.injOn, h0C, ?_, ?_⟩
  · rintro z ⟨w, hw, rfl⟩
    exact isGood_of_path (mem_orientedWetCluster_iff.mp hw)
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨(0, 0), h0C⟩, ?_⟩
    rintro ⟨z, w, hw, rfl⟩
    rw [mem_orientedWetCluster_iff] at hw
    exact reach_of_path (.refl hw.start_true) hw h0C ⟨w, mem_orientedWetCluster_iff.mpr hw, rfl⟩

/-! ### Finite-level disjoint seeding bound (`main.tex:762-764`) -/

/-- All non-closed sites in the origin box $B_{(0, 0)}$ become eventually occupied. -/
def OriginBoxFilled (n p : ℝ) (ξ : (ℤ × ℤ) → SiteState) : Prop :=
  ∀ u ∈ goodBox n p (0, 0), ξ u ≠ .closed → EventuallyOccupied ξ u

lemma originBoxFilled_iff (n p : ℝ) (ξ : (ℤ × ℤ) → SiteState) :
    OriginBoxFilled n p ξ ↔
      ∀ u ∈ goodBox n p (0, 0), ξ u ≠ .closed → EventuallyOccupied ξ u := by rfl

/-- Seeding event at $\ell_1$-level $2 k$: there exists an open oriented path of good boxes from
$(0, 0)$ to $w \in L_{2k}$ whose East neighbor box $B_{(w_1 + 1, w_2)}$ is initially completely
occupied (`main.tex:762-764`). -/
def HasSeedAt (n p : ℝ) (k : ℕ) : Set ((ℤ × ℤ) → SiteState) :=
  {ξ | ∃ w ∈ orientedLevelFinset (2 * k),
    HasOpenOrientedPath (goodBoxIndicator n p ξ) (0, 0) w ∧
    ∀ u ∈ goodBox n p ((w.1 : ℤ) + 1, (w.2 : ℤ)), ξ u = .occupied}

lemma hasSeedAt_iff (n p : ℝ) (k : ℕ) (ξ : (ℤ × ℤ) → SiteState) :
    ξ ∈ HasSeedAt n p k ↔ ∃ w ∈ orientedLevelFinset (2 * k),
      HasOpenOrientedPath (goodBoxIndicator n p ξ) (0, 0) w ∧
      ∀ u ∈ goodBox n p ((w.1 : ℤ) + 1, (w.2 : ℤ)), ξ u = .occupied := by rfl

private lemma isGoodBox_end_of_path {n p : ℝ} {ξ : (ℤ × ℤ) → SiteState} {u v : ℕ × ℕ}
    (h : HasOpenOrientedPath (goodBoxIndicator n p ξ) u v) :
    IsGoodBox n p ((v.1 : ℤ), (v.2 : ℤ)) ξ := by
  induction h with
  | refl hu => exact goodBoxIndicator_eq_true_iff.mp hu
  | step _ _ _ ih => exact ih

private lemma originBoxFilled_of_openPath {n p : ℝ} (hn : 12 ≤ n) (hnp : n ≤ Real.log p⁻¹)
    (hp0 : 0 < p) (hphalf : p ≤ 1 / 2) (hN : 1 ≤ goodBoxSide n p) {ξ : (ℤ × ℤ) → SiteState}
    {a w : ℕ × ℕ} (hap : HasOpenOrientedPath (goodBoxIndicator n p ξ) a w)
    (hfill_w : ∀ u ∈ goodBox n p ((w.1 : ℤ), (w.2 : ℤ)),
      ξ u ≠ .closed → EventuallyOccupied ξ u) :
    ∀ v ∈ goodBox n p ((a.1 : ℤ), (a.2 : ℤ)), ξ v ≠ .closed → EventuallyOccupied ξ v := by
  induction hap with
  | refl _ => exact hfill_w
  | @step a b _ ha hstep hbc ih =>
    have hgood_a : IsGoodBox n p ((a.1 : ℤ), (a.2 : ℤ)) ξ := goodBoxIndicator_eq_true_iff.mp ha
    have hgood_b : IsGoodBox n p ((b.1 : ℤ), (b.2 : ℤ)) ξ :=
      goodBoxIndicator_eq_true_iff.mp hbc.start_true
    obtain ⟨side, hsub, hnc⟩ := outsideBoundaryInterval_subset_adj_goodBox_and_ne_closed
      (gridGraphZ2_adj_of_orientedQuadStep hstep) hgood_b hN
    refine eventuallyOccupied_of_isGoodBox hn hnp hp0 hphalf hgood_a (side := side) ?_
    intro v hv
    exact ih hfill_w v (hsub hv) (hnc v hv)

/-- Deterministic backward propagation: if `ξ ∈ HasSeedAt n p k` then `OriginBoxFilled n p ξ`. -/
private lemma originBoxFilled_of_hasSeedAt {n p : ℝ} (hn : 12 ≤ n) (hnp : n ≤ Real.log p⁻¹)
    (hp0 : 0 < p) (hphalf : p ≤ 1 / 2) (hN : 1 ≤ goodBoxSide n p) {k : ℕ}
    {ξ : (ℤ × ℤ) → SiteState} (hseed : ξ ∈ HasSeedAt n p k) :
    OriginBoxFilled n p ξ := by
  rw [hasSeedAt_iff] at hseed
  obtain ⟨w, _, hpath, hfull⟩ := hseed
  have hfill_w : ∀ u ∈ goodBox n p ((w.1 : ℤ), (w.2 : ℤ)),
      ξ u ≠ .closed → EventuallyOccupied ξ u := by
    refine eventuallyOccupied_of_isGoodBox hn hnp hp0 hphalf
      (isGoodBox_end_of_path hpath) (side := .right) ?_
    intro u hu
    have hu_sub : u ∈ goodBox n p ((w.1 : ℤ) + 1, (w.2 : ℤ)) := by
      rw [boxOutsideBoundaryInterval_def, outsideBoundaryInterval_right, mem_rectFinset_iff] at hu
      rw [goodBox_def, mem_rectFinset_iff]
      dsimp only at hu ⊢
      have hmul : (goodBoxSide n p : ℤ) * ((w.1 : ℤ) + 1) =
          (goodBoxSide n p : ℤ) * (w.1 : ℤ) + (goodBoxSide n p : ℤ) := by ring
      omega
    exact EventuallyOccupied.of_occupied (hfull u hu_sub)
  exact originBoxFilled_of_openPath hn hnp hp0 hphalf hN hpath hfill_w

/-- Finite footprint consisting of all boxes $B_{(w_1, w_2)}$ with $w_1 + w_2 \le L$. -/
private noncomputable def levelFootprint (n p : ℝ) (L : ℕ) : Set (ℤ × ℤ) :=
  ⋃ (w : ℕ × ℕ) (_ : w.1 + w.2 ≤ L), (goodBox n p ((w.1 : ℤ), (w.2 : ℤ)) : Set (ℤ × ℤ))

private lemma levelFootprint_mono {n p : ℝ} {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) :
    levelFootprint n p L₁ ⊆ levelFootprint n p L₂ :=
  Set.iUnion₂_mono' fun w hw ↦ ⟨w, hw.trans hL, le_rfl⟩

private lemma goodBox_subset_levelFootprint {n p : ℝ} {w : ℕ × ℕ} {L : ℕ} (hw : w.1 + w.2 ≤ L) :
    (goodBox n p ((w.1 : ℤ), (w.2 : ℤ)) : Set (ℤ × ℤ)) ⊆ levelFootprint n p L :=
  Set.subset_iUnion₂ (s := fun (u : ℕ × ℕ) (_ : u.1 + u.2 ≤ L) ↦
    (goodBox n p ((u.1 : ℤ), (u.2 : ℤ)) : Set (ℤ × ℤ))) w hw

private lemma goodBox_disjoint_levelFootprint {n p : ℝ} (hN : 1 ≤ goodBoxSide n p)
    {L : ℕ} {w : ℕ × ℕ} (hw : L < w.1 + w.2) :
    Disjoint (levelFootprint n p L) (goodBox n p ((w.1 : ℤ), (w.2 : ℤ)) : Set (ℤ × ℤ)) := by
  unfold levelFootprint
  rw [Set.disjoint_iUnion₂_left]
  intro u hu
  refine goodBox_disjoint hN fun heq ↦ ?_
  rcases Prod.mk.inj heq with ⟨h1, h2⟩
  omega

private lemma hasOpenOrientedPath_iff_reach_rec (ω : ℕ × ℕ → Bool) (w : ℕ × ℕ) :
    ∀ (d : ℕ) (u : ℕ × ℕ), u.1 + u.2 + d = w.1 + w.2 →
      (HasOpenOrientedPath ω u w ↔
        (d = 0 ∧ u = w ∧ ω w = true) ∨
        (0 < d ∧ ω u = true ∧
          (HasOpenOrientedPath ω (u.1 + 1, u.2) w ∨
           HasOpenOrientedPath ω (u.1, u.2 + 1) w))) := by
  intro d u hd
  constructor
  · intro h
    cases h with
    | refl hu =>
      have hd0 : d = 0 := by omega
      exact Or.inl ⟨hd0, rfl, hu⟩
    | @step _ b _ hu hstep hrest =>
      have hadd := hstep.add_eq
      have hdpos : 0 < d := by
        have := Nat.add_le_add hrest.le_fst hrest.le_snd
        omega
      refine Or.inr ⟨hdpos, hu, ?_⟩
      rw [orientedQuadStep_iff] at hstep
      rcases hstep with rfl | rfl
      · exact Or.inl hrest
      · exact Or.inr hrest
  · rintro (⟨rfl, rfl, hw⟩ | ⟨_, hu, hE | hN⟩)
    · exact .refl hw
    · exact .step hu (.inl rfl) hE
    · exact .step hu (.inr rfl) hN

private lemma measurableSet_hasOpenOrientedPath_rec (n p : ℝ) (w : ℕ × ℕ) (L : ℕ)
    (hwL : w.1 + w.2 ≤ L) :
    ∀ (d : ℕ) (u : ℕ × ℕ), u.1 + u.2 + d = w.1 + w.2 →
      MeasurableSet[TauCeti.Probability.blockSigma
        (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (levelFootprint n p L)]
        {ξ | HasOpenOrientedPath (goodBoxIndicator n p ξ) u w} := by
  intro d
  induction d with
  | zero =>
    intro u hd
    have heq : {ξ : (ℤ × ℤ) → SiteState | HasOpenOrientedPath (goodBoxIndicator n p ξ) u w} =
        if u = w then {ξ | goodBoxIndicator n p ξ w = true} else ∅ := by
      ext ξ
      simp only [Set.mem_ofPred_eq]
      rw [hasOpenOrientedPath_iff_reach_rec _ w 0 u hd]
      by_cases huw : u = w <;> simp [huw]
    rw [heq]
    split_ifs
    · have hzm := (measurableSet_singleton true).preimage
        (measurable_blockSigma_decide_isGoodBox n p ((w.1 : ℤ), (w.2 : ℤ)))
      have hmono := TauCeti.Probability.blockSigma_mono
        (Z := fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i)
        (goodBox_subset_levelFootprint (n := n) (p := p) hwL)
      have hset : {ξ : (ℤ × ℤ) → SiteState | goodBoxIndicator n p ξ w = true} =
          (fun ξ ↦ decide (IsGoodBox n p ((w.1 : ℤ), (w.2 : ℤ)) ξ)) ⁻¹' {true} := by
        ext ξ; simp [goodBoxIndicator_def]
      rw [hset]
      exact hmono _ hzm
    · exact @MeasurableSet.empty _ (TauCeti.Probability.blockSigma
        (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (levelFootprint n p L))
  | succ d ih =>
    intro u hd
    have heq : {ξ : (ℤ × ℤ) → SiteState | HasOpenOrientedPath (goodBoxIndicator n p ξ) u w} =
        {ξ | goodBoxIndicator n p ξ u = true} ∩
          ({ξ | HasOpenOrientedPath (goodBoxIndicator n p ξ) (u.1 + 1, u.2) w} ∪
           {ξ | HasOpenOrientedPath (goodBoxIndicator n p ξ) (u.1, u.2 + 1) w}) := by
      ext ξ
      simp only [Set.mem_ofPred_eq]
      rw [hasOpenOrientedPath_iff_reach_rec _ w (d + 1) u hd]
      simp
    rw [heq]
    have huL : u.1 + u.2 ≤ L := by omega
    have hu_meas : MeasurableSet[TauCeti.Probability.blockSigma
        (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (levelFootprint n p L)]
        {ξ | goodBoxIndicator n p ξ u = true} := by
      have hzm := (measurableSet_singleton true).preimage
        (measurable_blockSigma_decide_isGoodBox n p ((u.1 : ℤ), (u.2 : ℤ)))
      have hmono := TauCeti.Probability.blockSigma_mono
        (Z := fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i)
        (goodBox_subset_levelFootprint (n := n) (p := p) huL)
      have hset : {ξ : (ℤ × ℤ) → SiteState | goodBoxIndicator n p ξ u = true} =
          (fun ξ ↦ decide (IsGoodBox n p ((u.1 : ℤ), (u.2 : ℤ)) ξ)) ⁻¹' {true} := by
        ext ξ; simp [goodBoxIndicator_def]
      rw [hset]
      exact hmono _ hzm
    exact hu_meas.inter ((ih (u.1 + 1, u.2) (by omega)).union (ih (u.1, u.2 + 1) (by omega)))

private lemma measurableSet_hasOpenOrientedPath_to (n p : ℝ) (w : ℕ × ℕ) (L : ℕ)
    (hwL : w.1 + w.2 ≤ L) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (levelFootprint n p L)]
      {ξ | HasOpenOrientedPath (goodBoxIndicator n p ξ) (0, 0) w} :=
  measurableSet_hasOpenOrientedPath_rec n p w L hwL (w.1 + w.2) (0, 0) (by omega)

private lemma measurableSet_orientedLevelEvent_goodBox (n p : ℝ) (L : ℕ) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (levelFootprint n p L)]
      (goodBoxIndicator n p ⁻¹' orientedLevelEvent L) := by
  have heq : goodBoxIndicator n p ⁻¹' orientedLevelEvent L =
      ⋃ w ∈ orientedLevelFinset L, {ξ | HasOpenOrientedPath (goodBoxIndicator n p ξ) (0, 0) w} := by
    ext ξ
    simp only [Set.mem_preimage, mem_orientedLevelEvent_iff, mem_orientedWetCluster_iff,
      Set.mem_iUnion, mem_orientedLevelFinset_iff, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨w, hw, hwL⟩ ↦ ⟨w, hwL, hw⟩, fun ⟨w, hwL, hw⟩ ↦ ⟨w, hw, hwL⟩⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun w hw ↦ ?_
  exact measurableSet_hasOpenOrientedPath_to n p w L (mem_orientedLevelFinset_iff.mp hw).le

private lemma measurableSet_hasSeedAt (n p : ℝ) (k : ℕ) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (levelFootprint n p (2 * k + 1))]
      (HasSeedAt n p k) := by
  have heq : HasSeedAt n p k =
      ⋃ w ∈ orientedLevelFinset (2 * k),
        ({ξ | HasOpenOrientedPath (goodBoxIndicator n p ξ) (0, 0) w} ∩
          ⋂ u ∈ goodBox n p ((w.1 : ℤ) + 1, (w.2 : ℤ)), {ξ | ξ u = .occupied}) := by
    ext ξ
    simp only [HasSeedAt, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, mem_orientedLevelFinset_iff, exists_prop]
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun w hw ↦ ?_
  have hw_eq : w.1 + w.2 = 2 * k := mem_orientedLevelFinset_iff.mp hw
  refine MeasurableSet.inter (measurableSet_hasOpenOrientedPath_to n p w (2 * k + 1) (by omega)) ?_
  refine Finset.measurableSet_biInter _ fun u hu ↦ ?_
  have hu_mem : u ∈ levelFootprint n p (2 * k + 1) :=
    goodBox_subset_levelFootprint (w := (w.1 + 1, w.2)) (by omega) hu
  have hmeas_u : Measurable[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (levelFootprint n p (2 * k + 1))]
      (fun ξ : (ℤ × ℤ) → SiteState ↦ ξ u) :=
    TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) hu_mem
  exact (measurableSet_singleton SiteState.occupied).preimage hmeas_u

/-- Event at stage $m$: an open good-box path reaches level $2m$ while no level $2k$ ($k < m$)
admits an occupied seed box to its East (`main.tex:762-764`). -/
private noncomputable def unseededLevelEvent (n p : ℝ) (m : ℕ) : Set ((ℤ × ℤ) → SiteState) :=
  (goodBoxIndicator n p ⁻¹' orientedLevelEvent (2 * m)) ∩
    (⋂ k ∈ Finset.range m, (HasSeedAt n p k)ᶜ)

private lemma measurableSet_unseededLevelEvent (n p : ℝ) (m : ℕ) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (levelFootprint n p (2 * m))]
      (unseededLevelEvent n p m) := by
  refine MeasurableSet.inter (measurableSet_orientedLevelEvent_goodBox n p (2 * m)) ?_
  refine Finset.measurableSet_biInter _ fun k hk ↦ MeasurableSet.compl ?_
  have hk_lt : k < m := Finset.mem_range.mp hk
  have hmono := TauCeti.Probability.blockSigma_mono
    (Z := fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i)
    (levelFootprint_mono (n := n) (p := p) (by omega : 2 * k + 1 ≤ 2 * m))
  exact hmono _ (measurableSet_hasSeedAt n p k)

/-- First coordinate $i \le L$ along level $L$ reachable by an open good-box path from $(0, 0)$. -/
private noncomputable def firstReachEvent (n p : ℝ) (L i : ℕ) : Set ((ℤ × ℤ) → SiteState) :=
  {ξ | HasOpenOrientedPath (goodBoxIndicator n p ξ) (0, 0) (i, L - i) ∧
    ∀ j < i, ¬ HasOpenOrientedPath (goodBoxIndicator n p ξ) (0, 0) (j, L - j)}

private lemma measurableSet_firstReachEvent (n p : ℝ) (L i : ℕ) (hi : i ≤ L) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (levelFootprint n p L)]
      (firstReachEvent n p L i) := by
  have heq : firstReachEvent n p L i =
      {ξ | HasOpenOrientedPath (goodBoxIndicator n p ξ) (0, 0) (i, L - i)} ∩
        ⋂ j ∈ Finset.range i,
          {ξ | HasOpenOrientedPath (goodBoxIndicator n p ξ) (0, 0) (j, L - j)}ᶜ := by
    ext ξ; simp [firstReachEvent, Finset.mem_range]
  rw [heq]
  refine MeasurableSet.inter
    (measurableSet_hasOpenOrientedPath_to n p (i, L - i) L (by omega))
    (Finset.measurableSet_biInter _ fun j hj ↦ MeasurableSet.compl ?_)
  have hj_lt : j < i := Finset.mem_range.mp hj
  exact measurableSet_hasOpenOrientedPath_to n p (j, L - j) L (by omega)

private lemma unseededLevelEvent_succ_step_bound {n p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) (hN : 1 ≤ goodBoxSide n p) (m : ℕ) :
    (pollutedMeasure p q).real (unseededLevelEvent n p (m + 1)) ≤
      (1 - p ^ (goodBoxSide n p ^ 2)) * (pollutedMeasure p q).real (unseededLevelEvent n p m) := by
  classical
  let μ := pollutedMeasure p q
  let E (i : ℕ) : Set ((ℤ × ℤ) → SiteState) :=
    unseededLevelEvent n p m ∩ firstReachEvent n p (2 * m) i
  let F (i : ℕ) : Set ((ℤ × ℤ) → SiteState) :=
    {ξ | ¬ ∀ u ∈ goodBox n p ((i : ℤ) + 1, ((2 * m - i : ℕ) : ℤ)), ξ u = .occupied}
  have hsub : unseededLevelEvent n p (m + 1) ⊆ ⋃ i ∈ Finset.range (2 * m + 1), (E i ∩ F i) := by
    intro ξ ⟨hlev, hnoseed⟩
    have hlev_prev : goodBoxIndicator n p ξ ∈ orientedLevelEvent (2 * m) := by
      have h1 := orientedLevelEvent_antitone (2 * m)
      have h2 := orientedLevelEvent_antitone (2 * m + 1)
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega] at hlev
      exact h1 (h2 hlev)
    have hAm : ξ ∈ unseededLevelEvent n p m := by
      refine ⟨hlev_prev, ?_⟩
      rw [Set.mem_iInter₂]
      intro k hk
      rw [Finset.mem_range] at hk
      exact Set.mem_iInter₂.mp hnoseed k (Finset.mem_range.mpr (by omega))
    obtain ⟨w, hw_mem, hw_eq⟩ := mem_orientedLevelEvent_iff.mp hlev_prev
    rw [mem_orientedWetCluster_iff] at hw_mem
    let S := (Finset.range (2 * m + 1)).filter fun j ↦
      HasOpenOrientedPath (goodBoxIndicator n p ξ) (0, 0) (j, 2 * m - j)
    have hS : S.Nonempty := by
      refine ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      simpa [show (w.1, 2 * m - w.1) = w from Prod.ext rfl (by omega)] using hw_mem
    let i := S.min' hS
    have hi_mem : i ∈ S := S.min'_mem hS
    have hi_flt := Finset.mem_filter.mp hi_mem
    have hi_rng := Finset.mem_range.mp hi_flt.1
    have hEi : ξ ∈ E i := by
      refine ⟨hAm, hi_flt.2, fun j hj hreach ↦ ?_⟩
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hreach⟩
      have := S.min'_le j hjS
      omega
    have hFi : ξ ∈ F i := by
      intro hfull
      have hnot : ξ ∉ HasSeedAt n p m := by
        have := Set.mem_iInter₂.mp hnoseed m (Finset.mem_range.mpr (by omega))
        simpa using this
      apply hnot
      rw [hasSeedAt_iff]
      refine ⟨(i, 2 * m - i), mem_orientedLevelFinset_iff.mpr (by omega), hi_flt.2, hfull⟩
    exact Set.mem_biUnion (Finset.mem_coe.mpr hi_flt.1) ⟨hEi, hFi⟩
  have hdisj : (Finset.range (2 * m + 1) : Set ℕ).PairwiseDisjoint (fun i ↦ E i ∩ F i) := by
    intro i _ j _ hij
    change Disjoint (E i ∩ F i) (E j ∩ F j)
    rw [Set.disjoint_left]
    intro ξ ⟨hEi, _⟩ ⟨hEj, _⟩
    rcases hij.lt_or_gt with hlt | hgt
    · exact hEj.2.2 i hlt hEi.2.1
    · exact hEi.2.2 j hgt hEj.2.1
  have hE_meas : ∀ i ∈ Finset.range (2 * m + 1),
      MeasurableSet[TauCeti.Probability.blockSigma
        (fun idx (ξ : (ℤ × ℤ) → SiteState) ↦ ξ idx) (levelFootprint n p (2 * m))] (E i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    exact (measurableSet_unseededLevelEvent n p m).inter
      (measurableSet_firstReachEvent n p (2 * m) i (by omega))
  have hF_meas : ∀ i ∈ Finset.range (2 * m + 1),
      MeasurableSet[TauCeti.Probability.blockSigma
        (fun idx (ξ : (ℤ × ℤ) → SiteState) ↦ ξ idx)
        (goodBox n p ((i : ℤ) + 1, ((2 * m - i : ℕ) : ℤ)) : Set (ℤ × ℤ))] (F i) := by
    intro i _
    have hF_eq : F i = (⋂ u ∈ goodBox n p ((i : ℤ) + 1, ((2 * m - i : ℕ) : ℤ)),
        {ξ | ξ u = .occupied})ᶜ := by
      ext ξ; simp [F]
    rw [hF_eq]
    refine MeasurableSet.compl (Finset.measurableSet_biInter _ fun u hu ↦ ?_)
    have hmeas_u : Measurable[TauCeti.Probability.blockSigma
        (fun idx (ξ : (ℤ × ℤ) → SiteState) ↦ ξ idx)
        (goodBox n p ((i : ℤ) + 1, ((2 * m - i : ℕ) : ℤ)) : Set (ℤ × ℤ))]
        (fun ξ : (ℤ × ℤ) → SiteState ↦ ξ u) :=
      TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun idx (ξ : (ℤ × ℤ) → SiteState) ↦ ξ idx) hu
    exact (measurableSet_singleton SiteState.occupied).preimage hmeas_u
  have hEF_amb : ∀ i ∈ Finset.range (2 * m + 1), MeasurableSet (E i ∩ F i) := by
    intro i hi
    have h1 := TauCeti.Probability.blockSigma_le
      (Z := fun idx (ξ : (ℤ × ℤ) → SiteState) ↦ ξ idx)
      (levelFootprint n p (2 * m)) (fun idx _ ↦ measurable_pi_apply idx) _ (hE_meas i hi)
    have h2 := TauCeti.Probability.blockSigma_le
      (Z := fun idx (ξ : (ℤ × ℤ) → SiteState) ↦ ξ idx)
      (goodBox n p ((i : ℤ) + 1, ((2 * m - i : ℕ) : ℤ)) : Set (ℤ × ℤ))
      (fun idx _ ↦ measurable_pi_apply idx) _ (hF_meas i hi)
    exact h1.inter h2
  have hterm : ∀ i ∈ Finset.range (2 * m + 1),
      μ.real (E i ∩ F i) = μ.real (E i) * (1 - p ^ (goodBoxSide n p ^ 2)) := by
    intro i hi
    have hind_block := TauCeti.Probability.indep_blockSigma_of_disjoint
      (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℤ × ℤ ↦ pollutedSiteMeasure p q))
      (fun idx ↦ measurable_pi_apply idx)
      (goodBox_disjoint_levelFootprint hN (L := 2 * m) (w := (i + 1, 2 * m - i)) (by
        rw [Finset.mem_range] at hi; omega))
    have hind_set := hind_block.indepSet_of_measurableSet (hE_meas i hi) (hF_meas i hi)
    have hinter : μ.real (E i ∩ F i) = μ.real (E i) * μ.real (F i) := by
      have hm := hind_set.measure_inter_eq_mul
      simp only [μ, pollutedMeasure_def, measureReal_def, hm, ENNReal.toReal_mul]
    have hFi_prob : μ.real (F i) = 1 - p ^ (goodBoxSide n p ^ 2) := by
      have hF_amb := TauCeti.Probability.blockSigma_le
        (Z := fun idx (ξ : (ℤ × ℤ) → SiteState) ↦ ξ idx)
        (goodBox n p ((i : ℤ) + 1, ((2 * m - i : ℕ) : ℤ)) : Set (ℤ × ℤ))
        (fun idx _ ↦ measurable_pi_apply idx) _ (hF_meas i hi)
      have h_amb : MeasurableSet
          {ξ : (ℤ × ℤ) → SiteState |
            ∀ u ∈ goodBox n p ((i : ℤ) + 1, ((2 * m - i : ℕ) : ℤ)), ξ u = .occupied} := by
        have hcomp : {ξ : (ℤ × ℤ) → SiteState |
            ∀ u ∈ goodBox n p ((i : ℤ) + 1, ((2 * m - i : ℕ) : ℤ)), ξ u = .occupied} =
            (F i)ᶜ := by
          ext ξ; simp [F]
        rw [hcomp]
        exact hF_amb.compl
      have hF_comp : F i = ({ξ | ∀ u ∈ goodBox n p ((i : ℤ) + 1, ((2 * m - i : ℕ) : ℤ)),
          ξ u = .occupied})ᶜ := by
        ext ξ; simp [F]
      rw [hF_comp, probReal_compl_eq_one_sub h_amb]
      rw [show (μ.real {ξ | ∀ u ∈ goodBox n p ((i : ℤ) + 1, ((2 * m - i : ℕ) : ℤ)),
          ξ u = .occupied}) = p ^ (goodBoxSide n p ^ 2) by
        dsimp [μ]
        rw [pollutedMeasure_real_all_occupied hp hq hpq, goodBox_def, card_rectFinset, sq]]
    rw [hinter, hFi_prob]
  have hE_disj : (Finset.range (2 * m + 1) : Set ℕ).PairwiseDisjoint E := by
    intro i _ j _ hij
    change Disjoint (E i) (E j)
    rw [Set.disjoint_left]
    intro ξ hEi hEj
    rcases hij.lt_or_gt with hlt | hgt
    · exact hEj.2.2 i hlt hEi.2.1
    · exact hEi.2.2 j hgt hEj.2.1
  have hE_sub : (⋃ i ∈ Finset.range (2 * m + 1), E i) ⊆ unseededLevelEvent n p m := by
    intro ξ hξ
    rcases Set.mem_iUnion₂.mp hξ with ⟨i, _, hEi⟩
    exact hEi.1
  have hE_amb : ∀ i ∈ Finset.range (2 * m + 1), MeasurableSet (E i) := fun i hi ↦
    TauCeti.Probability.blockSigma_le
      (Z := fun idx (ξ : (ℤ × ℤ) → SiteState) ↦ ξ idx)
      (levelFootprint n p (2 * m)) (fun idx _ ↦ measurable_pi_apply idx) _ (hE_meas i hi)
  calc μ.real (unseededLevelEvent n p (m + 1))
      ≤ μ.real (⋃ i ∈ Finset.range (2 * m + 1), (E i ∩ F i)) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ = ∑ i ∈ Finset.range (2 * m + 1), μ.real (E i ∩ F i) :=
        measureReal_biUnion_finset hdisj hEF_amb
    _ = ∑ i ∈ Finset.range (2 * m + 1), μ.real (E i) * (1 - p ^ (goodBoxSide n p ^ 2)) :=
        Finset.sum_congr rfl hterm
    _ = (∑ i ∈ Finset.range (2 * m + 1), μ.real (E i)) * (1 - p ^ (goodBoxSide n p ^ 2)) :=
        (Finset.sum_mul _ _ _).symm
    _ = μ.real (⋃ i ∈ Finset.range (2 * m + 1), E i) * (1 - p ^ (goodBoxSide n p ^ 2)) := by
        rw [measureReal_biUnion_finset hE_disj hE_amb]
    _ ≤ μ.real (unseededLevelEvent n p m) * (1 - p ^ (goodBoxSide n p ^ 2)) := by
        refine mul_le_mul_of_nonneg_right (measureReal_mono hE_sub (measure_ne_top _ _)) ?_
        have hp1 : p ≤ 1 := by linarith
        exact sub_nonneg.mpr (pow_le_one₀ hp hp1)
    _ = (1 - p ^ (goodBoxSide n p ^ 2)) * μ.real (unseededLevelEvent n p m) := mul_comm _ _

private lemma unseededLevelEvent_prob_le_pow {n p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) (hN : 1 ≤ goodBoxSide n p) (m : ℕ) :
    (pollutedMeasure p q).real (unseededLevelEvent n p m) ≤
      (1 - p ^ (goodBoxSide n p ^ 2)) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact measureReal_le_one
  | succ m ih =>
    have hstep := unseededLevelEvent_succ_step_bound (n := n) hp hq hpq hN m
    have hnn : 0 ≤ 1 - p ^ (goodBoxSide n p ^ 2) :=
      sub_nonneg.mpr (pow_le_one₀ hp (by linarith))
    calc (pollutedMeasure p q).real (unseededLevelEvent n p (m + 1))
        ≤ (1 - p ^ (goodBoxSide n p ^ 2)) *
            (pollutedMeasure p q).real (unseededLevelEvent n p m) := hstep
      _ ≤ (1 - p ^ (goodBoxSide n p ^ 2)) * (1 - p ^ (goodBoxSide n p ^ 2)) ^ m :=
          mul_le_mul_of_nonneg_left ih hnn
      _ = (1 - p ^ (goodBoxSide n p ^ 2)) ^ (m + 1) := (pow_succ' _ _).symm

private lemma prob_orientedInfEvent_and_not_originBoxFilled_eq_zero {n p q : ℝ}
    (hn : 12 ≤ n) (hnp : n ≤ Real.log p⁻¹) (hp0 : 0 < p) (hphalf : p ≤ 1 / 2)
    (hq0 : 0 ≤ q) (hpq : p + q ≤ 1) (hN : 1 ≤ goodBoxSide n p) :
    (pollutedMeasure p q).real
      ((goodBoxIndicator n p ⁻¹' orientedInfEvent) ∩ {ξ | ¬ OriginBoxFilled n p ξ}) = 0 := by
  have hsub : ∀ m : ℕ,
      (goodBoxIndicator n p ⁻¹' orientedInfEvent) ∩ {ξ | ¬ OriginBoxFilled n p ξ} ⊆
        unseededLevelEvent n p m := by
    intro m ξ ⟨hinf, hnot⟩
    refine ⟨?_, ?_⟩
    · have := orientedInfEvent_eq_iInter ▸ Set.iInter_subset orientedLevelEvent (2 * m)
      exact this hinf
    · rw [Set.mem_iInter₂]
      intro k _ hseed
      exact hnot (originBoxFilled_of_hasSeedAt hn hnp hp0 hphalf hN hseed)
  have hle_m : ∀ m : ℕ,
      (pollutedMeasure p q).real
        ((goodBoxIndicator n p ⁻¹' orientedInfEvent) ∩ {ξ | ¬ OriginBoxFilled n p ξ}) ≤
        (1 - p ^ (goodBoxSide n p ^ 2)) ^ m := fun m ↦
    (measureReal_mono (hsub m) (measure_ne_top _ _)).trans
      (unseededLevelEvent_prob_le_pow hp0.le hq0 hpq hN m)
  have hbase_nn : 0 ≤ 1 - p ^ (goodBoxSide n p ^ 2) :=
    sub_nonneg.mpr (pow_le_one₀ hp0.le (by linarith))
  have hbase_lt : 1 - p ^ (goodBoxSide n p ^ 2) < 1 := by
    have : 0 < p ^ (goodBoxSide n p ^ 2) := pow_pos hp0 _
    linarith
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nn hbase_lt
  exact le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall hle_m))
    measureReal_nonneg

/-! ### Theorem 1.2 (`main.tex:259-269`) and augmented-dynamics corollary (`main.tex:518`) -/

/-- Uniform $(\varepsilon, p_0)$ bound (`main.tex:259-269`, `thm:lb`): if
$q \le p^2 / (\log(1/p) (\log\log(1/p))^4)$ with $p > 0$ small enough, then $(0, 0)$ is
eventually occupied with $\mathbb{P}_{p,q}$-probability at least $1 - \varepsilon$. -/
theorem originOccProb_ge_one_sub {ε : ℝ} (hε : 0 < ε) :
    ∃ p₀ > 0, ∀ p q : ℝ, 0 < p → p ≤ p₀ → 0 ≤ q → p + q ≤ 1 →
      q ≤ p ^ 2 / (Real.log (1 / p) * (Real.log (Real.log (1 / p))) ^ 4) →
      1 - ε ≤ originOccProb p q := by
  let ε₀ : ℝ := min (1 / 32) (ε / 1000)
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by linarith)
  have hε₀_lt : ε₀ < 1 / 16 := (min_le_left _ _).trans_lt (by norm_num)
  have hε₀_le : ε₀ ≤ ε / 1000 := min_le_right _ _
  have hε₀_132 : ε₀ ≤ 1 / 32 := min_le_left _ _
  have hpeierls_le : ε₀ ^ 2 + 64 * ε₀ ^ 2 / (1 - 16 * ε₀) ≤ ε / 3 := by
    have hdenom : (1 / 2 : ℝ) ≤ 1 - 16 * ε₀ := by linarith
    have hdiv : 64 * ε₀ ^ 2 / (1 - 16 * ε₀) ≤ 128 * ε₀ ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hsq : ε₀ ^ 2 ≤ ε₀ := by nlinarith
    nlinarith
  obtain ⟨p₁, hp₁, hgood_bound⟩ := prob_not_isGoodBox_le (pow_pos hε₀_pos 2)
  let M : ℝ := max 16 (3 / ε)
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let p₀ : ℝ := min (min p₁ (1 / 2)) (Real.exp (Real.exp (M + 1)))⁻¹
  have hp₀_pos : 0 < p₀ := lt_min (lt_min hp₁ (by norm_num)) (inv_pos.mpr (Real.exp_pos _))
  refine ⟨p₀, hp₀_pos, fun p q hp0 hp_le hq0 hpq hq_paper ↦ ?_⟩
  have hp_p₁ : p ≤ p₁ := hp_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hp_half : p ≤ 1 / 2 := hp_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hp_exp : p ≤ (Real.exp (Real.exp (M + 1)))⁻¹ := hp_le.trans (min_le_right _ _)
  have hpinv : Real.exp (Real.exp (M + 1)) ≤ p⁻¹ :=
    (le_inv_comm₀ (Real.exp_pos _) hp0).mpr hp_exp
  have hL : Real.exp (M + 1) ≤ Real.log p⁻¹ := by
    calc Real.exp (M + 1) = Real.log (Real.exp (Real.exp (M + 1))) := (Real.log_exp _).symm
      _ ≤ Real.log p⁻¹ := Real.log_le_log (Real.exp_pos _) hpinv
  have hlogL : M + 1 ≤ Real.log (Real.log p⁻¹) := by
    calc M + 1 = Real.log (Real.exp (M + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.log p⁻¹) := Real.log_le_log (Real.exp_pos _) hL
  set n := goodParamN p with hn_def
  have hn_le_logL : n ≤ Real.log (Real.log p⁻¹) := by
    rw [hn_def, goodParamN_def]
    exact Nat.floor_le (by linarith)
  have hM_le_n : M ≤ n := by
    have hlt : Real.log (Real.log p⁻¹) < n + 1 := by
      rw [hn_def, goodParamN_def]
      exact Nat.lt_floor_add_one _
    linarith
  have hn12 : 12 ≤ n := (by norm_num : (12 : ℝ) ≤ 16).trans ((le_max_left _ _).trans hM_le_n)
  have hn_pos : 0 < n := by linarith
  have hL_pos : 0 < Real.log (1 / p) := by
    rw [one_div]
    exact lt_of_lt_of_le (Real.exp_pos _) hL
  have hL_ge_exp17 : Real.exp 17 ≤ Real.log p⁻¹ := by
    have : Real.exp 17 ≤ Real.exp (M + 1) :=
      Real.exp_le_exp.mpr (by linarith [le_max_left 16 (3 / ε)])
    exact this.trans hL
  have hL_ge12 : 12 ≤ Real.log p⁻¹ := by
    have : (18 : ℝ) ≤ Real.exp 17 := by linarith [Real.add_one_le_exp (17 : ℝ)]
    linarith
  have hnp : n ≤ Real.log p⁻¹ := hn_le_logL.trans (Real.log_le_self (by
    rw [← one_div]; exact hL_pos.le))
  have hq_box : q ≤ p ^ 2 / (Real.log (1 / p) * n ^ 4) := by
    refine hq_paper.trans (div_le_div_of_nonneg_left (sq_nonneg p) (by positivity) ?_)
    have hn_le_logL' : n ≤ Real.log (Real.log (1 / p)) := by simpa [one_div] using hn_le_logL
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hn_pos.le hn_le_logL' 4) hL_pos.le
  have hN1 : 1 ≤ goodBoxSide n p := by
    rw [goodBoxSide_def]
    have hpinv2 : (2 : ℝ) ≤ p⁻¹ := (le_inv_comm₀ (by norm_num) hp0).mpr (by linarith)
    refine Nat.le_floor ?_
    push_cast
    have h1 : (1 : ℝ) ≤ n * p⁻¹ := by nlinarith
    have h2 : (1 : ℝ) ≤ (n * p⁻¹) * Real.log p⁻¹ := by nlinarith
    linarith
  have h00_mem : (0, 0) ∈ goodBox n p (0, 0) := by
    rw [goodBox_def, mem_rectFinset_iff]
    omega
  -- Event 1: infinite good-box cluster
  have hsurv : 1 - ε / 3 ≤
      (pollutedMeasure p q).real (goodBoxIndicator n p ⁻¹' orientedInfEvent) := by
    have hpeierls := one_sub_measureReal_preimage_orientedInfEvent_le_of_infinitePi
      (fun _ : ℤ × ℤ ↦ pollutedSiteMeasure p q)
      (goodBoxIndicator n p)
      (fun w ↦ (goodBox n p ((w.1 : ℤ), (w.2 : ℤ)) : Set (ℤ × ℤ)))
      (K := 1) le_rfl hε₀_pos.le hε₀_lt
      (fun w ↦ measurable_blockSigma_decide_isGoodBox n p ((w.1 : ℤ), (w.2 : ℤ)))
      (fun z w hzw _ ↦ goodBox_disjoint hN1 fun heq ↦ by
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact hzw (Prod.ext (Int.ofNat.inj h1) (Int.ofNat.inj h2)))
      (fun w ↦ by
        have hfalse : {ξ | goodBoxIndicator n p ξ w = false} =
            {ξ | ¬ IsGoodBox n p ((w.1 : ℤ), (w.2 : ℤ)) ξ} := by
          ext ξ; simp
        rw [← pollutedMeasure_def, hfalse]
        simpa [pow_mul] using hgood_bound p q hp0 hp_p₁ hq0 hpq hq_box ((w.1 : ℤ), (w.2 : ℤ)))
    rw [← pollutedMeasure_def] at hpeierls
    linarith
  -- Event 2: infinite good-box cluster implies OriginBoxFilled a.s.
  have hnull := prob_orientedInfEvent_and_not_originBoxFilled_eq_zero
    hn12 hnp hp0 hp_half hq0 hpq hN1
  -- Event 3: (0, 0) is not closed with probability ≥ 1 - ε / 3
  have hnot_closed_le : (pollutedMeasure p q).real {ξ | ξ (0, 0) = .closed} ≤ ε / 3 := by
    have hev : (pollutedMeasure p q).real {ξ | ξ (0, 0) = .closed} = q := by
      simpa [pollutedSiteMeasure_real_closed hp0.le hq0 hpq] using
        pollutedMeasure_real_eval (p := p) (q := q) (0, 0) {.closed}
    rw [hev]
    have hL_ge1 : 1 ≤ Real.log (1 / p) := by
      rw [one_div]; linarith
    have hp_le1 : p ≤ 1 := by linarith
    have hq_le_inv_n : q ≤ 1 / n := by
      calc q ≤ p ^ 2 / (Real.log (1 / p) * n ^ 4) := hq_box
        _ ≤ 1 / (1 * n ^ 4) := div_le_div₀ (by positivity) (by nlinarith) (by positivity)
            (mul_le_mul_of_nonneg_right hL_ge1 (by positivity))
        _ = 1 / n ^ 4 := by ring
        _ ≤ 1 / n := by
            rw [one_div_le_one_div (by positivity) hn_pos]
            have : n ^ 1 ≤ n ^ 4 := pow_le_pow_right₀ (by linarith) (by omega)
            simpa using this
    have hn_inv : 1 / n ≤ ε / 3 := by
      have h3e : 3 / ε ≤ n := (le_max_right _ _).trans hM_le_n
      rw [div_le_iff₀ hn_pos]
      have := (div_le_iff₀ hε).mp h3e
      linarith
    exact hq_le_inv_n.trans hn_inv
  -- Combine Event 1, Event 2, and Event 3
  have hsub_occ :
      (goodBoxIndicator n p ⁻¹' orientedInfEvent) ∩
        {ξ | OriginBoxFilled n p ξ} ∩ {ξ | ξ (0, 0) ≠ .closed} ⊆
      {ξ | EventuallyOccupied ξ (0, 0)} := by
    rintro ξ ⟨⟨_, hfill⟩, hnc⟩
    exact hfill (0, 0) h00_mem hnc
  have hcomp_cov :
      ({ξ | EventuallyOccupied ξ (0, 0)} : Set ((ℤ × ℤ) → SiteState))ᶜ ⊆
        (goodBoxIndicator n p ⁻¹' orientedInfEvent)ᶜ ∪
        ((goodBoxIndicator n p ⁻¹' orientedInfEvent) ∩ {ξ | ¬ OriginBoxFilled n p ξ}) ∪
        {ξ | ξ (0, 0) = .closed} := by
    intro ξ hnot
    by_cases hinf : goodBoxIndicator n p ξ ∈ orientedInfEvent
    · by_cases hfill : OriginBoxFilled n p ξ
      · by_cases hcl : ξ (0, 0) = .closed
        · exact Or.inr hcl
        · exact absurd (hsub_occ ⟨⟨hinf, hfill⟩, hcl⟩) hnot
      · exact Or.inl (Or.inr ⟨hinf, hfill⟩)
    · exact Or.inl (Or.inl hinf)
  have hinf_meas : MeasurableSet (goodBoxIndicator n p ⁻¹' orientedInfEvent) :=
    measurableSet_orientedInfEvent.preimage (measurable_goodBoxIndicator n p)
  have hocc_compl :
      1 - originOccProb p q ≤
        (pollutedMeasure p q).real (goodBoxIndicator n p ⁻¹' orientedInfEvent)ᶜ +
        (pollutedMeasure p q).real
          ((goodBoxIndicator n p ⁻¹' orientedInfEvent) ∩ {ξ | ¬ OriginBoxFilled n p ξ}) +
        (pollutedMeasure p q).real {ξ | ξ (0, 0) = .closed} := by
    rw [originOccProb_def, ← probReal_compl_eq_one_sub (measurableSet_eventuallyOccupied (0, 0))]
    calc (pollutedMeasure p q).real {ξ | EventuallyOccupied ξ (0, 0)}ᶜ
        ≤ (pollutedMeasure p q).real
            ((goodBoxIndicator n p ⁻¹' orientedInfEvent)ᶜ ∪
             ((goodBoxIndicator n p ⁻¹' orientedInfEvent) ∩ {ξ | ¬ OriginBoxFilled n p ξ}) ∪
             {ξ | ξ (0, 0) = .closed}) :=
          measureReal_mono hcomp_cov (measure_ne_top _ _)
      _ ≤ (pollutedMeasure p q).real
            ((goodBoxIndicator n p ⁻¹' orientedInfEvent)ᶜ ∪
             ((goodBoxIndicator n p ⁻¹' orientedInfEvent) ∩ {ξ | ¬ OriginBoxFilled n p ξ})) +
          (pollutedMeasure p q).real {ξ | ξ (0, 0) = .closed} :=
          measureReal_union_le _ _
      _ ≤ _ := add_le_add (measureReal_union_le _ _) le_rfl
  have hinf_compl :
      (pollutedMeasure p q).real (goodBoxIndicator n p ⁻¹' orientedInfEvent)ᶜ ≤ ε / 3 := by
    rw [probReal_compl_eq_one_sub hinf_meas]
    linarith
  linarith

/-- **Theorem 1.2** (`main.tex:259-269`):
whenever $0 \le q(p)$, $p + q(p) \le 1$, and
$q(p) \le p^2 / (\log(1/p) (\log\log(1/p))^4)$ eventually as $p \to 0^+$, the origin eventual
occupation probability $\mathbb{P}_{p,q(p)}((0,0)\text{ is eventually occupied})$ converges to $1$.
-/
theorem tendsto_originOccProb_one {q : ℝ → ℝ}
    (hq0 : ∀ᶠ p in nhdsWithin 0 (Set.Ioi 0), 0 ≤ q p)
    (hpq : ∀ᶠ p in nhdsWithin 0 (Set.Ioi 0), p + q p ≤ 1)
    (hq : ∀ᶠ p in nhdsWithin 0 (Set.Ioi 0),
      q p ≤ p ^ 2 / (Real.log (1 / p) * (Real.log (Real.log (1 / p))) ^ 4)) :
    Filter.Tendsto (fun p ↦ originOccProb p (q p)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨p₀, hp₀, hbound⟩ := originOccProb_ge_one_sub (half_pos hε)
  have hp_mem : ∀ᶠ p in nhdsWithin 0 (Set.Ioi 0), 0 < p ∧ p ≤ p₀ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hp₀)] with p hp1 hp2
    exact ⟨hp1, hp2⟩
  filter_upwards [hp_mem, hq0, hpq, hq] with p ⟨hp_pos, hp_le⟩ hq0_p hpq_p hq_p
  have hge := hbound p (q p) hp_pos hp_le hq0_p hpq_p hq_p
  have hle1 : originOccProb p (q p) ≤ 1 := by
    rw [originOccProb_def]
    exact measureReal_le_one
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  linarith

/-- **Remark (Vertical-pair augmented dynamics, `main.tex:518`)**: by monotonicity of the augmented
update rule (`originOccProb_le_vertAug`), Theorem 1.2 also holds for `originVertAugOccProb`. -/
theorem tendsto_originVertAugOccProb_one {q : ℝ → ℝ}
    (hq0 : ∀ᶠ p in nhdsWithin 0 (Set.Ioi 0), 0 ≤ q p)
    (hpq : ∀ᶠ p in nhdsWithin 0 (Set.Ioi 0), p + q p ≤ 1)
    (hq : ∀ᶠ p in nhdsWithin 0 (Set.Ioi 0),
      q p ≤ p ^ 2 / (Real.log (1 / p) * (Real.log (Real.log (1 / p))) ^ 4)) :
    Filter.Tendsto (fun p ↦ originVertAugOccProb p (q p))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_originOccProb_one hq0 hpq hq) tendsto_const_nhds
    (fun p ↦ originOccProb_le_vertAug p (q p))
    (fun p ↦ by rw [originVertAugOccProb_def]; exact measureReal_le_one)

/-- Joint non-vacuity witness for Theorem 1.2: there exist parameters $0 < p$, $0 \le q$
satisfying $p + q \le 1$ and $q \le p^2 / (\log(1/p) (\log\log(1/p))^4)$ such that
$\mathbb{P}_{p,q}((0,0)\text{ is eventually occupied}) \ge 1 - 1 / 100$. -/
theorem exists_lowerBound_regime_witness :
    ∃ p q : ℝ, 0 < p ∧ 0 ≤ q ∧ p + q ≤ 1 ∧
      q ≤ p ^ 2 / (Real.log (1 / p) * (Real.log (Real.log (1 / p))) ^ 4) ∧
      1 - 1 / 100 ≤ originOccProb p q := by
  obtain ⟨p₀, hp₀, hbound⟩ := originOccProb_ge_one_sub (ε := 1 / 100) (by norm_num)
  let p : ℝ := min p₀ (1 / 100)
  have hp_pos : 0 < p := lt_min hp₀ (by norm_num)
  have hp_le : p ≤ p₀ := min_le_left _ _
  have hp_100 : p ≤ 1 / 100 := min_le_right _ _
  have hden_nn : 0 ≤ Real.log (1 / p) * (Real.log (Real.log (1 / p))) ^ 4 :=
    mul_nonneg (Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hp_pos).mpr (by linarith)))
      (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _)
  have hdiv_nn : 0 ≤ p ^ 2 / (Real.log (1 / p) * (Real.log (Real.log (1 / p))) ^ 4) :=
    div_nonneg (sq_nonneg p) hden_nn
  exact ⟨p, 0, hp_pos, le_rfl, by linarith, hdiv_nn,
    hbound p 0 hp_pos hp_le le_rfl (by linarith) hdiv_nn⟩

end Papers.arxiv_2503_15746
