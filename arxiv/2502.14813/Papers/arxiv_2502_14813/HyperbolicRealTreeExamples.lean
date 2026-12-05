module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Tent, "On universal-homogeneous
   hyperbolic graphs and spaces and their isometry groups", arXiv:2502.14813,
   https://arxiv.org/abs/2502.14813, DOI: https://doi.org/10.1112/blms.70307. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.HopfRinow
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree
public import PaperLib.Topology.GeodesicQuasiIsometry
public import Mathlib.Topology.MetricSpace.Completion
public import Papers.arxiv_2502_14813.HyperbolicExamples

/-!
# Universal-Homogeneous Rational Trees and Real-Interval $\mathbb{R}$-Trees

Formalizes the marked Fraïssé limits of Examples 3.17(ii) and 3.17(iii) (`\label{ex: dense set}`,
`hyperbolicUrysohn.tex:507-511`) of Katrin Tent, *On universal-homogeneous hyperbolic graphs and
spaces and their isometry groups* (`arXiv:2502.14813`):

1. **General $0$-hyperbolic permanence and infinite branching in `markedHyperbolicLimit`**:
   - Every gated subset of a $0$-hyperbolic space is $0$-closed (`isDeltaClosed_zero_of_isGated`),
     so `markedHyperbolicLimit hC₀` is $0$-hyperbolic whenever every space in `C₀` is
     $0$-hyperbolic (`isDeltaHyperbolic_zero_markedHyperbolicLimit`).
   - At every distinguished singleton of `markedHyperbolicLimit hC₀`, any pointed space in
     `markedDeltaClosureClass δ C₀` extends to a countably infinite family of marked embeddings
     pairwise separated by the basepoint gate (`exists_infinite_spokes_markedHyperbolicLimit`).
2. **Example 3.17(ii) (`\label{ex: dense set}` (ii), `ratHyperbolicLimit`)**:
   - `ratHyperbolicLimit hδ` is countable, $0$-hyperbolic, rational-distance, and rationally
     geodesic (`IsRatGeodesicSpace`), with all singletons distinguished.
   - It branches infinitely at *every* point (`exists_infinite_ratRays_ratHyperbolicLimit`),
     admits bi-infinite paths isometric to $\mathbb{Q}$ through every point, has *every* unbounded
     metric-convex linear path isometric to $\mathbb{Q}$
     (`biInfinitePath_iso_rat_of_ratHyperbolicLimit`), and its metric completion is an
     $\mathbb{R}$-tree (`isRealTree_completion_ratHyperbolicLimit`).
3. **Example 3.17(iii) link**: the uncountable real-interval $\mathbb{R}$-tree
   `realIntervalHyperbolicLimit` and its tripod-center branching characterization are formalized
   in `Papers.arxiv_2502_14813.RealIntervalTreeExamples`.

## Main declarations

- `isDeltaClosed_zero_of_isGated`, `isDeltaHyperbolic_zero_markedHyperbolicLimit`,
  `exists_infinite_spokes_markedHyperbolicLimit`
- `ratHyperbolicLimit`, `IsRatGeodesicSpace`, `ratHyperbolicLimit_basic_properties`,
  `isRatGeodesicSpace_ratHyperbolicLimit`, `exists_infinite_ratRays_ratHyperbolicLimit`,
  `biInfinitePath_iso_rat_of_ratHyperbolicLimit`, `isRealTree_completion_ratHyperbolicLimit`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  `\label{ex: dense set}` (ii)–(iii) (`L507-511`).

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2502_14813

universe u

/-! ### General $0$-Hyperbolic Permanence and Countably Infinite Spoke Branching -/

section GeneralZeroHyperbolicAndSpokes

/-- In any Gromov $0$-hyperbolic space, every gated subset is $0$-closed. -/
theorem isDeltaClosed_zero_of_isGated {X : Type*} [PseudoMetricSpace X]
    (hX : IsDeltaHyperbolic X 0) {A : Set X} (hA : IsGated A) :
    IsDeltaClosed 0 A := by
  refine ⟨hA, fun b₁ b₂ g₁ g₂ _ _ hg₁ hg₂ _ ↦ ?_⟩
  have h1 : dist b₁ g₂ = dist b₁ g₁ + dist g₁ g₂ := hg₁.dist_eq hg₂.mem
  have h2 : dist b₂ g₁ = dist b₂ g₂ + dist g₂ g₁ := hg₂.dist_eq hg₁.mem
  have hfp := hX.four_point b₁ g₁ g₂ b₂
  rw [h1, dist_comm g₁ b₂, h2, dist_comm g₂ g₁, dist_comm b₂ g₂, mul_zero, add_zero] at hfp
  have htri : dist b₁ b₂ ≤ dist b₁ g₁ + dist g₁ g₂ + dist g₂ b₂ := by
    have ha := dist_triangle b₁ g₁ b₂
    have hb := dist_triangle g₁ g₂ b₂
    linarith
  have hmin : dist b₁ g₁ + dist g₁ g₂ + dist g₂ b₂ ≤ dist b₁ b₂ := by
    rcases max_cases (dist b₁ g₁ + dist g₂ b₂) (dist b₁ b₂ + dist g₁ g₂) with hmax | hmax
    · rw [hmax.1] at hfp; linarith
    · rw [hmax.1] at hfp; linarith
  exact le_antisymm htri hmin

/-- If every space in a marked $\delta$-hyperbolic class `C₀` is $0$-hyperbolic, then every space
in `markedDeltaClosureClass δ C₀` and the limit `markedHyperbolicLimit hC₀` are $0$-hyperbolic. -/
theorem isDeltaHyperbolic_zero_markedHyperbolicLimit {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}}
    (hC₀ : IsMarkedDeltaClass δ C₀) (h0 : ∀ M ∈ C₀, IsDeltaHyperbolic M 0) :
    (∀ M ∈ markedDeltaClosureClass δ C₀, IsDeltaHyperbolic M 0) ∧
      IsDeltaHyperbolic (markedHyperbolicLimit hC₀) 0 := by
  have hcls : ∀ M ∈ markedDeltaClosureClass δ C₀, IsDeltaHyperbolic M 0 := fun M hM ↦
    markedDeltaClosureClass_induction (P := fun M ↦ IsDeltaHyperbolic M 0) hC₀ h0
      (fun _ _ hPM S _ ↦ hPM.subtype S)
      (fun _ _ _ _ _ _ _ _ hB₁ hB₂ _ _ hA₁ hA₂ ↦
        isDeltaHyperbolic_canonicalAmalgam hB₁ hB₂
          (isDeltaClosed_zero_of_isGated hB₁ (IsDeltaClosed.isGated hA₁))
          (isDeltaClosed_zero_of_isGated hB₂ (IsDeltaClosed.isGated hA₂)))
      (fun _ _ hPN φ ↦ φ.isometry.isDeltaHyperbolic hPN) hM
  have hH : IsMarkedFraisseLimit (markedDeltaClosureClass δ C₀) (markedHyperbolicLimit hC₀) :=
    (exists_markedHyperbolicLimit_of_markedDeltaClass hC₀).1
  obtain ⟨chain, hcm, hmono, hunion, -⟩ := hH.cofinal
  refine ⟨hcls, (isDeltaHyperbolic_iff_four_point).mpr ⟨le_rfl, fun x₁ x₂ x₃ x₄ ↦ ?_⟩⟩
  obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x₁)
  obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x₂)
  obtain ⟨n₃, hn₃⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x₃)
  obtain ⟨n₄, hn₄⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x₄)
  let N := max (max n₁ n₂) (max n₃ n₄)
  obtain ⟨A, hA, ⟨φ⟩⟩ := hH.age (chain N) (hcm N)
  exact (φ.isometry.isDeltaHyperbolic (hcls A hA)).four_point
    ⟨x₁, hmono ((le_max_left n₁ n₂).trans (le_max_left _ _)) hn₁⟩
    ⟨x₂, hmono ((le_max_right n₁ n₂).trans (le_max_left _ _)) hn₂⟩
    ⟨x₃, hmono ((le_max_left n₃ n₄).trans (le_max_right _ _)) hn₃⟩
    ⟨x₄, hmono ((le_max_right n₃ n₄).trans (le_max_right _ _)) hn₄⟩

private noncomputable def singletonPointEmb {A B : MarkedMetricSpace.{u}} {δ : ℝ}
    (hdcA : ∀ S ∈ A.distinguished, IsDeltaClosed δ S)
    (hdcB : ∀ T ∈ B.distinguished, IsDeltaClosed δ T)
    (hunivA : Set.univ ∈ A.distinguished)
    (hSub : Subsingleton A) [Nonempty A]
    {b₀ : B} (hb₀ : ({b₀} : Set B) ∈ B.distinguished) :
    MarkedMetricEmb A B where
  toFun _ := b₀
  isometry' := Isometry.of_dist_eq fun x y ↦ by
    rw [Subsingleton.elim x y, dist_self, dist_self]
  range_mem := by
    have hR : Set.range (fun _ : A ↦ b₀) = {b₀} := by
      ext y; exact ⟨by rintro ⟨_, rfl⟩; rfl, fun hy ↦ ⟨Classical.arbitrary A, hy.symm⟩⟩
    rwa [hR]
  image_mem_iff U := by
    by_cases hne : U.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      have hU' : U = Set.univ := Set.eq_univ_iff_forall.mpr fun a ↦ Subsingleton.elim a a₀ ▸ ha₀
      subst hU'
      have h1 : (fun _ : A ↦ b₀) '' Set.univ = {b₀} := by
        ext y
        exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun hy ↦ ⟨Classical.arbitrary A, trivial, hy.symm⟩⟩
      rw [h1]
      exact ⟨fun _ ↦ hunivA, fun _ ↦ hb₀⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      rw [Set.image_empty]
      exact ⟨fun h ↦ False.elim ((hdcB ∅ h).nonempty.ne_empty rfl),
        fun h ↦ False.elim ((hdcA ∅ h).nonempty.ne_empty rfl)⟩

private structure SpokeStage {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}}
    (hC₀ : IsMarkedDeltaClass δ C₀) (R : MarkedMetricSpace.{u}) (r₀ : R)
    (p : markedHyperbolicLimit hC₀) (k : ℕ) where
  dom : Set (markedHyperbolicLimit hC₀)
  dom_mem : dom ∈ (markedHyperbolicLimit hC₀).distinguished
  base_mem : p ∈ dom
  emb : Fin k → MarkedMetricEmb R (markedHyperbolicLimit hC₀)
  emb_base : ∀ i, emb i r₀ = p
  range_sub : ∀ i, Set.range (emb i) ⊆ dom
  sep : ∀ i j, i ≠ j → ∀ u v : R, dist (emb i u) (emb j v) = dist u r₀ + dist r₀ v

/-- **Countably infinite spoke branching in `markedHyperbolicLimit`**: for any space `R` in
`markedDeltaClosureClass δ C₀` with a distinguished singleton `{r₀}` and any distinguished
singleton `{p}` of `H := markedHyperbolicLimit hC₀`, there exists a sequence of marked embeddings
`f : ℕ → MarkedMetricEmb R H` sending `r₀ ↦ p` whose images meet metric-orthogonally at gate `p`.
-/
theorem exists_infinite_spokes_markedHyperbolicLimit {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}}
    (hC₀ : IsMarkedDeltaClass δ C₀) {R : MarkedMetricSpace.{u}}
    (hR : R ∈ markedDeltaClosureClass δ C₀) {r₀ : R} (hr₀ : ({r₀} : Set R) ∈ R.distinguished)
    {p : markedHyperbolicLimit hC₀}
    (hp : ({p} : Set (markedHyperbolicLimit hC₀)) ∈ (markedHyperbolicLimit hC₀).distinguished) :
    ∃ f : ℕ → MarkedMetricEmb R (markedHyperbolicLimit hC₀),
      (∀ n, f n r₀ = p) ∧
      ∀ m n, m ≠ n → ∀ u v : R, dist (f m u) (f n v) = dist u r₀ + dist r₀ v := by
  let H := markedHyperbolicLimit hC₀
  have hH : IsMarkedFraisseLimit (markedDeltaClosureClass δ C₀) H :=
    (exists_markedHyperbolicLimit_of_markedDeltaClass hC₀).1
  obtain ⟨_, hunivR, hdcR⟩ := markedDeltaClosureClass_invariants hC₀ hR
  obtain ⟨A₀, hA₀, ⟨φA₀⟩⟩ := (isMarkedFraisse_markedDeltaClosureClass hC₀).hp R hR {r₀} hr₀
  have hA_mem : R.restrict {r₀} hr₀ ∈ markedDeltaClosureClass δ C₀ :=
    mem_markedDeltaClosureClass_of_iso hA₀ φA₀.symm
  obtain ⟨_, hunivA, hdcA⟩ := markedDeltaClosureClass_invariants hC₀ hA_mem
  have hstep : ∀ (k : ℕ) (st : SpokeStage hC₀ R r₀ p k),
      ∃ st' : SpokeStage hC₀ R r₀ p (k + 1),
        ∀ i : Fin k, st'.emb i.castSucc = st.emb i := fun k st ↦ by
    obtain ⟨B₁, hB₁, ⟨φ⟩⟩ := hH.age st.dom st.dom_mem
    obtain ⟨_, huniv₁, hdc₁⟩ := markedDeltaClosureClass_invariants hC₀ hB₁
    let pDom : H.restrict st.dom st.dom_mem := ⟨p, st.base_mem⟩
    let pS : st.dom := ⟨p, st.base_mem⟩
    have hpDom : ({pDom} : Set (H.restrict st.dom st.dom_mem)) ∈
        (H.restrict st.dom st.dom_mem).distinguished := by
      change ((↑) : st.dom → H) '' ({pS} : Set st.dom) ∈ H.distinguished
      rwa [Set.image_singleton]
    have hb₀ : ({φ pDom} : Set B₁) ∈ B₁.distinguished := by
      rw [← Set.image_singleton, φ.image_mem_distinguished_iff]
      exact hpDom
    have _ : Subsingleton (R.restrict {r₀} hr₀) :=
      ⟨fun ⟨_, h1⟩ ⟨_, h2⟩ ↦ Subtype.ext ((Set.mem_singleton_iff.mp h1).trans
        (Set.mem_singleton_iff.mp h2).symm)⟩
    have _ : Nonempty (R.restrict {r₀} hr₀) := ⟨⟨r₀, rfl⟩⟩
    let i₁ : MarkedMetricEmb (R.restrict {r₀} hr₀) B₁ :=
      singletonPointEmb hdcA hdc₁ hunivA ‹_› hb₀
    let i₂ : MarkedMetricEmb (R.restrict {r₀} hr₀) R := R.restrictEmb {r₀} hr₀
    have hA₁ : IsDeltaClosed δ (Set.range i₁) := hdc₁ _ i₁.range_mem_distinguished
    have hA₂ : IsDeltaClosed δ (Set.range i₂) := hdcR _ i₂.range_mem_distinguished
    let D := canonicalAmalgamMarked i₁ i₂ hA₁ hA₂
    have hD : D ∈ markedDeltaClosureClass δ C₀ :=
      canonicalAmalgamMarked_mem_markedDeltaClosureClass hC₀ hA_mem hB₁ hR i₁ i₂ hA₁ hA₂
    let inlEmb := canonicalAmalgamMarkedInl i₁ i₂ hA₁ hA₂ huniv₁ hdc₁
    let inrEmb := canonicalAmalgamMarkedInr i₁ i₂ hA₁ hA₂ hunivR hdcR
    obtain ⟨kEmb, hkEmb⟩ := hH.exists_emb_extending st.dom st.dom_mem D hD
      (inlEmb.comp (φ.toEmb (H.univ_mem_restrict st.dom st.dom_mem)))
    let gNew : MarkedMetricEmb R H := kEmb.comp inrEmb
    let a₀r : R.restrict {r₀} hr₀ := ⟨r₀, rfl⟩
    have hgNew_base : gNew r₀ = p := by
      have hcomm := DFunLike.congr_fun
        (canonicalAmalgamMarked_inl_comp_eq_inr_comp i₁ i₂ hA₁ hA₂ huniv₁ hdc₁ hunivR hdcR)
        a₀r
      change kEmb ((inrEmb.comp i₂) a₀r) = p
      rw [← hcomm]
      exact hkEmb pS
    have hdom_sub : st.dom ⊆ Set.range kEmb := fun x hx ↦
      ⟨inlEmb (φ ⟨x, hx⟩), hkEmb ⟨x, hx⟩⟩
    have hcross : ∀ (i : Fin k) (u v : R), dist (st.emb i u) (gNew v) = dist u r₀ + dist r₀ v := by
      intro i u v
      let s_u : st.dom := ⟨st.emb i u, st.range_sub i ⟨u, rfl⟩⟩
      let uDom : H.restrict st.dom st.dom_mem := s_u
      have hu_eq : st.emb i u = kEmb (inlEmb (φ uDom)) := (hkEmb s_u).symm
      rw [hu_eq]
      change dist (kEmb (inlEmb (φ uDom))) (kEmb (inrEmb v)) = dist u r₀ + dist r₀ v
      rw [kEmb.dist_eq]
      change dist (CanonicalAmalgam.inl (φ uDom) :
          CanonicalAmalgam hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂))
        (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂) v) = _
      rw [CanonicalAmalgam.dist_inl_inr, CanonicalAmalgam.crossDist_def]
      have hg₁_mem : gate (Set.range i₁) hA₁.isGated (φ uDom) ∈ Set.range i₁ :=
        gate_mem (Set.range i₁) hA₁.isGated (φ uDom)
      obtain ⟨a₁, ha₁⟩ := hg₁_mem
      have hg₁_eq : gate (Set.range i₁) hA₁.isGated (φ uDom) = φ pDom := ha₁.symm
      have hg₂_mem : gate (Set.range i₂) hA₂.isGated v ∈ Set.range i₂ :=
        gate_mem (Set.range i₂) hA₂.isGated v
      obtain ⟨a₂, ha₂⟩ := hg₂_mem
      have ha₂_eq : a₂ = a₀r := Subtype.ext (Set.mem_singleton_iff.mp a₂.2)
      have hg₂_eq : gate (Set.range i₂) hA₂.isGated v = r₀ := by
        rw [← ha₂, ha₂_eq]; rfl
      let g₁Sub : Set.range i₁ := ⟨gate (Set.range i₁) hA₁.isGated (φ uDom), ⟨a₁, ha₁⟩⟩
      have hbr_mem : (canonicalAmalgamBridge i₁ i₂ g₁Sub).1 ∈ Set.range i₂ :=
        (canonicalAmalgamBridge i₁ i₂ g₁Sub).2
      obtain ⟨a₃, ha₃⟩ := hbr_mem
      have ha₃_eq : a₃ = a₀r := Subtype.ext (Set.mem_singleton_iff.mp a₃.2)
      have hbr_eq : (canonicalAmalgamBridge i₁ i₂ g₁Sub).1 = r₀ := by
        rw [← ha₃, ha₃_eq]; rfl
      rw [hbr_eq, hg₂_eq, dist_self, add_zero, hg₁_eq, φ.dist_eq uDom pDom]
      have hu_p : dist uDom pDom = dist u r₀ := by
        change dist (st.emb i u) p = dist u r₀
        have hbase : dist (st.emb i u) p = dist (st.emb i u) (st.emb i r₀) :=
          congrArg (dist (st.emb i u)) (st.emb_base i).symm
        rw [hbase, (st.emb i).dist_eq]
      change dist uDom pDom + dist r₀ v = dist u r₀ + dist r₀ v
      rw [hu_p]
    let emb' : Fin (k + 1) → MarkedMetricEmb R H := Fin.snoc st.emb gNew
    refine ⟨{
      dom := Set.range kEmb
      dom_mem := kEmb.range_mem_distinguished
      base_mem := hdom_sub st.base_mem
      emb := emb'
      emb_base := Fin.lastCases (by dsimp only [emb']; rw [Fin.snoc_last]; exact hgNew_base)
        (fun i ↦ by dsimp only [emb']; rw [Fin.snoc_castSucc]; exact st.emb_base i)
      range_sub := Fin.lastCases
        (by dsimp only [emb']; rw [Fin.snoc_last]; rintro _ ⟨u, rfl⟩; exact ⟨inrEmb u, rfl⟩)
        (fun i ↦ by
          dsimp only [emb']; rw [Fin.snoc_castSucc]; exact (st.range_sub i).trans hdom_sub)
      sep := by
        intro i j hij u v
        refine Fin.lastCases
          (fun j' hij' ↦ Fin.lastCases (fun hne ↦ False.elim (hne rfl))
            (fun j₀ _ ↦ by
              dsimp only [emb']; rw [Fin.snoc_last, Fin.snoc_castSucc, dist_comm, hcross j₀ v u]
              rw [dist_comm v r₀, dist_comm r₀ u]; ring)
            j' hij')
          (fun i₀ j' hij' ↦ Fin.lastCases
            (fun _ ↦ by
              dsimp only [emb']; rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hcross i₀ u v)
            (fun j₀ hne ↦ by
              dsimp only [emb']; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact st.sep i₀ j₀ (fun h ↦ hne (congrArg Fin.castSucc h)) u v)
            j' hij')
          i j hij },
      fun i ↦ by simp only [emb', Fin.snoc_castSucc]⟩
  let st0 : SpokeStage hC₀ R r₀ p 0 :=
    { dom := {p}, dom_mem := hp, base_mem := rfl, emb := Fin.elim0,
      emb_base := fun i ↦ Fin.elim0 i, range_sub := fun i ↦ Fin.elim0 i,
      sep := fun i ↦ Fin.elim0 i }
  let seqSt : ∀ k : ℕ, SpokeStage hC₀ R r₀ p k :=
    fun k ↦ Nat.rec st0 (fun m st ↦ (hstep m st).choose) k
  have hcompat : ∀ k (i : Fin k), (seqSt (k + 1)).emb i.castSucc = (seqSt k).emb i :=
    fun k i ↦ (hstep k (seqSt k)).choose_spec i
  have hcompat_le : ∀ {a b : ℕ} (hab : a ≤ b) (i : Fin a),
      (seqSt b).emb (Fin.castLE hab i) = (seqSt a).emb i := by
    intro a b hab
    induction b with
    | zero =>
      intro i; obtain rfl := Nat.eq_zero_of_le_zero hab; exact Fin.elim0 i
    | succ b ih =>
      intro i
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · have hle := Nat.le_of_lt_succ hlt
        have hcast : Fin.castLE hab i = (Fin.castLE hle i).castSucc := rfl
        rw [hcast, hcompat b _, ih hle i]
  let f : ℕ → MarkedMetricEmb R H := fun n ↦ (seqSt (n + 1)).emb (Fin.last n)
  refine ⟨f, fun n ↦ (seqSt (n + 1)).emb_base (Fin.last n), ?_⟩
  intro m n hmn u v
  let K := max (m + 1) (n + 1)
  have hmK : m + 1 ≤ K := le_max_left _ _
  have hnK : n + 1 ≤ K := le_max_right _ _
  have hfm : f m = (seqSt K).emb (Fin.castLE hmK (Fin.last m)) :=
    (hcompat_le hmK (Fin.last m)).symm
  have hfn : f n = (seqSt K).emb (Fin.castLE hnK (Fin.last n)) :=
    (hcompat_le hnK (Fin.last n)).symm
  rw [hfm, hfn]
  refine (seqSt K).sep _ _ (fun hEq ↦ hmn ?_) u v
  exact congrArg Fin.val hEq

end GeneralZeroHyperbolicAndSpokes

/-! ### Example 3.17(ii): Rational Hyperbolic Limit, Infinite Branching, $\mathbb{Q}$-Lines, and
$\mathbb{R}$-Tree Completion -/

section RationalHyperbolicLimit

/-- Canonical marked Fraïssé limit $\mathbb{H}_{\mathcal{C}}$ of `{ratMarkedMetricSpace δ}`
(`\label{ex: dense set}` (ii)). -/
noncomputable def ratHyperbolicLimit {δ : ℝ} (hδ : 0 ≤ δ) : MarkedMetricSpace.{0} :=
  markedHyperbolicLimit (isMarkedDeltaClass_ratMarkedMetricSpace hδ)

/-- A metric space `X` is *rationally geodesic* if every pair `x, y : X` is joined by an isometric
embedding of a closed rational interval `Set.Icc (0 : ℚ) q` (`0 ≤ q`). -/
def IsRatGeodesicSpace (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ (q : ℚ) (hq : 0 ≤ q) (γ : Set.Icc (0 : ℚ) q → X),
    Isometry γ ∧ γ ⟨0, Set.left_mem_Icc.mpr hq⟩ = x ∧ γ ⟨q, Set.right_mem_Icc.mpr hq⟩ = y

private lemma isRatGeodesicSpace_rat : IsRatGeodesicSpace ℚ := fun x y ↦ by
  by_cases hxy : x ≤ y
  · have hq : 0 ≤ y - x := sub_nonneg.mpr hxy
    refine ⟨y - x, hq, fun t ↦ x + t.1, Isometry.of_dist_eq fun s t ↦ ?_, by simp, by simp⟩
    rw [Rat.dist_eq, Subtype.dist_eq, Rat.dist_eq]
    have hEq : ((x + s.1 : ℚ) : ℝ) - ((x + t.1 : ℚ) : ℝ) = (s.1 : ℝ) - (t.1 : ℝ) := by
      push_cast; ring
    rw [hEq]
  · have hyx : y ≤ x := le_of_not_ge hxy
    have hq : 0 ≤ x - y := sub_nonneg.mpr hyx
    refine ⟨x - y, hq, fun t ↦ x - t.1, Isometry.of_dist_eq fun s t ↦ ?_, by simp, by simp⟩
    rw [Rat.dist_eq, Subtype.dist_eq, Rat.dist_eq]
    have hEq : ((x - s.1 : ℚ) : ℝ) - ((x - t.1 : ℚ) : ℝ) = -((s.1 : ℝ) - (t.1 : ℝ)) := by
      push_cast; ring
    rw [hEq, abs_neg]

private lemma isRatGeodesicSpace_subtype_of_isMetricConvex {X : Type*} [MetricSpace X]
    (hX : IsRatGeodesicSpace X) {S : Set X} (hS : IsMetricConvex S) :
    IsRatGeodesicSpace S := fun x y ↦ by
  obtain ⟨q, hq, γ, hγ, h0, h1⟩ := hX x.1 y.1
  have hmem : ∀ t : Set.Icc (0 : ℚ) q, γ t ∈ S := fun t ↦ by
    refine (isMetricConvex_iff.mp hS) x.2 y.2 ?_
    rw [isGeodeticTriple_iff, ← h0, ← h1, hγ.dist_eq, hγ.dist_eq, hγ.dist_eq]
    have ht0 : (0 : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast t.2.1
    have htq : (t.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast t.2.2
    simp only [Subtype.dist_eq, Rat.dist_eq, Rat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (ht0.trans htq), abs_of_nonneg ht0,
      abs_of_nonpos (sub_nonpos.mpr htq)]
    ring
  refine ⟨q, hq, fun t ↦ ⟨γ t, hmem t⟩, Isometry.of_dist_eq fun s t ↦ hγ.dist_eq s t,
    Subtype.ext h0, Subtype.ext h1⟩

private lemma isGate_of_geodeticTriple_to_gate {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : IsGated A) {x z : X} (hxz : dist x (gate A hA x) = dist x z + dist z (gate A hA x)) :
    IsGate A z (gate A hA x) := by
  refine ⟨gate_mem A hA x, fun a ha ↦ ?_⟩
  have hxa : dist x a = dist x (gate A hA x) + dist (gate A hA x) a :=
    dist_eq_dist_gate_add A hA x ha
  have htri1 := dist_triangle x z a
  have htri2 := dist_triangle z (gate A hA x) a
  linarith

private lemma isRatGeodesicSpace_canonicalAmalgam {B₁ B₂ : Type*} [MetricSpace B₁] [MetricSpace B₂]
    {A₁ : Set B₁} {A₂ : Set B₂} (hA₁ : IsGated A₁) (hA₂ : IsGated A₂) (e : A₁ ≃ᵢ A₂)
    (hB₁ : IsRatGeodesicSpace B₁) (hB₂ : IsRatGeodesicSpace B₂) :
    IsRatGeodesicSpace (CanonicalAmalgam hA₁ hA₂ e) := by
  have hcross : ∀ (x : B₁) (y : B₂),
      ∃ (q : ℚ) (hq : 0 ≤ q) (γ : Set.Icc (0 : ℚ) q → CanonicalAmalgam hA₁ hA₂ e),
        Isometry γ ∧ γ ⟨0, Set.left_mem_Icc.mpr hq⟩ = CanonicalAmalgam.inl x ∧
          γ ⟨q, Set.right_mem_Icc.mpr hq⟩ = CanonicalAmalgam.inr hA₁ hA₂ e y := by
    intro x y
    let g₁ := gate A₁ hA₁ x
    let g₂ := (e ⟨g₁, gate_mem A₁ hA₁ x⟩).1
    obtain ⟨q₁, hq₁, γ₁, hγ₁, hγ₁0, hγ₁1⟩ := hB₁ x g₁
    obtain ⟨q₂, hq₂, γ₂, hγ₂, hγ₂0, hγ₂1⟩ := hB₂ g₂ y
    have hq : 0 ≤ q₁ + q₂ := add_nonneg hq₁ hq₂
    let γ : Set.Icc (0 : ℚ) (q₁ + q₂) → CanonicalAmalgam hA₁ hA₂ e := fun t ↦
      if ht : t.1 ≤ q₁ then CanonicalAmalgam.inl (γ₁ ⟨t.1, t.2.1, ht⟩)
      else CanonicalAmalgam.inr hA₁ hA₂ e
        (γ₂ ⟨t.1 - q₁, sub_nonneg.mpr (le_of_not_ge ht), by linarith [t.2.2]⟩)
    have hval_q₁ : γ ⟨q₁, hq₁, le_add_of_nonneg_right hq₂⟩ = CanonicalAmalgam.inl g₁ := by
      dsimp only [γ]; rw [dite_eq_left le_rfl]; exact congrArg CanonicalAmalgam.inl hγ₁1
    have hinl_eq_inr : (CanonicalAmalgam.inl g₁ : CanonicalAmalgam hA₁ hA₂ e) =
        CanonicalAmalgam.inr hA₁ hA₂ e g₂ :=
      CanonicalAmalgam.inl_eq_inr hA₁ hA₂ e ⟨g₁, gate_mem A₁ hA₁ x⟩
    have h0 : γ ⟨0, Set.left_mem_Icc.mpr hq⟩ = CanonicalAmalgam.inl x := by
      dsimp only [γ]; rw [dite_eq_left hq₁]; exact congrArg CanonicalAmalgam.inl hγ₁0
    have h1 : γ ⟨q₁ + q₂, Set.right_mem_Icc.mpr hq⟩ = CanonicalAmalgam.inr hA₁ hA₂ e y := by
      rcases eq_or_lt_of_le hq₂ with rfl | hq₂_pos
      · have hgy : g₂ = y := by
          have hd : dist g₂ y = 0 := by
            rw [← hγ₂0, ← hγ₂1, hγ₂.dist_eq]; simp
          exact dist_eq_zero.mp hd
        have hidx : (⟨q₁ + 0, Set.right_mem_Icc.mpr hq⟩ : Set.Icc (0 : ℚ) (q₁ + 0)) =
            ⟨q₁, hq₁, le_add_of_nonneg_right le_rfl⟩ := Subtype.ext (add_zero q₁)
        rw [hidx, hval_q₁, hinl_eq_inr, hgy]
      · have hnot : ¬ (q₁ + q₂ ≤ q₁) := not_le.mpr (lt_add_of_pos_right q₁ hq₂_pos)
        dsimp only [γ]; rw [dite_eq_right hnot]
        have hsub : (⟨q₁ + q₂ - q₁, sub_nonneg.mpr (le_of_not_ge hnot), by linarith⟩ :
            Set.Icc (0 : ℚ) q₂) = ⟨q₂, Set.right_mem_Icc.mpr hq₂⟩ :=
          Subtype.ext (add_sub_cancel_left q₁ q₂)
        rw [hsub, hγ₂1]
    have hdist_le : ∀ s t : Set.Icc (0 : ℚ) (q₁ + q₂), s.1 ≤ t.1 →
        dist (γ s) (γ t) = ((t.1 : ℝ) - (s.1 : ℝ)) := by
      intro s t hst
      by_cases ht : t.1 ≤ q₁
      · have hs : s.1 ≤ q₁ := hst.trans ht
        dsimp only [γ]; rw [dite_eq_left hs, dite_eq_left ht, CanonicalAmalgam.dist_inl_inl,
          hγ₁.dist_eq]
        have hst' : (s.1 : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast hst
        simp only [Subtype.dist_eq, Rat.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst')]; ring
      · by_cases hs : s.1 ≤ q₁
        · dsimp only [γ]; rw [dite_eq_left hs, dite_eq_right ht, CanonicalAmalgam.dist_inl_inr,
            CanonicalAmalgam.crossDist_eq_dist_add_right]
          have hgeo1 :
              dist x g₁ = dist x (γ₁ ⟨s.1, s.2.1, hs⟩) + dist (γ₁ ⟨s.1, s.2.1, hs⟩) g₁ := by
            rw [← hγ₁0, ← hγ₁1, hγ₁.dist_eq, hγ₁.dist_eq, hγ₁.dist_eq]
            have hs0 : (0 : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast s.2.1
            have hsq : (s.1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hs
            simp only [Subtype.dist_eq, Rat.dist_eq, Rat.cast_zero, zero_sub, abs_neg,
              abs_of_nonneg (hs0.trans hsq), abs_of_nonneg hs0,
              abs_of_nonpos (sub_nonpos.mpr hsq)]; ring
          have hgate_s : gate A₁ hA₁ (γ₁ ⟨s.1, s.2.1, hs⟩) = g₁ :=
            (isGate_gate A₁ hA₁ _).unique (isGate_of_geodeticTriple_to_gate hA₁ hgeo1)
          have hgate_mem_eq : (e ⟨gate A₁ hA₁ (γ₁ ⟨s.1, s.2.1, hs⟩), gate_mem A₁ hA₁ _⟩).1 = g₂ :=
            congrArg Subtype.val (congrArg e (Subtype.ext hgate_s))
          rw [hgate_mem_eq, hgate_s]
          have hd1 : dist (γ₁ ⟨s.1, s.2.1, hs⟩) g₁ = (q₁ : ℝ) - (s.1 : ℝ) := by
            rw [← hγ₁1, hγ₁.dist_eq]
            have hsq : (s.1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hs
            simp only [Subtype.dist_eq, Rat.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsq)]; ring
          have hd2 : dist g₂ (γ₂ ⟨t.1 - q₁, sub_nonneg.mpr (le_of_not_ge ht),
              sub_le_iff_le_add'.mpr (by linarith [t.2.2])⟩) = (t.1 : ℝ) - (q₁ : ℝ) := by
            rw [← hγ₂0, hγ₂.dist_eq]
            have hqt : (q₁ : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast le_of_not_ge ht
            simp only [Subtype.dist_eq, Rat.dist_eq, Rat.cast_zero, zero_sub, abs_neg,
              Rat.cast_sub, abs_of_nonneg (sub_nonneg.mpr hqt)]
          linarith
        · dsimp only [γ]; rw [dite_eq_right hs, dite_eq_right ht, CanonicalAmalgam.dist_inr_inr,
            hγ₂.dist_eq]
          have hst' : (s.1 : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast hst
          simp only [Subtype.dist_eq, Rat.dist_eq, Rat.cast_sub]
          have hEq : (s.1 : ℝ) - (q₁ : ℝ) - ((t.1 : ℝ) - (q₁ : ℝ)) = (s.1 : ℝ) - (t.1 : ℝ) := by
            ring
          rw [hEq, abs_of_nonpos (sub_nonpos.mpr hst')]; ring
    refine ⟨q₁ + q₂, hq, γ, Isometry.of_dist_eq fun s t ↦ ?_, h0, h1⟩
    rcases le_total s.1 t.1 with hst | hts
    · have hst' : (s.1 : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast hst
      rw [hdist_le s t hst, Subtype.dist_eq, Rat.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst')]; ring
    · have hts' : (t.1 : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast hts
      rw [dist_comm, hdist_le t s hts, Subtype.dist_eq, Rat.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hts')]
  intro p₁ p₂
  cases p₁ with
  | inl x₁ =>
    cases p₂ with
    | inl x₂ =>
      obtain ⟨q, hq, γ, hγ, h0, h1⟩ := hB₁ x₁ x₂
      exact ⟨q, hq, CanonicalAmalgam.inl ∘ γ,
        (CanonicalAmalgam.isometry_inl hA₁ hA₂ e).comp hγ,
        congrArg CanonicalAmalgam.inl h0, congrArg CanonicalAmalgam.inl h1⟩
    | inrRest y₂ =>
      rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₂.2]
      exact hcross x₁ y₂.1
  | inrRest y₁ =>
    rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₁.2]
    cases p₂ with
    | inl x₂ =>
      obtain ⟨q, hq, γ, hγ, h0, h1⟩ := hcross x₂ y₁.1
      let rev : Set.Icc (0 : ℚ) q → Set.Icc (0 : ℚ) q := fun t ↦
        ⟨q - t.1, sub_nonneg.mpr t.2.2, sub_le_self q t.2.1⟩
      have hrev : Isometry rev := Isometry.of_dist_eq fun s t ↦ by
        simp only [rev, Subtype.dist_eq, Rat.dist_eq, Rat.cast_sub]
        have hEq : (q : ℝ) - (s.1 : ℝ) - ((q : ℝ) - (t.1 : ℝ)) = -((s.1 : ℝ) - (t.1 : ℝ)) := by
          ring
        rw [hEq, abs_neg]
      refine ⟨q, hq, γ ∘ rev, hγ.comp hrev, ?_, ?_⟩
      · change γ (rev ⟨0, Set.left_mem_Icc.mpr hq⟩) = _
        have hidx : rev ⟨0, Set.left_mem_Icc.mpr hq⟩ = ⟨q, Set.right_mem_Icc.mpr hq⟩ :=
          Subtype.ext (sub_zero q)
        rw [hidx, h1]
      · change γ (rev ⟨q, Set.right_mem_Icc.mpr hq⟩) = _
        have hidx : rev ⟨q, Set.right_mem_Icc.mpr hq⟩ = ⟨0, Set.left_mem_Icc.mpr hq⟩ :=
          Subtype.ext (sub_self q)
        rw [hidx, h0]
    | inrRest y₂ =>
      rw [← CanonicalAmalgam.inr_of_notMem hA₁ hA₂ e y₂.2]
      obtain ⟨q, hq, γ, hγ, h0, h1⟩ := hB₂ y₁.1 y₂.1
      exact ⟨q, hq, CanonicalAmalgam.inr hA₁ hA₂ e ∘ γ,
        (CanonicalAmalgam.isometry_inr hA₁ hA₂ e).comp hγ,
        congrArg (CanonicalAmalgam.inr hA₁ hA₂ e) h0,
        congrArg (CanonicalAmalgam.inr hA₁ hA₂ e) h1⟩

/-- Fundamental properties of `ratHyperbolicLimit hδ`: it is countable, Gromov $0$-hyperbolic, has
all distances rational, distinguishes every singleton, and is rationally geodesic. -/
theorem ratHyperbolicLimit_basic_properties {δ : ℝ} (hδ : 0 ≤ δ) :
    let H := ratHyperbolicLimit hδ
    Countable H ∧ IsDeltaHyperbolic H 0 ∧
      (∀ x y : H, ∃ q : ℚ, dist x y = (q : ℝ)) ∧
      (∀ x : H, ({x} : Set H) ∈ H.distinguished) ∧
      IsRatGeodesicSpace H := by
  let hC₀ := isMarkedDeltaClass_ratMarkedMetricSpace hδ
  let H := ratHyperbolicLimit hδ
  have hH : IsMarkedFraisseLimit (markedDeltaClosureClass δ {ratMarkedMetricSpace δ}) H :=
    (exists_markedHyperbolicLimit_of_markedDeltaClass hC₀).1
  obtain ⟨chain, hcm, hmono, hunion, -⟩ := hH.cofinal
  have hcnt_cls : ∀ M ∈ markedDeltaClosureClass δ {ratMarkedMetricSpace δ}, Countable M :=
    fun M hM ↦ markedDeltaClosureClass_induction (P := fun M ↦ Countable M) hC₀
      (by rintro _ rfl; exact (inferInstance : Countable ℚ))
      (fun M _ hPM S _ ↦ by
        have _ : Countable M := hPM
        exact (inferInstance : Countable S))
      (fun A B₁ B₂ _ _ _ _ hPA hB₁ hB₂ i₁ i₂ hA₁ hA₂ ↦ by
        have _ : Countable B₁ := hB₁
        have _ : Countable B₂ := hB₂
        exact CanonicalAmalgam.instCountable hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂))
      (fun _ _ hPN φ ↦ by
        have _ := hPN; exact φ.toIsometryEquiv.toEquiv.countable_iff.mpr hPN) hM
  have hhyp0 := (isDeltaHyperbolic_zero_markedHyperbolicLimit hC₀
    (by rintro _ rfl; exact (ratMarkedMetricSpace_isDeltaHyperbolic_zero δ).1)).2
  have hrat_cls : ∀ M ∈ markedDeltaClosureClass δ {ratMarkedMetricSpace δ},
      ∀ x y : M, ∃ q : ℚ, dist x y = (q : ℝ) := fun M hM ↦
    markedDeltaClosureClass_induction (P := fun M ↦ ∀ x y : M, ∃ q : ℚ, dist x y = (q : ℝ)) hC₀
      (by
        rintro _ rfl x y
        let qx : ℚ := x
        let qy : ℚ := y
        exact ⟨|qx - qy|, by rw [Rat.cast_abs, Rat.cast_sub]; exact Rat.dist_eq qx qy⟩)
      (fun _ _ hPM _ _ x y ↦ hPM x.1 y.1)
      (fun _ _ _ _ _ _ _ _ hB₁ hB₂ i₁ i₂ hA₁ hA₂ ↦
        exists_rat_dist_canonicalAmalgam hB₁ hB₂)
      (fun _ _ hPN φ x y ↦ by rw [← φ.dist_eq x y]; exact hPN (φ x) (φ y)) hM
  have hsing_cls : ∀ M ∈ markedDeltaClosureClass δ {ratMarkedMetricSpace δ},
      ∀ x : M, ({x} : Set M) ∈ M.distinguished := fun M hM ↦
    markedDeltaClosureClass_induction
      (P := fun M ↦ ∀ x : M, ({x} : Set M) ∈ M.distinguished) hC₀
      (by rintro _ rfl q; exact isDeltaClosed_singleton hδ q)
      (fun M _ hPM S hS x ↦ by
        let xS : S := x
        change ((↑) : S → M) '' ({xS} : Set S) ∈ M.distinguished
        rw [Set.image_singleton]
        exact hPM xS.1)
      (fun _ _ _ huniv₁ hdc₁ huniv₂ hdc₂ _ hB₁ hB₂ i₁ i₂ hA₁ hA₂ z ↦ by
        let inlEmb := canonicalAmalgamMarkedInl i₁ i₂ hA₁ hA₂ huniv₁ hdc₁
        let inrEmb := canonicalAmalgamMarkedInr i₁ i₂ hA₁ hA₂ huniv₂ hdc₂
        cases z with
        | inl x =>
          change ({inlEmb x} : Set _) ∈ (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂).distinguished
          rw [← Set.image_singleton, inlEmb.image_mem_distinguished_iff]
          exact hB₁ x
        | inrRest y =>
          have hy_eq : (CanonicalAmalgam.inrRest y :
              canonicalAmalgamMarked i₁ i₂ hA₁ hA₂) = inrEmb y.1 :=
            (CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated _ y.2).symm
          rw [hy_eq, ← Set.image_singleton, inrEmb.image_mem_distinguished_iff]
          exact hB₂ y.1)
      (fun _ _ hPN φ x ↦ by
        have himg := (φ.image_mem_distinguished_iff {x}).mp (by
          rw [Set.image_singleton]; exact hPN (φ x))
        exact himg) hM
  have hgeo_cls : ∀ M ∈ markedDeltaClosureClass δ {ratMarkedMetricSpace δ},
      IsRatGeodesicSpace M := fun M hM ↦
    markedDeltaClosureClass_induction (P := fun M ↦ IsRatGeodesicSpace M) hC₀
      (by rintro _ rfl; exact isRatGeodesicSpace_rat)
      (fun _ hdc hPM S hS ↦
        isRatGeodesicSpace_subtype_of_isMetricConvex hPM (hdc S hS).isGated.isMetricConvex)
      (fun _ _ _ _ _ _ _ _ hB₁ hB₂ i₁ i₂ hA₁ hA₂ ↦
        isRatGeodesicSpace_canonicalAmalgam hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)
          hB₁ hB₂)
      (fun _ _ hPN φ x y ↦ by
        obtain ⟨q, hq, γ, hγ, h0, h1⟩ := hPN (φ x) (φ y)
        exact ⟨q, hq, φ.symm ∘ γ, φ.symm.isometry.comp hγ,
          (congrArg φ.symm h0).trans (φ.symm_apply_apply x),
          (congrArg φ.symm h1).trans (φ.symm_apply_apply y)⟩) hM
  refine ⟨hH.countable_of_countable hcnt_cls, hhyp0, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x)
    obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ y)
    obtain ⟨A, hA, ⟨φ⟩⟩ := hH.age (chain (max n₁ n₂)) (hcm (max n₁ n₂))
    let x' : H.restrict (chain (max n₁ n₂)) (hcm (max n₁ n₂)) := ⟨x, hmono (le_max_left _ _) hn₁⟩
    let y' : H.restrict (chain (max n₁ n₂)) (hcm (max n₁ n₂)) := ⟨y, hmono (le_max_right _ _) hn₂⟩
    rw [show dist x y = dist (φ x') (φ y') from (φ.dist_eq x' y').symm]
    exact hrat_cls A hA (φ x') (φ y')
  · intro x
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x)
    obtain ⟨A, hA, ⟨φ⟩⟩ := hH.age (chain n) (hcm n)
    let x' : H.restrict (chain n) (hcm n) := ⟨x, hn⟩
    let xS : chain n := ⟨x, hn⟩
    have hx' : ({x'} : Set (H.restrict (chain n) (hcm n))) ∈
        (H.restrict (chain n) (hcm n)).distinguished := by
      rw [← φ.image_mem_distinguished_iff, Set.image_singleton]
      exact hsing_cls A hA (φ x')
    change ({x} : Set H) ∈ H.distinguished
    have hEq : ((↑) : chain n → H) '' ({xS} : Set (chain n)) = {x} := Set.image_singleton
    rw [← hEq]; exact hx'
  · intro x y
    obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x)
    obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ y)
    obtain ⟨A, hA, ⟨φ⟩⟩ := hH.age (chain (max n₁ n₂)) (hcm (max n₁ n₂))
    let x' : H.restrict (chain (max n₁ n₂)) (hcm (max n₁ n₂)) := ⟨x, hmono (le_max_left _ _) hn₁⟩
    let y' : H.restrict (chain (max n₁ n₂)) (hcm (max n₁ n₂)) := ⟨y, hmono (le_max_right _ _) hn₂⟩
    obtain ⟨q, hq, γ, hγ, h0, h1⟩ := hgeo_cls A hA (φ x') (φ y')
    let liftFun : Set.Icc (0 : ℚ) q → H := fun t ↦ ((φ.symm (γ t) : chain (max n₁ n₂)).1)
    refine ⟨q, hq, liftFun, Isometry.of_dist_eq fun s t ↦ ?_, ?_, ?_⟩
    · change dist (φ.symm (γ s)) (φ.symm (γ t)) = dist s t
      rw [φ.symm.dist_eq, hγ.dist_eq]
    · change (φ.symm (γ ⟨0, _⟩) : chain (max n₁ n₂)).1 = x
      rw [h0, φ.symm_apply_apply]
    · change (φ.symm (γ ⟨q, _⟩) : chain (max n₁ n₂)).1 = y
      rw [h1, φ.symm_apply_apply]

/-- `ratHyperbolicLimit hδ` is rationally geodesic. -/
theorem isRatGeodesicSpace_ratHyperbolicLimit {δ : ℝ} (hδ : 0 ≤ δ) :
    IsRatGeodesicSpace (ratHyperbolicLimit hδ) :=
  (ratHyperbolicLimit_basic_properties hδ).2.2.2.2

/-- **Example (`\label{ex: dense set}` (ii)), infinite branching at every point**: at *every*
point `x : ratHyperbolicLimit hδ`, there exists a countably infinite family of isometric rays
`{q : ℚ // 0 ≤ q} → ratHyperbolicLimit hδ` emanating from `x` and meeting pairwise at gate `x`. -/
theorem exists_infinite_ratRays_ratHyperbolicLimit {δ : ℝ} (hδ : 0 ≤ δ)
    (x : ratHyperbolicLimit hδ) :
    ∃ r : ℕ → {q : ℚ // 0 ≤ q} → ratHyperbolicLimit hδ,
      (∀ n, Isometry (r n) ∧ r n ⟨0, le_rfl⟩ = x) ∧
      ∀ m n, m ≠ n → ∀ s t : {q : ℚ // 0 ≤ q},
        dist (r m s) (r n t) = (s.1 : ℝ) + (t.1 : ℝ) := by
  let hC₀ := isMarkedDeltaClass_ratMarkedMetricSpace hδ
  have hQ_mem : ratMarkedMetricSpace δ ∈ markedDeltaClosureClass δ {ratMarkedMetricSpace δ} :=
    subset_markedDeltaClosureClass hC₀ rfl
  have h0_mem : ({(0 : ℚ)} : Set (ratMarkedMetricSpace δ)) ∈
      (ratMarkedMetricSpace δ).distinguished := isDeltaClosed_singleton hδ (0 : ℚ)
  have hx_mem : ({x} : Set (ratHyperbolicLimit hδ)) ∈ (ratHyperbolicLimit hδ).distinguished :=
    (ratHyperbolicLimit_basic_properties hδ).2.2.2.1 x
  obtain ⟨f, hf0, hfsep⟩ := exists_infinite_spokes_markedHyperbolicLimit hC₀ hQ_mem h0_mem hx_mem
  let inc : {q : ℚ // 0 ≤ q} → ratMarkedMetricSpace δ := fun s ↦ s.1
  have hinc : Isometry inc := Isometry.of_dist_eq fun _ _ ↦ rfl
  refine ⟨fun n s ↦ f n (inc s), fun n ↦ ⟨(f n).isometry.comp hinc, hf0 n⟩, fun m n hmn s t ↦ ?_⟩
  have hdist := hfsep m n hmn (inc s) (inc t)
  change dist (f m (inc s)) (f n (inc t)) = (s.1 : ℝ) + (t.1 : ℝ)
  rw [hdist]
  have hs0 : (0 : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast s.2
  have ht0 : (0 : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast t.2
  change dist s.1 (0 : ℚ) + dist (0 : ℚ) t.1 = (s.1 : ℝ) + (t.1 : ℝ)
  simp only [Rat.dist_eq, Rat.cast_zero, sub_zero, zero_sub, abs_neg,
    abs_of_nonneg hs0, abs_of_nonneg ht0]

/-- **Example (`\label{ex: dense set}` (ii)), bi-infinite paths isometric to $\mathbb{Q}$**:
every point of `ratHyperbolicLimit hδ` lies on a distinguished bi-infinite line isometric to `ℚ`,
and conversely *every* metric-convex subset `L` of `ratHyperbolicLimit hδ` admitting an
unbounded-below and unbounded-above isometric embedding into `ℝ` is isometric to `ℚ`. -/
theorem biInfinitePath_iso_rat_of_ratHyperbolicLimit {δ : ℝ} (hδ : 0 ≤ δ) :
    let H := ratHyperbolicLimit hδ
    (∀ x : H, ∃ f : MarkedMetricEmb (ratMarkedMetricSpace δ) H, f (0 : ℚ) = x) ∧
      ∀ (L : Set H), IsMetricConvex L →
        ∀ (ι : L → ℝ), Isometry ι → ¬ BddBelow (Set.range ι) → ¬ BddAbove (Set.range ι) →
          Nonempty (L ≃ᵢ ℚ) := by
  let hC₀ := isMarkedDeltaClass_ratMarkedMetricSpace hδ
  let H := ratHyperbolicLimit hδ
  obtain ⟨_, _, hrat, hsing, hgeo⟩ := ratHyperbolicLimit_basic_properties hδ
  have hQ_mem : ratMarkedMetricSpace δ ∈ markedDeltaClosureClass δ {ratMarkedMetricSpace δ} :=
    subset_markedDeltaClosureClass hC₀ rfl
  have h0_mem : ({(0 : ℚ)} : Set (ratMarkedMetricSpace δ)) ∈
      (ratMarkedMetricSpace δ).distinguished := isDeltaClosed_singleton hδ (0 : ℚ)
  refine ⟨fun x ↦ ?_, fun L hconv ι hι hlo hhi ↦ ?_⟩
  · obtain ⟨f, hf0, -⟩ := exists_infinite_spokes_markedHyperbolicLimit hC₀ hQ_mem h0_mem (hsing x)
    exact ⟨f 0, hf0 0⟩
  · obtain ⟨_, ⟨x₀, rfl⟩, -⟩ := not_bddAbove_iff.mp hhi 0
    have hdiff_rat : ∀ x : L, ∃ q : ℚ, ι x - ι x₀ = (q : ℝ) := fun x ↦ by
      obtain ⟨r, hr⟩ := hrat x.1 x₀.1
      have habs : |ι x - ι x₀| = (r : ℝ) := by
        rw [← Real.dist_eq, hι.dist_eq, Subtype.dist_eq, hr]
      rcases le_total (ι x₀) (ι x) with hle | hle
      · exact ⟨r, by rw [← habs, abs_of_nonneg (sub_nonneg.mpr hle)]⟩
      · exact ⟨-r, by rw [Rat.cast_neg, ← habs, abs_of_nonpos (sub_nonpos.mpr hle)]; ring⟩
    let toQ : L → ℚ := fun x ↦ (hdiff_rat x).choose
    have htoQ_spec : ∀ x : L, ((toQ x : ℚ) : ℝ) = ι x - ι x₀ :=
      fun x ↦ (hdiff_rat x).choose_spec.symm
    have htoQ_isom : Isometry toQ := Isometry.of_dist_eq fun x y ↦ by
      rw [Rat.dist_eq, htoQ_spec x, htoQ_spec y]
      have hsub : ι x - ι x₀ - (ι y - ι x₀) = ι x - ι y := by ring
      rw [hsub, ← Real.dist_eq, hι.dist_eq]
    have hsurj : Surjective toQ := fun q ↦ by
      obtain ⟨_, ⟨b, rfl⟩, hb⟩ := not_bddAbove_iff.mp hhi (ι x₀ + (q : ℝ))
      obtain ⟨_, ⟨a, rfl⟩, ha⟩ := not_bddBelow_iff.mp hlo (ι x₀ + (q : ℝ))
      have hd₁_eq : ((q - toQ a : ℚ) : ℝ) = ι x₀ + (q : ℝ) - ι a := by
        rw [Rat.cast_sub, htoQ_spec a]; ring
      have hd₁_pos : (0 : ℝ) < ((q - toQ a : ℚ) : ℝ) := by rw [hd₁_eq]; linarith
      have hd₁_nn : 0 ≤ q - toQ a := by exact_mod_cast hd₁_pos.le
      have hd_eq : ((toQ b - toQ a : ℚ) : ℝ) = ι b - ι a := by
        rw [Rat.cast_sub, htoQ_spec b, htoQ_spec a]; ring
      have hd_gt : ((q - toQ a : ℚ) : ℝ) < ((toQ b - toQ a : ℚ) : ℝ) := by
        rw [hd₁_eq, hd_eq]; linarith
      have hd_le : q - toQ a ≤ toQ b - toQ a := by exact_mod_cast hd_gt.le
      obtain ⟨d, hd0, σ, hσ, hσ0, hσ1⟩ := hgeo a.1 b.1
      have hd_dist : (d : ℝ) = ((toQ b - toQ a : ℚ) : ℝ) := by
        have h1 : dist a.1 b.1 = (d : ℝ) := by
          rw [← hσ0, ← hσ1, hσ.dist_eq]
          simp [Subtype.dist_eq, Rat.dist_eq, abs_of_nonneg (by exact_mod_cast hd0 : (0 : ℝ) ≤ d)]
        have h2 : dist a.1 b.1 = ι b - ι a := by
          rw [← Subtype.dist_eq, ← hι.dist_eq, Real.dist_eq, abs_of_neg (by linarith)]; ring
        linarith
      have hd_val : d = toQ b - toQ a := Rat.cast_injective hd_dist
      let t : Set.Icc (0 : ℚ) d := ⟨q - toQ a, hd₁_nn, by rw [hd_val]; exact hd_le⟩
      have hgtrip : IsGeodeticTriple a.1 (σ t) b.1 := by
        rw [isGeodeticTriple_iff, ← hσ0, ← hσ1, hσ.dist_eq, hσ.dist_eq, hσ.dist_eq]
        have ht0 : (0 : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast t.2.1
        have htd : (t.1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast t.2.2
        simp only [Subtype.dist_eq, Rat.dist_eq, Rat.cast_zero, zero_sub, abs_neg,
          abs_of_nonneg (ht0.trans htd), abs_of_nonneg ht0,
          abs_of_nonpos (sub_nonpos.mpr htd)]; ring
      let z : L := ⟨σ t, (isMetricConvex_iff.mp hconv) a.2 b.2 hgtrip⟩
      have hz_da : |ι z - ι a| = ((q - toQ a : ℚ) : ℝ) := by
        rw [← Real.dist_eq, hι.dist_eq, Subtype.dist_eq, ← hσ0, hσ.dist_eq,
          Subtype.dist_eq, Rat.dist_eq]
        have hdiff_nn : (0 : ℝ) ≤ (q : ℝ) - (toQ a : ℝ) := by
          exact_mod_cast hd₁_nn
        simp only [t, Rat.cast_sub, Rat.cast_zero, sub_zero, abs_of_nonneg hdiff_nn]
      have hz_db : |ι z - ι b| = ((toQ b - q : ℚ) : ℝ) := by
        rw [← Real.dist_eq, hι.dist_eq, Subtype.dist_eq, ← hσ1, hσ.dist_eq]
        have hle' : (q : ℝ) ≤ (toQ b : ℝ) := by
          have := hd_le; exact_mod_cast (by linarith : q ≤ toQ b)
        simp only [t, hd_val, Subtype.dist_eq, Rat.dist_eq, Rat.cast_sub]
        have hEq : (q : ℝ) - (toQ a : ℝ) - ((toQ b : ℝ) - (toQ a : ℝ)) =
            -((toQ b : ℝ) - (q : ℝ)) := by ring
        rw [hEq, abs_neg, abs_of_nonneg (sub_nonneg.mpr hle')]
      have hz_val : ι z = ι x₀ + (q : ℝ) := by
        have hqb : ((toQ b - q : ℚ) : ℝ) = ι b - (ι x₀ + (q : ℝ)) := by
          rw [Rat.cast_sub, htoQ_spec b]; ring
        rw [hqb] at hz_db; rw [hd₁_eq] at hz_da
        rcases le_total (ι a) (ι z) with h1 | h1 <;> rcases le_total (ι z) (ι b) with h2 | h2
        · rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hz_da; linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr h2)] at hz_db
          rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hz_da; linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr h2)] at hz_db; linarith
        · linarith
      exact ⟨z, Rat.cast_injective (by rw [htoQ_spec z, hz_val]; ring)⟩
    exact ⟨{ toEquiv := Equiv.ofBijective toQ ⟨htoQ_isom.injective, hsurj⟩,
             isometry_toFun := htoQ_isom }⟩

private lemma dist_isMetricMidpoint_le_of_zero_hyperbolic {X : Type*} [PseudoMetricSpace X]
    (hX : IsDeltaHyperbolic X 0) {x₁ x₂ y₁ y₂ m₁ m₂ : X}
    (hm₁ : IsMetricMidpoint x₁ m₁ y₁) (hm₂ : IsMetricMidpoint x₂ m₂ y₂) :
    dist m₁ m₂ ≤ 2 * (dist x₁ x₂ + dist y₁ y₂) := by
  have h1 := hX.four_point x₁ m₁ y₁ m₂
  have h2 := hX.four_point x₂ m₁ y₂ m₂
  rw [mul_zero, add_zero, hm₁.dist_left, hm₁.dist_right] at h1
  rw [mul_zero, add_zero] at h2
  have ht1 : dist x₁ m₂ ≤ dist x₁ x₂ + dist x₂ y₂ / 2 :=
    (dist_triangle x₁ x₂ m₂).trans_eq (by rw [hm₂.dist_left])
  have ht2 : dist y₁ m₂ ≤ dist y₁ y₂ + dist x₂ y₂ / 2 :=
    (dist_triangle y₁ y₂ m₂).trans_eq (by rw [dist_comm y₂ m₂, hm₂.dist_right])
  have ht3 : dist x₂ m₁ ≤ dist x₁ x₂ + dist x₁ y₁ / 2 := by
    rw [dist_comm x₁ x₂]; exact (dist_triangle x₂ x₁ m₁).trans_eq (by rw [hm₁.dist_left])
  have ht4 : dist m₁ y₂ ≤ dist x₁ y₁ / 2 + dist y₁ y₂ :=
    (dist_triangle m₁ y₁ y₂).trans_eq (by rw [hm₁.dist_right])
  have hb1 : dist x₁ y₁ + dist m₁ m₂ ≤
      dist x₁ y₁ / 2 + dist x₂ y₂ / 2 + (dist x₁ x₂ + dist y₁ y₂) := by
    rcases max_cases (dist x₁ y₁ / 2 + dist y₁ m₂) (dist x₁ m₂ + dist x₁ y₁ / 2) with h | h
    · rw [h.1] at h1; linarith [dist_nonneg (x := x₁) (y := x₂)]
    · rw [h.1] at h1; linarith [dist_nonneg (x := y₁) (y := y₂)]
  have hb2 : dist x₂ y₂ + dist m₁ m₂ ≤
      dist x₁ y₁ / 2 + dist x₂ y₂ / 2 + (dist x₁ x₂ + dist y₁ y₂) := by
    rw [dist_comm y₂ m₂, hm₂.dist_right, hm₂.dist_left] at h2
    rcases max_cases (dist x₂ m₁ + dist x₂ y₂ / 2) (dist x₂ y₂ / 2 + dist m₁ y₂) with h | h
    · rw [h.1] at h2; linarith [dist_nonneg (x := y₁) (y := y₂)]
    · rw [h.1] at h2; linarith [dist_nonneg (x := x₁) (y := x₂)]
  have hsum : dist m₁ m₂ ≤ dist x₁ x₂ + dist y₁ y₂ := by linarith
  linarith [dist_nonneg (x := x₁) (y := x₂), dist_nonneg (x := y₁) (y := y₂)]

/-- **Example (`\label{ex: dense set}` (ii)), metric completion is an $\mathbb{R}$-tree**:
for every $\delta \ge 0$, the uniform metric completion
`UniformSpace.Completion (ratHyperbolicLimit hδ)` is a canonical $\mathbb{R}$-tree
(`Metric.IsRealTree`). -/
theorem isRealTree_completion_ratHyperbolicLimit {δ : ℝ} (hδ : 0 ≤ δ) :
    IsRealTree (UniformSpace.Completion (ratHyperbolicLimit hδ)) := by
  let H := ratHyperbolicLimit hδ
  obtain ⟨_, hhyp0, _, _, hgeo⟩ := ratHyperbolicLimit_basic_properties hδ
  have hmidH : ∀ x y : H, ∃ m : H, IsMetricMidpoint x m y := fun x y ↦ by
    obtain ⟨q, hq, γ, hγ, h0, h1⟩ := hgeo x y
    let half : Set.Icc (0 : ℚ) q := ⟨q / 2, div_nonneg hq (by norm_num), half_le_self hq⟩
    refine ⟨γ half, ?_⟩
    rw [isMetricMidpoint_iff, ← h0, ← h1, hγ.dist_eq, hγ.dist_eq, hγ.dist_eq]
    have hq' : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    simp only [half, Subtype.dist_eq, Rat.dist_eq, Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat,
      zero_sub, abs_neg, abs_of_nonneg hq', abs_of_nonneg (div_nonneg hq' zero_le_two)]
    have hsub : (q : ℝ) / 2 - (q : ℝ) = -((q : ℝ) / 2) := by ring
    rw [hsub, abs_neg, abs_of_nonneg (div_nonneg hq' zero_le_two)]
    simp
  have hdense := Metric.denseRange_iff.mp (@UniformSpace.Completion.denseRange_coe H _)
  have hhyp_comp : IsGromovHyperbolicWith 0 (UniformSpace.Completion H) := by
    rw [isGromovHyperbolicWith_iff_four_point]
    refine ⟨le_rfl, fun u₁ u₂ u₃ u₄ ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    obtain ⟨z₁, hz₁⟩ := hdense u₁ (ε / 8) (by positivity)
    obtain ⟨z₂, hz₂⟩ := hdense u₂ (ε / 8) (by positivity)
    obtain ⟨z₃, hz₃⟩ := hdense u₃ (ε / 8) (by positivity)
    obtain ⟨z₄, hz₄⟩ := hdense u₄ (ε / 8) (by positivity)
    have hfp := hhyp0.four_point z₁ z₃ z₂ z₄
    rw [mul_zero, add_zero] at hfp
    have hz12 : dist z₁ z₂ = dist (z₁ : UniformSpace.Completion H) z₂ :=
      (UniformSpace.Completion.dist_eq z₁ z₂).symm
    have hz34 : dist z₃ z₄ = dist (z₃ : UniformSpace.Completion H) z₄ :=
      (UniformSpace.Completion.dist_eq z₃ z₄).symm
    have hz13 : dist z₁ z₃ = dist (z₁ : UniformSpace.Completion H) z₃ :=
      (UniformSpace.Completion.dist_eq z₁ z₃).symm
    have hz24 : dist z₂ z₄ = dist (z₂ : UniformSpace.Completion H) z₄ :=
      (UniformSpace.Completion.dist_eq z₂ z₄).symm
    have hz14 : dist z₁ z₄ = dist (z₁ : UniformSpace.Completion H) z₄ :=
      (UniformSpace.Completion.dist_eq z₁ z₄).symm
    have hz23 : dist z₃ z₂ = dist (z₃ : UniformSpace.Completion H) z₂ :=
      (UniformSpace.Completion.dist_eq z₃ z₂).symm
    rw [hz12, hz34, hz13, hz24, hz14, hz23] at hfp
    have d1 : dist u₁ u₂ ≤ dist (z₁ : UniformSpace.Completion H) z₂ + ε / 4 := by
      have a := dist_triangle u₁ (z₁ : UniformSpace.Completion H) u₂
      have b := dist_triangle (z₁ : UniformSpace.Completion H) (z₂ : UniformSpace.Completion H) u₂
      rw [dist_comm (z₂ : UniformSpace.Completion H) u₂] at b; linarith
    have d2 : dist u₃ u₄ ≤ dist (z₃ : UniformSpace.Completion H) z₄ + ε / 4 := by
      have a := dist_triangle u₃ (z₃ : UniformSpace.Completion H) u₄
      have b := dist_triangle (z₃ : UniformSpace.Completion H) (z₄ : UniformSpace.Completion H) u₄
      rw [dist_comm (z₄ : UniformSpace.Completion H) u₄] at b; linarith
    have d3 : dist (z₁ : UniformSpace.Completion H) z₃ ≤ dist u₁ u₃ + ε / 4 := by
      have a := dist_triangle (z₁ : UniformSpace.Completion H) u₁ (z₃ : UniformSpace.Completion H)
      have b := dist_triangle u₁ u₃ (z₃ : UniformSpace.Completion H)
      rw [dist_comm (z₁ : UniformSpace.Completion H) u₁] at a
      linarith
    have d4 : dist (z₂ : UniformSpace.Completion H) z₄ ≤ dist u₂ u₄ + ε / 4 := by
      have a := dist_triangle (z₂ : UniformSpace.Completion H) u₂ (z₄ : UniformSpace.Completion H)
      have b := dist_triangle u₂ u₄ (z₄ : UniformSpace.Completion H)
      rw [dist_comm (z₂ : UniformSpace.Completion H) u₂] at a
      linarith
    have d5 : dist (z₁ : UniformSpace.Completion H) z₄ ≤ dist u₁ u₄ + ε / 4 := by
      have a := dist_triangle (z₁ : UniformSpace.Completion H) u₁ (z₄ : UniformSpace.Completion H)
      have b := dist_triangle u₁ u₄ (z₄ : UniformSpace.Completion H)
      rw [dist_comm (z₁ : UniformSpace.Completion H) u₁] at a
      linarith
    have d6 : dist (z₂ : UniformSpace.Completion H) z₃ ≤ dist u₂ u₃ + ε / 4 := by
      have a := dist_triangle (z₂ : UniformSpace.Completion H) u₂ (z₃ : UniformSpace.Completion H)
      have b := dist_triangle u₂ u₃ (z₃ : UniformSpace.Completion H)
      rw [dist_comm (z₂ : UniformSpace.Completion H) u₂] at a
      linarith
    rw [mul_zero, add_zero]
    rcases max_cases
        (dist (z₁ : UniformSpace.Completion H) z₃ + dist (z₂ : UniformSpace.Completion H) z₄)
        (dist (z₁ : UniformSpace.Completion H) z₄ + dist (z₃ : UniformSpace.Completion H) z₂)
      with hm | hm
    · rw [hm.1] at hfp
      linarith [le_max_left (dist u₁ u₃ + dist u₂ u₄) (dist u₁ u₄ + dist u₂ u₃)]
    · rw [hm.1] at hfp
      rw [dist_comm (z₃ : UniformSpace.Completion H) z₂] at hfp
      linarith [le_max_right (dist u₁ u₃ + dist u₂ u₄) (dist u₁ u₄ + dist u₂ u₃)]
  have hgeo_comp : TauCeti.IsGeodesicSpace (UniformSpace.Completion H) := by
    rw [TauCeti.isGeodesicSpace_iff_exists_isMetricMidpoint]
    intro u v
    choose x hx using fun n : ℕ ↦ hdense u (1 / (n + 1 : ℝ)) (by positivity)
    choose y hy using fun n : ℕ ↦ hdense v (1 / (n + 1 : ℝ)) (by positivity)
    choose m hm using fun n : ℕ ↦ hmidH (x n) (y n)
    have hcauchy : CauchySeq (fun n : ℕ ↦ (m n : UniformSpace.Completion H)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / 9 by positivity)
      refine ⟨N, fun j hj k hk ↦ ?_⟩
      have hNj : (N : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hj
      have hNk : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
      have hxj : dist u (x j : UniformSpace.Completion H) < ε / 9 :=
        (hx j).trans ((one_div_le_one_div_of_le (by positivity) hNj).trans_lt hN)
      have hxk : dist u (x k : UniformSpace.Completion H) < ε / 9 :=
        (hx k).trans ((one_div_le_one_div_of_le (by positivity) hNk).trans_lt hN)
      have hyj : dist v (y j : UniformSpace.Completion H) < ε / 9 :=
        (hy j).trans ((one_div_le_one_div_of_le (by positivity) hNj).trans_lt hN)
      have hyk : dist v (y k : UniformSpace.Completion H) < ε / 9 :=
        (hy k).trans ((one_div_le_one_div_of_le (by positivity) hNk).trans_lt hN)
      have hdx : dist (x j) (x k) < 2 * ε / 9 := by
        rw [← UniformSpace.Completion.dist_eq, dist_comm (x j : UniformSpace.Completion H)]
        have ht := dist_triangle (x k : UniformSpace.Completion H) u (x j)
        rw [dist_comm (x k : UniformSpace.Completion H) u] at ht
        linarith
      have hdy : dist (y j) (y k) < 2 * ε / 9 := by
        rw [← UniformSpace.Completion.dist_eq, dist_comm (y j : UniformSpace.Completion H)]
        have ht := dist_triangle (y k : UniformSpace.Completion H) v (y j)
        rw [dist_comm (y k : UniformSpace.Completion H) v] at ht
        linarith
      have hlip := dist_isMetricMidpoint_le_of_zero_hyperbolic hhyp0 (hm j) (hm k)
      rw [UniformSpace.Completion.dist_eq]
      linarith
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hlim := Metric.tendsto_atTop.mp hw
    refine ⟨w, isMetricMidpoint_iff_dist_le.mpr ⟨?_, ?_⟩⟩
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
      obtain ⟨N₂, hN₂⟩ := hlim (ε / 4) (by positivity)
      let N := max N₁ N₂
      have hN1N : (N₁ : ℝ) + 1 ≤ (N : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (le_max_left N₁ N₂)
      have hxN : dist u (x N : UniformSpace.Completion H) < ε / 4 :=
        (hx N).trans ((one_div_le_one_div_of_le (by positivity) hN1N).trans_lt hN₁)
      have hyN : dist v (y N : UniformSpace.Completion H) < ε / 4 :=
        (hy N).trans ((one_div_le_one_div_of_le (by positivity) hN1N).trans_lt hN₁)
      have hmN : dist (m N : UniformSpace.Completion H) w < ε / 4 := hN₂ N (le_max_right N₁ N₂)
      have hd1 : dist u w ≤ dist u (x N : UniformSpace.Completion H) +
          dist (x N : UniformSpace.Completion H) (m N : UniformSpace.Completion H) +
          dist (m N : UniformSpace.Completion H) w := by
        have ht1 := dist_triangle u (x N : UniformSpace.Completion H) w
        have ht2 := dist_triangle (x N : UniformSpace.Completion H)
          (m N : UniformSpace.Completion H) w
        linarith
      have hd2 : dist (x N) (y N) ≤ dist u v + ε / 2 := by
        rw [← UniformSpace.Completion.dist_eq]
        have a := dist_triangle (x N : UniformSpace.Completion H) u (y N)
        have b := dist_triangle u v (y N : UniformSpace.Completion H)
        rw [dist_comm (x N : UniformSpace.Completion H) u] at a; linarith
      rw [UniformSpace.Completion.dist_eq, (hm N).dist_left] at hd1
      linarith
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
      obtain ⟨N₂, hN₂⟩ := hlim (ε / 4) (by positivity)
      let N := max N₁ N₂
      have hN1N : (N₁ : ℝ) + 1 ≤ (N : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (le_max_left N₁ N₂)
      have hxN : dist u (x N : UniformSpace.Completion H) < ε / 4 :=
        (hx N).trans ((one_div_le_one_div_of_le (by positivity) hN1N).trans_lt hN₁)
      have hyN : dist v (y N : UniformSpace.Completion H) < ε / 4 :=
        (hy N).trans ((one_div_le_one_div_of_le (by positivity) hN1N).trans_lt hN₁)
      have hmN : dist (m N : UniformSpace.Completion H) w < ε / 4 := hN₂ N (le_max_right N₁ N₂)
      have hd1 : dist w v ≤ dist w (m N : UniformSpace.Completion H) +
          dist (m N : UniformSpace.Completion H) (y N : UniformSpace.Completion H) +
          dist (y N : UniformSpace.Completion H) v := by
        have ht1 := dist_triangle w (m N : UniformSpace.Completion H) v
        have ht2 := dist_triangle (m N : UniformSpace.Completion H)
          (y N : UniformSpace.Completion H) v
        linarith
      have hd2 : dist (x N) (y N) ≤ dist u v + ε / 2 := by
        rw [← UniformSpace.Completion.dist_eq]
        have a := dist_triangle (x N : UniformSpace.Completion H) u (y N)
        have b := dist_triangle u v (y N : UniformSpace.Completion H)
        rw [dist_comm (x N : UniformSpace.Completion H) u] at a; linarith
      rw [dist_comm w (m N : UniformSpace.Completion H),
        dist_comm (y N : UniformSpace.Completion H) v,
        UniformSpace.Completion.dist_eq, (hm N).dist_right] at hd1
      linarith
  exact (isRealTree_iff _).mpr ⟨hgeo_comp, hhyp_comp⟩

end RationalHyperbolicLimit

end Papers.arxiv_2502_14813
