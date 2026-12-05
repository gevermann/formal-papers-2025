module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Islas, Benjamín A. Itzá Ortiz, Rocío
   Leonel, "Generalized cell maps", arXiv:2501.14126, https://arxiv.org/abs/2501.14126. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14126.GCellMap
public import Mathlib.Basic.Real.Basic

/-!
# Examples of Weak g-Cell Maps and Continuous g-Cell Maps (`arXiv:2501.14126`)

This module formalizes the first interval example (`\label{Ex:Fcont}`, lines 423–450 and
548–549) and the constant-union g-cell map example (Example 3.6, lines 932–958) from Carlos Islas,
Benjamín A. Itzá-Ortiz, and Rocío Leonel, *Generalized cell maps*
(`main.tex`, `arXiv:2501.14126`). The topologist's sine-curve
example (Example 2.6, lines 555–595) appears in
`Papers.«arxiv-2501.14126».SineCurveExample`.

## Main declarations

* `Papers.«arxiv-2501.14126».unitIccGraphOfEq`,
  `Papers.«arxiv-2501.14126».unitIccGraphComplete`,
  `Papers.«arxiv-2501.14126».constIccThread`.
* `Papers.«arxiv-2501.14126».ex1LiteralH_not_isGCellStructure`,
  `Papers.«arxiv-2501.14126».ex1_hasNeighborhoodSep`,
  `Papers.«arxiv-2501.14126».ex1_quotients_homeomorph_and_F_continuous`,
  `Papers.«arxiv-2501.14126».ex1_exists_discontinuous_and_continuous_lift`.
* `Papers.«arxiv-2501.14126».ex36_continuous_gcellMap_discontinuous_lift`.

## Source correspondence

* `main.tex` (`arXiv:2501.14126`):
  - Section 2 Example (`\label{Ex:Fcont}`, lines 423–450, 548–549): `ex1G`, `ex1LiteralH`,
    `ex1H`, `ex1F`, `ex1ContLift`, `ex1DiscLift`, `ex1_exists_discontinuous_and_continuous_lift`.
  - Section 3 Example 3.6 (lines 932–958): `ex36G`, `ex36H`, `ex36F`,
    `ex36_continuous_gcellMap_discontinuous_lift`.
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_2501_14126

open Topology

section UnitIntervalHelpers

/-- Diagonal cellular graph on `[0, 1]`. -/
def unitIccGraphOfEq : CellularGraph.{0} :=
  let _ : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  CellularGraph.ofEq (Set.Icc (0 : ℝ) 1)

/-- Complete cellular graph on `[0, 1]`. -/
def unitIccGraphComplete : CellularGraph.{0} :=
  let _ : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  CellularGraph.complete (Set.Icc (0 : ℝ) 1)

/-- Constant thread `n ↦ t` in
`InverseLimit (CellularInverseSeq.const unitIccGraphOfEq).toInverseSeq`. -/
def constIccThread (t : Set.Icc (0 : ℝ) 1) :
    InverseLimit (CellularInverseSeq.const unitIccGraphOfEq).toInverseSeq :=
  ⟨fun _ ↦ t, fun _ ↦ rfl⟩

lemma continuous_constIccThread :
    let G := CellularInverseSeq.const unitIccGraphOfEq
    let _ : ∀ n, TopologicalSpace (G.toInverseSeq.obj n) := fun n ↦ (G.graph n).topology
    Continuous constIccThread := by
  intro G _
  exact Continuous.subtype_mk (continuous_pi fun _ ↦ continuous_id) _

lemma constIccThread_surj
    (x : InverseLimit (CellularInverseSeq.const unitIccGraphOfEq).toInverseSeq) :
    constIccThread (x 0) = x := by
  ext n
  induction n with
  | zero => rfl
  | succ n ih =>
    have hb := InverseLimit.bond_proj x n
    change x (n + 1) = x n at hb
    exact ih.trans hb.symm

lemma unitIcc_hasNeighborhoodSep :
    (CellularInverseSeq.const unitIccGraphOfEq).HasNeighborhoodSep := by
  intro n x U hU hxU
  refine ⟨U, hU, hxU (CellularGraph.mem_ball_self _ x), ?_⟩
  rintro v hv
  rcases (CellularGraph.mem_ballSet_iff).mp hv with ⟨a, ha, rfl⟩
  exact ha

end UnitIntervalHelpers

section Example1

/-- Underlying space `[0, 1] × {0} ∪ {1/2} × [0, 1]` of the target cellular graphs in the first
interval-versus-T example. -/
abbrev Ex1Carrier : Type :=
  { p : ℝ × ℝ // (p.1 ∈ Set.Icc 0 1 ∧ p.2 = 0) ∨ (p.1 = 1 / 2 ∧ p.2 ∈ Set.Icc 0 1) }

/-- Constructor for points of `Ex1Carrier`. -/
def ex1Pt (x y : ℝ)
    (h : (x ∈ Set.Icc 0 1 ∧ y = 0) ∨ (x = 1 / 2 ∧ y ∈ Set.Icc 0 1)) : Ex1Carrier :=
  ⟨(x, y), h⟩

private lemma ex1Pt_snd_eq_zero_of_ne_half {p : Ex1Carrier} (hp : p.1.1 ≠ 1 / 2) : p.1.2 = 0 := by
  rcases p.2 with ⟨_, h0⟩ | ⟨h1, _⟩
  · exact h0
  · exact absurd h1 hp

lemma ex1Nonempty : Nonempty Ex1Carrier :=
  ⟨⟨(0, 0), Or.inl ⟨⟨le_rfl, zero_le_one⟩, rfl⟩⟩⟩

/-- Constant cellular inverse sequence on `[0, 1]` with diagonal relation. -/
def ex1G : CellularInverseSeq.{0} :=
  CellularInverseSeq.const unitIccGraphOfEq

/-- Literal star-shaped cellular graph on `Ex1Carrier` with edges only to `(1/2, 0)`. -/
def ex1LiteralGraph : CellularGraph.{0} where
  carrier := Ex1Carrier
  nonempty := ex1Nonempty
  rel p q := p = q ∨
    (p.1.1 = 1 / 2 ∧ q.1 = (1 / 2, 0)) ∨ (q.1.1 = 1 / 2 ∧ p.1 = (1 / 2, 0))
  refl _ := Or.inl rfl
  symm := by
    rintro p q (rfl | ⟨hp, hq⟩ | ⟨hq, hp⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨hp, hq⟩)
    · exact Or.inr (Or.inl ⟨hq, hp⟩)

/-- Constant cellular inverse sequence built from `ex1LiteralGraph`. -/
def ex1LiteralH : CellularInverseSeq.{0} :=
  CellularInverseSeq.const ex1LiteralGraph

/-- Under the literal star relation connecting `{1/2} × [0, 1]` only to `(1/2, 0)`,
`ex1LiteralH.limitRel` fails transitivity and therefore is not a g-cell structure. -/
theorem ex1LiteralH_not_isGCellStructure : ¬ IsGCellStructure ex1LiteralH := by
  intro hg
  let p1 : Ex1Carrier := ex1Pt (1 / 2) 1 (Or.inr ⟨rfl, zero_le_one, le_rfl⟩)
  let p0 : Ex1Carrier := ex1Pt (1 / 2) 0 (Or.inr ⟨rfl, le_rfl, zero_le_one⟩)
  let p2 : Ex1Carrier := ex1Pt (1 / 2) (1 / 2) (Or.inr ⟨rfl, by norm_num, by norm_num⟩)
  let t1 : InverseLimit ex1LiteralH.toInverseSeq := ⟨fun _ ↦ p1, fun _ ↦ rfl⟩
  let t0 : InverseLimit ex1LiteralH.toInverseSeq := ⟨fun _ ↦ p0, fun _ ↦ rfl⟩
  let t2 : InverseLimit ex1LiteralH.toInverseSeq := ⟨fun _ ↦ p2, fun _ ↦ rfl⟩
  have h10 : ex1LiteralH.limitRel t1 t0 := fun _ ↦ Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h02 : ex1LiteralH.limitRel t0 t2 := fun _ ↦ Or.inr (Or.inr ⟨rfl, rfl⟩)
  have h12 := (hg.limitRel_trans h10 h02) 0
  rcases h12 with h | ⟨_, h⟩ | ⟨_, h⟩
  · have := congrArg (fun p : Ex1Carrier ↦ p.1.2) h
    dsimp [t1, t2, p1, p2, ex1Pt] at this
    norm_num at this
  · have := congrArg Prod.snd h
    dsimp [t2, p2, ex1Pt] at this
    norm_num at this
  · have := congrArg Prod.snd h
    dsimp [t1, p1, ex1Pt] at this
    norm_num at this

/-- Transitive-closure graph on `Ex1Carrier` collapsing the vertical segment `{1/2} × [0, 1]`. -/
def ex1Graph : CellularGraph.{0} where
  carrier := Ex1Carrier
  nonempty := ex1Nonempty
  rel p q := p = q ∨ (p.1.1 = 1 / 2 ∧ q.1.1 = 1 / 2)
  refl _ := Or.inl rfl
  symm := by
    rintro p q (rfl | ⟨hp, hq⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hq, hp⟩

/-- Repaired g-cell structure on `Ex1Carrier`. -/
def ex1H : CellularInverseSeq.{0} :=
  CellularInverseSeq.const ex1Graph

instance instIsGCellStructureEx1G : IsGCellStructure ex1G :=
  ⟨fun {_ _ _} huv hvw n ↦ (huv n).trans (hvw n)⟩

instance instIsGCellStructureEx1H : IsGCellStructure ex1H := by
  refine ⟨fun {u v w} huv hvw n ↦ ?_⟩
  rcases huv n with h1 | ⟨hu1, hv1⟩
  · rw [h1]; exact hvw n
  · rcases hvw n with h2 | ⟨_, hw1⟩
    · rw [← h2]; exact Or.inr ⟨hu1, hv1⟩
    · exact Or.inr ⟨hu1, hw1⟩

/-- Both `ex1G` and `ex1H` satisfy `HasNeighborhoodSep`. -/
theorem ex1_hasNeighborhoodSep :
    ex1G.HasNeighborhoodSep ∧ ex1H.HasNeighborhoodSep := by
  refine ⟨unitIcc_hasNeighborhoodSep, fun n x U hU hxU ↦ ?_⟩
  by_cases hx : x.1.1 = 1 / 2
  · refine ⟨U, hU, hxU (CellularGraph.mem_ball_self _ x), ?_⟩
    rintro v hv
    rcases (CellularGraph.mem_ballSet_iff).mp hv with ⟨a, ha, hav⟩
    rcases hav with rfl | ⟨_, hv1⟩
    · exact ha
    · exact hxU (Or.inr ⟨hx, hv1⟩)
  · let O : Set Ex1Carrier := U ∩ { p : Ex1Carrier | p.1.1 ≠ 1 / 2 }
    have hne_open : IsOpen { p : Ex1Carrier | p.1.1 ≠ 1 / 2 } :=
      (isOpen_ne).preimage (continuous_fst.comp continuous_subtype_val)
    refine ⟨O, hU.inter hne_open, ⟨hxU (CellularGraph.mem_ball_self _ x), hx⟩, ?_⟩
    rintro v hv
    rcases (CellularGraph.mem_ballSet_iff).mp hv with ⟨a, ha, hav⟩
    rcases hav with rfl | ⟨ha1, _⟩
    · exact ha.1
    · exact absurd ha1 ha.2

/-- Horizontal embedding of `[0, 1]` into `Ex1Carrier` along `y = 0`. -/
def ex1Embed (t : Set.Icc (0 : ℝ) 1) : Ex1Carrier :=
  ⟨(t.1, 0), Or.inl ⟨t.2, rfl⟩⟩

lemma ex1Embed_continuous : Continuous ex1Embed :=
  (continuous_subtype_val.prodMk continuous_const).subtype_mk _

/-- Continuous weak g-cell map `x̄ ↦ const (x₀, 0)` from `ex1G` to `ex1H`. -/
def ex1ContLift (x : InverseLimit ex1G.toInverseSeq) :
    InverseLimit ex1H.toInverseSeq :=
  ⟨fun _ ↦ ex1Embed (x 0), fun _ ↦ rfl⟩

/-- `ex1ContLift` is a continuous weak g-cell map. -/
theorem isWeakGCellMap_ex1ContLift : IsWeakGCellMap ex1G ex1H ex1ContLift := by
  intro x y hxy n
  have h0 : (x 0 : Set.Icc (0 : ℝ) 1) = y 0 := hxy 0
  exact Or.inl (congrArg ex1Embed h0)

/-- Continuity of `ex1ContLift`. -/
theorem continuous_ex1ContLift :
    let _ : ∀ n, TopologicalSpace (ex1G.toInverseSeq.obj n) := fun n ↦ (ex1G.graph n).topology
    let _ : ∀ n, TopologicalSpace (ex1H.toInverseSeq.obj n) := fun n ↦ (ex1H.graph n).topology
    Continuous ex1ContLift := by
  intro _ _
  refine Continuous.subtype_mk (continuous_pi fun _ ↦ ?_) _
  exact ex1Embed_continuous.comp (InverseLimit.continuous_proj 0)

/-- The quotient map `ex1F : G^* → H^*` induced by `ex1ContLift`. -/
def ex1F : GCellQuotient ex1G → GCellQuotient ex1H :=
  WeakGCellMap.quotMap isWeakGCellMap_ex1ContLift

/-- Both quotient spaces `G^*` and `H^*` in the first example are homeomorphic to `[0, 1]`,
and `ex1F` is continuous. -/
theorem ex1_quotients_homeomorph_and_F_continuous :
    let _ : ∀ n, TopologicalSpace (ex1G.toInverseSeq.obj n) := fun n ↦ (ex1G.graph n).topology
    let _ : ∀ n, TopologicalSpace (ex1H.toInverseSeq.obj n) := fun n ↦ (ex1H.graph n).topology
    Nonempty (GCellQuotient ex1G ≃ₜ Set.Icc (0 : ℝ) 1) ∧
    Nonempty (GCellQuotient ex1H ≃ₜ Set.Icc (0 : ℝ) 1) ∧
    Continuous ex1F := by
  intro _ _
  have hG_cont : Continuous (fun x : InverseLimit ex1G.toInverseSeq ↦ (x 0 : Set.Icc (0 : ℝ) 1)) :=
    InverseLimit.continuous_proj 0
  let φG : GCellQuotient ex1G → Set.Icc (0 : ℝ) 1 :=
    Quotient.lift (fun x ↦ (x 0 : Set.Icc (0 : ℝ) 1)) fun _ _ hxy ↦
      ((CellularInverseSeq.limitSetoid_rel ex1G _ _).mp hxy) 0
  have hφG_cont : Continuous φG := Continuous.quotient_lift hG_cont _
  let ψG : Set.Icc (0 : ℝ) 1 → GCellQuotient ex1G := fun t ↦ ex1G.gcellQuotProj (constIccThread t)
  have hψG_cont : Continuous ψG :=
    (CellularInverseSeq.continuous_gcellQuotProj ex1G).comp continuous_constIccThread
  have hG_left : Function.LeftInverse ψG φG := fun q ↦ by
    induction q using Quotient.ind with
    | _ x =>
      change ex1G.gcellQuotProj (constIccThread (x 0)) = ex1G.gcellQuotProj x
      rw [constIccThread_surj x]
  let eG : GCellQuotient ex1G ≃ₜ Set.Icc (0 : ℝ) 1 :=
    { toFun := φG
      invFun := ψG
      left_inv := hG_left
      right_inv := fun _ ↦ rfl
      continuous_toFun := hφG_cont
      continuous_invFun := hψG_cont }
  let proj1 : Ex1Carrier → Set.Icc (0 : ℝ) 1 := fun p ↦
    ⟨p.1.1, by
      rcases p.2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · rw [h]; norm_num⟩
  have hproj1_cont : Continuous proj1 :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  let φH : GCellQuotient ex1H → Set.Icc (0 : ℝ) 1 :=
    Quotient.lift (fun y ↦ proj1 (y 0)) fun u v huv ↦ by
      rcases ((CellularInverseSeq.limitSetoid_rel ex1H _ _).mp huv) 0 with h | ⟨hu1, hv1⟩
      · exact congrArg proj1 h
      · ext; exact hu1.trans hv1.symm
  have hφH_cont : Continuous φH :=
    Continuous.quotient_lift (hproj1_cont.comp (InverseLimit.continuous_proj 0)) _
  let ψH : Set.Icc (0 : ℝ) 1 → GCellQuotient ex1H :=
    fun t ↦ ex1H.gcellQuotProj ⟨fun _ ↦ ex1Embed t, fun _ ↦ rfl⟩
  have hψH_cont : Continuous ψH :=
    (CellularInverseSeq.continuous_gcellQuotProj ex1H).comp
      (Continuous.subtype_mk (continuous_pi fun _ ↦ ex1Embed_continuous) _)
  have hH_left : Function.LeftInverse ψH φH := fun q ↦ by
    induction q using Quotient.ind with
    | _ y =>
      change ex1H.gcellQuotProj ⟨fun _ ↦ ex1Embed (proj1 (y 0)), _⟩ = ex1H.gcellQuotProj y
      refine (ex1H.gcellQuotProj_eq_iff).mpr fun n ↦ ?_
      have hyn : (y n : Ex1Carrier) = y 0 := by
        induction n with
        | zero => rfl
        | succ k ih =>
          have hb := InverseLimit.bond_proj y k
          change (y (k + 1) : Ex1Carrier) = y k at hb
          exact hb.trans ih
      rw [hyn]
      by_cases h0 : (y 0 : Ex1Carrier).1.1 = 1 / 2
      · exact Or.inr ⟨h0, h0⟩
      · refine Or.inl (Subtype.ext (Prod.ext rfl ?_))
        exact (ex1Pt_snd_eq_zero_of_ne_half h0).symm
  let eH : GCellQuotient ex1H ≃ₜ Set.Icc (0 : ℝ) 1 :=
    { toFun := φH
      invFun := ψH
      left_inv := hH_left
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := hφH_cont
      continuous_invFun := hψH_cont }
  exact ⟨⟨eG⟩, ⟨eH⟩,
    WeakGCellMap.continuous_quotMap isWeakGCellMap_ex1ContLift continuous_ex1ContLift⟩

/-- Discontinuous weak g-cell map `f` lifting `ex1F`, sending `1/2` to `(1/2, 1)` and `x ≠ 1/2`
to `(x, 0)`. -/
noncomputable def ex1DiscLift (x : InverseLimit ex1G.toInverseSeq) :
    InverseLimit ex1H.toInverseSeq :=
  ⟨fun _ ↦
    if (x 0 : Set.Icc (0 : ℝ) 1).1 = 1 / 2
      then ex1Pt (1 / 2) 1 (Or.inr ⟨rfl, zero_le_one, le_rfl⟩)
    else ex1Embed (x 0), fun _ ↦ rfl⟩

/-- `ex1DiscLift` is a discontinuous weak g-cell map whose induced quotient map equals `ex1F`,
while `ex1ContLift` is a continuous weak g-cell lift of `ex1F`. -/
theorem ex1_exists_discontinuous_and_continuous_lift :
    let _ : ∀ n, TopologicalSpace (ex1G.toInverseSeq.obj n) := fun n ↦ (ex1G.graph n).topology
    let _ : ∀ n, TopologicalSpace (ex1H.toInverseSeq.obj n) := fun n ↦ (ex1H.graph n).topology
    ∃ (hf_disc : IsWeakGCellMap ex1G ex1H ex1DiscLift),
      WeakGCellMap.quotMap hf_disc = ex1F ∧
      ¬ Continuous ex1DiscLift ∧
      (WeakGCellMap.quotMap isWeakGCellMap_ex1ContLift = ex1F ∧ Continuous ex1ContLift) := by
  intro _ _
  have hf_disc : IsWeakGCellMap ex1G ex1H ex1DiscLift := by
    intro x y hxy n
    have h0 : (x 0 : Set.Icc (0 : ℝ) 1) = y 0 := hxy 0
    simp only [ex1DiscLift, h0]
    exact Or.inl rfl
  refine ⟨hf_disc, ?_, ?_, rfl, continuous_ex1ContLift⟩
  · ext q
    induction q using Quotient.ind with
    | _ x =>
      change ex1H.gcellQuotProj (ex1DiscLift x) = ex1H.gcellQuotProj (ex1ContLift x)
      rw [ex1H.gcellQuotProj_eq_iff]
      intro n
      by_cases hx : (x 0 : Set.Icc (0 : ℝ) 1).1 = 1 / 2
      · simp only [ex1DiscLift, ex1ContLift, hx, ↓reduceIte]
        exact Or.inr ⟨rfl, hx⟩
      · simp only [ex1DiscLift, ex1ContLift, hx, ↓reduceIte]
        exact Or.inl rfl
  · intro hcont
    let g : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦ (ex1DiscLift (constIccThread t) 0 : Ex1Carrier).1.2
    have hg_cont : Continuous g :=
      (continuous_snd.comp continuous_subtype_val).comp
        ((InverseLimit.continuous_proj 0).comp (hcont.comp continuous_constIccThread))
    have hpre : g ⁻¹' Set.Ioi (1 / 2 : ℝ) = ({⟨1 / 2, by norm_num, by norm_num⟩} :
        Set (Set.Icc (0 : ℝ) 1)) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_singleton_iff, g, ex1DiscLift,
        constIccThread]
      split_ifs with ht
      · simp only [ex1Pt, Subtype.ext_iff, ht, iff_true]
        norm_num
      · simp only [ex1Embed]
        exact ⟨fun h ↦ by simp only [ht, ↓reduceIte] at h; norm_num at h,
          fun h ↦ absurd (congrArg Subtype.val h) ht⟩
    have hopen : IsOpen ({⟨1 / 2, by norm_num, by norm_num⟩} : Set (Set.Icc (0 : ℝ) 1)) :=
      hpre ▸ isOpen_Ioi.preimage hg_cont
    rcases Metric.isOpen_iff.mp hopen ⟨1 / 2, by norm_num, by norm_num⟩ rfl with
      ⟨ε, hε, hball⟩
    let δ : ℝ := min (1 / 4) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
    have hδ_lt : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    let t' : Set.Icc (0 : ℝ) 1 := ⟨1 / 2 + δ, by linarith [hδ_pos], by
      have : δ ≤ 1 / 4 := min_le_left _ _
      linarith⟩
    have ht'_ball : t' ∈ Metric.ball (⟨1 / 2, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      dsimp [t']
      rw [show (1 / 2 + δ) - 1 / 2 = δ by ring, abs_of_pos hδ_pos]
      exact hδ_lt
    have ht'_eq := hball ht'_ball
    have hval := congrArg Subtype.val ht'_eq
    dsimp [t'] at hval
    linarith

end Example1

section Example36

/-- Domain inverse sequence `[0, 1]_Δ` for the continuous g-cell map example with a discontinuous
thread selection. -/
def ex36G : CellularInverseSeq.{0} :=
  CellularInverseSeq.const unitIccGraphOfEq

/-- Target inverse sequence `[0, 1]` with the complete relation (required by Axiom (3) of
`IsGCellMap` on `f(g) = ⋃_{k ≤ i} H_k`). -/
def ex36H : CellularInverseSeq.{0} :=
  CellularInverseSeq.const unitIccGraphComplete

instance instIsGCellStructureEx36G : IsGCellStructure ex36G :=
  ⟨fun {_ _ _} huv hvw n ↦ (huv n).trans (hvw n)⟩

instance instIsGCellStructureEx36H : IsGCellStructure ex36H :=
  ⟨fun {_ _ _} _ _ _ ↦ trivial⟩

/-- The constant-on-summands set-valued map `f(x) = ⋃_{k ≤ i} H_k` for `x ∈ G_i`. -/
def ex36F (p : Σ i, ex36G.graph i) : Set (Σ k, ex36H.graph k) :=
  { q | q.1 ≤ p.1 }

/-- `ex36F` is a continuous (`UpperHemicontinuous` and `LowerHemicontinuous`) g-cell map between
g-cell structures with compact, Hausdorff, nontrivial levels `H_n`, yet admits a discontinuous
weak g-cell thread selection `fbar : G_∞ → H_∞`. -/
theorem ex36_continuous_gcellMap_discontinuous_lift :
    let _ : ∀ n, TopologicalSpace (ex36G.toInverseSeq.obj n) := fun n ↦ (ex36G.graph n).topology
    let _ : ∀ k, TopologicalSpace (ex36H.toInverseSeq.obj k) := fun k ↦ (ex36H.graph k).topology
    (∀ n : ℕ, CompactSpace (ex36H.graph n) ∧ T2Space (ex36H.graph n) ∧
      Nontrivial (ex36H.graph n)) ∧
    IsGCellMap ex36G ex36H ex36F ∧
    UpperHemicontinuous ex36F ∧
    LowerHemicontinuous ex36F ∧
    ∃ fbar : InverseLimit ex36G.toInverseSeq → InverseLimit ex36H.toInverseSeq,
      IsWeakGCellMap ex36G ex36H fbar ∧
      (∀ (x : InverseLimit ex36G.toInverseSeq) (i : ℕ), ⟨i, fbar x i⟩ ∈ ex36F ⟨i, x i⟩) ∧
      ¬ Continuous fbar := by
  intro _ _
  have hH_top : ∀ n : ℕ, CompactSpace (ex36H.graph n) ∧ T2Space (ex36H.graph n) ∧
      Nontrivial (ex36H.graph n) := fun n ↦ by
    refine ⟨inferInstanceAs (CompactSpace (Set.Icc (0 : ℝ) 1)),
      inferInstanceAs (T2Space (Set.Icc (0 : ℝ) 1)),
      ⟨⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩, ?_⟩⟩⟩
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  have hGCell : IsGCellMap ex36G ex36H ex36F := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨n, _⟩ i j hij y hmem
      exact le_trans hij hmem
    · intro i j hij x k ⟨a, ha⟩
      refine ⟨⟨a, le_trans ha hij⟩, fun b _ ↦ ha⟩
    · intro i k x y a b _ _ _
      trivial
    · intro x k
      refine ⟨k, ?_⟩
      have hseq : { a : ex36H.graph k | ⟨k, a⟩ ∈ ex36F ⟨k, x k⟩ } = Set.univ := by
        ext a; simp [ex36F]
      dsimp only
      rw [hseq]
      have hcomp : IsCompact (Set.univ : Set (Set.Icc (0 : ℝ) 1)) := isCompact_univ
      have ht2 : T2Space (Set.univ : Set (Set.Icc (0 : ℝ) 1)) := inferInstance
      exact ⟨hcomp, ht2, Set.univ_nonempty⟩
  have hupper : UpperHemicontinuous ex36F := by
    rw [upperHemicontinuous_iff_isOpen_preimage_Iic]
    intro W _
    rw [isOpen_sigma_iff]
    intro n
    by_cases h : { q : Σ k, ex36H.graph k | q.1 ≤ n } ⊆ W
    · have heq : Sigma.mk n ⁻¹' (ex36F ⁻¹' Set.Iic W) = Set.univ := by
        ext t
        simpa [ex36F] using h
      rw [heq]
      exact isOpen_univ
    · have heq : Sigma.mk n ⁻¹' (ex36F ⁻¹' Set.Iic W) = ∅ := by
        ext t
        simpa [ex36F] using h
      rw [heq]
      exact isOpen_empty
  have hlower : LowerHemicontinuous ex36F := by
    rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
    intro W _
    rw [isOpen_sigma_iff]
    intro n
    by_cases h : ({ q : Σ k, ex36H.graph k | q.1 ≤ n } ∩ W).Nonempty
    · have heq : Sigma.mk n ⁻¹' { x | (ex36F x ∩ W).Nonempty } = Set.univ := by
        ext t
        simpa [ex36F] using h
      rw [heq]
      exact isOpen_univ
    · have heq : Sigma.mk n ⁻¹' { x | (ex36F x ∩ W).Nonempty } = ∅ := by
        ext t
        simpa [ex36F] using h
      rw [heq]
      exact isOpen_empty
  let fbar : InverseLimit ex36G.toInverseSeq → InverseLimit ex36H.toInverseSeq :=
    fun x ↦ if (x 0 : Set.Icc (0 : ℝ) 1).1 ≤ 1 / 2
      then ⟨fun _ ↦ ⟨0, le_rfl, zero_le_one⟩, fun _ ↦ rfl⟩
      else ⟨fun _ ↦ ⟨1, zero_le_one, le_rfl⟩, fun _ ↦ rfl⟩
  have hfbar_weak : IsWeakGCellMap ex36G ex36H fbar := fun _ _ _ _ ↦ trivial
  have hfbar_mem : ∀ (x : InverseLimit ex36G.toInverseSeq) (i : ℕ),
      ⟨i, fbar x i⟩ ∈ ex36F ⟨i, x i⟩ := fun _ _ ↦ by
    simp only [ex36F, Set.mem_ofPred_eq, le_refl]
  have hfbar_discont : ¬ Continuous fbar := by
    intro hcont
    let g : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦ (fbar (constIccThread t) 0 : Set.Icc (0 : ℝ) 1).1
    have hg_cont : Continuous g :=
      continuous_subtype_val.comp
        ((InverseLimit.continuous_proj 0).comp (hcont.comp continuous_constIccThread))
    have hpre : g ⁻¹' Set.Iio (1 / 2 : ℝ) = { t : Set.Icc (0 : ℝ) 1 | t.1 ≤ 1 / 2 } := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq, g, fbar, constIccThread]
      split_ifs with ht
      · exact ⟨fun _ ↦ ht, fun _ ↦ by simp only [ht, ↓reduceIte]; norm_num⟩
      · exact ⟨fun h ↦ by simp only [ht, ↓reduceIte] at h; norm_num at h, fun h ↦ absurd h ht⟩
    have hopen : IsOpen { t : Set.Icc (0 : ℝ) 1 | t.1 ≤ 1 / 2 } :=
      hpre ▸ isOpen_Iio.preimage hg_cont
    rcases Metric.isOpen_iff.mp hopen ⟨1 / 2, by norm_num, by norm_num⟩ (by norm_num) with
      ⟨ε, hε, hball⟩
    let δ : ℝ := min (1 / 4) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
    have hδ_lt : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    let t' : Set.Icc (0 : ℝ) 1 := ⟨1 / 2 + δ, by linarith, by
      have : δ ≤ 1 / 4 := min_le_left _ _
      linarith⟩
    have ht'_ball : t' ∈ Metric.ball (⟨1 / 2, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      dsimp [t']
      rw [show (1 / 2 + δ) - 1 / 2 = δ by ring, abs_of_pos hδ_pos]
      exact hδ_lt
    have ht'_le : t'.1 ≤ 1 / 2 := hball ht'_ball
    dsimp [t'] at ht'_le
    linarith
  exact ⟨hH_top, hGCell, hupper, hlower, fbar, hfbar_weak, hfbar_mem, hfbar_discont⟩

end Example36

end Papers.arxiv_2501_14126
