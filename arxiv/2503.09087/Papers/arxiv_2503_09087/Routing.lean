module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "Shortest Circuits in Homology
   Classes of Graphs", arXiv:2503.09087, https://arxiv.org/abs/2503.09087. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09087.RoutingDoubling
public import TauCeti.Combinatorics.Graph.Serre.Cycle.Basis

import Mathlib.Tactic.Linarith

/-!
# One-Carrier Transportation Routing Problem of Type `(1, 1)` (`A:1cTRP`, `T:1c-TRP`)

Formalizes the fundamental cycle basis of `H_1(\hat{G}, ℤ)` (`L639`), Algorithm 3 (`A:1cTRP`), and
Theorem `T:1c-TRP` (`L668--678`) from Section 5 of `arXiv:2503.09087v1` (*Shortest Circuits in
Homology Classes of Graphs*, Ye Luo).

## Main declarations

- `h1EquivCycleLattice`, `h1CycleBasis`, `doubledGraph_h1CycleBasis`,
  `h1CycleBasis_eq_fundamentalCircuit_ab`: fundamental cycle basis of `H_1(\hat{G}, ℤ)` (`L639`).
- `trpCandidateSet`, `trpSelectedChain`, `trpWalkOfChain`, `trpAlgorithm`,
  `trp_solves_of_min_chain`, `trp_algorithm_solves`:
  Algorithm 3 (`A:1cTRP`, `L642--666`) and Theorem `T:1c-TRP` (`L668--678`).

## Source correspondence

- `DCC-arxiv.tex`, Section 5 (`L639--678`).
-/

public section

namespace Papers.arxiv_2503_09087

open Set
open scoped BigOperators Graph

universe u v

/-! ### Fundamental Cycle Basis of `H_1(\hat{G}, ℤ)` (`L639`) -/

section CycleBasis

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- Compatibility of `chainEquivOrient` with `TauCeti.SerreGraph.incidenceBoundary`:
`(∂ (chainEquivOrient O c)) v = -deg_c(v)`. -/
theorem incidenceBoundary_chainEquivOrient (O : Set G.toSerreGraph.E)
    (hO : G.toSerreGraph.IsOrientation O) (c : Chain1 G) (v : G.toSerreGraph.V) :
    G.toSerreGraph.incidenceBoundary O ℤ (chainEquivOrient G O hO c) v = -vertexDeg G c v := by
  classical
  let x := chainEquivOrient G O hO c
  suffices h : ∀ y : O →₀ ℤ,
      G.toSerreGraph.incidenceBoundary O ℤ y v =
        -vertexDeg G ((chainEquivOrient G O hO).symm y) v by simpa [x] using h x
  intro y
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, vertexDeg_add, ha, hb]; ring
  | single d r =>
    rw [chainEquivOrient_symm_single G O hO d r, TauCeti.SerreGraph.incidenceBoundary_single,
      vertexDeg_smul]
    simp only [Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
    by_cases hloop : G.toSerreGraph.src d.1 = G.toSerreGraph.tgt d.1
    · rw [hloop, sub_self, mul_zero, vertexDeg_dartChain_of_src_eq_tgt G hloop, mul_zero, neg_zero]
    · by_cases hs : G.toSerreGraph.src d.1 = v
      · have ht : G.toSerreGraph.tgt d.1 ≠ v := fun h ↦ hloop (hs.trans h.symm)
        rw [← hs, vertexDeg_dartChain_src_of_ne G hloop, hs,
          Finsupp.single_eq_of_ne (Ne.symm ht), Finsupp.single_eq_same]; ring
      · by_cases ht : G.toSerreGraph.tgt d.1 = v
        · rw [← ht, vertexDeg_dartChain_tgt_of_ne G hloop, ht,
            Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hs)]; ring
        · rw [vertexDeg_dartChain_of_ne G hs ht,
            Finsupp.single_eq_of_ne (Ne.symm ht), Finsupp.single_eq_of_ne (Ne.symm hs)]; ring

/-- Linear equivalence `H_1(G, ℤ) ≃ₗ[ℤ] ker(∂_O)` for any Serre orientation `O` of `G`. -/
noncomputable def h1EquivCycleLattice (O : Set G.toSerreGraph.E)
    (hO : G.toSerreGraph.IsOrientation O) :
    H1 G ≃ₗ[ℤ] (G.toSerreGraph.incidenceBoundary O ℤ).ker :=
  LinearEquiv.ofLinearMap
    { toFun := fun c ↦ ⟨chainEquivOrient G O hO c.1, by
        rw [LinearMap.mem_ker]; ext v
        rw [incidenceBoundary_chainEquivOrient G O hO c.1 v, (mem_H1_iff G c.1).mp c.2 v,
          neg_zero, Finsupp.zero_apply]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    { toFun := fun z ↦ ⟨(chainEquivOrient G O hO).symm z.1, by
        rw [mem_H1_iff]; intro v
        have hz : G.toSerreGraph.incidenceBoundary O ℤ z.1 v = 0 := by
          rw [LinearMap.mem_ker.mp z.2, Finsupp.zero_apply]
        have h := incidenceBoundary_chainEquivOrient G O hO
          ((chainEquivOrient G O hO).symm z.1) v
        rw [LinearEquiv.apply_symm_apply, hz] at h; omega⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    (LinearMap.ext fun z ↦ Subtype.ext ((chainEquivOrient G O hO).apply_symm_apply z.1))
    (LinearMap.ext fun c ↦ Subtype.ext ((chainEquivOrient G O hO).symm_apply_apply c.1))

/-- Fundamental cycle `ℤ`-basis of `H_1(G, ℤ)` induced by a spanning forest `F ⊆ O` (`L639`). -/
noncomputable def h1CycleBasis {O F : Set G.toSerreGraph.E} (hO : G.toSerreGraph.IsOrientation O)
    (hF : G.toSerreGraph.IsSpanningForest O F) : Module.Basis ↥(O \ F) ℤ (H1 G) :=
  (hF.cycleBasis ℤ).map (h1EquivCycleLattice G O hO).symm

/-- Fundamental cycle `ℤ`-basis of `H_1(\hat{G}, ℤ)` indexed by chords `\hat{\mfrako} \ F`. -/
noncomputable def doubledGraph_h1CycleBasis [G.Simple] {F : Set (doubledGraph G).toSerreGraph.E}
    (hF : (doubledGraph G).toSerreGraph.IsSpanningForest (doubledOrient G) F) :
    Module.Basis ↥(doubledOrient G \ F) ℤ (H1 (doubledGraph G)) :=
  h1CycleBasis (doubledGraph G) (doubledOrient_isOrientation G) hF

theorem h1CycleBasis_repr {O F : Set G.toSerreGraph.E} (hO : G.toSerreGraph.IsOrientation O)
    (hF : G.toSerreGraph.IsSpanningForest O F) (c : H1 G) (e : ↥(O \ F)) :
    (h1CycleBasis G hO hF).repr c e = dartDeg G c.1 e.1 := by
  rw [h1CycleBasis, Module.Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    TauCeti.SerreGraph.IsSpanningForest.cycleBasis_repr]
  exact chainEquivOrient_apply G O hO c.1 ⟨e.1, e.2.1⟩

private theorem liftSimpleWalkToForest {F : Set G.toSerreGraph.E} {a b : G.toSerreGraph.V}
    (w : (G.toSerreGraph.supportGraph F).Walk a b) :
    ∃ p : G.toSerreGraph.Path a b,
      ∀ d ∈ TauCeti.SerreGraph.Path.darts G.toSerreGraph p, d ∈ F ∨ G.toSerreGraph.rev d ∈ F := by
  induction w with
  | nil => exact ⟨.nil, fun d hd ↦ by simp [TauCeti.SerreGraph.Path.darts_nil] at hd⟩
  | @cons u v _ hadj _ ih =>
    obtain ⟨p', hp'⟩ := ih; rw [TauCeti.SerreGraph.supportGraph_adj] at hadj
    rcases hadj.2 with ⟨e, heF, hs, ht⟩ | ⟨e, heF, hs, ht⟩
    · refine ⟨(Quiver.Hom.toPath (⟨e, hs, ht⟩ : Quiver.Hom (V := G.toSerreGraph.V) u v)).comp p',
        fun d hd ↦ ?_⟩
      rw [TauCeti.SerreGraph.Path.darts_comp, TauCeti.SerreGraph.Path.darts_toPath,
        List.mem_append, List.mem_singleton] at hd
      exact hd.elim (fun h ↦ Or.inl (h ▸ heF)) (hp' d)
    · have hrev : G.toSerreGraph.src (G.toSerreGraph.rev e) = u ∧
          G.toSerreGraph.tgt (G.toSerreGraph.rev e) = v := by
        rw [TauCeti.SerreGraph.src_rev, TauCeti.SerreGraph.tgt_rev]; exact ⟨ht, hs⟩
      refine ⟨(Quiver.Hom.toPath (⟨G.toSerreGraph.rev e, hrev⟩ :
          Quiver.Hom (V := G.toSerreGraph.V) u v)).comp p', fun d hd ↦ ?_⟩
      rw [TauCeti.SerreGraph.Path.darts_comp, TauCeti.SerreGraph.Path.darts_toPath,
        List.mem_append, List.mem_singleton] at hd
      exact hd.elim (fun h ↦ Or.inr (by rw [h, TauCeti.SerreGraph.rev_rev]; exact heF)) (hp' d)

/-- Each basis vector `h1CycleBasis G hO hF e` is the abelianization of the fundamental closed
walk formed by chord `e` followed by a forest path from `tgt e` to `src e` in `F` (`L639`). -/
theorem h1CycleBasis_eq_fundamentalCircuit_ab {O F : Set G.toSerreGraph.E}
    (hO : G.toSerreGraph.IsOrientation O) (hF : G.toSerreGraph.IsSpanningForest O F)
    (e : ↥(O \ F)) :
    ∃ q : G.toSerreGraph.Path (G.toSerreGraph.tgt e.1) (G.toSerreGraph.src e.1),
      (∀ d ∈ TauCeti.SerreGraph.Path.darts G.toSerreGraph q, d ∈ F ∨ G.toSerreGraph.rev d ∈ F) ∧
      pathAb G ((G.toSerreGraph.dart e.1).toPath.comp q) = (h1CycleBasis G hO hF e).1 := by
  have hreach : (G.toSerreGraph.supportGraph F).Reachable
      (G.toSerreGraph.tgt e.1) (G.toSerreGraph.src e.1) := by
    rw [hF.reachable_eq]
    by_cases hloop : G.toSerreGraph.src e.1 = G.toSerreGraph.tgt e.1
    · rw [hloop]
    · exact SimpleGraph.Adj.reachable <|
        (TauCeti.SerreGraph.supportGraph_adj G.toSerreGraph O _ _).mpr
          ⟨Ne.symm hloop, Or.inr ⟨e.1, e.2.1, rfl, rfl⟩⟩
  obtain ⟨w⟩ := hreach; obtain ⟨q, hqF⟩ := liftSimpleWalkToForest G w; refine ⟨q, hqF, ?_⟩
  let p := (G.toSerreGraph.dart e.1).toPath.comp q
  have heq : (⟨pathAb G p, pathAb_mem_H1_of_closed G p⟩ : H1 G) = h1CycleBasis G hO hF e := by
    apply (h1CycleBasis G hO hF).repr.injective; ext f
    rw [h1CycleBasis_repr, Module.Basis.repr_self]; dsimp only [p]
    classical
    rw [pathAb_comp, dartDeg_add,
      show pathAb G (G.toSerreGraph.dart e.1).toPath = dartChain G e.1 by simp [Quiver.Hom.toPath]]
    have hq_zero : dartDeg G (pathAb G q) f.1 = 0 := by
      rw [dartDeg_pathAb_eq_count]
      have hf_not : f.1 ∉ TauCeti.SerreGraph.Path.darts G.toSerreGraph q := fun hm ↦
        (hqF f.1 hm).elim f.2.2 fun hrF ↦
          TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem _ hO f.1 f.2.1 (hF.subset hrF)
      have hfr_not : G.toSerreGraph.rev f.1 ∉ TauCeti.SerreGraph.Path.darts G.toSerreGraph q :=
        fun hm ↦ (hqF _ hm).elim
          (fun hrF ↦ TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem _ hO f.1 f.2.1
            (hF.subset hrF))
          (fun hF' ↦ f.2.2 (by simpa [TauCeti.SerreGraph.rev_rev] using hF'))
      rw [List.count_eq_zero.mpr hf_not, List.count_eq_zero.mpr hfr_not]; simp
    rw [hq_zero, add_zero]
    by_cases hef : e = f
    · subst hef; simp
    · have h1 : f.1 ≠ e.1 := fun h ↦ hef (Subtype.ext h.symm)
      have h2 : f.1 ≠ G.toSerreGraph.rev e.1 := fun h ↦
        TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem _ hO e.1 e.2.1 (h ▸ f.2.1)
      rw [dartDeg_dartChain_of_ne G h1 h2, Finsupp.single_eq_of_ne (Ne.symm hef)]
  exact congrArg Subtype.val heq

end CycleBasis

/-! ### Algorithm 3 (`A:1cTRP`, `L642--666`) and Theorem `T:1c-TRP` (`L668--678`) -/

section Algorithm3

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- Every nonempty set of integral `1`-chains on a finite-edge graph with positive metric `μ`
admits a minimum-`L^1`-norm element (Steps 6 and 11 of `A:1cTRP`). -/
theorem exists_min_l1Norm [Finite E(G)] {μ : β → ℝ} (hμ : IsMetric G μ)
    {S : Set (Chain1 G)} (hS : S.Nonempty) :
    ∃ c ∈ S, ∀ c' ∈ S, l1Norm G μ c ≤ l1Norm G μ c' := by
  classical
  obtain ⟨c₀, hc₀⟩ := hS; let B := l1Norm G μ c₀
  let S' : Set (Chain1 G) := {c ∈ S | l1Norm G μ c ≤ B}
  let _ : Finite (canonOrient G) := Finite.of_equiv G.edgeSet (canonOrientEquiv G).symm
  let M : canonOrient G → ℕ := fun e ↦ Nat.ceil (B / μ e.1.1.1)
  have hS'fin : S'.Finite := by
    have hbox : (Set.pi Set.univ fun e : canonOrient G ↦ Set.Icc (-(M e : ℤ)) (M e : ℤ)).Finite :=
      Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
    refine Set.Finite.of_finite_image (hbox.subset ?_) DFunLike.coe_injective.injOn
    rintro _ ⟨c, ⟨_, hcB⟩, rfl⟩ e _
    have hμe : 0 < μ e.1.1.1 := (isMetric_def G μ).mp hμ e.1.1.1 e.1.1.2
    have hterm : |(c e : ℝ)| * μ e.1.1.1 ≤ l1Norm G μ c := by
      rw [l1Norm_def, Finsupp.sum]
      by_cases he : e ∈ c.support
      · exact Finset.single_le_sum (f := fun x : canonOrient G ↦ |(c x : ℝ)| * μ x.1.1.1)
          (fun x _ ↦ mul_nonneg (abs_nonneg _) ((isMetric_def G μ).mp hμ x.1.1.1 x.1.1.2).le) he
      · rw [Finsupp.notMem_support_iff.mp he, Int.cast_zero, abs_zero, zero_mul]
        exact Finset.sum_nonneg fun x _ ↦
          mul_nonneg (abs_nonneg _) ((isMetric_def G μ).mp hμ x.1.1.1 x.1.1.2).le
    have hceil : |(c e : ℝ)| ≤ (M e : ℝ) :=
      ((le_div_iff₀ hμe).mpr (hterm.trans hcB)).trans (Nat.le_ceil _)
    exact abs_le.mp (by exact_mod_cast hceil : |c e| ≤ (M e : ℤ))
  obtain ⟨c, hc, hmin⟩ := hS'fin.toFinset.exists_min_image (l1Norm G μ)
    ⟨c₀, hS'fin.mem_toFinset.mpr ⟨hc₀, le_rfl⟩⟩
  have hcS' := hS'fin.mem_toFinset.mp hc
  refine ⟨c, hcS'.1, fun c' hc' ↦ ?_⟩
  by_cases hle : l1Norm G μ c' ≤ B
  · exact hmin c' (hS'fin.mem_toFinset.mpr ⟨hc', hle⟩)
  · exact hcS'.2.trans (le_of_not_ge hle)

/-- Translate circuit `C` to start at `v₀ ∈ V(supp(C^{ab}))` (`A:1cTRP` Step 16). -/
noncomputable def translateCircuitToBase (C : Circuit G) {v₀ : G.toSerreGraph.V}
    (hv₀ : v₀.1 ∈ V(suppGraph G C.ab)) : Circuit G :=
  let hex := exists_dart_src_eq_of_mem_suppGraph G C hv₀
  let hd := List.mem_iff_getElem.mp (Classical.choose_spec hex).1
  C.translate ((Classical.choose hd : ℕ) : ℤ)

theorem translateCircuitToBase_base (C : Circuit G) {v₀ : G.toSerreGraph.V}
    (hv₀ : v₀.1 ∈ V(suppGraph G C.ab)) : (translateCircuitToBase G C hv₀).base = v₀ := by
  let hex := exists_dart_src_eq_of_mem_suppGraph G C hv₀
  let hd := List.mem_iff_getElem.mp (Classical.choose_spec hex).1
  let k : ℕ := Classical.choose hd
  have hk_lt : k < C.darts.length := (Classical.choose_spec hd).1
  have hdk : C.darts[k]'hk_lt = Classical.choose hex := (Classical.choose_spec hd).2
  have hk : k < C.length := C.length_darts ▸ hk_lt
  have hmod : ((k : ℤ) % (C.length : ℤ)).toNat = k := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg k) (Int.ofNat_lt.mpr hk), Int.toNat_natCast]
  have h0 : 0 < (C.translate (k : ℤ)).darts.length := by
    rw [Circuit.length_darts, Circuit.length_translate, C.length_eq_path_length]; exact C.nonempty
  apply Subtype.ext; rw [translateCircuitToBase]
  change (C.translate (k : ℤ)).base.1 = v₀.1
  rw [← (C.translate (k : ℤ)).head_src_eq_base, ← List.getElem_zero h0]
  have hrot : (C.translate (k : ℤ)).darts[0]'h0 = C.darts[k]'hk_lt := by
    simp only [Circuit.darts_translate, hmod, List.getElem_rotate, Nat.zero_add]
    congr 1; rw [C.length_darts, Nat.mod_eq_of_lt hk]
  change (G.toSerreGraph.src ((C.translate (k : ℤ)).darts[0]'h0)).1 = v₀.1
  rw [hrot, hdk]; exact (Classical.choose_spec hex).2

@[simp] theorem translateCircuitToBase_ab (C : Circuit G) {v₀ : G.toSerreGraph.V}
    (hv₀ : v₀.1 ∈ V(suppGraph G C.ab)) : (translateCircuitToBase G C hv₀).ab = C.ab := by
  rw [translateCircuitToBase]; exact Circuit.ab_translate G _ C

@[simp] theorem translateCircuitToBase_lengthMetric (μ : β → ℝ) (C : Circuit G)
    {v₀ : G.toSerreGraph.V} (hv₀ : v₀.1 ∈ V(suppGraph G C.ab)) :
    (translateCircuitToBase G C hv₀).lengthMetric μ = C.lengthMetric μ := by
  rw [translateCircuitToBase]; exact Circuit.lengthMetric_translate G μ _ C

/-- Candidate circulation set in `A:1cTRP` (Case 1 Step 6 / Case 2 Steps 8--13). -/
noncomputable def trpCandidateSet [G.Simple] [Finite E(G)] (Q : α → α → ℕ)
    (v₀ : G.toSerreGraph.V) : Set (Chain1 (doubledGraph G)) := by
  classical
  let a := taskMatrixLift G Q
  exact if v₀.1 ∈ V(suppGraph (doubledGraph G) a) then
    chainUpperCone (doubledGraph G) a ∩ H1 (doubledGraph G)
  else
    ⋃ d ∈ {d ∈ doubledOrient G | (doubledGraph G).toSerreGraph.src d = doubledVert G v₀},
      chainUpperCone (doubledGraph G) (a + dartChain (doubledGraph G) d) ∩ H1 (doubledGraph G)

theorem trpCandidateSet_case1 [G.Simple] [Finite E(G)] (Q : α → α → ℕ) {v₀ : G.toSerreGraph.V}
    (hv₀ : v₀.1 ∈ V(suppGraph (doubledGraph G) (taskMatrixLift G Q))) :
    trpCandidateSet G Q v₀ =
      chainUpperCone (doubledGraph G) (taskMatrixLift G Q) ∩ H1 (doubledGraph G) := by
  classical
  rw [trpCandidateSet]; exact ite_eq_left_iff.mpr fun h ↦ absurd hv₀ h

theorem trpCandidateSet_case2 [G.Simple] [Finite E(G)] (Q : α → α → ℕ) {v₀ : G.toSerreGraph.V}
    (hv₀ : v₀.1 ∉ V(suppGraph (doubledGraph G) (taskMatrixLift G Q))) :
    trpCandidateSet G Q v₀ =
      ⋃ d ∈ {d ∈ doubledOrient G | (doubledGraph G).toSerreGraph.src d = doubledVert G v₀},
        chainUpperCone (doubledGraph G) (taskMatrixLift G Q + dartChain (doubledGraph G) d) ∩
          H1 (doubledGraph G) := by
  classical
  rw [trpCandidateSet]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hv₀

private theorem dartDeg_eq_zero_of_notMem_suppGraph {c : Chain1 G} {v₀ : G.toSerreGraph.V}
    (hv₀ : v₀.1 ∉ V(suppGraph G c)) {d : G.toSerreGraph.E} (hs : G.toSerreGraph.src d = v₀) :
    dartDeg G c d = 0 := by
  by_contra hne; apply hv₀; rw [vertexSet_suppGraph, mem_ofPred_eq]
  have hinc : G.Inc d.1.1 v₀.1 :=
    ⟨(G.toSerreGraph.tgt d).1, (G.toSerreGraph_isLink d _ _).mpr (.inl ⟨hs, rfl⟩)⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨d.1.1, (mem_suppEdges_iff G c d.1.1).mpr
      ⟨G.toSerreGraph.rev d, by simp, by rw [dartDeg_rev]; omega⟩, hinc⟩
  · exact ⟨d.1.1, (mem_suppEdges_iff G c d.1.1).mpr ⟨d, rfl, hgt⟩, hinc⟩

private theorem chainLe_add_dartChain_of_notMem_suppGraph {c : Chain1 G} {v₀ : G.toSerreGraph.V}
    (hv₀ : v₀.1 ∉ V(suppGraph G c)) {d : G.toSerreGraph.E} (hs : G.toSerreGraph.src d = v₀) :
    chainLe G c (c + dartChain G d) := by
  have h0 := dartDeg_eq_zero_of_notMem_suppGraph G hv₀ hs
  rw [chainLe_iff_dartDeg]; intro d' hp
  have h1 : d' ≠ d := fun h ↦ by subst h; omega
  have h2 : d' ≠ G.toSerreGraph.rev d := fun h ↦ by subst h; rw [dartDeg_rev] at hp; omega
  rw [dartDeg_add, dartDeg_dartChain_of_ne G h1 h2, add_zero]

theorem trpCandidateSet_nonempty [G.Simple] [Finite E(G)] (hGno : NoIsolatedVertices G)
    (Q : α → α → ℕ) (v₀ : G.toSerreGraph.V) : (trpCandidateSet G Q v₀).Nonempty := by
  by_cases hv₀ : v₀.1 ∈ V(suppGraph (doubledGraph G) (taskMatrixLift G Q))
  · rw [trpCandidateSet_case1 G Q hv₀]; exact doubledGraph_cone_inter_H1_nonempty G Q
  · rw [trpCandidateSet_case2 G Q hv₀]
    obtain ⟨e, he⟩ := (noIsolatedVertices_def G).mp hGno v₀.1 v₀.2
    obtain ⟨w, hlink⟩ := (G.mem_incidenceSet v₀.1 e).mp he
    obtain ⟨d, hd, hs, _⟩ :=
      exists_doubledOrient_dart_of_adj G (u := v₀) (w := ⟨w, hlink.right_mem⟩) ⟨e, hlink⟩
    have hnn : ∀ d' ∈ doubledOrient G,
        0 ≤ dartDeg (doubledGraph G) (taskMatrixLift G Q + dartChain (doubledGraph G) d) d' := by
      intro d' hd'; rw [dartDeg_add]
      have h1 := dartDeg_taskMatrixLift_nonneg_of_mem_doubledOrient G Q hd'
      by_cases hdd : d' = d
      · subst hdd; rw [dartDeg_dartChain_self]; omega
      · have hr : d' ≠ (doubledGraph G).toSerreGraph.rev d := fun h ↦
          TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem _ (doubledOrient_isOrientation G) d hd
            (h ▸ hd')
        rw [dartDeg_dartChain_of_ne _ hdd hr]; omega
    obtain ⟨b, hb⟩ := doubledGraph_cone_inter_H1_nonempty_of_nonneg G hnn
    exact ⟨b, Set.mem_biUnion ⟨hd, hs⟩ hb⟩

theorem mem_trpCandidateSet_props [G.Simple] [Finite E(G)] {Q : α → α → ℕ}
    (hQ : IsTaskMatrix G Q) (hQ_ne : ∃ u v, 0 < Q u v) {v₀ : G.toSerreGraph.V}
    {b : Chain1 (doubledGraph G)} (hb : b ∈ trpCandidateSet G Q v₀) :
    b ∈ chainUpperCone (doubledGraph G) (taskMatrixLift G Q) ∧
      b ∈ H1 (doubledGraph G) ∧ b ≠ 0 ∧ v₀.1 ∈ V(suppGraph (doubledGraph G) b) := by
  by_cases hv₀ : v₀.1 ∈ V(suppGraph (doubledGraph G) (taskMatrixLift G Q))
  · rw [trpCandidateSet_case1 G Q hv₀] at hb
    obtain ⟨u, v, huv⟩ := hQ_ne; have hadj := (isTaskMatrix_def G Q).mp hQ u v huv
    obtain ⟨d, hd, hs, ht⟩ := exists_doubledOrient_dart_of_adj G (u := ⟨u, hadj.left_mem⟩)
      (w := ⟨v, hadj.right_mem⟩) hadj
    have hpos : 0 < dartDeg (doubledGraph G) (taskMatrixLift G Q) d := by
      rw [dartDeg_taskMatrixLift_of_mem_doubledOrient G Q hd, hs, ht]; exact_mod_cast huv
    have hle_b := (mem_chainUpperCone_iff _ _ _).mp hb.1
    have hbd := lt_of_lt_of_le hpos ((chainLe_iff_dartDeg _ _ _).mp hle_b d hpos)
    have hne : b ≠ 0 := fun h ↦ by rw [h, dartDeg_zero] at hbd; omega
    have hle_supp : suppGraph (doubledGraph G) (taskMatrixLift G Q) ≤
        suppGraph (doubledGraph G) b := by
      rw [← supp_alphaOrient, ← supp_alphaOrient]
      exact ((partialOrient_le_iff _ _ _).mp ((chainLe_def _ _ _).mp hle_b).1).1
    exact ⟨hb.1, hb.2, hne, hle_supp.vertexSet_mono hv₀⟩
  · rw [trpCandidateSet_case2 G Q hv₀] at hb
    obtain ⟨d, ⟨_, hsrc⟩, hb_cone, hb_H1⟩ := Set.mem_iUnion₂.mp hb
    have hb_cone' := (mem_chainUpperCone_iff _ _ _).mp hb_cone
    have hb_le : chainLe (doubledGraph G) (taskMatrixLift G Q) b :=
      (isPartialOrder_chainLe (doubledGraph G)).trans _ _ _
        (chainLe_add_dartChain_of_notMem_suppGraph (doubledGraph G) hv₀ hsrc) hb_cone'
    have h0 := dartDeg_eq_zero_of_notMem_suppGraph (doubledGraph G) hv₀ hsrc
    have hpos : 0 < dartDeg (doubledGraph G)
        (taskMatrixLift G Q + dartChain (doubledGraph G) d) d := by
      rw [dartDeg_add, h0, dartDeg_dartChain_self]; omega
    have hbd := lt_of_lt_of_le hpos ((chainLe_iff_dartDeg _ _ _).mp hb_cone' d hpos)
    refine ⟨(mem_chainUpperCone_iff _ _ _).mpr hb_le, hb_H1,
      fun h ↦ by rw [h, dartDeg_zero] at hbd; omega, ?_⟩
    rw [vertexSet_suppGraph, mem_ofPred_eq]
    exact ⟨d.1.1, (mem_suppEdges_iff _ b d.1.1).mpr ⟨d, rfl, hbd⟩,
      ⟨((doubledGraph G).toSerreGraph.tgt d).1,
        ((doubledGraph G).toSerreGraph_isLink d _ _).mpr (.inl ⟨hsrc, rfl⟩)⟩⟩

/-- If `Ĉ` lifts a valid TRP walk `p`, then `Ĉ^{ab} ∈ trpCandidateSet G Q v₀` (`L674`, `L676`). -/
theorem liftClosedWalkToCircuit_ab_mem_trpCandidateSet [G.Simple] [Finite E(G)] {Q : α → α → ℕ}
    {v₀ : G.toSerreGraph.V} {p : G.toSerreGraph.Path v₀ v₀}
    (hlen : 0 < p.length) (hvalid : IsValidTrpWalk G Q v₀ p) :
    (liftClosedWalkToCircuit G p hlen).ab ∈ trpCandidateSet G Q v₀ := by
  have hbase_mem := liftClosedWalkToCircuit_ab_mem G hlen hvalid
  by_cases hv₀ : v₀.1 ∈ V(suppGraph (doubledGraph G) (taskMatrixLift G Q))
  · rw [trpCandidateSet_case1 G Q hv₀]; exact hbase_mem
  · rw [trpCandidateSet_case2 G Q hv₀]
    let C := liftClosedWalkToCircuit G p hlen
    let d₀ := C.darts.head C.darts_ne_nil
    have hd₀_mem : d₀ ∈ C.darts := List.head_mem C.darts_ne_nil
    have hadm := (isAdmissible_def _ _ _).mp (liftClosedWalkToCircuit_isAdmissible G p hlen)
    have hd₀_ori : d₀ ∈ doubledOrient G := hadm d₀ (by rwa [← Circuit.darts_def])
    have hd₀_src : (doubledGraph G).toSerreGraph.src d₀ = doubledVert G v₀ :=
      C.head_src_eq_base.trans (liftClosedWalkToCircuit_base G p hlen)
    refine Set.mem_biUnion ⟨hd₀_ori, hd₀_src⟩
      ⟨(mem_chainUpperCone_iff _ _ _).mpr ((chainLe_iff_dartDeg _ _ _).mpr fun d hpos ↦ ?_),
       C.ab_mem_H1⟩
    have h0 := dartDeg_eq_zero_of_notMem_suppGraph (doubledGraph G) hv₀ hd₀_src
    by_cases hdd : d = d₀
    · subst hdd
      classical
      have hr_not : (doubledGraph G).toSerreGraph.rev d₀ ∉ C.darts := fun hm ↦
        TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem _ (doubledOrient_isOrientation G)
          d₀ hd₀_ori (hadm _ (by rwa [← Circuit.darts_def]))
      have h1 : dartDeg (doubledGraph G)
          (taskMatrixLift G Q + dartChain (doubledGraph G) d₀) d₀ = 1 := by
        rw [dartDeg_add, h0, dartDeg_dartChain_self, zero_add]
      have h2 : dartDeg (doubledGraph G) C.ab d₀ = (C.darts.count d₀ : ℤ) := by
        rw [Circuit.ab_def, dartDeg_pathAb_eq_count, ← Circuit.darts_def,
          List.count_eq_zero.mpr hr_not, Nat.cast_zero, sub_zero]
      have hp : 0 < C.darts.count d₀ := List.count_pos_iff.mpr hd₀_mem
      change dartDeg (doubledGraph G) (taskMatrixLift G Q + dartChain (doubledGraph G) d₀) d₀ ≤
        dartDeg (doubledGraph G) C.ab d₀
      rw [h1, h2]; omega
    · by_cases hrev : d = (doubledGraph G).toSerreGraph.rev d₀
      · subst hrev
        rw [dartDeg_add, dartDeg_rev, h0, neg_zero, zero_add, dartDeg_rev,
          dartDeg_dartChain_self] at hpos; omega
      · rw [dartDeg_add, dartDeg_dartChain_of_ne _ hdd hrev, add_zero] at hpos ⊢
        exact (chainLe_iff_dartDeg _ _ _).mp ((mem_chainUpperCone_iff _ _ _).mp hbase_mem.1) d hpos

/-- For any connected nonzero `c ∈ H_1(G, ℤ)`, `hsCdpDetect` returns length `‖c‖_μ` (`L674`). -/
theorem hsCdpDetect_lengthMetric_of_isConnected [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    {μ : β → ℝ} (hμ : IsMetric G μ) {c : Chain1 G} (hc : c ≠ 0) (hcH1 : c ∈ H1 G)
    (hconn : IsConnected G c) :
    (hsCdpDetect G hG hμ hc hcH1).lengthMetric μ = l1Norm G μ c := by
  let H := suppGraph G c; let W := G.contractProj E(H) '' V(H)
  obtain ⟨x₀, hx₀⟩ := (vertexSet_suppGraph_nonempty_iff G c).mpr hc
  have hW_eq : W = {G.contractProj E(H) x₀} := Set.ext fun w ↦
    ⟨fun ⟨x, hx, hxw⟩ ↦ hxw ▸ (contractProj_eq_iff_of_subgraph (suppGraph_le G c)
      ((suppGraph_le G c).vertexSet_mono hx)).mpr
      (Or.inr (((isConnected_def G c).mp hconn).reachable hx hx₀)),
      by rintro rfl; exact ⟨x₀, hx₀, rfl⟩⟩
  have hTmin : IsMinSteinerTree (G.contractEdges E(H)) μ W
      (Graph.noEdge {G.contractProj E(H) x₀} β) := (isMinSteinerTree_def _ _ _ _).mpr
    ⟨(isSteinerTree_def _ _ _).mpr ⟨Graph.noEdge_le_iff.mpr (by
        rw [Set.singleton_subset_iff, Graph.vertexSet_contractEdges]
        exact Set.mem_image_of_mem _ ((suppGraph_le G c).vertexSet_mono hx₀)),
      Graph.isTree_noEdge_singleton _, by rw [hW_eq, Graph.vertexSet_noEdge]⟩, fun T' hT' ↦ by
        rw [subgraphWeight_noEdge]
        have hT'le := ((isSteinerTree_def _ _ _).mp hT').1
        have hEfin : E(T').Finite := ((Set.toFinite E(G)).sdiff).subset
          (Graph.edgeSet_contractEdges G E(H) ▸ hT'le.edgeSet_mono)
        exact subgraphWeight_nonneg μ hEfin fun e he ↦ by
          have heG := hT'le.edgeSet_mono he; rw [Graph.edgeSet_contractEdges] at heG
          exact ((isMetric_def G μ).mp hμ e heG.1).le⟩
  have hlen := hsCdpDetect_lengthMetric G hG hμ hc hcH1 hTmin
  rw [subgraphWeight_noEdge, mul_zero, zero_add] at hlen; exact hlen

/-- Steps 15--17 of Algorithm 3 (`A:1cTRP`) on a chosen circulation `b ∈ trpCandidateSet`. -/
noncomputable def trpWalkOfChain [G.Simple] [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    {μ : β → ℝ} (hμ : IsMetric G μ) {Q : α → α → ℕ} (hQ : IsTaskMatrix G Q)
    (hQ_ne : ∃ u v, 0 < Q u v) (v₀ : G.toSerreGraph.V)
    {b : Chain1 (doubledGraph G)} (hb : b ∈ trpCandidateSet G Q v₀) :
    G.toSerreGraph.Path v₀ v₀ :=
  let _ : Finite V(doubledGraph G) := doubledGraph_finite_vertexSet G
  let _ : Finite E(doubledGraph G) := doubledGraph_finite_edgeSet G
  have hprops := mem_trpCandidateSet_props G hQ hQ_ne hb
  let C_hat := hsCdpDetect (doubledGraph G) (doubledGraph_connected G hG)
    (isMetric_doubledMetric G hμ) hprops.2.2.1 hprops.2.1
  have hab : C_hat.ab = b := (mem_circuitSetOfClass_iff _ _ _).mp
    (hsCdpDetect_mem (doubledGraph G) (doubledGraph_connected G hG)
      (isMetric_doubledMetric G hμ) hprops.2.2.1 hprops.2.1)
  let C_v := translateCircuitToBase (doubledGraph G) C_hat (v₀ := doubledVert G v₀)
    (hab.symm ▸ hprops.2.2.2)
  have hbase : doubledVertInv G C_v.base = v₀ := by
    rw [translateCircuitToBase_base, doubledVertInv_doubledVert]
  (doubledProjPath G C_v.path).cast hbase hbase

theorem pathLength_trpWalkOfChain [G.Simple] [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    {μ : β → ℝ} (hμ : IsMetric G μ) {Q : α → α → ℕ} (hQ : IsTaskMatrix G Q)
    (hQ_ne : ∃ u v, 0 < Q u v) (v₀ : G.toSerreGraph.V)
    {b : Chain1 (doubledGraph G)} (hb : b ∈ trpCandidateSet G Q v₀) :
    let _ : Finite V(doubledGraph G) := doubledGraph_finite_vertexSet G
    let _ : Finite E(doubledGraph G) := doubledGraph_finite_edgeSet G
    have hp := mem_trpCandidateSet_props G hQ hQ_ne hb
    pathLength G μ (trpWalkOfChain G hG hμ hQ hQ_ne v₀ hb) =
      (hsCdpDetect (doubledGraph G) (doubledGraph_connected G hG)
        (isMetric_doubledMetric G hμ) hp.2.2.1 hp.2.1).lengthMetric (doubledMetric μ) := by
  dsimp only [trpWalkOfChain]
  have hcast : ∀ {a₁ a₂ : G.toSerreGraph.V} (ha : a₁ = a₂) (p : G.toSerreGraph.Path a₁ a₁),
      pathLength G μ (p.cast ha ha) = pathLength G μ p := fun ha _ ↦ by subst ha; rfl
  rw [hcast, pathLength_doubledProjPath, ← Circuit.lengthMetric_def,
    translateCircuitToBase_lengthMetric]

theorem trpWalkOfChain_isValid [G.Simple] [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    {μ : β → ℝ} (hμ : IsMetric G μ) {Q : α → α → ℕ} (hQ : IsTaskMatrix G Q)
    (hQ_ne : ∃ u v, 0 < Q u v) (v₀ : G.toSerreGraph.V)
    {b : Chain1 (doubledGraph G)} (hb : b ∈ trpCandidateSet G Q v₀) :
    IsValidTrpWalk G Q v₀ (trpWalkOfChain G hG hμ hQ hQ_ne v₀ hb) := by
  let _ : Finite V(doubledGraph G) := doubledGraph_finite_vertexSet G
  let _ : Finite E(doubledGraph G) := doubledGraph_finite_edgeSet G
  have hprops := mem_trpCandidateSet_props G hQ hQ_ne hb
  let C_hat := hsCdpDetect (doubledGraph G) (doubledGraph_connected G hG)
    (isMetric_doubledMetric G hμ) hprops.2.2.1 hprops.2.1
  have hab : C_hat.ab = b := (mem_circuitSetOfClass_iff _ _ _).mp
    (hsCdpDetect_mem (doubledGraph G) (doubledGraph_connected G hG)
      (isMetric_doubledMetric G hμ) hprops.2.2.1 hprops.2.1)
  let C_v := translateCircuitToBase (doubledGraph G) C_hat (v₀ := doubledVert G v₀)
    (hab.symm ▸ hprops.2.2.2)
  have hval := circuitProj_isValidTrpWalk G hQ (C := C_v)
    (by dsimp only [C_v]; rw [translateCircuitToBase_ab, hab]; exact hprops.1)
  rw [isValidTrpWalk_def]; intro u w
  dsimp only [trpWalkOfChain]; rw [walkTransitionCount_cast]
  exact (isValidTrpWalk_def G Q _ _).mp hval u w

/-- **Theorem `T:1c-TRP`** (`L668--678`, general minimizer form): if a minimal-`L^1`-norm
circulation `b ∈ trpCandidateSet G Q v₀` is connected, then `trpWalkOfChain` is optimal. -/
theorem trp_solves_of_min_chain [G.Simple] [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    {μ : β → ℝ} (hμ : IsMetric G μ) {Q : α → α → ℕ} (hQ : IsTaskMatrix G Q)
    (hQ_ne : ∃ u v, 0 < Q u v) (v₀ : G.toSerreGraph.V)
    {b : Chain1 (doubledGraph G)} (hb : b ∈ trpCandidateSet G Q v₀)
    (hb_min : ∀ b' ∈ trpCandidateSet G Q v₀,
      l1Norm (doubledGraph G) (doubledMetric μ) b ≤ l1Norm (doubledGraph G) (doubledMetric μ) b')
    (hb_conn : IsConnected (doubledGraph G) b) :
    IsOptimalTrpWalk G μ Q v₀ (trpWalkOfChain G hG hμ hQ hQ_ne v₀ hb) := by
  let _ : Finite V(doubledGraph G) := doubledGraph_finite_vertexSet G
  let _ : Finite E(doubledGraph G) := doubledGraph_finite_edgeSet G
  have hprops := mem_trpCandidateSet_props G hQ hQ_ne hb
  rw [isOptimalTrpWalk_def]
  refine ⟨trpWalkOfChain_isValid G hG hμ hQ hQ_ne v₀ hb, fun p' hp' ↦ ?_⟩
  have hlen' : 0 < p'.length := by
    obtain ⟨u, v, huv⟩ := hQ_ne; have hadj := (isTaskMatrix_def G Q).mp hQ u v huv
    have hcnt := (isValidTrpWalk_def G Q v₀ p').mp hp' ⟨u, hadj.left_mem⟩ ⟨v, hadj.right_mem⟩
    dsimp only at hcnt
    have hle : walkTransitionCount G p' ⟨u, hadj.left_mem⟩ ⟨v, hadj.right_mem⟩ ≤ p'.length := by
      classical
      rw [walkTransitionCount_eq_countP, ← TauCeti.SerreGraph.Path.length_darts G.toSerreGraph p']
      exact List.countP_le_length
    omega
  let C' := liftClosedWalkToCircuit G p' hlen'
  calc pathLength G μ (trpWalkOfChain G hG hμ hQ hQ_ne v₀ hb)
      = (hsCdpDetect (doubledGraph G) (doubledGraph_connected G hG)
          (isMetric_doubledMetric G hμ) hprops.2.2.1 hprops.2.1).lengthMetric
          (doubledMetric μ) := pathLength_trpWalkOfChain G hG hμ hQ hQ_ne v₀ hb
    _ = l1Norm (doubledGraph G) (doubledMetric μ) b :=
        hsCdpDetect_lengthMetric_of_isConnected (doubledGraph G) (doubledGraph_connected G hG)
          (isMetric_doubledMetric G hμ) hprops.2.2.1 hprops.2.1 hb_conn
    _ ≤ l1Norm (doubledGraph G) (doubledMetric μ) C'.ab :=
        hb_min C'.ab (liftClosedWalkToCircuit_ab_mem_trpCandidateSet G hlen' hp')
    _ ≤ C'.lengthMetric (doubledMetric μ) :=
        l1Norm_circuitAb_le_lengthMetric (doubledGraph G) (doubledMetric μ)
          (isMetric_doubledMetric G hμ) C'
    _ = pathLength G μ p' := liftClosedWalkToCircuit_lengthMetric G μ p' hlen'

/-- Chosen minimal-`L^1`-norm circulation `β` at Step 6 / Step 13 of Algorithm 3 (`A:1cTRP`). -/
noncomputable def trpSelectedChain [G.Simple] [Finite E(G)] (hGno : NoIsolatedVertices G)
    {μ : β → ℝ} (hμ : IsMetric G μ) (Q : α → α → ℕ) (v₀ : G.toSerreGraph.V) :
    Chain1 (doubledGraph G) :=
  let _ : Finite E(doubledGraph G) := doubledGraph_finite_edgeSet G
  Classical.choose (exists_min_l1Norm (doubledGraph G) (isMetric_doubledMetric G hμ)
    (trpCandidateSet_nonempty G hGno Q v₀))

theorem trpSelectedChain_mem [G.Simple] [Finite E(G)] (hGno : NoIsolatedVertices G)
    {μ : β → ℝ} (hμ : IsMetric G μ) (Q : α → α → ℕ) (v₀ : G.toSerreGraph.V) :
    trpSelectedChain G hGno hμ Q v₀ ∈ trpCandidateSet G Q v₀ :=
  let _ : Finite E(doubledGraph G) := doubledGraph_finite_edgeSet G
  (Classical.choose_spec (exists_min_l1Norm (doubledGraph G) (isMetric_doubledMetric G hμ)
    (trpCandidateSet_nonempty G hGno Q v₀))).1

theorem trpSelectedChain_isMin [G.Simple] [Finite E(G)] (hGno : NoIsolatedVertices G)
    {μ : β → ℝ} (hμ : IsMetric G μ) (Q : α → α → ℕ) (v₀ : G.toSerreGraph.V)
    {b' : Chain1 (doubledGraph G)} (hb' : b' ∈ trpCandidateSet G Q v₀) :
    l1Norm (doubledGraph G) (doubledMetric μ) (trpSelectedChain G hGno hμ Q v₀) ≤
      l1Norm (doubledGraph G) (doubledMetric μ) b' :=
  let _ : Finite E(doubledGraph G) := doubledGraph_finite_edgeSet G
  (Classical.choose_spec (exists_min_l1Norm (doubledGraph G) (isMetric_doubledMetric G hμ)
    (trpCandidateSet_nonempty G hGno Q v₀))).2 b' hb'

/-- Complete Algorithm 3 (`A:1cTRP`, `L642--666`). -/
noncomputable def trpAlgorithm [G.Simple] [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (hGno : NoIsolatedVertices G) {μ : β → ℝ} (hμ : IsMetric G μ) {Q : α → α → ℕ}
    (hQ : IsTaskMatrix G Q) (hQ_ne : ∃ u v, 0 < Q u v) (v₀ : G.toSerreGraph.V) :
    G.toSerreGraph.Path v₀ v₀ :=
  trpWalkOfChain G hG hμ hQ hQ_ne v₀ (trpSelectedChain_mem G hGno hμ Q v₀)

theorem trpAlgorithm_def [G.Simple] [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (hGno : NoIsolatedVertices G) {μ : β → ℝ} (hμ : IsMetric G μ) {Q : α → α → ℕ}
    (hQ : IsTaskMatrix G Q) (hQ_ne : ∃ u v, 0 < Q u v) (v₀ : G.toSerreGraph.V) :
    trpAlgorithm G hG hGno hμ hQ hQ_ne v₀ =
      trpWalkOfChain G hG hμ hQ hQ_ne v₀ (trpSelectedChain_mem G hGno hμ Q v₀) := by rfl

/-- **Theorem `T:1c-TRP`** (`L668--678`): if the minimal-`L^1`-norm circulation `β` selected at
Step 6 or Step 13 of Algorithm 3 is connected, then Algorithm 3 solves Problem `Pr:1c-TRP-new`. -/
theorem trp_algorithm_solves [G.Simple] [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (hGno : NoIsolatedVertices G) {μ : β → ℝ} (hμ : IsMetric G μ) {Q : α → α → ℕ}
    (hQ : IsTaskMatrix G Q) (hQ_ne : ∃ u v, 0 < Q u v) (v₀ : G.toSerreGraph.V)
    (hconn : IsConnected (doubledGraph G) (trpSelectedChain G hGno hμ Q v₀)) :
    IsOptimalTrpWalk G μ Q v₀ (trpAlgorithm G hG hGno hμ hQ hQ_ne v₀) :=
  trp_solves_of_min_chain G hG hμ hQ hQ_ne v₀ (trpSelectedChain_mem G hGno hμ Q v₀)
    (fun _ hb' ↦ trpSelectedChain_isMin G hGno hμ Q v₀ hb') hconn

end Algorithm3

end Papers.arxiv_2503_09087
