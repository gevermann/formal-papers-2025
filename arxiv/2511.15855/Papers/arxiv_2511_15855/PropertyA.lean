module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "Paths in graphs: bounded
   geometry and property A", arXiv:2511.15855, https://arxiv.org/abs/2511.15855. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2511_15855.BoundedGeometry
public import Papers.arxiv_2511_15855.CoarseGeometry
public import Papers.arxiv_2511_15855.Defs
public import Papers.arxiv_2511_15855.GraphPaths
public import Papers.arxiv_2511_15855.HammingObstacles
public import Papers.arxiv_2511_15855.PathMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Property A and the Higson–Roe Condition for Path Spaces (`arXiv:2511.15855`)

Formalization of Section 6 (Theorem 11) of V. Manuilov, *Paths in graphs: bounded geometry and
property A* (`arXiv:2511.15855`), proved under standard Lean axioms:

1. **Unconditional implications**:
   * `hasWeightFreePropertyA_pathSpace_of_hasBoundedGeometry` and
     `hasPropertyA_pathSpace_of_hasBoundedGeometry`: $(1) \Rightarrow (2)$ for any loopless graph
     with controlled cycles (no degree bound needed), incorporating the finite cross-component
     core $K_R$ in the coarse disjoint union $P(\Gamma)$.
   * `satisfiesHigsonRoe_pathSpace_of_hasPropertyA`: $(2) \Rightarrow (3)$.
2. **Uniformly bounded component diameter**:
   * `hasWeightFreePropertyA_coarseDisjointUnion_of_uniform_diam`: any coarse disjoint union whose
     components have uniformly bounded diameter has weight-free property $\mathrm{A}$ (hence
     property $\mathrm{A}$ and the Higson–Roe condition).
3. **Counterexamples to literal $(3) \Rightarrow (1)$ without a degree bound**:
   * `bananaGraph` and `not_thmain_without_degree_bound_multigraph`: an infinite-multiplicity
     banana multigraph with controlled cycles whose path space has property $\mathrm{A}$ and the
     Higson–Roe condition yet fails bounded geometry.
   * `completeBipartiteTwoNat` and `not_thmain_without_degree_bound_simple`: the simple complete
     bipartite graph $K_{2,\infty}$ with controlled cycles whose path space has property
     $\mathrm{A}$ and the Higson–Roe condition yet fails bounded geometry.
4. **Sharp repairs of the equivalence**:
   * Under `HasUniformlyBoundedDegree G`:
     `hasBoundedGeometry_of_satisfiesHigsonRoe_of_boundedDegree`, `thmain_tfae_of_boundedDegree`,
     `hasBoundedGeometry_iff_hasPropertyA_of_boundedDegree`, and
     `hasBoundedGeometry_iff_satisfiesHigsonRoe_of_boundedDegree`.
   * Under `IsCactusGraph G` (with no degree bound):
     `hasBoundedGeometry_of_satisfiesHigsonRoe_of_cactus`, `thmain_tfae_of_cactus`,
     `hasBoundedGeometry_iff_hasPropertyA_of_cactus`, and
     `hasBoundedGeometry_iff_satisfiesHigsonRoe_of_cactus`.
-/

public section

namespace Papers.arxiv_2511_15855

open scoped symmDiff ENNReal Graph

/-! ## Section 1: Unconditional Implications `(1) ⇒ (2) ⇒ (3)` -/

section UnconditionalImplications

variable {V E : Type*}

private lemma symmDiff_card_le_of_pathEquivAtLevel [DecidableEq E]
    {G : Graph V E} [G.Loopless] {v₀ v : V} {n m : ℕ}
    {γ δ : EndpointSimplePath G v₀ v}
    (hfin : (cyclesLeIntersecting γ n).Finite)
    (hcard : (cyclesLeIntersecting γ n).ncard ≤ m)
    (heq : PathEquivAtLevel G n γ δ) :
    (γ.edgeFinset ∆ δ.edgeFinset).card ≤ m * n := by
  classical
  obtain ⟨𝒞, h𝒞_cyc, _, h𝒞_uni⟩ := endpoint_symmDiff_decomp_cycles γ δ
  have h𝒞_sub : (𝒞 : Set (Finset E)) ⊆ cyclesLeIntersecting γ n := by
    intro C hC
    have hCmem : C ∈ 𝒞 := Finset.mem_coe.mp hC
    have hCcyc : IsCycleEdgeFinset G C := h𝒞_cyc C hCmem
    have hCsub : C ⊆ γ.edgeFinset ∆ δ.edgeFinset := by
      rw [← h𝒞_uni]
      intro e he
      exact Finset.mem_biUnion.mpr ⟨C, hCmem, he⟩
    have hdiv : PathsDivergeOnCycle γ.edgeFinset δ.edgeFinset C :=
      (pathsDivergeOnCycle_iff_subset_symmDiff γ δ hCcyc).mpr hCsub
    have hCle : C.card ≤ n := by
      by_contra hgt
      exact (notDivergeAbove_iff.mp (pathEquivAtLevel_iff.mp heq)) C hCcyc (lt_of_not_ge hgt) hdiv
    exact mem_cyclesLeIntersecting_iff.mpr ⟨hCcyc, hCle, (pathsDivergeOnCycle_iff.mp hdiv).1⟩
  have h𝒞_card : 𝒞.card ≤ m := by
    have h1 : (𝒞 : Set (Finset E)).ncard ≤ (cyclesLeIntersecting γ n).ncard :=
      Set.ncard_le_ncard h𝒞_sub hfin
    rw [Set.ncard_coe_finset] at h1
    exact h1.trans hcard
  calc
    (γ.edgeFinset ∆ δ.edgeFinset).card = (𝒞.biUnion id).card := by rw [h𝒞_uni]
    _ ≤ ∑ C ∈ 𝒞, C.card := Finset.card_biUnion_le
    _ ≤ ∑ _C ∈ 𝒞, n := by
        refine Finset.sum_le_sum fun C hC ↦ ?_
        exact (mem_cyclesLeIntersecting_iff.mp (h𝒞_sub (Finset.mem_coe.mpr hC))).2.1
    _ = 𝒞.card * n := by simp
    _ ≤ m * n := Nat.mul_le_mul_right n h𝒞_card

private lemma pathEquivAtLevel_of_symmDiff_card_le [DecidableEq E]
    {G : Graph V E} [G.Loopless] {v₀ v : V} {n : ℕ}
    {γ δ : EndpointSimplePath G v₀ v}
    (hle : (γ.edgeFinset ∆ δ.edgeFinset).card ≤ n) :
    PathEquivAtLevel G n γ δ := by
  rw [pathEquivAtLevel_iff, notDivergeAbove_iff]
  intro C hC hgt hdiv
  have hsub : C ⊆ γ.edgeFinset ∆ δ.edgeFinset :=
    (pathsDivergeOnCycle_iff_subset_symmDiff γ δ hC).mp hdiv
  have hcard : C.card ≤ n := (Finset.card_le_card hsub).trans hle
  omega

/-- Bounded geometry implies weight-free property $\mathrm{A}$ for the path space $P(\Gamma)$ of
any loopless graph $\Gamma$ with controlled cycles. -/
theorem hasWeightFreePropertyA_pathSpace_of_hasBoundedGeometry [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hG : HasControlledCycles G) {v₀ : V}
    (D : PathCoarseUnionData G v₀) [DecidableEq (PathSpace D)]
    (hBG : @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace) :
    @HasWeightFreePropertyA (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace _ := by
  classical
  let _ : ∀ v : G.vertexSet, PseudoMetricSpace (EndpointSimplePath G v₀ v.1) :=
    fun v ↦ (EndpointSimplePath.metricSpace G v₀ v.1).toPseudoMetricSpace
  let _ : PseudoMetricSpace (PathSpace D) := (PathSpace.metricSpace D).toPseudoMetricSpace
  rw [hasWeightFreePropertyA_iff]
  intro R hR ε hε
  let n : ℕ := Nat.ceil R
  have hRn : R ≤ (n : ℝ) := Nat.le_ceil R
  obtain ⟨m, hm⟩ := cyclesLeIntersecting_bounded_of_hasBoundedGeometry hG D hBG n
  obtain ⟨C_ball, hC_ball⟩ :=
    hasBoundedGeometry_iff.mp hBG (((m * n : ℕ) : ℝ) + 1) (by positivity)
  have hequiv_fin : ∀ (v : G.vertexSet) (γ : EndpointSimplePath G v₀ v.1),
      {δ : EndpointSimplePath G v₀ v.1 | PathEquivAtLevel G n γ δ}.Finite := by
    intro v γ
    let ι : EndpointSimplePath G v₀ v.1 → PathSpace D := fun δ ↦ ⟨v, δ⟩
    have hι_inj : Function.Injective ι := fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
    have him_sub : ι '' {δ : EndpointSimplePath G v₀ v.1 | PathEquivAtLevel G n γ δ} ⊆
        openBall (((m * n : ℕ) : ℝ) + 1) (⟨v, γ⟩ : PathSpace D) := by
      rintro _ ⟨δ, hδ, rfl⟩
      rw [mem_openBall_iff]
      change @dist (PathSpace D) (PathSpace.metricSpace D).toDist ⟨v, γ⟩ ⟨v, δ⟩ <
        ((m * n : ℕ) : ℝ) + 1
      rw [PathSpace.dist_same]
      have hle := symmDiff_card_le_of_pathEquivAtLevel (hm v γ).1 (hm v γ).2 hδ
      have hle_r : ((γ.edgeFinset ∆ δ.edgeFinset).card : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
        exact_mod_cast hle
      linarith
    exact ((hC_ball ⟨v, γ⟩).1.subset him_sub).of_finite_image (Set.injOn_of_injective hι_inj)
  let equivFinset : ∀ (v : G.vertexSet),
      EndpointSimplePath G v₀ v.1 → Finset (EndpointSimplePath G v₀ v.1) :=
    fun v γ ↦ (hequiv_fin v γ).toFinset
  have mem_equivFinset : ∀ (v : G.vertexSet) (γ δ : EndpointSimplePath G v₀ v.1),
      δ ∈ equivFinset v γ ↔ PathEquivAtLevel G n γ δ := by
    intro v γ δ
    exact Set.Finite.mem_toFinset (hequiv_fin v γ)
  have equivFinset_eq : ∀ (v : G.vertexSet) {γ δ : EndpointSimplePath G v₀ v.1},
      PathEquivAtLevel G n γ δ → equivFinset v γ = equivFinset v δ := by
    intro v γ δ hγδ
    have heqv := (hasControlledCycles_iff.mp hG).2 v₀ v.1 n
    ext η
    rw [mem_equivFinset, mem_equivFinset]
    exact ⟨fun h ↦ heqv.trans (heqv.symm hγδ) h, fun h ↦ heqv.trans hγδ h⟩
  let F_R : Finset G.vertexSet := (D.finite_le R).toFinset.image Prod.fst
  have mem_F_R_of_sep : ∀ {u w : G.vertexSet}, u ≠ w → D.sep u w ≤ R → u ∈ F_R := by
    intro u w huw hle
    exact Finset.mem_image.mpr ⟨(u, w), (D.finite_le R).mem_toFinset.mpr ⟨huw, hle⟩, rfl⟩
  let K_R : Finset (PathSpace D) :=
    F_R.biUnion fun u ↦ (equivFinset u (D.basepoint u)).image (fun δ ↦ (⟨u, δ⟩ : PathSpace D))
  have mem_K_R_iff : ∀ (u : G.vertexSet) (γ : EndpointSimplePath G v₀ u.1),
      (⟨u, γ⟩ : PathSpace D) ∈ K_R ↔ u ∈ F_R ∧ PathEquivAtLevel G n (D.basepoint u) γ := by
    intro u γ
    simp only [K_R, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨w, hw, δ, hδ, heq⟩
      have hwu : w = u := (Sigma.mk.inj heq).1
      subst hwu
      have hδγ : δ = γ := eq_of_heq (Sigma.mk.inj heq).2
      subst hδγ
      exact ⟨hw, (mem_equivFinset w (D.basepoint w) δ).mp hδ⟩
    · rintro ⟨hu, hγ⟩
      exact ⟨u, hu, γ, (mem_equivFinset u (D.basepoint u) γ).mpr hγ, rfl⟩
  let A : PathSpace D → Finset (PathSpace D) := fun x ↦
    if x ∈ K_R then K_R else (equivFinset x.1 x.2).image (fun δ ↦ (⟨x.1, δ⟩ : PathSpace D))
  let M_sep : ℝ := ∑ p ∈ F_R ×ˢ F_R, D.sep p.1 p.2
  have hM_nonneg : 0 ≤ M_sep := Finset.sum_nonneg fun p _ ↦ D.sep_nonneg p.1 p.2
  have hsep_le_M : ∀ {u w : G.vertexSet}, u ∈ F_R → w ∈ F_R → D.sep u w ≤ M_sep := by
    intro u w hu hw
    exact Finset.single_le_sum (fun p _ ↦ D.sep_nonneg p.1 p.2)
      (show (u, w) ∈ F_R ×ˢ F_R from Finset.mem_product.mpr ⟨hu, hw⟩)
  let S : ℝ := 2 * ((m * n : ℕ) : ℝ) + M_sep + 1
  have hS : 0 < S := by positivity
  have hself_mem : ∀ x : PathSpace D, x ∈ A x := by
    intro x
    dsimp only [A]
    split_ifs with hx
    · exact hx
    · refine Finset.mem_image.mpr ⟨x.2, ?_, rfl⟩
      rw [mem_equivFinset]
      exact pathEquivAtLevel_refl x.2
  refine ⟨S, hS, A, fun x ↦ ⟨x, hself_mem x⟩, ?_, ?_⟩
  · intro x y hxy
    have hAeq : A x = A y := by
      rcases x with ⟨u, γ⟩
      rcases y with ⟨w, δ⟩
      by_cases huw : u = w
      · subst huw
        change @dist (PathSpace D) (PathSpace.metricSpace D).toDist ⟨u, γ⟩ ⟨u, δ⟩ ≤ R at hxy
        rw [PathSpace.dist_same] at hxy
        have hcard_le : (γ.edgeFinset ∆ δ.edgeFinset).card ≤ n := by
          have : ((γ.edgeFinset ∆ δ.edgeFinset).card : ℝ) ≤ (n : ℝ) := hxy.trans hRn
          exact_mod_cast this
        have hγδ : PathEquivAtLevel G n γ δ := pathEquivAtLevel_of_symmDiff_card_le hcard_le
        have heqv := (hasControlledCycles_iff.mp hG).2 v₀ u.1 n
        have hKiff : (⟨u, γ⟩ : PathSpace D) ∈ K_R ↔ (⟨u, δ⟩ : PathSpace D) ∈ K_R := by
          rw [mem_K_R_iff, mem_K_R_iff]
          exact and_congr_right fun _ ↦
            ⟨fun h ↦ heqv.trans h hγδ, fun h ↦ heqv.trans h (heqv.symm hγδ)⟩
        simp only [A, hKiff, equivFinset_eq u hγδ]
      · change @dist (PathSpace D) (PathSpace.metricSpace D).toDist ⟨u, γ⟩ ⟨w, δ⟩ ≤ R at hxy
        rw [PathSpace.dist_ne D huw] at hxy
        have hsep_le : D.sep u w ≤ R := by
          linarith [Nat.cast_nonneg (α := ℝ) (γ.edgeFinset ∆ (D.basepoint u).edgeFinset).card,
            Nat.cast_nonneg (α := ℝ) (δ.edgeFinset ∆ (D.basepoint w).edgeFinset).card]
        have hu_mem : u ∈ F_R := mem_F_R_of_sep huw hsep_le
        have hw_mem : w ∈ F_R :=
          mem_F_R_of_sep (Ne.symm huw) (by rw [D.sep_comm]; exact hsep_le)
        have hγ_le : ((D.basepoint u).edgeFinset ∆ γ.edgeFinset).card ≤ n := by
          rw [symmDiff_comm]
          have h1 : ((γ.edgeFinset ∆ (D.basepoint u).edgeFinset).card : ℝ) ≤ R := by
            linarith [Nat.cast_nonneg (α := ℝ) (δ.edgeFinset ∆ (D.basepoint w).edgeFinset).card,
              D.sep_nonneg u w]
          have h2 : ((γ.edgeFinset ∆ (D.basepoint u).edgeFinset).card : ℝ) ≤ (n : ℝ) :=
            h1.trans hRn
          exact_mod_cast h2
        have hδ_le : ((D.basepoint w).edgeFinset ∆ δ.edgeFinset).card ≤ n := by
          rw [symmDiff_comm]
          have h1 : ((δ.edgeFinset ∆ (D.basepoint w).edgeFinset).card : ℝ) ≤ R := by
            linarith [Nat.cast_nonneg (α := ℝ) (γ.edgeFinset ∆ (D.basepoint u).edgeFinset).card,
              D.sep_nonneg u w]
          have h2 : ((δ.edgeFinset ∆ (D.basepoint w).edgeFinset).card : ℝ) ≤ (n : ℝ) :=
            h1.trans hRn
          exact_mod_cast h2
        have hxK : (⟨u, γ⟩ : PathSpace D) ∈ K_R :=
          (mem_K_R_iff u γ).mpr ⟨hu_mem, pathEquivAtLevel_of_symmDiff_card_le hγ_le⟩
        have hyK : (⟨w, δ⟩ : PathSpace D) ∈ K_R :=
          (mem_K_R_iff w δ).mpr ⟨hw_mem, pathEquivAtLevel_of_symmDiff_card_le hδ_le⟩
        simp only [A, hxK, hyK, ↓reduceIte]
    rw [hAeq, Finset.inter_self, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty]
    exact ⟨⟨y, hself_mem y⟩, by simpa using hε⟩
  · intro x z hz
    rw [mem_openBall_iff]
    rcases x with ⟨u, γ⟩
    rcases z with ⟨w, δ⟩
    by_cases hxK : (⟨u, γ⟩ : PathSpace D) ∈ K_R
    · simp only [A, hxK, ↓reduceIte] at hz
      obtain ⟨huF, hγeq⟩ := (mem_K_R_iff u γ).mp hxK
      obtain ⟨hwF, hδeq⟩ := (mem_K_R_iff w δ).mp hz
      have hγ_card := symmDiff_card_le_of_pathEquivAtLevel
        (hm u (D.basepoint u)).1 (hm u (D.basepoint u)).2 hγeq
      have hδ_card := symmDiff_card_le_of_pathEquivAtLevel
        (hm w (D.basepoint w)).1 (hm w (D.basepoint w)).2 hδeq
      have hγ_r : ((γ.edgeFinset ∆ (D.basepoint u).edgeFinset).card : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
        rw [symmDiff_comm]
        exact_mod_cast hγ_card
      have hδ_r : ((δ.edgeFinset ∆ (D.basepoint w).edgeFinset).card : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
        rw [symmDiff_comm]
        exact_mod_cast hδ_card
      by_cases huw : u = w
      · subst huw
        have htri : dist (⟨u, γ⟩ : PathSpace D) ⟨u, δ⟩ ≤
            dist (⟨u, γ⟩ : PathSpace D) ⟨u, D.basepoint u⟩ +
              dist (⟨u, D.basepoint u⟩ : PathSpace D) ⟨u, δ⟩ :=
          dist_triangle _ _ _
        have hd1 : dist (⟨u, γ⟩ : PathSpace D) ⟨u, D.basepoint u⟩ =
            ((γ.edgeFinset ∆ (D.basepoint u).edgeFinset).card : ℝ) := PathSpace.dist_same D u _ _
        have hd2 : dist (⟨u, D.basepoint u⟩ : PathSpace D) ⟨u, δ⟩ =
            (((D.basepoint u).edgeFinset ∆ δ.edgeFinset).card : ℝ) := PathSpace.dist_same D u _ _
        rw [symmDiff_comm] at hd2
        linarith
      · change @dist (PathSpace D) (PathSpace.metricSpace D).toDist ⟨u, γ⟩ ⟨w, δ⟩ < S
        rw [PathSpace.dist_ne D huw]
        have hsep : D.sep u w ≤ M_sep := hsep_le_M huF hwF
        linarith
    · simp only [A, hxK, ↓reduceIte, Finset.mem_image] at hz
      obtain ⟨δ', hδ', heq⟩ := hz
      have huw : u = w := (Sigma.mk.inj heq).1
      subst huw
      have hδeq : δ' = δ := eq_of_heq (Sigma.mk.inj heq).2
      subst hδeq
      have hγδ : PathEquivAtLevel G n γ δ' := (mem_equivFinset u γ δ').mp hδ'
      have hcard := symmDiff_card_le_of_pathEquivAtLevel (hm u γ).1 (hm u γ).2 hγδ
      change @dist (PathSpace D) (PathSpace.metricSpace D).toDist ⟨u, γ⟩ ⟨u, δ'⟩ < S
      rw [PathSpace.dist_same]
      have hcard_r : ((γ.edgeFinset ∆ δ'.edgeFinset).card : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
        exact_mod_cast hcard
      have hmn_nn : (0 : ℝ) ≤ ((m * n : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith

/-- Bounded geometry implies Yu's property $\mathrm{A}$ for the path space $P(\Gamma)$ of any
loopless graph $\Gamma$ with controlled cycles. -/
theorem hasPropertyA_pathSpace_of_hasBoundedGeometry [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hG : HasControlledCycles G) {v₀ : V}
    (D : PathCoarseUnionData G v₀) [DecidableEq (PathSpace D)]
    (hBG : @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace) :
    @HasPropertyA (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace _ := by
  let _ : PseudoMetricSpace (PathSpace D) := (PathSpace.metricSpace D).toPseudoMetricSpace
  exact (hasWeightFreePropertyA_pathSpace_of_hasBoundedGeometry hG D hBG).hasPropertyA

/-- Yu's property $\mathrm{A}$ implies the Higson–Roe condition for the path space $P(\Gamma)$. -/
theorem satisfiesHigsonRoe_pathSpace_of_hasPropertyA [DecidableEq E]
    {G : Graph V E} {v₀ : V} (D : PathCoarseUnionData G v₀) [DecidableEq (PathSpace D)]
    (hA : @HasPropertyA (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace _) :
    @SatisfiesHigsonRoe (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace := by
  let _ : PseudoMetricSpace (PathSpace D) := (PathSpace.metricSpace D).toPseudoMetricSpace
  exact hA.satisfiesHigsonRoe

end UnconditionalImplications

/-! ## Section 2: Uniformly Bounded Component Diameter Implies Property A -/

section UniformDiamPropertyA

/-- Any coarse disjoint union whose components have uniformly bounded diameter has weight-free
property $\mathrm{A}$ (and therefore property $\mathrm{A}$ and the Higson–Roe condition). -/
theorem hasWeightFreePropertyA_coarseDisjointUnion_of_uniform_diam
    {ι : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
    (D : CoarseDisjointUnionData ι X) [DecidableEq (CoarseDisjointUnion D)]
    {B : ℝ} (hB : 0 ≤ B) (hdiam : ∀ i (y z : X i), dist y z ≤ B) :
    @HasWeightFreePropertyA (CoarseDisjointUnion D)
      (CoarseDisjointUnion.pseudoMetricSpace D) _ := by
  classical
  let _ : PseudoMetricSpace (CoarseDisjointUnion D) := CoarseDisjointUnion.pseudoMetricSpace D
  rw [hasWeightFreePropertyA_iff]
  intro R hR ε hε
  let F_R : Finset ι := (D.finite_le R).toFinset.image Prod.fst
  have mem_F_R_of_sep : ∀ {i j : ι}, i ≠ j → D.sep i j ≤ R → i ∈ F_R := by
    intro i j hij hle
    exact Finset.mem_image.mpr ⟨(i, j), (D.finite_le R).mem_toFinset.mpr ⟨hij, hle⟩, rfl⟩
  let M_sep : ℝ := ∑ p ∈ F_R ×ˢ F_R, D.sep p.1 p.2
  have hM_nonneg : 0 ≤ M_sep := Finset.sum_nonneg fun p _ ↦ D.sep_nonneg p.1 p.2
  have hsep_le_M : ∀ {i j : ι}, i ∈ F_R → j ∈ F_R → D.sep i j ≤ M_sep := by
    intro i j hi hj
    exact Finset.single_le_sum (fun p _ ↦ D.sep_nonneg p.1 p.2)
      (show (i, j) ∈ F_R ×ˢ F_R from Finset.mem_product.mpr ⟨hi, hj⟩)
  let A : CoarseDisjointUnion D → Finset (CoarseDisjointUnion D) := fun x ↦
    if h : F_R.Nonempty ∧ x.1 ∈ F_R then
      {⟨h.1.choose, D.basepoint h.1.choose⟩}
    else
      {⟨x.1, D.basepoint x.1⟩}
  let S : ℝ := B + M_sep + 1
  have hS : 0 < S := by positivity
  have hAne : ∀ x : CoarseDisjointUnion D, (A x).Nonempty := by
    intro x
    dsimp only [A]
    split_ifs <;> exact Finset.singleton_nonempty _
  refine ⟨S, hS, A, hAne, ?_, ?_⟩
  · intro x y hxy
    have hAeq : A x = A y := by
      rcases x with ⟨i, yi⟩
      rcases y with ⟨j, yj⟩
      by_cases hij : i = j
      · subst hij
        rfl
      · rw [CoarseDisjointUnion.dist_eq, coarseDisjointUnionDist_ne D hij] at hxy
        have hsep : D.sep i j ≤ R := by
          linarith [dist_nonneg (x := yi) (y := D.basepoint i),
            dist_nonneg (x := yj) (y := D.basepoint j)]
        have hi : i ∈ F_R := mem_F_R_of_sep hij hsep
        have hj : j ∈ F_R := mem_F_R_of_sep (Ne.symm hij) (by rw [D.sep_comm]; exact hsep)
        have hFne : F_R.Nonempty := ⟨i, hi⟩
        have h1 : F_R.Nonempty ∧ i ∈ F_R := ⟨hFne, hi⟩
        have h2 : F_R.Nonempty ∧ j ∈ F_R := ⟨hFne, hj⟩
        dsimp only [A]
        split_ifs
        rfl
    rw [hAeq, Finset.inter_self, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty]
    exact ⟨hAne y, by simpa using hε⟩
  · intro x z hz
    rw [mem_openBall_iff]
    rcases x with ⟨i, yi⟩
    dsimp only [A] at hz
    split_ifs at hz with h
    · rw [Finset.mem_singleton] at hz
      subst hz
      rw [CoarseDisjointUnion.dist_eq]
      by_cases hij : i = h.1.choose
      · have hdist : coarseDisjointUnionDist D ⟨i, yi⟩ ⟨h.1.choose, D.basepoint h.1.choose⟩ =
            dist yi (D.basepoint i) := by
          generalize h.1.choose = j at hij ⊢
          subst hij
          exact coarseDisjointUnionDist_same D i yi (D.basepoint i)
        rw [hdist]
        linarith [hdiam i yi (D.basepoint i)]
      · rw [coarseDisjointUnionDist_ne D hij, dist_self, add_zero]
        have hsep : D.sep i h.1.choose ≤ M_sep := hsep_le_M h.2 h.1.choose_spec
        linarith [hdiam i yi (D.basepoint i)]
    · rw [Finset.mem_singleton] at hz
      subst hz
      rw [CoarseDisjointUnion.dist_eq, coarseDisjointUnionDist_same]
      linarith [hdiam i yi (D.basepoint i)]

end UniformDiamPropertyA

/-! ## Section 3: Counterexamples to Literal `(3) ⇒ (1)` Without Degree Bound -/

section Counterexamples

private lemma hasControlledCycles_of_forall_cycle_card_eq {V E : Type*} [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hconn : G.Connected) (k : ℕ)
    (hk : ∀ C : Finset E, IsCycleEdgeFinset G C → C.card = k) :
    HasControlledCycles G := by
  rw [hasControlledCycles_iff]
  refine ⟨hconn, fun u v n ↦ ⟨fun γ ↦ pathEquivAtLevel_refl γ, fun h ↦ pathEquivAtLevel_symm h, ?_⟩⟩
  intro γ₁ γ₂ γ₃ h12 h23
  rcases le_or_gt k n with hkn | hnk
  · rw [pathEquivAtLevel_iff, notDivergeAbove_iff]
    intro C hC hgt _
    have hCk := hk C hC
    omega
  · have hγeq : γ₁ = γ₂ := by
      obtain ⟨𝒞, h𝒞_cyc, _, h𝒞_uni⟩ := endpoint_symmDiff_decomp_cycles γ₁ γ₂
      have h𝒞_empty : 𝒞 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro C hC
        have hCcyc := h𝒞_cyc C hC
        have hCsub : C ⊆ γ₁.edgeFinset ∆ γ₂.edgeFinset := by
          rw [← h𝒞_uni]
          intro e he
          exact Finset.mem_biUnion.mpr ⟨C, hC, he⟩
        have hdiv : PathsDivergeOnCycle γ₁.edgeFinset γ₂.edgeFinset C :=
          (pathsDivergeOnCycle_iff_subset_symmDiff γ₁ γ₂ hCcyc).mpr hCsub
        have hgt : n < C.card := by rw [hk C hCcyc]; exact hnk
        exact (notDivergeAbove_iff.mp (pathEquivAtLevel_iff.mp h12)) C hCcyc hgt hdiv
      have hsd : γ₁.edgeFinset ∆ γ₂.edgeFinset = ∅ := by
        rw [← h𝒞_uni, h𝒞_empty]
        simp
      exact EndpointSimplePath.ext_edgeFinset (symmDiff_eq_bot.mp hsd)
    exact hγeq ▸ h23

private lemma hasWeightFreePropertyA_pathSpace_of_uniform_diam {V E : Type*} [DecidableEq E]
    {G : Graph V E} {v₀ : V} (D : PathCoarseUnionData G v₀) [DecidableEq (PathSpace D)]
    {B : ℝ} (hB : 0 ≤ B)
    (hdiam : ∀ (v : G.vertexSet) (γ δ : EndpointSimplePath G v₀ v.1),
      ((γ.edgeFinset ∆ δ.edgeFinset).card : ℝ) ≤ B) :
    @HasWeightFreePropertyA (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace _ := by
  let _ : ∀ v : G.vertexSet, PseudoMetricSpace (EndpointSimplePath G v₀ v.1) :=
    fun v ↦ (EndpointSimplePath.metricSpace G v₀ v.1).toPseudoMetricSpace
  have hdiam' : ∀ (v : G.vertexSet) (γ δ : EndpointSimplePath G v₀ v.1),
      dist γ δ ≤ B := fun v γ δ ↦ by
    simpa [EndpointSimplePath.dist_eq] using hdiam v γ δ
  have hdist_eq : ∀ x y : PathSpace D,
      @dist (PathSpace D) (PathSpace.metricSpace D).toDist x y =
        @dist (CoarseDisjointUnion D) (CoarseDisjointUnion.pseudoMetricSpace D).toDist x y := by
    rintro ⟨u, γ⟩ ⟨w, δ⟩
    rw [CoarseDisjointUnion.dist_eq]
    by_cases huw : u = w
    · subst huw
      rw [PathSpace.dist_same, coarseDisjointUnionDist_same]
      exact (EndpointSimplePath.dist_eq G v₀ u.1 γ δ).symm
    · rw [PathSpace.dist_ne D huw, coarseDisjointUnionDist_ne D huw]
      change ((γ.edgeFinset ∆ (D.basepoint u).edgeFinset).card : ℝ) +
          ((δ.edgeFinset ∆ (D.basepoint w).edgeFinset).card : ℝ) + D.sep u w =
        dist γ (D.basepoint u) + dist δ (D.basepoint w) + D.sep u w
      rw [EndpointSimplePath.dist_eq G v₀ u.1, EndpointSimplePath.dist_eq G v₀ w.1]
  have hwf := hasWeightFreePropertyA_coarseDisjointUnion_of_uniform_diam D hB hdiam'
  rw [@hasWeightFreePropertyA_iff _ (CoarseDisjointUnion.pseudoMetricSpace D) _] at hwf
  rw [@hasWeightFreePropertyA_iff _ (PathSpace.metricSpace D).toPseudoMetricSpace _]
  intro R hR ε hε
  obtain ⟨S, hS, A, hne, hsym, hball⟩ := hwf R hR ε hε
  refine ⟨S, hS, A, hne, ?_, ?_⟩
  · intro x y hxy
    exact hsym x y (hdist_eq x y ▸ hxy)
  · intro x z hz
    have hlt : @dist (CoarseDisjointUnion D)
        (CoarseDisjointUnion.pseudoMetricSpace D).toDist x z < S :=
      (@mem_openBall_iff _ (CoarseDisjointUnion.pseudoMetricSpace D) S x z).mp (hball x z hz)
    rw [@mem_openBall_iff _ (PathSpace.metricSpace D).toPseudoMetricSpace]
    exact (hdist_eq x z).symm ▸ hlt

/-! ### 3.1 Multigraph Counterexample: The Infinite Banana Graph -/

/-- The infinite-multiplicity banana multigraph on vertex set `Bool` with countably many parallel
edges `e : ℕ` joining `false` and `true`. -/
def bananaGraph : Graph Bool ℕ where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink _ u v := (u = false ∧ v = true) ∨ (u = true ∧ v = false)
  isLink_symm := fun _ _ ↦ ⟨by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro _ u v w z (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  edge_mem_iff_exists_isLink := fun _ ↦ ⟨fun _ ↦ ⟨false, true, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink := fun _ _ _ _ ↦ trivial

@[simp]
theorem bananaGraph_vertexSet : bananaGraph.vertexSet = Set.univ := by rfl

@[simp]
theorem bananaGraph_edgeSet : bananaGraph.edgeSet = Set.univ := by rfl

@[simp]
theorem bananaGraph_isLink_iff (e : ℕ) (u v : Bool) :
    bananaGraph.IsLink e u v ↔ (u = false ∧ v = true) ∨ (u = true ∧ v = false) := by rfl

/-- The banana multigraph is loopless. -/
theorem bananaGraph_loopless : bananaGraph.Loopless :=
  ⟨fun _ _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h2 <;> simp at h2⟩

/-- The banana multigraph is connected. -/
theorem bananaGraph_connected : bananaGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨false, trivial⟩, fun x y _ _ ↦ ?_⟩
  cases x <;> cases y
  · exact (Graph.Walk.nil : bananaGraph.Walk false false).reachable trivial
  · exact Graph.IsLink.reachable
      ((bananaGraph_isLink_iff 0 false true).mpr (Or.inl ⟨rfl, rfl⟩))
  · exact Graph.IsLink.reachable
      ((bananaGraph_isLink_iff 0 true false).mpr (Or.inr ⟨rfl, rfl⟩))
  · exact (Graph.Walk.nil : bananaGraph.Walk true true).reachable trivial

/-- Every cycle in `bananaGraph` has edge cardinality `2`. -/
theorem bananaGraph_cycle_card_eq_two {C : Finset ℕ} (hC : IsCycleEdgeFinset bananaGraph C) :
    C.card = 2 := by
  have : bananaGraph.Loopless := bananaGraph_loopless
  obtain ⟨u, _, c, hc, rfl⟩ := isCycleEdgeFinset_iff.mp hC
  have hge : 2 ≤ c.length := two_le_length_of_isCycle hc
  have hnodup : c.support.tail.Nodup := ((Graph.Walk.isCycle_def c).mp hc).2.2
  have hlen_tail : c.support.tail.length = c.length := by
    have h := c.length_support
    cases hs : c.support with
    | nil => simp [hs] at h
    | cons a t =>
      simp only [List.tail_cons]
      simp [hs] at h
      omega
  have hle : c.length ≤ 2 := by
    rw [← hlen_tail]
    have hcard : c.support.tail.length ≤ Fintype.card Bool := hnodup.length_le_card
    simpa using hcard
  rw [card_walkEdgeFinset_of_isCycle hc]
  omega

/-- The banana multigraph has controlled cycles. -/
theorem bananaGraph_hasControlledCycles : HasControlledCycles bananaGraph := by
  have : bananaGraph.Loopless := bananaGraph_loopless
  exact hasControlledCycles_of_forall_cycle_card_eq bananaGraph_connected 2
    fun _ hC ↦ bananaGraph_cycle_card_eq_two hC

/-- Every simple path in `bananaGraph` has length at most `1`. -/
theorem bananaGraph_path_length_le_one {u v : Bool} {p : bananaGraph.Walk u v} (hp : p.IsPath) :
    p.length ≤ 1 := by
  have hnodup : p.support.Nodup := (Graph.Walk.isPath_def p).mp hp
  have hcard : p.support.length ≤ Fintype.card Bool := hnodup.length_le_card
  have hlen := p.length_support
  simp only [Fintype.card_bool] at hcard
  omega

/-- Every path space of `bananaGraph` has weight-free property $\mathrm{A}$. -/
theorem bananaGraph_hasWeightFreePropertyA
    (D : PathCoarseUnionData bananaGraph false) [DecidableEq (PathSpace D)] :
    @HasWeightFreePropertyA (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace _ := by
  refine hasWeightFreePropertyA_pathSpace_of_uniform_diam D (B := 2) (by norm_num) ?_
  intro v γ δ
  have hγ_eq : γ.edgeFinset = walkEdgeFinset γ.1 := by ext e; simp
  have hδ_eq : δ.edgeFinset = walkEdgeFinset δ.1 := by ext e; simp
  have hγ : γ.edgeFinset.card ≤ 1 := by
    rw [hγ_eq, card_walkEdgeFinset_of_isPath γ.2]
    exact bananaGraph_path_length_le_one γ.2
  have hδ : δ.edgeFinset.card ≤ 1 := by
    rw [hδ_eq, card_walkEdgeFinset_of_isPath δ.2]
    exact bananaGraph_path_length_le_one δ.2
  have hsd : (γ.edgeFinset ∆ δ.edgeFinset).card ≤ 2 := by
    have hsub : γ.edgeFinset ∆ δ.edgeFinset ⊆ γ.edgeFinset ∪ δ.edgeFinset :=
      Finset.symmDiff_subset_union
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  exact_mod_cast hsd

/-- Every path space of `bananaGraph` has property $\mathrm{A}$. -/
theorem bananaGraph_hasPropertyA
    (D : PathCoarseUnionData bananaGraph false) [DecidableEq (PathSpace D)] :
    @HasPropertyA (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace _ := by
  let _ : PseudoMetricSpace (PathSpace D) := (PathSpace.metricSpace D).toPseudoMetricSpace
  exact (bananaGraph_hasWeightFreePropertyA D).hasPropertyA

/-- Every path space of `bananaGraph` satisfies the Higson–Roe condition. -/
theorem bananaGraph_satisfiesHigsonRoe (D : PathCoarseUnionData bananaGraph false) :
    @SatisfiesHigsonRoe (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace := by
  classical
  let _ : PseudoMetricSpace (PathSpace D) := (PathSpace.metricSpace D).toPseudoMetricSpace
  exact (bananaGraph_hasPropertyA D).satisfiesHigsonRoe

private def bananaEdgePath (e : ℕ) : EndpointSimplePath bananaGraph false true :=
  ⟨Graph.Walk.cons e ((bananaGraph_isLink_iff e false true).mpr (Or.inl ⟨rfl, rfl⟩)) .nil, by
    rw [Graph.Walk.isPath_def, Graph.Walk.support_cons, Graph.Walk.support_nil]
    simp⟩

private lemma bananaEdgePath_edgeFinset (e : ℕ) :
    (bananaEdgePath e).edgeFinset = {e} := by
  ext a
  simp [bananaEdgePath, Graph.Walk.edges_cons, Graph.Walk.edges_nil]

/-- No path space of `bananaGraph` has bounded geometry. -/
theorem bananaGraph_not_hasBoundedGeometry (D : PathCoarseUnionData bananaGraph false) :
    ¬ @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace := by
  let _ : PseudoMetricSpace (PathSpace D) := (PathSpace.metricSpace D).toPseudoMetricSpace
  intro hBG
  obtain ⟨C, hC⟩ := hasBoundedGeometry_iff.mp hBG 3 (by norm_num)
  let vtrue : bananaGraph.vertexSet := ⟨true, trivial⟩
  let f : ℕ → PathSpace D := fun e ↦ ⟨vtrue, bananaEdgePath e⟩
  have hf_inj : Function.Injective f := by
    intro e₁ e₂ heq
    have hp : bananaEdgePath e₁ = bananaEdgePath e₂ := eq_of_heq (Sigma.mk.inj heq).2
    have hset : ({e₁} : Finset ℕ) = {e₂} := by
      rw [← bananaEdgePath_edgeFinset e₁, ← bananaEdgePath_edgeFinset e₂, hp]
    exact Finset.singleton_injective hset
  have hf_sub : Set.range f ⊆ openBall 3 (f 0) := by
    rintro _ ⟨e, rfl⟩
    rw [mem_openBall_iff]
    change @dist (PathSpace D) (PathSpace.metricSpace D).toDist
      ⟨vtrue, bananaEdgePath 0⟩ ⟨vtrue, bananaEdgePath e⟩ < 3
    rw [PathSpace.dist_same, bananaEdgePath_edgeFinset, bananaEdgePath_edgeFinset]
    have hcard : (({0} : Finset ℕ) ∆ {e}).card ≤ 2 := by
      have hsub : ({0} : Finset ℕ) ∆ {e} ⊆ {0} ∪ {e} := Finset.symmDiff_subset_union
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      simpa using hle
    have hcard_r : ((({0} : Finset ℕ) ∆ {e}).card : ℝ) ≤ 2 := by exact_mod_cast hcard
    linarith
  have hfin : (Set.range f).Finite := (hC (f 0)).1.subset hf_sub
  exact Set.infinite_range_of_injective hf_inj hfin

/-- Multigraph counterexample showing that without a degree bound, controlled cycles plus property
$\mathrm{A}$ and the Higson–Roe condition do not imply bounded geometry of $P(\Gamma)$. -/
theorem not_thmain_without_degree_bound_multigraph :
    ∃ (G : Graph Bool ℕ) (_ : G.Loopless) (v₀ : Bool), v₀ ∈ G.vertexSet ∧
      ∃ D : PathCoarseUnionData G v₀,
        HasControlledCycles G ∧
          (∀ [DecidableEq (PathSpace D)],
            @HasPropertyA (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace _) ∧
          @SatisfiesHigsonRoe (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace ∧
          ¬ @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace := by
  obtain ⟨D⟩ := exists_pathCoarseUnionData bananaGraph_connected (v₀ := false) trivial
  exact ⟨bananaGraph, bananaGraph_loopless, false, trivial, D,
    bananaGraph_hasControlledCycles,
    fun [DecidableEq (PathSpace D)] ↦ bananaGraph_hasPropertyA D,
    bananaGraph_satisfiesHigsonRoe D,
    bananaGraph_not_hasBoundedGeometry D⟩

/-! ### 3.2 Simple-Graph Counterexample: The Complete Bipartite Graph $K_{2, \infty}$ -/

/-- The simple complete bipartite graph $K_{2, \infty}$ on vertex set `Bool ⊕ ℕ` with edges
`Bool × ℕ`, where `(b, k)` joins `Sum.inl b` and `Sum.inr k`. -/
def completeBipartiteTwoNat : Graph (Bool ⊕ ℕ) (Bool × ℕ) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v :=
    (u = Sum.inl e.1 ∧ v = Sum.inr e.2) ∨ (u = Sum.inr e.2 ∧ v = Sum.inl e.1)
  isLink_symm := fun e _ ↦ ⟨by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e u v w z (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  edge_mem_iff_exists_isLink := fun e ↦
    ⟨fun _ ↦ ⟨Sum.inl e.1, Sum.inr e.2, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink := fun _ _ _ _ ↦ trivial

@[simp]
theorem completeBipartiteTwoNat_vertexSet :
    completeBipartiteTwoNat.vertexSet = Set.univ := by rfl

@[simp]
theorem completeBipartiteTwoNat_edgeSet : completeBipartiteTwoNat.edgeSet = Set.univ := by rfl

@[simp]
theorem completeBipartiteTwoNat_isLink_iff (e : Bool × ℕ) (u v : Bool ⊕ ℕ) :
    completeBipartiteTwoNat.IsLink e u v ↔
      (u = Sum.inl e.1 ∧ v = Sum.inr e.2) ∨ (u = Sum.inr e.2 ∧ v = Sum.inl e.1) := by rfl

/-- The complete bipartite graph $K_{2, \infty}$ is simple (loopless with no parallel edges). -/
theorem completeBipartiteTwoNat_simple : completeBipartiteTwoNat.Simple where
  not_isLoopAt := by
    intro e u h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h2 <;> simp at h2
  eq_of_isLink := by
    intro e f x y he hf
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · simp at h1
    · simp at h1
    · exact Prod.ext (Sum.inl.inj h2) (Sum.inr.inj h1)

/-- The complete bipartite graph $K_{2, \infty}$ is loopless. -/
theorem completeBipartiteTwoNat_loopless : completeBipartiteTwoNat.Loopless :=
  completeBipartiteTwoNat_simple.toLoopless

/-- The complete bipartite graph $K_{2, \infty}$ is connected. -/
theorem completeBipartiteTwoNat_connected : completeBipartiteTwoNat.Connected := by
  have hreach_root : ∀ u : Bool ⊕ ℕ, completeBipartiteTwoNat.Reachable (Sum.inl false) u := by
    intro u
    cases u with
    | inl b =>
      cases b
      · exact (Graph.Walk.nil :
          completeBipartiteTwoNat.Walk (Sum.inl false) (Sum.inl false)).reachable trivial
      · exact (Graph.Walk.cons (false, 0)
            ((completeBipartiteTwoNat_isLink_iff (false, 0) _ _).mpr (Or.inl ⟨rfl, rfl⟩))
            (Graph.Walk.cons (true, 0)
              ((completeBipartiteTwoNat_isLink_iff (true, 0) _ _).mpr (Or.inr ⟨rfl, rfl⟩))
              .nil)).reachable trivial
    | inr k =>
      exact Graph.IsLink.reachable
        ((completeBipartiteTwoNat_isLink_iff (false, k) _ _).mpr (Or.inl ⟨rfl, rfl⟩))
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨Sum.inl false, trivial⟩, fun x y _ _ ↦ (hreach_root x).symm.trans (hreach_root y)⟩

private def countInl (l : List (Bool ⊕ ℕ)) : ℕ :=
  (l.filter Sum.isLeft).length

private lemma countInl_le_two {l : List (Bool ⊕ ℕ)} (hl : l.Nodup) : countInl l ≤ 2 := by
  have hnodup : (l.filter Sum.isLeft).Nodup := hl.filter Sum.isLeft
  have hsub :
      (l.filter Sum.isLeft).toFinset ⊆ ({Sum.inl false, Sum.inl true} : Finset (Bool ⊕ ℕ)) := by
    intro x hx
    rw [List.mem_toFinset, List.mem_filter] at hx
    cases x with
    | inl b => cases b <;> simp
    | inr k => simp at hx
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnodup] at hcard
  have htwo : ({Sum.inl false, Sum.inl true} : Finset (Bool ⊕ ℕ)).card ≤ 2 :=
    Finset.card_le_two
  exact hcard.trans htwo

private lemma k2nat_walk_length_le_two_mul_countInl {u v : Bool ⊕ ℕ}
    (p : completeBipartiteTwoNat.Walk u v) :
    (if u.isLeft then p.length + 1 else p.length) ≤ 2 * countInl p.support := by
  induction p with
  | @nil u =>
    rw [Graph.Walk.length_nil, Graph.Walk.support_nil]
    cases u <;> simp [countInl, List.filter_cons]
  | @cons u w v e h p' ih =>
    rw [Graph.Walk.length_cons, Graph.Walk.support_cons]
    rw [completeBipartiteTwoNat_isLink_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Sum.isLeft_inl, ↓reduceIte, countInl, List.filter_cons,
        List.length_cons] at ih ⊢
      simp only [Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte] at ih
      omega
    · simp only [Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte, countInl,
        List.filter_cons] at ih ⊢
      simp only [Sum.isLeft_inl, ↓reduceIte] at ih
      exact ih

private lemma k2nat_walk_length_mod_two {u v : Bool ⊕ ℕ}
    (p : completeBipartiteTwoNat.Walk u v) :
    p.length % 2 = if u.isLeft = v.isLeft then 0 else 1 := by
  induction p with
  | @nil u =>
    rw [Graph.Walk.length_nil]
    simp
  | @cons u w v e h p' ih =>
    rw [Graph.Walk.length_cons]
    rw [completeBipartiteTwoNat_isLink_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases v with
      | inl b =>
        simp only [Sum.isLeft_inl, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        omega
      | inr k =>
        simp only [Sum.isLeft_inl, Sum.isLeft_inr, Bool.true_eq_false, ↓reduceIte] at ih ⊢
        omega
    · cases v with
      | inl b =>
        simp only [Sum.isLeft_inl, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        omega
      | inr k =>
        simp only [Sum.isLeft_inl, Sum.isLeft_inr, Bool.true_eq_false, ↓reduceIte] at ih ⊢
        omega

/-- Every cycle in $K_{2, \infty}$ has edge cardinality `4`. -/
theorem completeBipartiteTwoNat_cycle_card_eq_four {C : Finset (Bool × ℕ)}
    (hC : IsCycleEdgeFinset completeBipartiteTwoNat C) :
    C.card = 4 := by
  have hsimp : completeBipartiteTwoNat.Simple := completeBipartiteTwoNat_simple
  have : completeBipartiteTwoNat.Loopless := completeBipartiteTwoNat_loopless
  obtain ⟨u, _, c, hc, rfl⟩ := isCycleEdgeFinset_iff.mp hC
  have hge2 : 2 ≤ c.length := two_le_length_of_isCycle hc
  have hne2 : c.length ≠ 2 := by
    intro hlen2
    cases c with
    | nil => simp [Graph.Walk.length_nil] at hlen2
    | cons e₁ h₁ p₁ =>
      cases p₁ with
      | nil => simp [Graph.Walk.length_cons, Graph.Walk.length_nil] at hlen2
      | cons e₂ h₂ p₂ =>
        cases p₂ with
        | nil =>
          have heq : e₁ = e₂ := hsimp.eq_of_isLink h₁ h₂.symm
          have hnodup : [e₁, e₂].Nodup := by
            simpa [Graph.Walk.edges_cons, Graph.Walk.edges_nil] using
              ((Graph.Walk.isCycle_def _).mp hc).2.1
          simp [heq] at hnodup
        | cons e₃ h₃ p₃ =>
          rw [Graph.Walk.length_cons, Graph.Walk.length_cons, Graph.Walk.length_cons] at hlen2
          omega
  have heven : c.length % 2 = 0 := by
    simpa using k2nat_walk_length_mod_two c
  have hle5 : c.length ≤ 5 := by
    cases c with
    | nil => simp [Graph.Walk.length_nil] at hge2
    | @cons _ w _ e h p' =>
      have htail_nodup : p'.support.Nodup := by
        simpa [Graph.Walk.support_cons] using ((Graph.Walk.isCycle_def _).mp hc).2.2
      have hcnt : countInl p'.support ≤ 2 := countInl_le_two htail_nodup
      have hbd := k2nat_walk_length_le_two_mul_countInl p'
      have hp'_le : p'.length ≤ 4 := by
        cases hw : w.isLeft with
        | false =>
          simp only [hw, Bool.false_eq_true, ↓reduceIte] at hbd
          omega
        | true =>
          simp only [hw, ↓reduceIte] at hbd
          omega
      rw [Graph.Walk.length_cons]
      omega
  rw [card_walkEdgeFinset_of_isCycle hc]
  omega

/-- The complete bipartite graph $K_{2, \infty}$ has controlled cycles. -/
theorem completeBipartiteTwoNat_hasControlledCycles :
    HasControlledCycles completeBipartiteTwoNat := by
  have : completeBipartiteTwoNat.Loopless := completeBipartiteTwoNat_loopless
  exact hasControlledCycles_of_forall_cycle_card_eq completeBipartiteTwoNat_connected 4
    fun _ hC ↦ completeBipartiteTwoNat_cycle_card_eq_four hC

/-- Every simple path in $K_{2, \infty}$ starting at `Sum.inl false` has length at most `3`. -/
theorem completeBipartiteTwoNat_path_length_le_three {v : Bool ⊕ ℕ}
    {p : completeBipartiteTwoNat.Walk (Sum.inl false) v} (hp : p.IsPath) :
    p.length ≤ 3 := by
  have hbd := k2nat_walk_length_le_two_mul_countInl p
  have hcnt : countInl p.support ≤ 2 := countInl_le_two ((Graph.Walk.isPath_def p).mp hp)
  simp only [Sum.isLeft_inl, ↓reduceIte] at hbd
  omega

/-- Every path space of $K_{2, \infty}$ has weight-free property $\mathrm{A}$. -/
theorem completeBipartiteTwoNat_hasWeightFreePropertyA
    (D : PathCoarseUnionData completeBipartiteTwoNat (Sum.inl false))
    [DecidableEq (PathSpace D)] :
    @HasWeightFreePropertyA (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace _ := by
  refine hasWeightFreePropertyA_pathSpace_of_uniform_diam D (B := 6) (by norm_num) ?_
  intro v γ δ
  have hγ_eq : γ.edgeFinset = walkEdgeFinset γ.1 := by ext e; simp
  have hδ_eq : δ.edgeFinset = walkEdgeFinset δ.1 := by ext e; simp
  have hγ : γ.edgeFinset.card ≤ 3 := by
    rw [hγ_eq, card_walkEdgeFinset_of_isPath γ.2]
    exact completeBipartiteTwoNat_path_length_le_three γ.2
  have hδ : δ.edgeFinset.card ≤ 3 := by
    rw [hδ_eq, card_walkEdgeFinset_of_isPath δ.2]
    exact completeBipartiteTwoNat_path_length_le_three δ.2
  have hsd : (γ.edgeFinset ∆ δ.edgeFinset).card ≤ 6 := by
    have hsub : γ.edgeFinset ∆ δ.edgeFinset ⊆ γ.edgeFinset ∪ δ.edgeFinset :=
      Finset.symmDiff_subset_union
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  exact_mod_cast hsd

/-- Every path space of $K_{2, \infty}$ has property $\mathrm{A}$. -/
theorem completeBipartiteTwoNat_hasPropertyA
    (D : PathCoarseUnionData completeBipartiteTwoNat (Sum.inl false))
    [DecidableEq (PathSpace D)] :
    @HasPropertyA (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace _ := by
  let _ : PseudoMetricSpace (PathSpace D) := (PathSpace.metricSpace D).toPseudoMetricSpace
  exact (completeBipartiteTwoNat_hasWeightFreePropertyA D).hasPropertyA

/-- Every path space of $K_{2, \infty}$ satisfies the Higson–Roe condition. -/
theorem completeBipartiteTwoNat_satisfiesHigsonRoe
    (D : PathCoarseUnionData completeBipartiteTwoNat (Sum.inl false)) :
    @SatisfiesHigsonRoe (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace := by
  classical
  let _ : PseudoMetricSpace (PathSpace D) := (PathSpace.metricSpace D).toPseudoMetricSpace
  exact (completeBipartiteTwoNat_hasPropertyA D).satisfiesHigsonRoe

private def k2natTwoEdgePath (k : ℕ) :
    EndpointSimplePath completeBipartiteTwoNat (Sum.inl false) (Sum.inl true) :=
  ⟨Graph.Walk.cons (false, k)
      ((completeBipartiteTwoNat_isLink_iff (false, k) _ _).mpr (Or.inl ⟨rfl, rfl⟩))
      (Graph.Walk.cons (true, k)
        ((completeBipartiteTwoNat_isLink_iff (true, k) _ _).mpr (Or.inr ⟨rfl, rfl⟩)) .nil), by
    rw [Graph.Walk.isPath_def, Graph.Walk.support_cons, Graph.Walk.support_cons,
      Graph.Walk.support_nil]
    simp⟩

private lemma k2natTwoEdgePath_edgeFinset (k : ℕ) :
    (k2natTwoEdgePath k).edgeFinset = {(false, k), (true, k)} := by
  ext e
  simp [k2natTwoEdgePath, Graph.Walk.edges_cons, Graph.Walk.edges_nil]

/-- No path space of $K_{2, \infty}$ has bounded geometry. -/
theorem completeBipartiteTwoNat_not_hasBoundedGeometry
    (D : PathCoarseUnionData completeBipartiteTwoNat (Sum.inl false)) :
    ¬ @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace := by
  let _ : PseudoMetricSpace (PathSpace D) := (PathSpace.metricSpace D).toPseudoMetricSpace
  intro hBG
  obtain ⟨C, hC⟩ := hasBoundedGeometry_iff.mp hBG 5 (by norm_num)
  let vtrue : completeBipartiteTwoNat.vertexSet := ⟨Sum.inl true, trivial⟩
  let f : ℕ → PathSpace D := fun k ↦ ⟨vtrue, k2natTwoEdgePath k⟩
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ heq
    have hp : k2natTwoEdgePath k₁ = k2natTwoEdgePath k₂ := eq_of_heq (Sigma.mk.inj heq).2
    have hmem : (false, k₁) ∈ (k2natTwoEdgePath k₂).edgeFinset := by
      rw [← hp, k2natTwoEdgePath_edgeFinset]
      simp
    rw [k2natTwoEdgePath_edgeFinset] at hmem
    simpa using hmem
  have hf_sub : Set.range f ⊆ openBall 5 (f 0) := by
    rintro _ ⟨k, rfl⟩
    rw [mem_openBall_iff]
    change @dist (PathSpace D) (PathSpace.metricSpace D).toDist
      ⟨vtrue, k2natTwoEdgePath 0⟩ ⟨vtrue, k2natTwoEdgePath k⟩ < 5
    rw [PathSpace.dist_same, k2natTwoEdgePath_edgeFinset, k2natTwoEdgePath_edgeFinset]
    have hcard :
        (({(false, 0), (true, 0)} : Finset (Bool × ℕ)) ∆ {(false, k), (true, k)}).card ≤ 4 := by
      have hsub :
          ({(false, 0), (true, 0)} : Finset (Bool × ℕ)) ∆ {(false, k), (true, k)} ⊆
            {(false, 0), (true, 0)} ∪ {(false, k), (true, k)} :=
        Finset.symmDiff_subset_union
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h1 : ({(false, 0), (true, 0)} : Finset (Bool × ℕ)).card ≤ 2 := Finset.card_le_two
      have h2 : ({(false, k), (true, k)} : Finset (Bool × ℕ)).card ≤ 2 := Finset.card_le_two
      omega
    have hcard_r :
        ((({(false, 0), (true, 0)} : Finset (Bool × ℕ)) ∆
          {(false, k), (true, k)}).card : ℝ) ≤ 4 := by
      exact_mod_cast hcard
    linarith
  have hfin : (Set.range f).Finite := (hC (f 0)).1.subset hf_sub
  exact Set.infinite_range_of_injective hf_inj hfin

/-- Simple-graph counterexample ($K_{2, \infty}$) showing that without a degree bound, even a
simple graph with controlled cycles can have path space satisfying property $\mathrm{A}$ and the
Higson–Roe condition while failing bounded geometry. -/
theorem not_thmain_without_degree_bound_simple :
    ∃ (G : Graph (Bool ⊕ ℕ) (Bool × ℕ)) (_ : G.Simple) (v₀ : Bool ⊕ ℕ), v₀ ∈ G.vertexSet ∧
      ∃ D : PathCoarseUnionData G v₀,
        HasControlledCycles G ∧
          (∀ [DecidableEq (PathSpace D)],
            @HasPropertyA (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace _) ∧
          @SatisfiesHigsonRoe (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace ∧
          ¬ @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace := by
  obtain ⟨D⟩ :=
    exists_pathCoarseUnionData completeBipartiteTwoNat_connected (v₀ := Sum.inl false) trivial
  exact ⟨completeBipartiteTwoNat, completeBipartiteTwoNat_simple, Sum.inl false, trivial, D,
    completeBipartiteTwoNat_hasControlledCycles,
    fun [DecidableEq (PathSpace D)] ↦ completeBipartiteTwoNat_hasPropertyA D,
    completeBipartiteTwoNat_satisfiesHigsonRoe D,
    completeBipartiteTwoNat_not_hasBoundedGeometry D⟩

end Counterexamples

/-! ## Section 4: Sharp Repairs of the Main Equivalence -/

section SharpRepairs

variable {V E : Type*}

/-- For a loopless graph $\Gamma$ with controlled cycles and uniformly bounded vertex degrees,
the Higson–Roe condition for $P(\Gamma)$ implies bounded geometry. -/
theorem hasBoundedGeometry_of_satisfiesHigsonRoe_of_boundedDegree [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hG : HasControlledCycles G)
    (hdeg : HasUniformlyBoundedDegree G) {v₀ : V} (D : PathCoarseUnionData G v₀)
    (hHR : @SatisfiesHigsonRoe (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace) :
    @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace := by
  let _ : PseudoMetricSpace (PathSpace D) := (PathSpace.metricSpace D).toPseudoMetricSpace
  by_contra hnotBG
  obtain ⟨n, hn, f, hf_low, hf_up⟩ :=
    exists_hammingCube_embeddings_of_not_hasBoundedGeometry_of_boundedDegree hG hdeg D hnotBG
  exact not_satisfiesHigsonRoe_of_hammingCube_embeddings hn f hf_low hf_up hHR

/-- For a loopless graph $\Gamma$ with controlled cycles and uniformly bounded vertex degrees,
bounded geometry, property $\mathrm{A}$, and the Higson–Roe condition are equivalent for
$P(\Gamma)$. -/
theorem thmain_tfae_of_boundedDegree [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hG : HasControlledCycles G)
    (hdeg : HasUniformlyBoundedDegree G) {v₀ : V} (D : PathCoarseUnionData G v₀)
    [DecidableEq (PathSpace D)] :
    List.TFAE [
      @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace,
      @HasPropertyA (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace _,
      @SatisfiesHigsonRoe (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace] := by
  tfae_have 1 → 2 := hasPropertyA_pathSpace_of_hasBoundedGeometry hG D
  tfae_have 2 → 3 := satisfiesHigsonRoe_pathSpace_of_hasPropertyA D
  tfae_have 3 → 1 := hasBoundedGeometry_of_satisfiesHigsonRoe_of_boundedDegree hG hdeg D
  tfae_finish

/-- Equivalence of bounded geometry and property $\mathrm{A}$ for $P(\Gamma)$ on a loopless graph
$\Gamma$ with controlled cycles and uniformly bounded vertex degrees. -/
theorem hasBoundedGeometry_iff_hasPropertyA_of_boundedDegree [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hG : HasControlledCycles G)
    (hdeg : HasUniformlyBoundedDegree G) {v₀ : V} (D : PathCoarseUnionData G v₀)
    [DecidableEq (PathSpace D)] :
    @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace ↔
      @HasPropertyA (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace _ :=
  (thmain_tfae_of_boundedDegree hG hdeg D).out 1 2

/-- Equivalence of bounded geometry and the Higson–Roe condition for $P(\Gamma)$ on a loopless
graph $\Gamma$ with controlled cycles and uniformly bounded vertex degrees. -/
theorem hasBoundedGeometry_iff_satisfiesHigsonRoe_of_boundedDegree [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hG : HasControlledCycles G)
    (hdeg : HasUniformlyBoundedDegree G) {v₀ : V} (D : PathCoarseUnionData G v₀) :
    @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace ↔
      @SatisfiesHigsonRoe (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace := by
  classical
  exact (thmain_tfae_of_boundedDegree hG hdeg D).out 1 3

/-- For a loopless cactus graph $\Gamma$ (with no vertex-degree bound), the Higson–Roe condition
for $P(\Gamma)$ implies bounded geometry. -/
theorem hasBoundedGeometry_of_satisfiesHigsonRoe_of_cactus [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hG : IsCactusGraph G) {v₀ : V} (D : PathCoarseUnionData G v₀)
    (hHR : @SatisfiesHigsonRoe (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace) :
    @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace := by
  let _ : PseudoMetricSpace (PathSpace D) := (PathSpace.metricSpace D).toPseudoMetricSpace
  by_contra hnotBG
  obtain ⟨n, hn, f, hf_low, hf_up⟩ :=
    exists_hammingCube_embeddings_of_not_hasBoundedGeometry_of_cactus hG D hnotBG
  exact not_satisfiesHigsonRoe_of_hammingCube_embeddings hn f hf_low hf_up hHR

/-- For a loopless cactus graph $\Gamma$ (with no vertex-degree bound), bounded geometry,
property $\mathrm{A}$, and the Higson–Roe condition are equivalent for $P(\Gamma)$. -/
theorem thmain_tfae_of_cactus [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hG : IsCactusGraph G) {v₀ : V} (D : PathCoarseUnionData G v₀)
    [DecidableEq (PathSpace D)] :
    List.TFAE [
      @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace,
      @HasPropertyA (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace _,
      @SatisfiesHigsonRoe (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace] := by
  tfae_have 1 → 2 := hasPropertyA_pathSpace_of_hasBoundedGeometry hG.hasControlledCycles D
  tfae_have 2 → 3 := satisfiesHigsonRoe_pathSpace_of_hasPropertyA D
  tfae_have 3 → 1 := hasBoundedGeometry_of_satisfiesHigsonRoe_of_cactus hG D
  tfae_finish

/-- Equivalence of bounded geometry and property $\mathrm{A}$ for $P(\Gamma)$ on any loopless
cactus graph $\Gamma$ (without any vertex-degree bound). -/
theorem hasBoundedGeometry_iff_hasPropertyA_of_cactus [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hG : IsCactusGraph G) {v₀ : V} (D : PathCoarseUnionData G v₀)
    [DecidableEq (PathSpace D)] :
    @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace ↔
      @HasPropertyA (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace _ :=
  (thmain_tfae_of_cactus hG D).out 1 2

/-- Equivalence of bounded geometry and the Higson–Roe condition for $P(\Gamma)$ on any loopless
cactus graph $\Gamma$ (without any vertex-degree bound). -/
theorem hasBoundedGeometry_iff_satisfiesHigsonRoe_of_cactus [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hG : IsCactusGraph G) {v₀ : V} (D : PathCoarseUnionData G v₀) :
    @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace ↔
      @SatisfiesHigsonRoe (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace := by
  classical
  exact (thmain_tfae_of_cactus hG D).out 1 3

end SharpRepairs

end Papers.arxiv_2511_15855
