module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Mukherjee, Pritam Chandra Pramanik,
   "Combinatorial degree version of a generalized $\mathbb{Z}_p$-Tucker's lemma with a
   combinatorial proof", arXiv:2511.10319v1, https://arxiv.org/abs/2511.10319v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10319.HopfTraceSection

/-!
# Appendix A & Section 4: Orientability, Combinatorial Degree, and the Cone Lemma

Formalizes the orientability, fundamental-chain uniqueness, combinatorial chain-map degree, and
cone-lemma results of Section 4 and Appendix A of arXiv:2511.10319 over `ℤ`:

- `A1` (`abs_coeff_eq_of_isPseudomanifold_of_cycle`): constant absolute value of top-cycle
  coefficients on closed strong `d`-pseudomanifolds (`1 ≤ d`).
- `l4.7` (`boundary_criticalChain_top_eq_zero`): vanishing of `outBoundary` on the top critical
  chain of a combinatorial `d`-sphere (`d : ℕ`).
- `A2` (`criticalChain_isFundamentalChain`, `IsFormanSphere.isOrientablePseudomanifold`): every
  combinatorial `d`-sphere is orientable (`d : ℕ`).
- `A3` (`eq_or_neg_of_isFundamentalChain`): uniqueness of fundamental chains up to sign (`1 ≤ d`).
- `A4` (`cycle_eq_smul_isFundamentalChain`): every top `d`-cycle on a closed strong
  `d`-pseudomanifold is a unique integer multiple of any fundamental chain (`1 ≤ d`).
- `A5` (`chainMapDegree`, `chainMapDegree_spec`, `eq_chainMapDegree_of_isFundamentalChain`,
  `chainMapDegree_apply_cycle`, `chainMapDegree_eq_zero_of_cycle_ne_zero_map_eq_zero`):
  well-definedness and cycle properties of the degree of a chain endomorphism (`1 ≤ d`).
- `A6` (`coneInlMap`, `coneChain`, `boundary_coneChain`, `cone_map_cycle_eq_zero`): the cone
  lemma for simplicial maps out of `K.cone` into complexes of dimension at most `d` (`1 ≤ d`).

## Source correspondence

- `Hopf-trace_JV_.tex`: `d4.6` & chain-map degree (L774–788),
  `l4.7` (L789–868), `A1` (L1052–1069), `A2` (L1070–1084), `A3` (L1085–1111), `A4` (L1112–1127),
  `A5` (L1130–1146), `A6` (L1148–1211).
-/

public section

open Finset TauCeti PreAbstractSimplicialComplex

namespace Papers.arxiv_2511_10319

section Orientability

private theorem abs_coeff_eq_of_ridgeAdjacent {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hc : K.IsClosedWeakPseudomanifold (m + 1))
    (β : OrderedSimplicialChain K ℤ (m + 1))
    (hcyc : K.outBoundary ℤ (m + 1) β = 0)
    {σ₁ σ₂ : K.RealizationCell (m + 1)}
    (hadj : RidgeAdjacent (m + 1) σ₁.1.1 σ₂.1.1) :
    |β σ₁| = |β σ₂| := by
  rw [AbstractSimplicialComplex.outBoundary_succ] at hcyc
  rw [ridgeAdjacent_iff_card_inter] at hadj
  obtain ⟨hne, hcard⟩ := hadj
  let τ : Finset ι := σ₁.1.1 ∩ σ₂.1.1
  have hτ_pos : 0 < τ.card := by rw [hcard]; omega
  have hτ_ne : τ.Nonempty := Finset.card_pos.mp hτ_pos
  have hτ_mem : τ ∈ K := (K.isRelLowerSet_faces σ₁.1.2).2 Finset.inter_subset_left hτ_ne
  let cτ : K.RealizationCell m := ⟨⟨τ, hτ_mem⟩, hcard⟩
  have hweak : K.toPreAbstractSimplicialComplex.IsWeakPseudomanifold (m + 1) :=
    (AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp
      (AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp hc).1)
  have hclosed : K.toPreAbstractSimplicialComplex.pseudomanifoldBoundary (m + 1) = ⊥ := by
    rw [AbstractSimplicialComplex.pseudomanifoldBoundary_toPreAbstractSimplicialComplex]
    exact (AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp hc).2
  have hridge : K.toPreAbstractSimplicialComplex.IsRidge (m + 1) τ :=
    isRidge_iff.mpr ⟨hτ_mem, hcard⟩
  have hnb : ¬ K.toPreAbstractSimplicialComplex.IsBoundaryRidge (m + 1) τ :=
    pseudomanifoldBoundary_eq_bot_iff.mp hclosed τ
  have hint : K.toPreAbstractSimplicialComplex.IsInteriorRidge (m + 1) τ :=
    hweak.isInteriorRidge_iff_not_isBoundaryRidge.mpr ⟨hridge, hnb⟩
  obtain ⟨_, a, b, hab, hinc⟩ := isInteriorRidge_iff_exists_pair.mp hint
  have hinc₁ : σ₁.1.1 ∈ K.toPreAbstractSimplicialComplex.incidentFacets (m + 1) τ :=
    mem_incidentFacets_iff.mpr ⟨σ₁.1.2, Finset.inter_subset_left, σ₁.2⟩
  have hinc₂ : σ₂.1.1 ∈ K.toPreAbstractSimplicialComplex.incidentFacets (m + 1) τ :=
    mem_incidentFacets_iff.mpr ⟨σ₂.1.2, Finset.inter_subset_right, σ₂.2⟩
  rw [hinc] at hinc₁ hinc₂
  have honly : ∀ σ : K.RealizationCell (m + 1), τ ⊆ σ.1.1 → σ = σ₁ ∨ σ = σ₂ := by
    intro σ hτσ
    have hmem : σ.1.1 ∈ K.toPreAbstractSimplicialComplex.incidentFacets (m + 1) τ :=
      mem_incidentFacets_iff.mpr ⟨σ.1.2, hτσ, σ.2⟩
    rw [hinc] at hmem
    rcases hmem with rfl | rfl <;>
      rcases hinc₁ with h1 | h1 <;>
      rcases hinc₂ with h2 | h2
    · exact Or.inl (AbstractSimplicialComplex.RealizationCell.ext h1.symm)
    · exact Or.inl (AbstractSimplicialComplex.RealizationCell.ext h1.symm)
    · exact Or.inr (AbstractSimplicialComplex.RealizationCell.ext h2.symm)
    · exact absurd (h1.trans h2.symm) hne
    · exact absurd (h1.trans h2.symm) hne
    · exact Or.inr (AbstractSimplicialComplex.RealizationCell.ext h2.symm)
    · exact Or.inl (AbstractSimplicialComplex.RealizationCell.ext h1.symm)
    · exact Or.inl (AbstractSimplicialComplex.RealizationCell.ext h1.symm)
  have hbd : OrderedSimplicialChain.boundary ℤ m β cτ = 0 := by rw [hcyc, Finsupp.zero_apply]
  rw [FormanVectorField.boundary_apply_eq_sum_incidence ℤ β cτ, Finsupp.sum] at hbd
  have hcne : σ₁ ≠ σ₂ := fun h ↦ hne (congrArg (fun x : K.RealizationCell (m + 1) ↦ x.1.1) h)
  let S : Finset (K.RealizationCell (m + 1)) := β.support ∪ {σ₁, σ₂}
  have hsub : β.support ⊆ S := Finset.subset_union_left
  have hsum_ext :
      (∑ σ ∈ β.support, β σ * K.incidence ℤ σ.1.1 τ) =
        ∑ σ ∈ S, β σ * K.incidence ℤ σ.1.1 τ := by
    refine Finset.sum_subset hsub fun σ _ hnot ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
  have hsum_two :
      (∑ σ ∈ S, β σ * K.incidence ℤ σ.1.1 τ) =
        β σ₁ * K.incidence ℤ σ₁.1.1 τ + β σ₂ * K.incidence ℤ σ₂.1.1 τ := by
    refine Finset.sum_eq_add σ₁ σ₂ hcne (fun σ _ hnot ↦ ?_)
      (fun h ↦ (h (Finset.mem_union_right _ (Finset.mem_insert_self _ _))).elim)
      (fun h ↦ (h (Finset.mem_union_right _ (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)))).elim)
    have hnot_sub : ¬ τ ⊂ σ.1.1 := fun hsub' ↦ by
      rcases honly σ hsub'.subset with rfl | rfl
      · exact hnot.1 rfl
      · exact hnot.2 rfl
    rw [K.incidence_eq_zero_of_not_ssubset ℤ hnot_sub, mul_zero]
  rw [hsum_ext, hsum_two] at hbd
  have hτ_ss₁ : τ ⊂ σ₁.1.1 := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_left, fun h ↦ by
      have hc1 := congrArg Finset.card h; rw [hcard, σ₁.2] at hc1; omega⟩
  have hτ_ss₂ : τ ⊂ σ₂.1.1 := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_right, fun h ↦ by
      have hc2 := congrArg Finset.card h; rw [hcard, σ₂.2] at hc2; omega⟩
  have he₁ := K.incidence_sq_eq_one ℤ σ₁.1.2 hτ_mem hτ_ss₁ (by rw [σ₁.2, hcard])
  have he₂ := K.incidence_sq_eq_one ℤ σ₂.1.2 hτ_mem hτ_ss₂ (by rw [σ₂.2, hcard])
  have hor₁ : K.incidence ℤ σ₁.1.1 τ = 1 ∨ K.incidence ℤ σ₁.1.1 τ = -1 :=
    mul_self_eq_one_iff.mp he₁
  have hor₂ : K.incidence ℤ σ₂.1.1 τ = 1 ∨ K.incidence ℤ σ₂.1.1 τ = -1 :=
    mul_self_eq_one_iff.mp he₂
  rcases hor₁ with h1 | h1 <;> rcases hor₂ with h2 | h2
  · simp only [h1, h2, mul_one] at hbd
    have heq : β σ₁ = -β σ₂ := by omega
    rw [heq, abs_neg]
  · simp only [h1, h2, mul_one, mul_neg_one] at hbd
    have heq : β σ₁ = β σ₂ := by omega
    rw [heq]
  · simp only [h1, h2, mul_one, mul_neg_one] at hbd
    have heq : β σ₁ = β σ₂ := by omega
    rw [heq]
  · simp only [h1, h2, mul_neg_one] at hbd
    have heq : β σ₁ = -β σ₂ := by omega
    rw [heq, abs_neg]

private theorem abs_coeff_eq_of_reflTransGen {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hc : K.IsClosedWeakPseudomanifold (m + 1))
    (β : OrderedSimplicialChain K ℤ (m + 1))
    (hcyc : K.outBoundary ℤ (m + 1) β = 0)
    {x₁ x₂ : {σ : Finset ι // σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = (m + 1) + 1}}
    (hconn : Relation.ReflTransGen (fun τ₁ τ₂ ↦ RidgeAdjacent (m + 1) τ₁.1 τ₂.1) x₁ x₂) :
    |β ⟨⟨x₁.1, x₁.2.1⟩, x₁.2.2⟩| = |β ⟨⟨x₂.1, x₂.2.1⟩, x₂.2.2⟩| := by
  induction hconn with
  | refl => rfl
  | @tail b c _ hbc ih =>
    let cb : K.RealizationCell (m + 1) := ⟨⟨b.1, b.2.1⟩, b.2.2⟩
    let cc : K.RealizationCell (m + 1) := ⟨⟨c.1, c.2.1⟩, c.2.2⟩
    exact ih.trans (abs_coeff_eq_of_ridgeAdjacent hc β hcyc (σ₁ := cb) (σ₂ := cc) hbc)

/-- **Proposition (`A1`)**: on a closed strong `d`-pseudomanifold (`1 ≤ d`), every integral
`d`-cycle has constant coefficient absolute value across all `d`-cells. -/
theorem abs_coeff_eq_of_isPseudomanifold_of_cycle {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d)
    (hp : K.IsPseudomanifold d) (hc : K.IsClosedWeakPseudomanifold d)
    (β : OrderedSimplicialChain K ℤ d) (hcyc : K.outBoundary ℤ d β = 0)
    (σ₁ σ₂ : K.RealizationCell d) :
    |β σ₁| = |β σ₂| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hconn := (PreAbstractSimplicialComplex.isPseudomanifold_iff.mp
    (AbstractSimplicialComplex.isPseudomanifold_iff.mp hp)).2
    ⟨σ₁.1.1, σ₁.1.2, σ₁.2⟩ ⟨σ₂.1.1, σ₂.1.2, σ₂.2⟩
  exact abs_coeff_eq_of_reflTransGen hc β hcyc hconn

private theorem vTrajectory_zero_len_eq_zero {ι : Type*} {K : AbstractSimplicialComplex ι}
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField} (P : V.VTrajectory 0) :
    P.len = 0 := by
  by_contra hnz
  have hpos : 0 < P.len := Nat.pos_of_ne_zero hnz
  have hα := P.alpha_mem ⟨0, hpos⟩
  have hne := (K.isRelLowerSet_faces hα.1).1
  have hposc := Finset.card_pos.mpr hne
  omega

private theorem criticalChain_zero_eq_single {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι}
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad : V.IsGradient) (hfin : K.faces.Finite)
    {v : Finset ι} (hvK : v ∈ K) (hvc : v.card = 1) :
    V.criticalChain hgrad hfin ℤ 0 v =
      Finsupp.single (⟨⟨v, hvK⟩, hvc⟩ : K.RealizationCell 0) 1 := by
  have hfin_traj : Finite (V.VTrajectory 0) := hgrad.finite_vTrajectory hfin 0
  let _ : Fintype (V.VTrajectory 0) := Fintype.ofFinite _
  let cv : K.RealizationCell 0 := ⟨⟨v, hvK⟩, hvc⟩
  let P₀ : V.VTrajectory 0 := FormanVectorField.VTrajectory.refl V hvK hvc
  change (∑ P : V.VTrajectory 0 with P.init = v, P.weight ℤ • Finsupp.single P.termCell 1) =
    Finsupp.single cv 1
  rw [Finset.sum_eq_single P₀]
  · have htc : P₀.termCell = cv := AbstractSimplicialComplex.RealizationCell.ext rfl
    rw [FormanVectorField.VTrajectory.weight_refl rfl ℤ, one_smul, htc]
  · intro P hP hne
    exfalso
    rw [Finset.mem_filter] at hP
    have hlen0 : P.len = 0 := vTrajectory_zero_len_eq_zero P
    apply hne
    refine FormanVectorField.VTrajectory.ext hlen0 fun i ↦ ?_
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    exact hP.2
  · intro hnot
    exfalso
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ P₀, rfl⟩)

/-- **Lemma (`l4.7`)**: for any gradient discrete vector field `V` on a finite simplicial complex
`K` having exactly two critical simplices, one `0`-simplex `v` and one `d`-simplex `τ`, the
outgoing boundary of the top critical chain `τ⃗^(V)` vanishes (`K.outBoundary ℤ d (τ⃗^(V)) = 0`).
Holds for all `d : ℕ`. -/
theorem boundary_criticalChain_top_eq_zero {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ}
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad : V.IsGradient) (hfin : K.faces.Finite)
    {v τ : Finset ι} (hvc : v.card = 1) (hτc : τ.card = d + 1) (hne : v ≠ τ)
    (hcrit : ∀ σ, V.IsCritical σ ↔ σ = v ∨ σ = τ) :
    K.outBoundary ℤ d (V.criticalChain hgrad hfin ℤ d τ) = 0 := by
  classical
  let _ := hne
  rcases d with _ | _ | q
  · rw [AbstractSimplicialComplex.outBoundary_zero, LinearMap.zero_apply]
  · rw [AbstractSimplicialComplex.outBoundary_succ]
    have hfin_cell : Finite (K.RealizationCell 0) :=
      FormanVectorField.finite_realizationCell_of_finite hfin 0
    let _ : Fintype {c : K.RealizationCell 0 // V.IsCritical c.1.1} := Fintype.ofFinite _
    have hvK : v ∈ K := ((hcrit v).mpr (Or.inl rfl)).1
    have hτ : V.IsCritical τ := (hcrit τ).mpr (Or.inr rfl)
    let cv : K.RealizationCell 0 := ⟨⟨v, hvK⟩, hvc⟩
    have hbd := FormanVectorField.boundary_criticalChain V hgrad hfin ℤ (q := 0) hτ
    rw [finsum_eq_sum_of_fintype, Fintype.sum_eq_single ⟨cv, (hcrit v).mpr (Or.inl rfl)⟩
      (fun σ hne ↦ False.elim (hne (Subtype.ext (AbstractSimplicialComplex.RealizationCell.ext (by
        rcases (hcrit σ.1.1.1).mp σ.2 with hσv | hστ
        · exact hσv
        · have hc1 := σ.1.2; rw [hστ, hτc] at hc1; omega)))))] at hbd
    dsimp only [cv] at hbd
    rw [criticalChain_zero_eq_single hgrad hfin hvK hvc] at hbd
    set c : ℤ := ∑ᶠ P : {P : V.VTrajectory 1 // P.init = τ},
      P.1.weight ℤ * K.incidence ℤ P.1.term v
    have haug := DFunLike.congr_fun
      (OrderedSimplicialChain.augmentation_comp_boundary (K := K) ℤ)
      (V.criticalChain hgrad hfin ℤ 1 τ)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at haug
    rw [hbd, map_zsmul, Finsupp.linearCombination_single] at haug
    simp only [smul_eq_mul, mul_one] at haug
    rw [hbd, haug, zero_smul]
  · rw [AbstractSimplicialComplex.outBoundary_succ]
    have hτ : V.IsCritical τ := (hcrit τ).mpr (Or.inr rfl)
    rw [FormanVectorField.boundary_criticalChain V hgrad hfin ℤ (q := q + 1) hτ]
    have hempty : IsEmpty {c : K.RealizationCell (q + 1) // V.IsCritical c.1.1} := ⟨fun σ ↦ by
      rcases (hcrit σ.1.1.1).mp σ.2 with hσv | hστ
      · have hc := σ.1.2; rw [hσv, hvc] at hc; omega
      · have hc := σ.1.2; rw [hστ, hτc] at hc; omega⟩
    exact finsum_of_isEmpty _

/-- **Theorem (`A2`, critical-chain form, `1 ≤ d`)**: on a finite closed strong `d`-pseudomanifold
(`1 ≤ d`) with a gradient discrete vector field having exactly one `0`-critical simplex `v` and
one `d`-critical simplex `τ`, the top critical chain `τ⃗^(V)` is an integral fundamental
`d`-chain of `K`. -/
theorem criticalChain_isFundamentalChain {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d)
    (hp : K.IsPseudomanifold d) (hc : K.IsClosedWeakPseudomanifold d)
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad : V.IsGradient) (hfin : K.faces.Finite)
    {v τ : Finset ι} (hvc : v.card = 1) (hτc : τ.card = d + 1) (hne : v ≠ τ)
    (hcrit : ∀ σ, V.IsCritical σ ↔ σ = v ∨ σ = τ) :
    K.IsFundamentalChain d (V.criticalChain hgrad hfin ℤ d τ) := by
  have hcyc : K.outBoundary ℤ d (V.criticalChain hgrad hfin ℤ d τ) = 0 :=
    boundary_criticalChain_top_eq_zero hgrad hfin hvc hτc hne hcrit
  have hτcrit : V.IsCritical τ := (hcrit τ).mpr (Or.inr rfl)
  let cτ : K.RealizationCell d := ⟨⟨τ, hτcrit.1⟩, hτc⟩
  have hself : V.criticalChain hgrad hfin ℤ d τ cτ = 1 :=
    ob2_13_iv_criticalChain hgrad hfin hτcrit hτc
  refine (AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero_of_coeff hd hc
    (fun σ ↦ ?_)).mpr hcyc
  have habs := abs_coeff_eq_of_isPseudomanifold_of_cycle hd hp hc
    (V.criticalChain hgrad hfin ℤ d τ) hcyc σ cτ
  rw [hself] at habs
  exact abs_eq (by decide : (0 : ℤ) ≤ 1) |>.mp (habs.trans (by decide))

/-- **Theorem (`A2`)**: every combinatorial `d`-sphere (`d : ℕ`) is an orientable
`d`-pseudomanifold over `ℤ`. -/
theorem IsFormanSphere.isOrientablePseudomanifold {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hS : IsFormanSphere K d) :
    K.IsOrientablePseudomanifold d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨v, τ, hvc, hτc, hne, hfaces⟩ := hS.card_zero_simplices_eq_two
    have hvK : v ∈ K := by change v ∈ K.faces; rw [hfaces]; exact Set.mem_insert _ _
    have hτK : τ ∈ K := by
      change τ ∈ K.faces; rw [hfaces]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    let cv : K.RealizationCell 0 := ⟨⟨v, hvK⟩, hvc⟩
    let cτ : K.RealizationCell 0 := ⟨⟨τ, hτK⟩, hτc⟩
    have hcne : cv ≠ cτ := fun h ↦ hne (congrArg (fun x : K.RealizationCell 0 ↦ x.1.1) h)
    let c : OrderedSimplicialChain K ℤ 0 := Finsupp.single cv 1 - Finsupp.single cτ 1
    refine AbstractSimplicialComplex.isOrientablePseudomanifold_iff.mpr
      ⟨hS.isPseudomanifold.isWeakPseudomanifold, hS.finite_faces, c, ?_⟩
    refine AbstractSimplicialComplex.isFundamentalChain_iff.mpr ⟨fun σ ↦ ?_, fun ρ _ ↦ ?_⟩
    · have hmem : σ.1.1 ∈ K.faces := σ.1.2
      rw [hfaces, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with hσv | hστ
      · have hσ : σ = cv := AbstractSimplicialComplex.RealizationCell.ext hσv
        subst hσ
        left
        simp [c, Finsupp.sub_apply, hcne]
      · have hσ : σ = cτ := AbstractSimplicialComplex.RealizationCell.ext hστ
        subst hσ
        right
        simp [c, Finsupp.sub_apply, hcne.symm]
    · rw [AbstractSimplicialComplex.outBoundary_zero, LinearMap.zero_apply, Finsupp.zero_apply]
  · obtain ⟨V, hgrad, v, τ, hvc, hτc, hne, hcrit⟩ := (isFormanSphere_iff.mp hS).2.2.2
    refine AbstractSimplicialComplex.isOrientablePseudomanifold_iff.mpr
      ⟨hS.isPseudomanifold.isWeakPseudomanifold, hS.finite_faces,
        V.criticalChain hgrad hS.finite_faces ℤ d τ,
        criticalChain_isFundamentalChain hd hS.isPseudomanifold hS.isClosedWeakPseudomanifold
          hgrad hS.finite_faces hvc hτc hne hcrit⟩

/-- **Proposition (`A3`)**: any two fundamental `d`-chains on a closed strong `d`-pseudomanifold
(`1 ≤ d`) agree up to sign (`c₁ = c₂ ∨ c₁ = -c₂`). -/
theorem eq_or_neg_of_isFundamentalChain {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d)
    (hp : K.IsPseudomanifold d) (hc : K.IsClosedWeakPseudomanifold d)
    [Nonempty (K.RealizationCell d)]
    {c₁ c₂ : OrderedSimplicialChain K ℤ d}
    (h₁ : K.IsFundamentalChain d c₁) (h₂ : K.IsFundamentalChain d c₂) :
    c₁ = c₂ ∨ c₁ = -c₂ := by
  obtain ⟨σ₀⟩ := ‹Nonempty (K.RealizationCell d)›
  obtain ⟨hcoeff₁, hcyc₁⟩ :=
    (AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero hd hc).mp h₁
  obtain ⟨hcoeff₂, hcyc₂⟩ :=
    (AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero hd hc).mp h₂
  rcases hcoeff₁ σ₀ with h1 | h1 <;> rcases hcoeff₂ σ₀ with h2 | h2
  · left
    ext σ
    have habs := abs_coeff_eq_of_isPseudomanifold_of_cycle hd hp hc (c₁ - c₂)
      (by rw [map_sub, hcyc₁, hcyc₂, sub_self]) σ σ₀
    simp only [Finsupp.sub_apply, h1, h2, sub_self, abs_zero, abs_eq_zero, sub_eq_zero] at habs
    exact habs
  · right
    ext σ
    have habs := abs_coeff_eq_of_isPseudomanifold_of_cycle hd hp hc (c₁ + c₂)
      (by rw [map_add, hcyc₁, hcyc₂, add_zero]) σ σ₀
    simp only [Finsupp.add_apply, h1, h2, add_neg_cancel, abs_zero, abs_eq_zero,
      add_eq_zero_iff_eq_neg] at habs
    exact habs
  · right
    ext σ
    have habs := abs_coeff_eq_of_isPseudomanifold_of_cycle hd hp hc (c₁ + c₂)
      (by rw [map_add, hcyc₁, hcyc₂, add_zero]) σ σ₀
    simp only [Finsupp.add_apply, h1, h2, neg_add_cancel, abs_zero, abs_eq_zero,
      add_eq_zero_iff_eq_neg] at habs
    exact habs
  · left
    ext σ
    have habs := abs_coeff_eq_of_isPseudomanifold_of_cycle hd hp hc (c₁ - c₂)
      (by rw [map_sub, hcyc₁, hcyc₂, sub_self]) σ σ₀
    simp only [Finsupp.sub_apply, h1, h2, sub_self, abs_zero, abs_eq_zero, sub_eq_zero] at habs
    exact habs

/-- **Theorem (`A4`)**: on a closed strong `d`-pseudomanifold (`1 ≤ d`), every integral `d`-cycle
`η` is a unique integer multiple of any fundamental `d`-chain `c`. -/
theorem cycle_eq_smul_isFundamentalChain {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d)
    (hp : K.IsPseudomanifold d) (hc : K.IsClosedWeakPseudomanifold d)
    [Nonempty (K.RealizationCell d)]
    {c η : OrderedSimplicialChain K ℤ d}
    (hfun : K.IsFundamentalChain d c) (hcyc : K.outBoundary ℤ d η = 0) :
    ∃! k : ℤ, η = k • c := by
  obtain ⟨σ₀⟩ := ‹Nonempty (K.RealizationCell d)›
  obtain ⟨hcoeff, hccyc⟩ :=
    (AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero hd hc).mp hfun
  let k : ℤ := c σ₀ * η σ₀
  refine ⟨k, ?_, fun k' hk' ↦ ?_⟩
  · have hc0_sq : c σ₀ * c σ₀ = 1 := by
      rcases hcoeff σ₀ with h | h <;> simp [h]
    have hdiff_cyc : K.outBoundary ℤ d (η - k • c) = 0 := by
      rw [map_sub, map_zsmul, hcyc, hccyc, smul_zero, sub_zero]
    have hdiff_at : (η - k • c) σ₀ = 0 := by
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, k]
      calc η σ₀ - c σ₀ * η σ₀ * c σ₀
          = η σ₀ - (c σ₀ * c σ₀) * η σ₀ := by ring
        _ = η σ₀ - 1 * η σ₀ := by rw [hc0_sq]
        _ = 0 := by ring
    ext σ
    have habs := abs_coeff_eq_of_isPseudomanifold_of_cycle hd hp hc (η - k • c)
      hdiff_cyc σ σ₀
    rw [hdiff_at, abs_zero, abs_eq_zero] at habs
    exact sub_eq_zero.mp habs
  · have hval := congrArg (fun x : OrderedSimplicialChain K ℤ d ↦ x σ₀) hk'
    simp only [Finsupp.smul_apply, smul_eq_mul] at hval
    rcases hcoeff σ₀ with h | h
    · rw [h, mul_one] at hval; simp [k, h, hval]
    · rw [h, mul_neg_one] at hval; simp [k, h, hval]

end Orientability

section Degree

private theorem outBoundary_chainMap_eq_zero {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d)
    (φ : ∀ q, OrderedSimplicialChain K ℤ q →ₗ[ℤ] OrderedSimplicialChain K ℤ q)
    (hcomm : ∀ q, OrderedSimplicialChain.boundary ℤ q ∘ₗ φ (q + 1) =
      φ q ∘ₗ OrderedSimplicialChain.boundary ℤ q)
    {z : OrderedSimplicialChain K ℤ d} (hz : K.outBoundary ℤ d z = 0) :
    K.outBoundary ℤ d (φ d z) = 0 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [AbstractSimplicialComplex.outBoundary_succ] at hz ⊢
  have h := DFunLike.congr_fun (hcomm q) z
  simp only [LinearMap.comp_apply] at h
  rw [h, hz, map_zero]

/-- **Combinatorial degree of a chain map** on a combinatorial `d`-sphere (`1 ≤ d`): the unique
integer `m` such that `φ d c = m • c` for every fundamental `d`-chain `c` of `K`. -/
noncomputable def chainMapDegree {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d) (hS : IsFormanSphere K d)
    (φ : ∀ q, OrderedSimplicialChain K ℤ q →ₗ[ℤ] OrderedSimplicialChain K ℤ q)
    (hcomm : ∀ q, OrderedSimplicialChain.boundary ℤ q ∘ₗ φ (q + 1) =
      φ q ∘ₗ OrderedSimplicialChain.boundary ℤ q) : ℤ :=
  let hEx : ∃ c : OrderedSimplicialChain K ℤ d, K.IsFundamentalChain d c :=
    (AbstractSimplicialComplex.isOrientablePseudomanifold_iff.mp
      hS.isOrientablePseudomanifold).2.2
  let c₀ := Classical.choose hEx
  have hc₀ : K.IsFundamentalChain d c₀ := Classical.choose_spec hEx
  have hcyc : K.outBoundary ℤ d c₀ = 0 :=
    ((AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero hd
      hS.isClosedWeakPseudomanifold).mp hc₀).2
  let _ : Nonempty (K.RealizationCell d) := hS.nonempty_realizationCell
  (cycle_eq_smul_isFundamentalChain hd hS.isPseudomanifold hS.isClosedWeakPseudomanifold
    hc₀ (outBoundary_chainMap_eq_zero hd φ hcomm hcyc)).choose

/-- Specification of `chainMapDegree`: for every fundamental `d`-chain `c` of `K`,
`φ d c = chainMapDegree hd hS φ hcomm • c`. -/
theorem chainMapDegree_spec {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d) (hS : IsFormanSphere K d)
    (φ : ∀ q, OrderedSimplicialChain K ℤ q →ₗ[ℤ] OrderedSimplicialChain K ℤ q)
    (hcomm : ∀ q, OrderedSimplicialChain.boundary ℤ q ∘ₗ φ (q + 1) =
      φ q ∘ₗ OrderedSimplicialChain.boundary ℤ q)
    {c : OrderedSimplicialChain K ℤ d} (hc : K.IsFundamentalChain d c) :
    φ d c = chainMapDegree hd hS φ hcomm • c := by
  let hEx : ∃ c' : OrderedSimplicialChain K ℤ d, K.IsFundamentalChain d c' :=
    (AbstractSimplicialComplex.isOrientablePseudomanifold_iff.mp
      hS.isOrientablePseudomanifold).2.2
  let c₀ := Classical.choose hEx
  have hc₀ : K.IsFundamentalChain d c₀ := Classical.choose_spec hEx
  have hcyc : K.outBoundary ℤ d c₀ = 0 :=
    ((AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero hd
      hS.isClosedWeakPseudomanifold).mp hc₀).2
  let _ : Nonempty (K.RealizationCell d) := hS.nonempty_realizationCell
  have hc₀_eq : φ d c₀ = chainMapDegree hd hS φ hcomm • c₀ :=
    (cycle_eq_smul_isFundamentalChain hd hS.isPseudomanifold hS.isClosedWeakPseudomanifold
      hc₀ (outBoundary_chainMap_eq_zero hd φ hcomm hcyc)).choose_spec.1
  rcases eq_or_neg_of_isFundamentalChain hd hS.isPseudomanifold hS.isClosedWeakPseudomanifold
      hc hc₀ with rfl | rfl
  · exact hc₀_eq
  · rw [map_neg, hc₀_eq, smul_neg]

/-- **Theorem (`A5`, well-definedness of degree)**: if `c` is any fundamental `d`-chain of `K`
(`1 ≤ d`) and `φ d c = m • c`, then `m = chainMapDegree hd hS φ hcomm`. -/
theorem eq_chainMapDegree_of_isFundamentalChain {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d) (hS : IsFormanSphere K d)
    (φ : ∀ q, OrderedSimplicialChain K ℤ q →ₗ[ℤ] OrderedSimplicialChain K ℤ q)
    (hcomm : ∀ q, OrderedSimplicialChain.boundary ℤ q ∘ₗ φ (q + 1) =
      φ q ∘ₗ OrderedSimplicialChain.boundary ℤ q)
    {c : OrderedSimplicialChain K ℤ d} (hc : K.IsFundamentalChain d c)
    {m : ℤ} (hm : φ d c = m • c) :
    m = chainMapDegree hd hS φ hcomm := by
  let _ : Nonempty (K.RealizationCell d) := hS.nonempty_realizationCell
  have hcyc : K.outBoundary ℤ d c = 0 :=
    ((AbstractSimplicialComplex.isFundamentalChain_iff_outBoundary_eq_zero hd
      hS.isClosedWeakPseudomanifold).mp hc).2
  obtain ⟨_, _, huniq⟩ := cycle_eq_smul_isFundamentalChain hd hS.isPseudomanifold
    hS.isClosedWeakPseudomanifold hc (outBoundary_chainMap_eq_zero hd φ hcomm hcyc)
  exact (huniq m hm).trans (huniq _ (chainMapDegree_spec hd hS φ hcomm hc)).symm

/-- Any chain map `φ` on a combinatorial `d`-sphere (`1 ≤ d`) acts on every `d`-cycle `z` as
scalar multiplication by `chainMapDegree hd hS φ hcomm`. -/
theorem chainMapDegree_apply_cycle {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d) (hS : IsFormanSphere K d)
    (φ : ∀ q, OrderedSimplicialChain K ℤ q →ₗ[ℤ] OrderedSimplicialChain K ℤ q)
    (hcomm : ∀ q, OrderedSimplicialChain.boundary ℤ q ∘ₗ φ (q + 1) =
      φ q ∘ₗ OrderedSimplicialChain.boundary ℤ q)
    {z : OrderedSimplicialChain K ℤ d} (hz : K.outBoundary ℤ d z = 0) :
    φ d z = chainMapDegree hd hS φ hcomm • z := by
  obtain ⟨c, hc⟩ := (AbstractSimplicialComplex.isOrientablePseudomanifold_iff.mp
    hS.isOrientablePseudomanifold).2.2
  let _ : Nonempty (K.RealizationCell d) := hS.nonempty_realizationCell
  obtain ⟨k, rfl, _⟩ := cycle_eq_smul_isFundamentalChain hd hS.isPseudomanifold
    hS.isClosedWeakPseudomanifold hc hz
  rw [map_zsmul, chainMapDegree_spec hd hS φ hcomm hc, smul_comm]

/-- If a chain map `φ` kills a nonzero `d`-cycle `z` on a combinatorial `d`-sphere (`1 ≤ d`),
then its degree is `0`. -/
theorem chainMapDegree_eq_zero_of_cycle_ne_zero_map_eq_zero {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d) (hS : IsFormanSphere K d)
    (φ : ∀ q, OrderedSimplicialChain K ℤ q →ₗ[ℤ] OrderedSimplicialChain K ℤ q)
    (hcomm : ∀ q, OrderedSimplicialChain.boundary ℤ q ∘ₗ φ (q + 1) =
      φ q ∘ₗ OrderedSimplicialChain.boundary ℤ q)
    {z : OrderedSimplicialChain K ℤ d} (hne : z ≠ 0) (hz : K.outBoundary ℤ d z = 0)
    (hzero : φ d z = 0) :
    chainMapDegree hd hS φ hcomm = 0 := by
  have hdeg := chainMapDegree_apply_cycle hd hS φ hcomm hz
  rw [hzero] at hdeg
  exact (smul_eq_zero.mp hdeg.symm).resolve_right hne

end Degree

section ConeLemma

universe v

/-- The canonical simplicial inclusion `K → K.cone` sending each vertex `x` to `Sum.inl x`. -/
def coneInlMap {ι : Type*} {d : DecidableEq (ι ⊕ PUnit.{v + 1})}
    (K : AbstractSimplicialComplex ι) :
    @SimplicialMap ι (ι ⊕ PUnit.{v + 1}) d
      K.toPreAbstractSimplicialComplex K.cone.toPreAbstractSimplicialComplex where
  toFun := Sum.inl
  map_face' σ hσ := by
    have hmem : σ ∈ K := hσ
    have hcone := AbstractSimplicialComplex.map_inl_mem_cone hmem
    have heq : @Finset.image ι (ι ⊕ PUnit.{v + 1}) d Sum.inl σ =
        σ.map Function.Embedding.inl := by
      ext y; simp [Finset.mem_image, Finset.mem_map]
    rw [heq]
    exact hcone

/-- Unapplied function equality for `coneInlMap`. -/
theorem coe_coneInlMap {ι : Type*} {d : DecidableEq (ι ⊕ PUnit.{v + 1})}
    (K : AbstractSimplicialComplex ι) :
    ⇑(coneInlMap.{v, _} (d := d) K) = Sum.inl := by rfl

/-- Evaluation of `coneInlMap`. -/
@[simp]
theorem coneInlMap_apply {ι : Type*} {d : DecidableEq (ι ⊕ PUnit.{v + 1})}
    (K : AbstractSimplicialComplex ι) (x : ι) :
    coneInlMap.{v, _} (d := d) K x = Sum.inl x := by rfl

/-- The cone homotopy operator `C_q(K; ℤ) → C_{q+1}(K.cone; ℤ)` sending each `q`-cell `σ` with
increasing vertex tuple `(v₀, …, v_q)` to the `(q + 1)`-tuple chain `(x, v₀, …, v_q)` in `K.cone`,
where `x = Sum.inr PUnit.unit` is the cone apex. -/
noncomputable def coneChain {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (q : ℕ) :
    let _ : LinearOrder (ι ⊕ PUnit.{v + 1}) := sumLinearOrder inferInstance inferInstance;
    OrderedSimplicialChain K ℤ q →ₗ[ℤ] OrderedSimplicialChain K.cone ℤ (q + 1) :=
  let _ : LinearOrder (ι ⊕ PUnit.{v + 1}) := sumLinearOrder inferInstance inferInstance
  Finsupp.linearCombination ℤ fun σ : K.RealizationCell q ↦
    OrderedSimplicialChain.tupleChain ℤ
      (Fin.cons (Sum.inr PUnit.unit) (Sum.inl ∘ σ.vertexEmbedding))

/-- Definitional equation for `coneChain`. -/
theorem coneChain_def {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (q : ℕ) :
    coneChain.{v, _} K q =
      (let _ : LinearOrder (ι ⊕ PUnit.{v + 1}) := sumLinearOrder inferInstance inferInstance;
      Finsupp.linearCombination ℤ fun σ : K.RealizationCell q ↦
        OrderedSimplicialChain.tupleChain ℤ
          (Fin.cons (Sum.inr PUnit.unit) (Sum.inl ∘ σ.vertexEmbedding))) := by
  rfl

/-- Evaluation of `coneChain` on a single cell multiple. -/
@[simp]
theorem coneChain_single {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (q : ℕ) (σ : K.RealizationCell q) (r : ℤ) :
    let _ : LinearOrder (ι ⊕ PUnit.{v + 1}) := sumLinearOrder inferInstance inferInstance;
    coneChain.{v, _} K q (Finsupp.single σ r) =
      r • OrderedSimplicialChain.tupleChain ℤ
        (Fin.cons (Sum.inr PUnit.unit) (Sum.inl ∘ σ.vertexEmbedding)) :=
  Finsupp.linearCombination_single ℤ r σ

private theorem image_coneCons_mem_cone {ι : Type*} [LinearOrder ι]
    {d : DecidableEq (ι ⊕ PUnit.{v + 1})}
    {K : AbstractSimplicialComplex ι} {q : ℕ} (σ : K.RealizationCell q) :
    @Finset.image (Fin ((q + 1) + 1)) (ι ⊕ PUnit.{v + 1}) d
      (Fin.cons (Sum.inr PUnit.unit) (Sum.inl ∘ σ.vertexEmbedding)) Finset.univ ∈ K.cone := by
  have heq :
      @Finset.image (Fin ((q + 1) + 1)) (ι ⊕ PUnit.{v + 1}) d
        (Fin.cons (Sum.inr PUnit.unit) (Sum.inl ∘ σ.vertexEmbedding)) Finset.univ =
        σ.1.1.disjSum ({PUnit.unit} : Finset PUnit.{v + 1}) := by
    ext y
    rcases y with x | ⟨⟨⟩⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.inl_mem_disjSum,
        ← σ.image_vertexEmbedding]
      rw [Fin.exists_fin_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
      refine ⟨?_, fun ⟨i, hi⟩ ↦ Or.inr ⟨i, congrArg Sum.inl hi⟩⟩
      rintro (h | ⟨i, h⟩)
      · cases h
      · exact ⟨i, Sum.inl.inj h⟩
    · simp [Finset.mem_image, Fin.exists_fin_succ]
  rw [heq]
  exact AbstractSimplicialComplex.disjSum_singleton_mem_cone σ.1.2

private theorem coneCons_comp_succAbove_zero {ι : Type*} {n : ℕ}
    (g : Fin (n + 1) → ι) :
    (Fin.cons (Sum.inr (PUnit.unit : PUnit.{v + 1})) (Sum.inl ∘ g)) ∘
        (0 : Fin (n + 2)).succAbove =
      Sum.inl ∘ g := by
  ext i
  simp [Fin.succAbove_zero]

private theorem coneCons_comp_succAbove_succ {ι : Type*} {n : ℕ}
    (g : Fin (n + 2) → ι) (k : Fin (n + 2)) :
    (Fin.cons (Sum.inr (PUnit.unit : PUnit.{v + 1})) (Sum.inl ∘ g)) ∘ k.succ.succAbove =
      Fin.cons (Sum.inr (PUnit.unit : PUnit.{v + 1})) (Sum.inl ∘ (g ∘ k.succAbove)) := by
  ext i
  induction i using Fin.cases with
  | zero => simp
  | succ j => simp [Fin.succ_succAbove_succ]

/-- Cone homotopy identity: for every `d' : ℕ` and every `(d' + 1)`-chain `z` on `K`,
`∂_{d'+1}(coneChain z) = inl_#(z) - coneChain(∂_{d'} z)`. -/
theorem boundary_coneChain {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (d' : ℕ)
    (z : OrderedSimplicialChain K ℤ (d' + 1)) :
    let _ : LinearOrder (ι ⊕ PUnit.{v + 1}) := sumLinearOrder inferInstance inferInstance;
    OrderedSimplicialChain.boundary ℤ (d' + 1) (coneChain.{v, _} K (d' + 1) z) =
      OrderedSimplicialChain.map ℤ (coneInlMap.{v, _} K) (d' + 1) z -
        coneChain.{v, _} K d' (OrderedSimplicialChain.boundary ℤ d' z) := by
  intro _
  let _ : LinearOrder (ι ⊕ PUnit.{v + 1}) := sumLinearOrder inferInstance inferInstance
  have hlin :
      OrderedSimplicialChain.boundary ℤ (d' + 1) ∘ₗ coneChain.{v, _} K (d' + 1) =
        OrderedSimplicialChain.map ℤ (coneInlMap.{v, _} K) (d' + 1) -
          coneChain.{v, _} K d' ∘ₗ OrderedSimplicialChain.boundary ℤ d' := by
    apply Finsupp.lhom_ext'
    intro σ
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, Finsupp.lsingle_apply,
      coneChain_single, one_smul, OrderedSimplicialChain.map_single]
    let g : Fin ((d' + 1) + 2) → ι ⊕ PUnit.{v + 1} :=
      Fin.cons (Sum.inr PUnit.unit) (Sum.inl ∘ σ.vertexEmbedding)
    have hg : @Finset.image _ _ LinearOrder.toDecidableEq g Finset.univ ∈ K.cone :=
      image_coneCons_mem_cone.{v, _} (d := LinearOrder.toDecidableEq) σ
    rw [OrderedSimplicialChain.boundary_tupleChain (K := K.cone) (R := ℤ) (n := d' + 1) hg,
      Fin.sum_univ_succ]
    have hhead :
        (-1 : ℤ) ^ ((0 : Fin (d' + 3)) : ℕ) •
            OrderedSimplicialChain.tupleChain (K := K.cone) ℤ
              (g ∘ (0 : Fin (d' + 3)).succAbove) =
          OrderedSimplicialChain.tupleChain (K := K.cone) ℤ
            (coneInlMap.{v, _} (d := LinearOrder.toDecidableEq) K ∘ σ.vertexEmbedding) := by
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_smul]
      rw [coneCons_comp_succAbove_zero, coe_coneInlMap]
    have htail :
        (∑ k : Fin (d' + 2),
            (-1 : ℤ) ^ ((k.succ : Fin (d' + 3)) : ℕ) •
              OrderedSimplicialChain.tupleChain (K := K.cone) ℤ (g ∘ k.succ.succAbove)) =
          -coneChain.{v, _} K d' (OrderedSimplicialChain.boundary ℤ d' (Finsupp.single σ 1)) := by
      rw [OrderedSimplicialChain.boundary_single, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_zsmul, coneChain_single, smul_smul, mul_one, ← neg_smul]
      congr 1
      · rw [Fin.val_succ, pow_succ', neg_one_mul]
      · simp only [g]
        rw [coneCons_comp_succAbove_succ,
          ← AbstractSimplicialComplex.RealizationCell.vertexEmbedding_face]
    rw [hhead, htail, sub_eq_add_neg]
  exact LinearMap.congr_fun hlin z

private theorem map_comp_coneInl {ι κ : Type*}
    [LinearOrder ι] [LinearOrder (ι ⊕ PUnit.{v + 1})] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {T : AbstractSimplicialComplex κ}
    (ψ : SimplicialMap K.cone.toPreAbstractSimplicialComplex T.toPreAbstractSimplicialComplex)
    (n : ℕ) :
    OrderedSimplicialChain.map ℤ (ψ.comp (coneInlMap.{v, _} K)) n =
      OrderedSimplicialChain.map ℤ ψ n ∘ₗ
        OrderedSimplicialChain.map ℤ (coneInlMap.{v, _} K) n := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  have himg : @Finset.image _ _ LinearOrder.toDecidableEq
      ((Sum.inl : ι → ι ⊕ PUnit.{v + 1}) ∘ c.vertexEmbedding) Finset.univ ∈ K.cone := by
    have heq : @Finset.image _ _ LinearOrder.toDecidableEq
        ((Sum.inl : ι → ι ⊕ PUnit.{v + 1}) ∘ c.vertexEmbedding) Finset.univ =
        c.1.1.map Function.Embedding.inl := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
        Function.comp_apply, Function.Embedding.inl_apply]
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨c.vertexEmbedding a, ?_, rfl⟩
        rw [← c.image_vertexEmbedding]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
      · rintro ⟨x, hx, rfl⟩
        rw [← c.image_vertexEmbedding, Finset.mem_image] at hx
        obtain ⟨a, _, rfl⟩ := hx
        exact ⟨a, rfl⟩
    rw [heq]
    exact AbstractSimplicialComplex.map_inl_mem_cone c.1.2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, OrderedSimplicialChain.map_single,
    one_smul, SimplicialMap.coe_comp, coe_coneInlMap]
  exact (OrderedSimplicialChain.map_tupleChain ψ himg).symm

/-- **Lemma (`A6`, cone lemma)**: if `T` has dimension at most `d` (`1 ≤ d`), `ψ : K.cone → T` is
any simplicial map, and `c` is an integral `d`-cycle on `K`, then `(ψ ∘ inl)_#(c) = 0`. -/
theorem cone_map_cycle_eq_zero {ι κ : Type*}
    [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {T : AbstractSimplicialComplex κ} {d : ℕ}
    (hd : 1 ≤ d) (hTdim : ∀ τ ∈ T, τ.card ≤ d + 1)
    (ψ : SimplicialMap K.cone.toPreAbstractSimplicialComplex T.toPreAbstractSimplicialComplex)
    {c : OrderedSimplicialChain K ℤ d} (hcyc : K.outBoundary ℤ d c = 0) :
    OrderedSimplicialChain.map ℤ (ψ.comp (coneInlMap.{v, _} K)) d c = 0 := by
  let _ : LinearOrder (ι ⊕ PUnit.{v + 1}) := sumLinearOrder inferInstance inferInstance
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [AbstractSimplicialComplex.outBoundary_succ] at hcyc
  have hcone :
      OrderedSimplicialChain.boundary ℤ (d' + 1) (coneChain.{v, _} K (d' + 1) c) =
        OrderedSimplicialChain.map ℤ (coneInlMap.{v, _} K) (d' + 1) c -
          coneChain.{v, _} K d' (OrderedSimplicialChain.boundary ℤ d' c) :=
    boundary_coneChain.{v, _} K d' c
  rw [hcyc, map_zero, sub_zero] at hcone
  have hcomp := LinearMap.congr_fun (map_comp_coneInl.{v, _, _} ψ (d' + 1)) c
  rw [LinearMap.comp_apply] at hcomp
  rw [hcomp, ← hcone]
  have hcomm := LinearMap.congr_fun (OrderedSimplicialChain.boundary_comp_map ψ (d' + 1))
    (coneChain.{v, _} K (d' + 1) c)
  simp only [LinearMap.comp_apply] at hcomm
  rw [← hcomm]
  have hempty : IsEmpty (T.RealizationCell (d' + 2)) := ⟨fun τ ↦ by
    have hle := hTdim τ.1.1 τ.1.2
    have hcard := τ.2
    omega⟩
  have hzero : OrderedSimplicialChain.map ℤ ψ (d' + 2) (coneChain.{v, _} K (d' + 1) c) = 0 :=
    Subsingleton.elim _ 0
  rw [hzero, map_zero]

end ConeLemma

end Papers.arxiv_2511_10319
