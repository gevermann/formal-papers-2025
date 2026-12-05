module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Fauvet, Frédéric Menous, David
   Sauzin, "Explicit linearization of multi-dimensional germs and vector fields through Ecalle's
   tree expansions", arXiv:2507.13216, https://arxiv.org/abs/2507.13216v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13216.VanishingCuts
public import Papers.arxiv_2507_13216.TreeExpansions
import all Papers.arxiv_2507_13216.Defs
import all Papers.arxiv_2507_13216.TreeDefs
import all Papers.arxiv_2507_13216.TreePosets

/-!
# Formal Linearization via Separative Armoulds `S^•(q)` and `\tilde{S}^•(λ)`

This module formalizes §3.5–§3.6 of `arXiv:2507.13216`: separativity and explicit vertex-product
representations of the linearizing armoulds `NForest.armouldDiff` (`S^•(q)`) and
`NForest.armouldVF` (`\tilde{S}^•(λ)`), vanishing of the coarmould `D_F(a)` off `ℱ^+(𝒩)`
(`propnullDcFplus`) and restriction of tree expansions to `ℱ^+(𝒩)` and `NV(𝒩)`
(`eqrestrictedseries`), and the formal linearization theorems with uniqueness for non-resonant
diffeomorphisms (`thmformaldiffeonu`) and vector fields (`thmformalfieldnu`). All proofs use
standard Lean axioms only.

## Main declarations

- `isSeparative_armouldDiff`, `isSeparative_armouldVF`: separativity of `S^•(q)` and
  `\tilde{S}^•(λ)` (`§3.5`).
- `prodDiff_eq_prod_vertex`, `prodVF_eq_prod_vertex`, `armouldDiff_singleton_eq`,
  `armouldVF_singleton_eq`, `mul_armouldDiff_singleton_attach`,
  `mul_armouldVF_singleton_attach`: vertex-product formulas and attachment recurrences
  (`DefSbulqnu`).
- `propnullDcFplus`, `treeExpansion_eq_tsum_nonVanishing`, `treeExpansion_eq_tsum_fPlus`,
  `coeff_treeExpansion_eq_sum_nonVanishing`, `coeff_treeExpansion_eq_sum_fPlus`: vanishing off
  `ℱ^+(𝒩)` and restricted series (`eqrestrictedseries`).
- `formalLinearDiff`, `formalLinearDiff_mem_ker`, `formalLinearDiff_compAlgHom`,
  `formalLinearDiff_eq_tsum`, `thmformaldiffeonu`, `thmformaldiffeonu_op`,
  `thmformaldiffeonu_unique`: formal diffeomorphism linearization and uniqueness
  (`thmformaldiffeonu`).
- `formalLinearVF`, `formalLinearVF_mem_ker`, `formalLinearVF_compAlgHom`,
  `formalLinearVF_eq_tsum`, `thmformalfieldnu`, `thmformalfieldnu_op`,
  `thmformalfieldnu_unique`: formal vector-field linearization and uniqueness
  (`thmformalfieldnu`).

## Source correspondence

Compiled source: `FMS_ArbolinMulti_2025_07_17.tex`.

- §3.5 (`\label{DefSbulqnu}`, `L2779–2856`): `isSeparative_armouldDiff`, `isSeparative_armouldVF`,
  `prodDiff_eq_prod_vertex`, `prodVF_eq_prod_vertex`, `armouldDiff_singleton_eq`,
  `armouldVF_singleton_eq`.
- §3.6 (`\label{propnullDcFplus}`, `L2876–2938`, `L3233`):
  `propnullDcFplus`, `treeExpansion_eq_tsum_nonVanishing`, `treeExpansion_eq_tsum_fPlus`.
- §3.6 (`\label{thmformaldiffeonu}`, `L2946–2976`, `L3028–3123`):
  `formalLinearDiff`, `thmformaldiffeonu`, `thmformaldiffeonu_op`, `thmformaldiffeonu_unique`.
- §3.6 (`\label{thmformalfieldnu}`, `L2978–3008`, `L3125–3205`):
  `formalLinearVF`, `thmformalfieldnu`, `thmformalfieldnu_op`, `thmformalfieldnu_unique`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2507_13216

public section

open scoped MvPowerSeries.WithPiTopology

/-! ### Private bridge lemmas for `TreeDefs` definitions -/

private lemma armouldDiff_eq {ν : ℕ} (q : Fin ν → ℂ) (F : NForest ν) :
    NForest.armouldDiff q F =
      by classical exact if NForest.FPlus F then (F.trees.map fun T ↦ T.1.prodDiff q).prod else 0 :=
  rfl

private lemma armouldVF_eq {ν : ℕ} (lam : Fin ν → ℂ) (F : NForest ν) :
    NForest.armouldVF lam F =
      by classical exact if NForest.FPlus F then (F.trees.map fun T ↦ T.1.prodVF lam).prod else 0 :=
  rfl

private lemma attach_val {ν : ℕ} (n : NIndex ν) (F : NForest ν) :
    (NTree.attach n F).1 = .node n (F.sortedTrees.map Subtype.val) :=
  rfl

private lemma prodDiff_node {ν : ℕ} (q : Fin ν → ℂ) (n : NIndex ν) (cs : List (RawTree ν)) :
    RawTree.prodDiff q (.node n cs) =
      (cPowZ q (RawTree.weight (.node n cs)) - 1)⁻¹ * (cs.map (RawTree.prodDiff q)).prod :=
  RawTree.prodDiff_node q n cs

private lemma prodVF_node {ν : ℕ} (lam : Fin ν → ℂ) (n : NIndex ν) (cs : List (RawTree ν)) :
    RawTree.prodVF lam (.node n cs) =
      (cDotZ lam (RawTree.weight (.node n cs)))⁻¹ * (cs.map (RawTree.prodVF lam)).prod :=
  RawTree.prodVF_node lam n cs

/-! ### Separativity and vertex-product formulas (§3.5) -/

/-- Separativity of the diffeomorphism linearizing armould `S^•(q)` (`§3.5`). -/
theorem isSeparative_armouldDiff {ν : ℕ} (q : Fin ν → ℂ) :
    IsSeparative (NForest.armouldDiff q) := by
  classical
  rw [isSeparative_def]
  refine ⟨NForest.armouldDiff_one q, fun F₁ F₂ ↦ ?_⟩
  simp only [armouldDiff_eq, NForest.fPlus_mul, NForest.trees_mul, Multiset.map_add,
    Multiset.prod_add]
  by_cases h₁ : NForest.FPlus F₁ <;> by_cases h₂ : NForest.FPlus F₂ <;> simp [h₁, h₂]

/-- Separativity of the vector-field linearizing armould `\tilde{S}^•(λ)` (`§3.5`). -/
theorem isSeparative_armouldVF {ν : ℕ} (lam : Fin ν → ℂ) :
    IsSeparative (NForest.armouldVF lam) := by
  classical
  rw [isSeparative_def]
  refine ⟨NForest.armouldVF_one lam, fun F₁ F₂ ↦ ?_⟩
  simp only [armouldVF_eq, NForest.fPlus_mul, NForest.trees_mul, Multiset.map_add,
    Multiset.prod_add]
  by_cases h₁ : NForest.FPlus F₁ <;> by_cases h₂ : NForest.FPlus F₂ <;> simp [h₁, h₂]

private lemma list_prod_map_eq_fin_prod {α β : Type*} [CommMonoid β] (l : List α) (f : α → β) :
    (l.map f).prod = ∏ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.prod_cons, ih]
    exact (Fin.prod_univ_succ fun i : Fin (a :: as).length ↦ f (a :: as)[i]).symm

private lemma prod_rawTree_eq_prod_vertex {ν : ℕ} (f : (Fin ν → ℤ) → ℂ) (g : RawTree ν → ℂ)
    (hg : ∀ n cs, g (.node n cs) = f (RawTree.weight (.node n cs)) * (cs.map g).prod)
    (T : NTree ν) :
    g T.1 = ∏ σ : NTree.Vertex T, f (NTree.subtreeWeight σ) := by
  have hT : T.1 = .node T.rootLabel (T.children.sortedTrees.map Subtype.val) := by
    have := congrArg Subtype.val (NTree.attach_rootLabel_children T)
    rw [attach_val] at this
    exact this.symm
  have hlhs : g T.1 = f T.weight *
      ∏ i : Fin T.children.sortedTrees.length, g (T.children.sortedTrees[i]).1 := by
    conv_lhs => rw [hT, hg]
    rw [← hT, List.map_map, list_prod_map_eq_fin_prod]
    rfl
  rw [hlhs]
  symm
  rw [Fintype.prod_equiv (NTree.vertexEquiv T) _
    (fun x ↦ f (NTree.subtreeWeight ((NTree.vertexEquiv T).symm x))) (fun _ ↦ by simp)]
  rw [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_sigma]
  have hroot : (NTree.vertexEquiv T).symm (Sum.inl ()) = T.rootVertex :=
    (NTree.vertexEquiv T).injective (by simp)
  rw [hroot, NTree.subtreeWeight_rootVertex]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hlt : T.children.sortedTrees[i].size < T.size := NTree.size_sortedChild_lt T i
  have hcongr :
      (∏ w : NTree.Vertex T.children.sortedTrees[i],
        f (NTree.subtreeWeight ((NTree.vertexEquiv T).symm (Sum.inr ⟨i, w⟩)))) =
      ∏ w : NTree.Vertex T.children.sortedTrees[i], f (NTree.subtreeWeight w) :=
    Finset.prod_congr rfl fun w _ ↦ by
      simp only [NTree.subtreeWeight_def, NTree.vertexSubtree_vertexEquiv_inr]
  rw [hcongr]
  exact (prod_rawTree_eq_prod_vertex f g hg T.children.sortedTrees[i]).symm
termination_by T.size
decreasing_by exact NTree.size_sortedChild_lt T i

/-- Identification of `T.1.prodDiff q` with the explicit product over `NTree.Vertex T`
(`DefSbulqnu`, `eqdefSFq`). -/
theorem prodDiff_eq_prod_vertex {ν : ℕ} (q : Fin ν → ℂ) (T : NTree ν) :
    T.1.prodDiff q = ∏ σ : NTree.Vertex T, (cPowZ q (NTree.subtreeWeight σ) - 1)⁻¹ :=
  prod_rawTree_eq_prod_vertex (fun w ↦ (cPowZ q w - 1)⁻¹) (RawTree.prodDiff q)
    (prodDiff_node q) T

/-- Identification of `T.1.prodVF lam` with the explicit product over `NTree.Vertex T`
(`DefSbulqnu`, `eqdeftiSFla`). -/
theorem prodVF_eq_prod_vertex {ν : ℕ} (lam : Fin ν → ℂ) (T : NTree ν) :
    T.1.prodVF lam = ∏ σ : NTree.Vertex T, (cDotZ lam (NTree.subtreeWeight σ))⁻¹ :=
  prod_rawTree_eq_prod_vertex (fun w ↦ (cDotZ lam w)⁻¹) (RawTree.prodVF lam)
    (prodVF_node lam) T

/-- Explicit vertex-product formula for `S^T(q)` on `T ∈ ℱ^+(𝒩)` (`eqdefSFq`). -/
theorem armouldDiff_singleton_eq {ν : ℕ} (q : Fin ν → ℂ) {T : NTree ν}
    (hT : NForest.FPlus (NForest.singleton T)) :
    NForest.armouldDiff q (NForest.singleton T) =
      ∏ σ : NTree.Vertex T, (cPowZ q (NTree.subtreeWeight σ) - 1)⁻¹ := by
  classical
  simp [armouldDiff_eq, hT, prodDiff_eq_prod_vertex]

/-- Explicit vertex-product formula for `\tilde{S}^T(λ)` on `T ∈ ℱ^+(𝒩)` (`eqdeftiSFla`). -/
theorem armouldVF_singleton_eq {ν : ℕ} (lam : Fin ν → ℂ) {T : NTree ν}
    (hT : NForest.FPlus (NForest.singleton T)) :
    NForest.armouldVF lam (NForest.singleton T) =
      ∏ σ : NTree.Vertex T, (cDotZ lam (NTree.subtreeWeight σ))⁻¹ := by
  classical
  simp [armouldVF_eq, hT, prodVF_eq_prod_vertex]

/-- Recurrence `(q^{‖n ↶ F‖} - 1) S^{n ↶ F}(q) = S^F(q)` for `n ↶ F ∈ ℱ^+(𝒩)` (`§3.6`). -/
theorem mul_armouldDiff_singleton_attach {ν : ℕ} {q : Fin ν → ℂ} (hq : IsNonResonantDiff q)
    (n : NIndex ν) (F : NForest ν)
    (hF : NForest.FPlus (NForest.singleton (NTree.attach n F))) :
    (cPowZ q (NTree.attach n F).weight - 1) *
        NForest.armouldDiff q (NForest.singleton (NTree.attach n F)) =
      NForest.armouldDiff q F := by
  classical
  have ⟨hFp, hnonlin⟩ := NForest.fPlus_singleton_attach.mp hF
  have hw : (NTree.attach n F).weight = (n : Fin ν → ℤ) + F.weight := NForest.weight_attach n F
  have hne : cPowZ q (NTree.attach n F).weight - 1 ≠ 0 := by
    rw [hw]
    exact sub_ne_zero.mpr
      ((isNonResonantDiff_iff_cPowZ.mp hq).2 ⟨(n : Fin ν → ℤ) + F.weight, hnonlin⟩)
  simp only [armouldDiff_eq, hF, hFp, ↓reduceIte, NForest.trees_singleton,
    Multiset.map_singleton, Multiset.prod_singleton]
  have hprod : (NTree.attach n F).1.prodDiff q =
      (cPowZ q (NTree.attach n F).weight - 1)⁻¹ *
        (F.trees.map fun T ↦ T.1.prodDiff q).prod := by
    rw [attach_val, prodDiff_node]
    congr 1
    rw [List.map_map, ← F.multiset_sortedTrees]
    rfl
  rw [hprod, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Recurrence `(λ · ‖n ↶ F‖) \tilde{S}^{n ↶ F}(λ) = \tilde{S}^F(λ)` for `n ↶ F ∈ ℱ^+(𝒩)`
(`§3.6`). -/
theorem mul_armouldVF_singleton_attach {ν : ℕ} {lam : Fin ν → ℂ} (hlam : IsNonResonantVF lam)
    (n : NIndex ν) (F : NForest ν)
    (hF : NForest.FPlus (NForest.singleton (NTree.attach n F))) :
    cDotZ lam (NTree.attach n F).weight *
        NForest.armouldVF lam (NForest.singleton (NTree.attach n F)) =
      NForest.armouldVF lam F := by
  classical
  have ⟨hFp, hnonlin⟩ := NForest.fPlus_singleton_attach.mp hF
  have hw : (NTree.attach n F).weight = (n : Fin ν → ℤ) + F.weight := NForest.weight_attach n F
  have hne : cDotZ lam (NTree.attach n F).weight ≠ 0 := by
    rw [hw]
    exact (isNonResonantVF_iff_cDotZ.mp hlam) ⟨(n : Fin ν → ℤ) + F.weight, hnonlin⟩
  simp only [armouldVF_eq, hF, hFp, ↓reduceIte, NForest.trees_singleton,
    Multiset.map_singleton, Multiset.prod_singleton]
  have hprod : (NTree.attach n F).1.prodVF lam =
      (cDotZ lam (NTree.attach n F).weight)⁻¹ *
        (F.trees.map fun T ↦ T.1.prodVF lam).prod := by
    rw [attach_val, prodVF_node]
    congr 1
    rw [List.map_map, ← F.multiset_sortedTrees]
    rfl
  rw [hprod, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-! ### Vanishing off `ℱ^+(𝒩)` and restricted tree expansions (`propnullDcFplus`) -/

/-- Every coarmould operator `D_F(a)` vanishes when `F ∉ ℱ^+(𝒩)` (`propnullDcFplus`). -/
theorem propnullDcFplus {ν : ℕ} (a : NonlinPart ν) {F : NForest ν} (hF : ¬ NForest.FPlus F) :
    NForest.coarmould a F = 0 := by
  have hnv : ¬ NForest.NonVanishingForest F := fun h ↦ hF (nonVanishingForest_subset_fPlus h)
  rw [NForest.nonVanishingForest_def, not_not, NForest.isUnivVanishing_def] at hnv
  exact hnv a

/-- Restriction of a tree expansion to non-vanishing forests `NV(𝒩)` (`eqrestrictedseries`). -/
theorem treeExpansion_eq_tsum_nonVanishing {ν : ℕ} (a : NonlinPart ν) (A : NForest ν → ℂ)
    (φ : FormalSeries ν) :
    treeExpansion a A φ =
      ∑' F : { F : NForest ν // NForest.NonVanishingForest F },
        A F.1 • NForest.coarmould a F.1 φ := by
  rw [treeExpansion_apply]
  symm
  refine tsum_subtype_eq_of_support_subset
    (f := fun F : NForest ν ↦ A F • NForest.coarmould a F φ)
    (s := { F : NForest ν | NForest.NonVanishingForest F }) ?_
  intro F hF
  by_contra hnv
  rw [Set.mem_ofPred_eq, NForest.nonVanishingForest_def, not_not,
    NForest.isUnivVanishing_def] at hnv
  exact hF (by simp [hnv a])

/-- Restriction of a tree expansion to `ℱ^+(𝒩)` (`eqrestrictedseries`). -/
theorem treeExpansion_eq_tsum_fPlus {ν : ℕ} (a : NonlinPart ν) (A : NForest ν → ℂ)
    (φ : FormalSeries ν) :
    treeExpansion a A φ =
      ∑' F : { F : NForest ν // NForest.FPlus F }, A F.1 • NForest.coarmould a F.1 φ := by
  rw [treeExpansion_apply]
  symm
  refine tsum_subtype_eq_of_support_subset
    (f := fun F : NForest ν ↦ A F • NForest.coarmould a F φ)
    (s := { F : NForest ν | NForest.FPlus F }) ?_
  intro F hF
  by_contra hFp
  rw [Set.mem_ofPred_eq] at hFp
  exact hF (by simp [propnullDcFplus a hFp])

/-- Finite-sum coefficient formula for `treeExpansion` restricted to `NV(𝒩)`. -/
theorem coeff_treeExpansion_eq_sum_nonVanishing {ν : ℕ} (a : NonlinPart ν) (A : NForest ν → ℂ)
    (φ : FormalSeries ν) (e : Fin ν →₀ ℕ) :
    MvPowerSeries.coeff e (treeExpansion a A φ) =
      ∑ F ∈ @Finset.filter (NForest ν) NForest.NonVanishingForest (Classical.decPred _)
          (NForest.finite_nForest_absWeight_le e.degree).toFinset,
        A F * MvPowerSeries.coeff e (NForest.coarmould a F φ) := by
  classical
  rw [coeff_treeExpansion_eq_sum]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun F hF hnot ↦ ?_
  have hnv : ¬ NForest.NonVanishingForest F := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hF, h⟩)
  rw [NForest.nonVanishingForest_def, not_not, NForest.isUnivVanishing_def] at hnv
  simp [hnv a]

/-- Finite-sum coefficient formula for `treeExpansion` restricted to `ℱ^+(𝒩)`. -/
theorem coeff_treeExpansion_eq_sum_fPlus {ν : ℕ} (a : NonlinPart ν) (A : NForest ν → ℂ)
    (φ : FormalSeries ν) (e : Fin ν →₀ ℕ) :
    MvPowerSeries.coeff e (treeExpansion a A φ) =
      ∑ F ∈ @Finset.filter (NForest ν) NForest.FPlus (Classical.decPred _)
          (NForest.finite_nForest_absWeight_le e.degree).toFinset,
        A F * MvPowerSeries.coeff e (NForest.coarmould a F φ) := by
  classical
  rw [coeff_treeExpansion_eq_sum]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun F hF hnot ↦ ?_
  have hFp : ¬ NForest.FPlus F := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hF, h⟩)
  simp [propnullDcFplus a hFp]

/-! ### Private auxiliary lemmas for attachment, homogeneity, and uniqueness -/

private lemma singleton_injective {ν : ℕ} : Function.Injective (NForest.singleton (ν := ν)) :=
  fun _ _ h ↦ by
    have ht := congrArg NForest.trees h
    rw [NForest.trees_singleton, NForest.trees_singleton] at ht
    exact Multiset.singleton_inj.mp ht

private lemma coeff_coarmouldTree_X_eq_zero_of_lt {ν : ℕ} (a : NonlinPart ν) (T : NTree ν)
    (i : Fin ν) {e : Fin ν →₀ ℕ} (hgt : e.degree < (NForest.singleton T).absWeight) :
    MvPowerSeries.coeff e (NForest.coarmouldTree a T (MvPowerSeries.X i)) = 0 := by
  have hge := coarmould_order_ge a (NForest.singleton T) (MvPowerSeries.X i)
  rw [NForest.coarmould_singleton] at hge
  have hlt : (e.degree : ℕ∞) < ((NForest.singleton T).absWeight : ℕ∞) := Nat.cast_lt.mpr hgt
  exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (lt_of_lt_of_le hlt le_add_self) hge)

private lemma summable_nonlinPart {ν : ℕ} (a : NonlinPart ν) (i : Fin ν) :
    Summable fun n : NIndex ν ↦
      a.aCoeff i n • MvPowerSeries.monomial (n.shiftNat i) (1 : ℂ) := by
  have h1 := (treeExpansion_summable a (fun _ ↦ 1) (MvPowerSeries.X i)).comp_injective
    (fun (n₁ n₂ : NIndex ν) (h : NForest.singleton (NTree.bambooTree n₁ []) =
        NForest.singleton (NTree.bambooTree n₂ [])) ↦ by
      simpa [NTree.bambooTree_nil] using congrArg NTree.rootLabel (singleton_injective h))
  refine h1.congr fun n ↦ ?_
  simpa [Function.comp_def] using coarmould_bamboo_one_X a n i

private lemma tsum_nonlinPart_eq {ν : ℕ} (a : NonlinPart ν) (i : Fin ν) :
    (∑' n : NIndex ν, a.aCoeff i n • MvPowerSeries.monomial (n.shiftNat i) (1 : ℂ)) = a i := by
  classical
  refine MvPowerSeries.ext fun e ↦ ?_
  have hmap : HasSum
      (fun n : NIndex ν ↦
        a.aCoeff i n * MvPowerSeries.coeff e (MvPowerSeries.monomial (n.shiftNat i) 1))
      (MvPowerSeries.coeff e
        (∑' n : NIndex ν, a.aCoeff i n • MvPowerSeries.monomial (n.shiftNat i) (1 : ℂ))) := by
    simpa [Function.comp_def, map_smul, smul_eq_mul] using
      (summable_nonlinPart a i).hasSum.map (MvPowerSeries.coeff (R := ℂ) e).toAddMonoidHom
        (MvPowerSeries.WithPiTopology.continuous_coeff ℂ e)
  rw [← hmap.tsum_eq]
  by_cases h2 : 2 ≤ e.degree
  · let n₀ := NIndex.ofNatSub e i h2
    rw [tsum_eq_single n₀]
    · simp [n₀]
    · intro n hne
      rw [MvPowerSeries.coeff_monomial]
      by_cases hnn : n.isShiftNonneg i
      · have hne' : e ≠ n.shiftNat i := fun h ↦
          hne (by subst h; exact (NIndex.ofNatSub_shiftNat hnn).symm)
        simp [hne']
      · rw [a.aCoeff_eq_zero_of_not_nonneg i n hnn, zero_mul]
  · rw [a.coeff_eq_zero_of_degree_le_one i (by omega)]
    refine (tsum_congr fun n ↦ ?_).trans tsum_zero
    rw [MvPowerSeries.coeff_monomial]
    by_cases hnn : n.isShiftNonneg i
    · have hge := NIndex.two_le_degree_shiftNat hnn
      have hne : e ≠ n.shiftNat i := fun h ↦ by subst h; omega
      simp [hne]
    · rw [a.aCoeff_eq_zero_of_not_nonneg i n hnn, zero_mul]

private lemma coarmouldTree_attach_X {ν : ℕ} (a : NonlinPart ν) (n : NIndex ν) (F : NForest ν)
    (i : Fin ν) :
    NForest.coarmouldTree a (NTree.attach n F) (MvPowerSeries.X i) =
      NForest.coarmould a F (a.aCoeff i n • MvPowerSeries.monomial (n.shiftNat i) 1) := by
  rw [← NForest.coarmould_singleton, NForest.coarmould_attach]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, Algebra.lsmul_apply, smul_eq_mul,
    Derivation.coeFn_coe, MvPowerSeries.pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma finite_nTree_absWeight_le {ν : ℕ} (W : ℕ) :
    Set.Finite { T : NTree ν | (NForest.singleton T).absWeight ≤ W } :=
  (NForest.finite_nForest_absWeight_le (ν := ν) W).preimage singleton_injective.injOn

private lemma finite_nIndex_absWeight_le {ν : ℕ} (W : ℕ) :
    Set.Finite { n : NIndex ν | n.absWeight ≤ W } := by
  have hinj : Function.Injective (fun n : NIndex ν ↦ NForest.singleton (NTree.attach n 1)) :=
    fun _ _ h ↦ by
      simpa [NTree.rootLabel_attach] using congrArg NTree.rootLabel (singleton_injective h)
  refine (NForest.finite_nForest_absWeight_le (ν := ν) W).preimage hinj.injOn |>.subset ?_
  intro n hn
  change (NForest.singleton (NTree.attach n 1)).absWeight ≤ W
  simpa [NForest.absWeight_attach] using hn

private lemma coeff_treeExpansion_X_eq_sum_trees {ν : ℕ} (a : NonlinPart ν) (A : NForest ν → ℂ)
    (hA1 : A 1 = 1) (i : Fin ν) (e : Fin ν →₀ ℕ) :
    MvPowerSeries.coeff e (treeExpansion a A (MvPowerSeries.X i)) =
      MvPowerSeries.coeff e (MvPowerSeries.X i) +
        ∑ T ∈ (finite_nTree_absWeight_le (ν := ν) e.degree).toFinset,
          A (NForest.singleton T) *
            MvPowerSeries.coeff e (NForest.coarmouldTree a T (MvPowerSeries.X i)) := by
  rw [treeExpansion_X_eq_sum_trees a hA1 i, map_add]
  congr 1
  have hsumT : Summable fun T : NTree ν ↦
      A (NForest.singleton T) • NForest.coarmouldTree a T (MvPowerSeries.X i) := by
    simpa [Function.comp_def, NForest.coarmould_singleton] using
      (treeExpansion_summable a A (MvPowerSeries.X i)).comp_injective singleton_injective
  have hmap : HasSum
      (fun T : NTree ν ↦
        A (NForest.singleton T) *
          MvPowerSeries.coeff e (NForest.coarmouldTree a T (MvPowerSeries.X i)))
      (MvPowerSeries.coeff e
        (∑' T : NTree ν,
          A (NForest.singleton T) • NForest.coarmouldTree a T (MvPowerSeries.X i))) := by
    simpa [Function.comp_def, map_smul, smul_eq_mul] using
      hsumT.hasSum.map (MvPowerSeries.coeff (R := ℂ) e).toAddMonoidHom
        (MvPowerSeries.WithPiTopology.continuous_coeff ℂ e)
  rw [← hmap.tsum_eq]
  refine tsum_eq_sum fun T hT ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hT
  rw [coeff_coarmouldTree_X_eq_zero_of_lt a T i hT, mul_zero]

private lemma coeff_treeExpansion_nonlinPart_eq_sum {ν : ℕ} (a : NonlinPart ν) (A : NForest ν → ℂ)
    (i : Fin ν) (e : Fin ν →₀ ℕ) :
    MvPowerSeries.coeff e (treeExpansion a A (a i)) =
      ∑ T ∈ (finite_nTree_absWeight_le (ν := ν) e.degree).toFinset,
        A T.children *
          MvPowerSeries.coeff e (NForest.coarmouldTree a T (MvPowerSeries.X i)) := by
  let SF := (NForest.finite_nForest_absWeight_le (ν := ν) e.degree).toFinset
  let SN := (finite_nIndex_absWeight_le (ν := ν) e.degree).toFinset
  let ST := (finite_nTree_absWeight_le (ν := ν) e.degree).toFinset
  rw [coeff_treeExpansion_eq_sum]
  have hterm : ∀ F ∈ SF,
      MvPowerSeries.coeff e (NForest.coarmould a F (a i)) =
        ∑ n ∈ SN, MvPowerSeries.coeff e
          (NForest.coarmouldTree a (NTree.attach n F) (MvPowerSeries.X i)) := by
    intro F _
    have hhas : HasSum
        (fun n : NIndex ν ↦
          NForest.coarmould a F (a.aCoeff i n • MvPowerSeries.monomial (n.shiftNat i) (1 : ℂ)))
        (NForest.coarmould a F (a i)) := by
      rw [← tsum_nonlinPart_eq a i]
      exact (summable_nonlinPart a i).hasSum.map (NForest.coarmould a F).toAddMonoidHom
        (coarmould_continuous a F)
    have hmap : HasSum
        (fun n : NIndex ν ↦
          MvPowerSeries.coeff e (NForest.coarmouldTree a (NTree.attach n F) (MvPowerSeries.X i)))
        (MvPowerSeries.coeff e (NForest.coarmould a F (a i))) := by
      simpa [Function.comp_def, coarmouldTree_attach_X] using
        hhas.map (MvPowerSeries.coeff (R := ℂ) e).toAddMonoidHom
          (MvPowerSeries.WithPiTopology.continuous_coeff ℂ e)
    rw [← hmap.tsum_eq]
    refine tsum_eq_sum fun n hn ↦ ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hn
    exact coeff_coarmouldTree_X_eq_zero_of_lt a (NTree.attach n F) i
      (by rw [NForest.absWeight_attach]; omega)
  calc
    ∑ F ∈ SF, A F * MvPowerSeries.coeff e (NForest.coarmould a F (a i))
        = ∑ F ∈ SF, ∑ n ∈ SN,
            A F * MvPowerSeries.coeff e
              (NForest.coarmouldTree a (NTree.attach n F) (MvPowerSeries.X i)) :=
          Finset.sum_congr rfl fun F hF ↦ by rw [hterm F hF, Finset.mul_sum]
    _ = ∑ p ∈ SF ×ˢ SN,
          A p.1 * MvPowerSeries.coeff e
            (NForest.coarmouldTree a (NTree.attach p.2 p.1) (MvPowerSeries.X i)) := by
          rw [Finset.sum_product]
    _ = ∑ p ∈ (SF ×ˢ SN).filter (fun p ↦ (NForest.singleton (NTree.attach p.2 p.1)).absWeight ≤
            e.degree),
          A p.1 * MvPowerSeries.coeff e
            (NForest.coarmouldTree a (NTree.attach p.2 p.1) (MvPowerSeries.X i)) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
          have hgt : e.degree < (NForest.singleton (NTree.attach p.2 p.1)).absWeight := by
            by_contra hle; push Not at hle
            exact hnot (Finset.mem_filter.mpr ⟨hp, hle⟩)
          rw [coeff_coarmouldTree_X_eq_zero_of_lt a (NTree.attach p.2 p.1) i hgt, mul_zero]
    _ = ∑ T ∈ ST, A T.children *
          MvPowerSeries.coeff e (NForest.coarmouldTree a T (MvPowerSeries.X i)) := by
          refine Finset.sum_bij (fun p _ ↦ NTree.attach p.2 p.1) ?_ ?_ ?_ ?_
          · intro p hp
            exact (Set.Finite.mem_toFinset _).mpr (Finset.mem_filter.mp hp).2
          · intro p₁ _ p₂ _ heq
            have hr := congrArg NTree.rootLabel heq
            have hc := congrArg NTree.children heq
            simp only [NTree.rootLabel_attach, NTree.children_attach] at hr hc
            exact Prod.ext hc hr
          · intro T hT
            have hTw : (NForest.singleton T).absWeight ≤ e.degree :=
              (Set.Finite.mem_toFinset _).mp hT
            have hTw' : T.rootLabel.absWeight + T.children.absWeight ≤ e.degree := by
              have h1 := NForest.absWeight_attach T.rootLabel T.children
              rw [NTree.attach_rootLabel_children] at h1
              omega
            refine ⟨(T.children, T.rootLabel), ?_, NTree.attach_rootLabel_children T⟩
            simp only [Finset.mem_filter, Finset.mem_product, SF, SN, Set.Finite.mem_toFinset,
              Set.mem_ofPred_eq, NTree.attach_rootLabel_children]
            exact ⟨⟨by omega, by omega⟩, hTw⟩
          · intro p _; simp only [NTree.children_attach]

private lemma prod_diagLinearFamily_pow {ν : ℕ} (q : Fin ν → ℂ) (d : Fin ν →₀ ℕ) :
    (d.prod fun j k ↦ (diagLinearFamily q j) ^ k) =
      MvPowerSeries.monomial d (cPowZ q (natToIntVec d)) := by
  have hprod : (d.prod fun j k ↦ (diagLinearFamily q j) ^ k) =
      MvPowerSeries.monomial d (d.prod fun j k ↦ q j ^ k) := by
    induction d using Finsupp.induction with
    | zero => simp [MvPowerSeries.monomial_zero_eq_C]
    | single_add j k f hj hk ih =>
      rw [Finsupp.prod_add_index (fun _ _ ↦ pow_zero _) (fun _ _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_add_index (fun _ _ ↦ pow_zero _) (fun _ _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (h := fun x n ↦ (diagLinearFamily q x) ^ n) (pow_zero _),
        Finsupp.prod_single_index (h := fun x n ↦ q x ^ n) (pow_zero _), ih]
      have hpow : (diagLinearFamily q j) ^ k =
          MvPowerSeries.monomial (Finsupp.single j k) (q j ^ k) := by
        clear hk
        induction k with
        | zero => simp [MvPowerSeries.monomial_zero_eq_C]
        | succ n ihn =>
          rw [pow_succ, ihn, diagLinearFamily_apply, MvPowerSeries.X_def,
            ← MvPowerSeries.smul_eq_C_mul, ← map_smul, smul_eq_mul, mul_one,
            MvPowerSeries.monomial_mul_monomial, ← Finsupp.single_add, pow_succ]
      rw [hpow, MvPowerSeries.monomial_mul_monomial]
  rw [hprod, cPowZ_natToIntVec, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]

private lemma coeff_diagCompOp {ν : ℕ} {q : Fin ν → ℂ} (hq : ∀ i, q i ≠ 0)
    (φ : FormalSeries ν) (e : Fin ν →₀ ℕ) :
    MvPowerSeries.coeff e (diagCompOp hq φ) =
      cPowZ q (natToIntVec e) * MvPowerSeries.coeff e φ := by
  have hsub : MvPowerSeries.HasSubst (diagLinearFamily q) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by simp [diagLinearFamily_apply]
  rw [diagCompOp_apply, MvPowerSeries.coeff_subst hsub]
  simp_rw [prod_diagLinearFamily_pow, MvPowerSeries.coeff_monomial, smul_eq_mul]
  rw [finsum_eq_single _ e]
  · simp [mul_comm]
  · intro d hd; simp [hd.symm]

private lemma coeff_linearDiagDeriv {ν : ℕ} (lam : Fin ν → ℂ) (φ : FormalSeries ν)
    (e : Fin ν →₀ ℕ) :
    MvPowerSeries.coeff e (linearDiagDeriv lam φ) =
      cDotZ lam (natToIntVec e) * MvPowerSeries.coeff e φ := by
  rw [linearDiagDeriv_apply, map_sum, cDotZ_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, MvPowerSeries.coeff_C_mul, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
  split_ifs with hj
  · have hpos : 1 ≤ e j := by simpa using hj j
    have hsub : e - Finsupp.single j 1 + Finsupp.single j 1 = e := by
      ext k
      by_cases hkj : k = j
      · subst hkj; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp [Ne.symm hkj]
    rw [one_mul, MvPowerSeries.coeff_pderiv, hsub, natToIntVec_apply, Int.cast_natCast, mul_assoc]
    congr 1
    have hcast : ((e - Finsupp.single j 1 : Fin ν →₀ ℕ) j : ℂ) + 1 = (e j : ℂ) := by
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      exact_mod_cast Nat.sub_add_cancel hpos
    rw [hcast, mul_comm]
  · have h0 : e j = 0 := by
      by_contra hne; apply hj; intro k
      by_cases hkj : k = j
      · subst hkj; simp; omega
      · simp [Ne.symm hkj]
    simp [natToIntVec_apply, h0]

private lemma natToIntVec_eq_of_isMultiHomogeneous_X {ν : ℕ} {D : FormalOp ν} {n : Fin ν → ℤ}
    (hD : IsMultiHomogeneous D n) {i : Fin ν} {e : Fin ν →₀ ℕ}
    (hne : MvPowerSeries.coeff e (D (MvPowerSeries.X i)) ≠ 0) :
    natToIntVec e = basisVec ν i + n := by
  rcases hD (Finsupp.single i 1) with ⟨c, hc⟩
  rw [MvPowerSeries.X_def, hc] at hne
  split_ifs at hne with hnn
  · rw [MvPowerSeries.coeff_monomial] at hne
    split_ifs at hne with heq
    · subst heq
      ext j
      rw [natToIntVec_apply, shiftExponent_apply_of_nonneg hnn, Pi.add_apply, basisVec_apply]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    · exact absurd rfl hne
  · exact absurd (map_zero _) hne

private lemma two_le_order_sub_of_mem_ker {ν : ℕ} {h₁ h₂ : MvPowerSeries.CoordAuto (Fin ν) ℂ}
    (hk₁ : h₁ ∈ MvPowerSeries.CoordAuto.jacobianHom.ker)
    (hk₂ : h₂ ∈ MvPowerSeries.CoordAuto.jacobianHom.ker) (i : Fin ν) :
    (2 : ℕ∞) ≤ (h₁ i - h₂ i).order := by
  refine MvPowerSeries.nat_le_order (n := 2) fun d hd ↦ ?_
  rw [map_sub, sub_eq_zero]
  have h1 := (MvPowerSeries.CoordAuto.mem_ker_jacobianHom_iff h₁).mp hk₁
  have h2 := (MvPowerSeries.CoordAuto.mem_ker_jacobianHom_iff h₂).mp hk₂
  rcases Nat.eq_zero_or_pos d.degree with h0 | hpos
  · obtain rfl := (Finsupp.degree_eq_zero_iff d).mp h0
    simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h₁.constantCoeff_apply,
      h₂.constantCoeff_apply]
  · have hmem : d ∈ Set.range (fun j : Fin ν ↦ Finsupp.single j 1) := by
      rw [Finsupp.range_single_one]; exact le_antisymm (Nat.lt_succ_iff.mp hd) hpos
    rcases hmem with ⟨j, rfl⟩
    have hj1 := congr_fun (congr_fun h1 i) j
    have hj2 := congr_fun (congr_fun h2 i) j
    rw [MvPowerSeries.originJacobian_eq_coeff_single] at hj1 hj2
    exact hj1.trans hj2.symm

private lemma eq_of_coeff_recurrence {ν : ℕ} (a : NonlinPart ν)
    {h h₀ : MvPowerSeries.CoordAuto (Fin ν) ℂ}
    (hk : h ∈ MvPowerSeries.CoordAuto.jacobianHom.ker)
    (hk₀ : h₀ ∈ MvPowerSeries.CoordAuto.jacobianHom.ker)
    (c : Fin ν → (Fin ν →₀ ℕ) → ℂ) (μ : Fin ν → ℂ)
    (hcne : ∀ i m, 2 ≤ m.degree → c i m ≠ 0)
    (hrec : ∀ i m, c i m * MvPowerSeries.coeff m (h i - h₀ i) =
      μ i * MvPowerSeries.coeff m
        (compAlgHom h h.constantCoeff_apply (a i) -
          compAlgHom h₀ h₀.constantCoeff_apply (a i))) :
    h = h₀ := by
  have hord : ∀ d : ℕ, ∀ i : Fin ν, (d : ℕ∞) ≤ (h i - h₀ i).order := by
    intro d
    induction d with
    | zero => intro i; simp
    | succ d ih =>
      by_cases hd : d < 2
      · intro i
        exact le_trans (by exact_mod_cast (by omega : d + 1 ≤ 2))
          (two_le_order_sub_of_mem_ker hk hk₀ i)
      · intro i
        have hlip := MvPowerSeries.le_order_subst_sub_subst (k := 2) (n := d) (a.order_ge_two i)
          (MvPowerSeries.hasSubst_of_constantCoeff_zero h.constantCoeff_apply)
          (MvPowerSeries.hasSubst_of_constantCoeff_zero h₀.constantCoeff_apply)
          h.constantCoeff_apply h₀.constantCoeff_apply ih
        have hlip' : ((d + 1 : ℕ) : ℕ∞) ≤
            (compAlgHom h h.constantCoeff_apply (a i) -
              compAlgHom h₀ h₀.constantCoeff_apply (a i)).order := by
          simpa [compAlgHom_apply, show d + 2 - 1 = d + 1 by omega] using hlip
        refine MvPowerSeries.nat_le_order fun m hm ↦ ?_
        by_cases hmd : m.degree < d
        · exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hmd) (ih i))
        · have haeq : MvPowerSeries.coeff m
              (compAlgHom h h.constantCoeff_apply (a i) -
                compAlgHom h₀ h₀.constantCoeff_apply (a i)) = 0 :=
            MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hm) hlip')
          have hc := hrec i m
          rw [haeq, mul_zero] at hc
          exact (mul_eq_zero.mp hc).resolve_left (hcne i m (by omega))
  rw [MvPowerSeries.CoordAuto.coe_ext_iff]
  intro i
  refine sub_eq_zero.mp ?_
  rw [← MvPowerSeries.order_eq_top_iff]
  by_contra hne
  have hfin : ((h i - h₀ i).order.toNat : ℕ∞) = (h i - h₀ i).order :=
    MvPowerSeries.ne_zero_iff_order_finite.mp fun hf0 ↦
      hne (by rw [hf0, MvPowerSeries.order_zero])
  exact absurd (Nat.cast_le.mp ((hord ((h i - h₀ i).order.toNat + 1) i).trans_eq hfin.symm))
    (by omega)

/-! ### Formal linearization of diffeomorphisms (`thmformaldiffeonu`) -/

/-- Explicit formal linearizing diffeomorphism `h` for `R_q ∘ (id + a)` (`thmformaldiffeonu`). -/
noncomputable def formalLinearDiff {ν : ℕ} (a : NonlinPart ν) (q : Fin ν → ℂ) :
    MvPowerSeries.CoordAuto (Fin ν) ℂ :=
  treeExpansionCoordAuto a (NForest.armouldDiff q) (isSeparative_armouldDiff q)

@[simp]
theorem formalLinearDiff_apply {ν : ℕ} (a : NonlinPart ν) (q : Fin ν → ℂ) (i : Fin ν) :
    formalLinearDiff a q i = treeExpansion a (NForest.armouldDiff q) (MvPowerSeries.X i) :=
  treeExpansionCoordAuto_apply a (NForest.armouldDiff q) (isSeparative_armouldDiff q) i

/-- `formalLinearDiff a q` is tangent to the identity (`∈ \tilde{\mathscr{G}}_{ν, id}`). -/
theorem formalLinearDiff_mem_ker {ν : ℕ} (a : NonlinPart ν) (q : Fin ν → ℂ) :
    formalLinearDiff a q ∈ MvPowerSeries.CoordAuto.jacobianHom.ker :=
  treeExpansionCoordAuto_mem_ker a (NForest.armouldDiff q) (isSeparative_armouldDiff q)

/-- Composition operator identity `C_h = ∑ S^•(q) D_•(a)` (`thmformaldiffeonu`). -/
theorem formalLinearDiff_compAlgHom {ν : ℕ} (a : NonlinPart ν) (q : Fin ν → ℂ) :
    (compAlgHom (formalLinearDiff a q) (formalLinearDiff a q).constantCoeff_apply).toLinearMap =
      treeExpansion a (NForest.armouldDiff q) :=
  (prop_arex_separative a (isSeparative_armouldDiff q)).symm

/-- Explicit tree-series expansion of `formalLinearDiff a q` (`eqdefhievalcontr`). -/
theorem formalLinearDiff_eq_tsum {ν : ℕ} (a : NonlinPart ν) (q : Fin ν → ℂ) (i : Fin ν) :
    formalLinearDiff a q i =
      MvPowerSeries.X i +
        ∑' T : NTree ν,
          (@ite ℂ (NForest.FPlus (NForest.singleton T)) (Classical.propDecidable _)
            (∏ σ : NTree.Vertex T, (cPowZ q (NTree.subtreeWeight σ) - 1)⁻¹)
            0) • NForest.coarmouldTree a T (MvPowerSeries.X i) := by
  classical
  rw [formalLinearDiff, treeExpansionCoordAuto_eq_tsum]
  congr 1
  refine tsum_congr fun T ↦ ?_
  congr 1
  by_cases hT : NForest.FPlus (NForest.singleton T)
  · simp [hT, armouldDiff_singleton_eq q hT]
  · simp [hT, NForest.armouldDiff_eq_zero_of_not_fPlus hT]

private lemma diff_conj_iff_components {ν : ℕ} {q : Fin ν → ℂ} (hq : ∀ i, q i ≠ 0)
    (a : NonlinPart ν) (h : MvPowerSeries.CoordAuto (Fin ν) ℂ) :
    diagCoordAuto hq * a.toCoordAuto * h = h * diagCoordAuto hq ↔
      ∀ i : Fin ν,
        diagCompOp hq (h i) =
          q i • (h i + compAlgHom h h.constantCoeff_apply (a i)) := by
  rw [MvPowerSeries.CoordAuto.coe_ext_iff]
  refine forall_congr' fun i ↦ ?_
  have hlhs : (diagCoordAuto hq * a.toCoordAuto * h) i =
      q i • (h i + compAlgHom h h.constantCoeff_apply (a i)) := by
    rw [mul_assoc, MvPowerSeries.CoordAuto.coe_mul, MvPowerSeries.substComp_apply,
      diagCoordAuto_apply, MvPowerSeries.subst_mul
        (MvPowerSeries.hasSubst_of_constantCoeff_zero (a.toCoordAuto * h).constantCoeff_apply),
      MvPowerSeries.subst_C, MvPowerSeries.subst_X
        (MvPowerSeries.hasSubst_of_constantCoeff_zero (a.toCoordAuto * h).constantCoeff_apply),
      ← MvPowerSeries.smul_eq_C_mul, MvPowerSeries.CoordAuto.coe_mul,
      MvPowerSeries.substComp_apply, NonlinPart.toCoordAuto_apply, MvPowerSeries.subst_add
        (MvPowerSeries.hasSubst_of_constantCoeff_zero h.constantCoeff_apply),
      MvPowerSeries.subst_X
        (MvPowerSeries.hasSubst_of_constantCoeff_zero h.constantCoeff_apply),
      compAlgHom_apply]
  have hrhs : (h * diagCoordAuto hq) i = diagCompOp hq (h i) := by
    rw [MvPowerSeries.CoordAuto.coe_mul, MvPowerSeries.substComp_apply, diagCompOp_apply]
    congr 1; funext j; rw [diagCoordAuto_apply, diagLinearFamily_apply]
  rw [hlhs, hrhs, eq_comm]

/-- Formal linearization theorem for non-resonant diffeomorphisms `R_q ∘ (id + a)`
(`thmformaldiffeonu`). -/
theorem thmformaldiffeonu {ν : ℕ} (a : NonlinPart ν) {q : Fin ν → ℂ}
    (hq : IsNonResonantDiff q) :
    diagCoordAuto (isNonResonantDiff_iff.mp hq).1 * a.toCoordAuto * formalLinearDiff a q =
      formalLinearDiff a q * diagCoordAuto (isNonResonantDiff_iff.mp hq).1 := by
  have hq0 : ∀ j, q j ≠ 0 := (isNonResonantDiff_iff.mp hq).1
  rw [diff_conj_iff_components hq0 a (formalLinearDiff a q)]
  intro i
  refine MvPowerSeries.ext fun e ↦ ?_
  have hcomp : compAlgHom (formalLinearDiff a q) (formalLinearDiff a q).constantCoeff_apply (a i) =
      treeExpansion a (NForest.armouldDiff q) (a i) :=
    LinearMap.congr_fun (formalLinearDiff_compAlgHom a q) (a i)
  rw [coeff_diagCompOp hq0, map_smul, map_add, smul_eq_mul, hcomp, formalLinearDiff_apply,
    coeff_treeExpansion_X_eq_sum_trees a (NForest.armouldDiff q) (NForest.armouldDiff_one q) i e,
    coeff_treeExpansion_nonlinPart_eq_sum a (NForest.armouldDiff q) i e,
    mul_add, Finset.mul_sum, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum,
    add_assoc (q i * MvPowerSeries.coeff e (MvPowerSeries.X i))]
  have hX : cPowZ q (natToIntVec e) * MvPowerSeries.coeff e (MvPowerSeries.X i) =
      q i * MvPowerSeries.coeff e (MvPowerSeries.X i) := by
    by_cases h0 : MvPowerSeries.coeff e (MvPowerSeries.X i : FormalSeries ν) = 0
    · rw [h0, mul_zero, mul_zero]
    · have hvec := natToIntVec_eq_of_isMultiHomogeneous_X (D := LinearMap.id)
        (isMultiHomogeneous_id (ν := ν)) (by simpa using h0)
      rw [hvec, add_zero, cPowZ_basisVec]
  rw [hX]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases hFp : NForest.FPlus (NForest.singleton T)
  · by_cases h0 : MvPowerSeries.coeff e (NForest.coarmouldTree a T (MvPowerSeries.X i)) = 0
    · simp [h0]
    · have hrec : NForest.armouldDiff q T.children =
          (cPowZ q T.weight - 1) * NForest.armouldDiff q (NForest.singleton T) := by
        have h1 := mul_armouldDiff_singleton_attach hq T.rootLabel T.children
          (by rwa [NTree.attach_rootLabel_children])
        rw [NTree.attach_rootLabel_children] at h1
        exact h1.symm
      have hvec := natToIntVec_eq_of_isMultiHomogeneous_X (coarmouldTree_isMultiHomogeneous a T) h0
      rw [hvec, cPowZ_add hq0, cPowZ_basisVec, hrec]
      ring
  · have h0 : NForest.coarmouldTree a T (MvPowerSeries.X i) = 0 := by
      rw [← NForest.coarmould_singleton, propnullDcFplus a hFp, LinearMap.zero_apply]
    simp [h0]

/-- Operator form `M_q C_h M_q⁻¹ = C_h C_{id + a}` of `thmformaldiffeonu`. -/
theorem thmformaldiffeonu_op {ν : ℕ} (a : NonlinPart ν) {q : Fin ν → ℂ}
    (hq : IsNonResonantDiff q) :
    (diagCompOp (isNonResonantDiff_iff.mp hq).1).toLinearMap ∘ₗ
        (compAlgHom (formalLinearDiff a q)
          (formalLinearDiff a q).constantCoeff_apply).toLinearMap ∘ₗ
        (diagCompOp (isNonResonantDiff_iff.mp hq).1).symm.toLinearMap =
      (compAlgHom (formalLinearDiff a q)
          (formalLinearDiff a q).constantCoeff_apply).toLinearMap ∘ₗ
        (compAlgHom a.toCoordAuto a.toCoordAuto.constantCoeff_apply).toLinearMap :=
  (prop_linoperators_diff (isNonResonantDiff_iff.mp hq).1 a (formalLinearDiff a q)).mp
    (thmformaldiffeonu a hq)

/-- Uniqueness of the tangent-to-identity formal linearizing diffeomorphism for a non-resonant
diffeomorphism `R_q ∘ (id + a)` (`thmformaldiffeonu`). -/
theorem thmformaldiffeonu_unique {ν : ℕ} (a : NonlinPart ν) {q : Fin ν → ℂ}
    (hq : IsNonResonantDiff q) {h : MvPowerSeries.CoordAuto (Fin ν) ℂ}
    (hker : h ∈ MvPowerSeries.CoordAuto.jacobianHom.ker)
    (hconj : diagCoordAuto (isNonResonantDiff_iff.mp hq).1 * a.toCoordAuto * h =
      h * diagCoordAuto (isNonResonantDiff_iff.mp hq).1) :
    h = formalLinearDiff a q := by
  have hq0 : ∀ j, q j ≠ 0 := (isNonResonantDiff_iff.mp hq).1
  have hcomp₁ := (diff_conj_iff_components hq0 a h).mp hconj
  have hcomp₂ := (diff_conj_iff_components hq0 a (formalLinearDiff a q)).mp (thmformaldiffeonu a hq)
  refine eq_of_coeff_recurrence a hker (formalLinearDiff_mem_ker a q)
    (fun i m ↦ cPowZ q (natToIntVec m) - q i) q (fun i m hm ↦ ?_) (fun i m ↦ ?_)
  · rw [cPowZ_natToIntVec]
    exact sub_ne_zero.mpr ((isNonResonantDiff_iff.mp hq).2 i m hm).symm
  · have hsub : diagCompOp hq0 (h i - formalLinearDiff a q i) -
        q i • (h i - formalLinearDiff a q i) =
        q i • (compAlgHom h h.constantCoeff_apply (a i) -
          compAlgHom (formalLinearDiff a q) (formalLinearDiff a q).constantCoeff_apply (a i)) := by
      rw [map_sub, hcomp₁ i, hcomp₂ i]; simp only [smul_add, smul_sub]; abel
    have hc := congrArg (MvPowerSeries.coeff m) hsub
    rw [map_sub, coeff_diagCompOp hq0, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← sub_mul] at hc
    exact hc

/-! ### Formal linearization of vector fields (`thmformalfieldnu`) -/

/-- Explicit formal linearizing diffeomorphism `h` for the vector field `V_λ + a`
(`thmformalfieldnu`). -/
noncomputable def formalLinearVF {ν : ℕ} (a : NonlinPart ν) (lam : Fin ν → ℂ) :
    MvPowerSeries.CoordAuto (Fin ν) ℂ :=
  treeExpansionCoordAuto a (NForest.armouldVF lam) (isSeparative_armouldVF lam)

@[simp]
theorem formalLinearVF_apply {ν : ℕ} (a : NonlinPart ν) (lam : Fin ν → ℂ) (i : Fin ν) :
    formalLinearVF a lam i = treeExpansion a (NForest.armouldVF lam) (MvPowerSeries.X i) :=
  treeExpansionCoordAuto_apply a (NForest.armouldVF lam) (isSeparative_armouldVF lam) i

/-- `formalLinearVF a lam` is tangent to the identity (`∈ \tilde{\mathscr{G}}_{ν, id}`). -/
theorem formalLinearVF_mem_ker {ν : ℕ} (a : NonlinPart ν) (lam : Fin ν → ℂ) :
    formalLinearVF a lam ∈ MvPowerSeries.CoordAuto.jacobianHom.ker :=
  treeExpansionCoordAuto_mem_ker a (NForest.armouldVF lam) (isSeparative_armouldVF lam)

/-- Composition operator identity `C_h = ∑ \tilde{S}^•(λ) D_•(a)` (`thmformalfieldnu`). -/
theorem formalLinearVF_compAlgHom {ν : ℕ} (a : NonlinPart ν) (lam : Fin ν → ℂ) :
    (compAlgHom (formalLinearVF a lam) (formalLinearVF a lam).constantCoeff_apply).toLinearMap =
      treeExpansion a (NForest.armouldVF lam) :=
  (prop_arex_separative a (isSeparative_armouldVF lam)).symm

/-- Explicit tree-series expansion of `formalLinearVF a lam` (`eqdefhievalcontrvf`). -/
theorem formalLinearVF_eq_tsum {ν : ℕ} (a : NonlinPart ν) (lam : Fin ν → ℂ) (i : Fin ν) :
    formalLinearVF a lam i =
      MvPowerSeries.X i +
        ∑' T : NTree ν,
          (@ite ℂ (NForest.FPlus (NForest.singleton T)) (Classical.propDecidable _)
            (∏ σ : NTree.Vertex T, (cDotZ lam (NTree.subtreeWeight σ))⁻¹)
            0) • NForest.coarmouldTree a T (MvPowerSeries.X i) := by
  classical
  rw [formalLinearVF, treeExpansionCoordAuto_eq_tsum]
  congr 1
  refine tsum_congr fun T ↦ ?_
  congr 1
  by_cases hT : NForest.FPlus (NForest.singleton T)
  · simp [hT, armouldVF_singleton_eq lam hT]
  · simp [hT, NForest.armouldVF_eq_zero_of_not_fPlus hT]

private lemma compAlgHom_diagLinearFamily_add {ν : ℕ} (lam : Fin ν → ℂ) (a : NonlinPart ν)
    (v : MvPowerSeries.CoordAuto (Fin ν) ℂ) (i : Fin ν) :
    compAlgHom v v.constantCoeff_apply (diagLinearFamily lam i + a i) =
      lam i • v i + compAlgHom v v.constantCoeff_apply (a i) := by
  rw [map_add, diagLinearFamily_apply, ← MvPowerSeries.smul_eq_C_mul, map_smul, compAlgHom_apply,
    MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero v.constantCoeff_apply)]

/-- Formal linearization theorem (component PDE `L_λ(h_i) = C_h(λ_i z_i + a_i)`) for non-resonant
vector fields `V_λ + a` (`thmformalfieldnu`). -/
theorem thmformalfieldnu {ν : ℕ} (a : NonlinPart ν) {lam : Fin ν → ℂ}
    (hlam : IsNonResonantVF lam) :
    ∀ i : Fin ν,
      linearDiagDeriv lam (formalLinearVF a lam i) =
        compAlgHom (formalLinearVF a lam) (formalLinearVF a lam).constantCoeff_apply
          (diagLinearFamily lam i + a i) := by
  intro i
  refine MvPowerSeries.ext fun e ↦ ?_
  have hcomp_a :
      compAlgHom (formalLinearVF a lam) (formalLinearVF a lam).constantCoeff_apply (a i) =
        treeExpansion a (NForest.armouldVF lam) (a i) :=
    LinearMap.congr_fun (formalLinearVF_compAlgHom a lam) (a i)
  rw [compAlgHom_diagLinearFamily_add, hcomp_a, coeff_linearDiagDeriv, map_add, map_smul,
    smul_eq_mul, formalLinearVF_apply,
    coeff_treeExpansion_X_eq_sum_trees a (NForest.armouldVF lam) (NForest.armouldVF_one lam) i e,
    coeff_treeExpansion_nonlinPart_eq_sum a (NForest.armouldVF lam) i e,
    mul_add, Finset.mul_sum, mul_add, Finset.mul_sum, add_assoc]
  have hdot_add : ∀ u : Fin ν → ℤ, cDotZ lam (basisVec ν i + u) = lam i + cDotZ lam u := fun u ↦ by
    rw [cDotZ_def, cDotZ_def]
    have hadd : (∑ j : Fin ν, lam j * ((basisVec ν i j + u j : ℤ) : ℂ)) =
        (∑ j : Fin ν, lam j * (basisVec ν i j : ℂ)) + ∑ j : Fin ν, lam j * (u j : ℂ) := by
      simp_rw [Int.cast_add, mul_add, Finset.sum_add_distrib]
    simpa [Pi.add_apply, basisVec_apply] using hadd
  have hX : cDotZ lam (natToIntVec e) * MvPowerSeries.coeff e (MvPowerSeries.X i) =
      lam i * MvPowerSeries.coeff e (MvPowerSeries.X i) := by
    by_cases h0 : MvPowerSeries.coeff e (MvPowerSeries.X i : FormalSeries ν) = 0
    · rw [h0, mul_zero, mul_zero]
    · have hvec := natToIntVec_eq_of_isMultiHomogeneous_X (D := LinearMap.id)
        (isMultiHomogeneous_id (ν := ν)) (by simpa using h0)
      rw [hvec, hdot_add]; simp [cDotZ_def]
  rw [hX]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases hFp : NForest.FPlus (NForest.singleton T)
  · by_cases h0 : MvPowerSeries.coeff e (NForest.coarmouldTree a T (MvPowerSeries.X i)) = 0
    · simp [h0]
    · have hrec : NForest.armouldVF lam T.children =
          cDotZ lam T.weight * NForest.armouldVF lam (NForest.singleton T) := by
        have h1 := mul_armouldVF_singleton_attach hlam T.rootLabel T.children
          (by rwa [NTree.attach_rootLabel_children])
        rw [NTree.attach_rootLabel_children] at h1
        exact h1.symm
      have hvec := natToIntVec_eq_of_isMultiHomogeneous_X (coarmouldTree_isMultiHomogeneous a T) h0
      rw [hvec, hdot_add, hrec]
      ring
  · have h0 : NForest.coarmouldTree a T (MvPowerSeries.X i) = 0 := by
      rw [← NForest.coarmould_singleton, propnullDcFplus a hFp, LinearMap.zero_apply]
    simp [h0]

/-- Operator commutator form `[L_λ, C_h] = C_h ∘ X_a` of `thmformalfieldnu`. -/
theorem thmformalfieldnu_op {ν : ℕ} (a : NonlinPart ν) {lam : Fin ν → ℂ}
    (hlam : IsNonResonantVF lam) :
    (linearDiagDeriv lam).toLinearMap ∘ₗ
        (compAlgHom (formalLinearVF a lam)
          (formalLinearVF a lam).constantCoeff_apply).toLinearMap -
      (compAlgHom (formalLinearVF a lam)
          (formalLinearVF a lam).constantCoeff_apply).toLinearMap ∘ₗ
        (linearDiagDeriv lam).toLinearMap =
      (compAlgHom (formalLinearVF a lam)
          (formalLinearVF a lam).constantCoeff_apply).toLinearMap ∘ₗ
        (derivOp a).toLinearMap :=
  (prop_linoperators_vf lam a (formalLinearVF a lam)).mpr (thmformalfieldnu a hlam)

/-- Uniqueness of the tangent-to-identity formal linearizing diffeomorphism for a non-resonant
vector field `V_λ + a` (`thmformalfieldnu`). -/
theorem thmformalfieldnu_unique {ν : ℕ} (a : NonlinPart ν) {lam : Fin ν → ℂ}
    (hlam : IsNonResonantVF lam) {h : MvPowerSeries.CoordAuto (Fin ν) ℂ}
    (hker : h ∈ MvPowerSeries.CoordAuto.jacobianHom.ker)
    (hpde : ∀ i : Fin ν,
      linearDiagDeriv lam (h i) =
        compAlgHom h h.constantCoeff_apply (diagLinearFamily lam i + a i)) :
    h = formalLinearVF a lam := by
  refine eq_of_coeff_recurrence a hker (formalLinearVF_mem_ker a lam)
    (fun i m ↦ cDotZ lam (natToIntVec m) - lam i) (fun _ ↦ 1) (fun i m hm ↦ ?_) (fun i m ↦ ?_)
  · have hdot : cDotZ lam (natToIntVec m) = ∑ j : Fin ν, (m j : ℂ) * lam j := by
      simp [cDotZ_def, natToIntVec_apply, mul_comm]
    rw [hdot]
    exact sub_ne_zero.mpr (hlam i m hm).symm
  · have hsub : linearDiagDeriv lam (h i - formalLinearVF a lam i) -
        lam i • (h i - formalLinearVF a lam i) =
        compAlgHom h h.constantCoeff_apply (a i) -
          compAlgHom (formalLinearVF a lam) (formalLinearVF a lam).constantCoeff_apply (a i) := by
      rw [map_sub, hpde i, thmformalfieldnu a hlam i, compAlgHom_diagLinearFamily_add,
        compAlgHom_diagLinearFamily_add, smul_sub]
      abel
    have hc := congrArg (MvPowerSeries.coeff m) hsub
    rw [map_sub, coeff_linearDiagDeriv, map_smul, smul_eq_mul, ← sub_mul] at hc
    rw [one_mul]
    exact hc

end

end Papers.arxiv_2507_13216
