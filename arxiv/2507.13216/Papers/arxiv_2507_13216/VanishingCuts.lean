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

public import Papers.arxiv_2507_13216.Coseparativity
public import Papers.arxiv_2507_13216.CoarmouldPolys
public import Papers.arxiv_2507_13216.AdmissibleCuts
import all Papers.arxiv_2507_13216.AdmissibleCuts
import all Papers.arxiv_2507_13216.Defs
import all Papers.arxiv_2507_13216.TreeDefs

/-!
# Vanishing Coarmoulds, Product Rule, and Admissible Cuts

This module formalizes §5.1–§5.3 of `arXiv:2507.13216`: basic structural properties of
non-vanishing forests `NV(𝒩)` (`prop:annul1`) and the bamboo counterexample in dimension `ν ≥ 3`
(`exampleNV`), the composition product rule for coarmould operators `D_{F₁}(a) ∘ D_{F₂}(a)`
(`eqdefprodrule`), and the preservation of `NV(𝒩)` under admissible cuts (`th:cutvanish`),
yielding `prop:annul2` and the inclusion `NV(𝒩) ⊂ F⁺(𝒩)` (`eqFpincludesNV`).

## Main declarations

- `prop_annul1_i`, `prop_annul1_ii`, `prop_annul1_iii`, `prop_annul1_iv`: basic closure and weight
  properties of `NForest.NonVanishingForest` (`prop:annul1`).
- `isUnivVanishing_bamboo_two`, `exampleNV`: universally vanishing length-`2` bamboo trees for
  `ν ≥ 3` (`exampleNV`).
- `cutSourceFinset`, `coarmould_comp_coarmould`: product rule for coarmould composition
  (`eqdefprodrule`).
- `th_cutvanish`: pruned and remainder forests of a non-vanishing forest are non-vanishing
  (`th:cutvanish`).
- `prop_annul2_i`, `prop_annul2_ii`, `prop_annul2_iii`, `nonVanishingForest_subset_fPlus`:
  subtree/cut consequences and `NV(𝒩) ⊂ F⁺(𝒩)` (`prop:annul2`, `eqFpincludesNV`).

## Source correspondence

Compiled source: `FMS_ArbolinMulti_2025_07_17.tex`.

- §5.1 (`L3826–4000`): `isUnivVanishing_bamboo_two`,
  `exampleNV`, `prop_annul1_i`–`prop_annul1_iv`.
- §5.2 (`L4002–4093`): `cutSourceFinset`, `coarmould_comp_coarmould`.
- §5.3 (`L4094–4283`):
  `th_cutvanish`, `prop_annul2_i`–`prop_annul2_iii`, `nonVanishingForest_subset_fPlus`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2507_13216

public section

/-! ### §5.1 Elementary properties of `NV(𝒩)` (`prop:annul1`, `exampleNV`) -/

private lemma orderedForestOp_eq_zero_of_mem {ν : ℕ}
    (op : NTree ν → FormalSeries ν → FormalSeries ν)
    {l : List (NTree ν)} {T : NTree ν} (hT : T ∈ l) (hop : ∀ φ, op T φ = 0) :
    NForest.orderedForestOp op l = 0 := by
  induction l with
  | nil => simp at hT
  | cons U rest ih =>
    rw [NForest.orderedForestOp_cons]
    rcases List.mem_cons.mp hT with rfl | hrest
    · exact Finset.sum_eq_zero fun i _ ↦ by
        rw [hop (MvPowerSeries.X i), map_zero, LinearMap.zero_comp]
    · exact Finset.sum_eq_zero fun i _ ↦ by rw [ih hrest, LinearMap.zero_comp, LinearMap.comp_zero]

/-- Proposition `prop:annul1` (i): every tree component of a non-vanishing forest is
non-vanishing (`§5.1`, `L3941`). -/
theorem prop_annul1_i {ν : ℕ} {F : NForest ν} (hF : NForest.NonVanishingForest F)
    (T : NTree ν) (hT : T ∈ F.trees) :
    NForest.NonVanishingForest (NForest.singleton T) := by
  rw [NForest.nonVanishingForest_def, NForest.isUnivVanishing_def] at hF ⊢; push Not at hF ⊢
  obtain ⟨a, ha⟩ := hF; refine ⟨a, fun hzero ↦ ha ?_⟩
  rw [NForest.coarmould_def,
    orderedForestOp_eq_zero_of_mem _ (NForest.mem_sortedTrees_iff.mpr hT), smul_zero]
  intro φ; simpa [NForest.coarmould_singleton] using LinearMap.congr_fun hzero φ

/-- Proposition `prop:annul1` (ii): if a single-tree attached forest `n ▷ F` is non-vanishing,
then `F` is non-vanishing (`§5.1`, `L3943`). -/
theorem prop_annul1_ii {ν : ℕ} {n : NIndex ν} {F : NForest ν}
    (hT : NForest.NonVanishingForest (NForest.singleton (NTree.attach n F))) :
    NForest.NonVanishingForest F := by
  rw [NForest.nonVanishingForest_def, NForest.isUnivVanishing_def] at hT ⊢; push Not at hT ⊢
  obtain ⟨a, ha⟩ := hT; refine ⟨a, fun hzero ↦ ha ?_⟩
  rw [NForest.coarmould_attach]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [hzero, LinearMap.zero_apply, map_zero, LinearMap.zero_comp]

private lemma pderivCount_unique {ν : ℕ} {R : Type*} [Fintype R] (r₀ : R)
    (hr : ∀ r : R, r = r₀) (i : R → Fin ν) (k : Fin ν) :
    (pderivCount i k : ℤ) = basisVec ν (i r₀) k := by
  rw [pderivCount_eq, basisVec_apply]
  have huniv : (Finset.univ : Finset R) = {r₀} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ r₀, fun r _ ↦ hr r⟩
  simp_rw [fun x : R ↦ congrArg i (hr x)]
  by_cases hik : k = i r₀ <;> simp [huniv, hik, eq_comm]

/-- Proposition `prop:annul1` (iii): the weight of a non-vanishing tree belongs to `𝒩`
(`§5.1`, `L3945`). -/
theorem prop_annul1_iii {ν : ℕ} {T : NTree ν}
    (hT : NForest.NonVanishingForest (NForest.singleton T)) :
    IsNonlinIndex ν T.weight := by
  rw [NForest.nonVanishingForest_def, NForest.isUnivVanishing_def] at hT; push Not at hT
  obtain ⟨a, ha⟩ := hT; rw [coarmould_eq_sum_betaPoly] at ha
  obtain ⟨i, hi⟩ : ∃ i : Fin (NForest.singleton T).sortedTrees.length → Fin ν,
      zShiftDeltaOp (NForest.singleton T).weight i ≠ 0 := by
    by_contra! hall; exact ha (Finset.sum_eq_zero fun i _ ↦ by rw [hall i, smul_zero])
  have hnonneg : ∀ k : Fin ν, 0 ≤ (NForest.singleton T).weight k + (pderivCount i k : ℤ) := by
    by_contra hnot; exact hi (zShiftDeltaOp_eq_zero_of_not_nonneg hnot)
  let r₀ : Fin (NForest.singleton T).sortedTrees.length := ⟨0, by simp⟩
  have hr₀ : ∀ r : Fin (NForest.singleton T).sortedTrees.length, r = r₀ := fun r ↦
    Fin.ext (by have := r.2; simp at this; omega)
  have hnonneg' : ∀ k : Fin ν, 0 ≤ T.weight k + basisVec ν (i r₀) k := fun k ↦ by
    simpa [NForest.weight_singleton, pderivCount_unique r₀ hr₀ i k] using hnonneg k
  let m : Fin ν →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun k ↦ (T.weight k + basisVec ν (i r₀) k).toNat
  refine ⟨m, i r₀, ?_, ?_⟩
  · have hsum_m : (m.degree : ℤ) = vecSum T.weight + 1 := by
      rw [← vecSum_natToIntVec, vecSum_def,
        Finset.sum_congr rfl fun k _ ↦ by
          simp only [natToIntVec_apply, m, Finsupp.equivFunOnFinite_symm_apply_apply]
          exact Int.toNat_of_nonneg (hnonneg' k),
        Finset.sum_add_distrib, ← vecSum_def, ← vecSum_def, vecSum_basisVec]
    have hle : (1 : ℤ) ≤ vecSum T.weight :=
      (Int.ofNat_le.mpr T.size_pos).trans (NForest.size_le_vecSum_weight_tree T)
    omega
  · ext k
    simp only [Pi.sub_apply, natToIntVec_apply, m, Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [Int.toNat_of_nonneg (hnonneg' k)]; ring

private lemma prop_annul1_iv_le_add_one {ν : ℕ} {n : NIndex ν} {F : NForest ν}
    (hT : NForest.NonVanishingForest (NForest.singleton (NTree.attach n F))) :
    F.deg ≤ n.absWeight + 1 := by
  rw [NForest.nonVanishingForest_def, NForest.isUnivVanishing_def] at hT; push Not at hT
  obtain ⟨a, ha⟩ := hT; rw [NForest.coarmould_attach] at ha
  obtain ⟨j, hj⟩ : ∃ j : Fin ν,
      NForest.coarmould a F
        (a.aCoeff j n • MvPowerSeries.monomial (n.shiftNat j) (1 : ℂ)) ≠ 0 := by
    by_contra! hall
    exact ha (Finset.sum_eq_zero fun j _ ↦ by rw [hall j, map_zero, LinearMap.zero_comp])
  have hnonneg : n.isShiftNonneg j := by
    by_contra hnot; exact hj (by rw [a.aCoeff_eq_zero_of_not_nonneg j n hnot, zero_smul, map_zero])
  have hmono : NForest.coarmould a F (MvPowerSeries.monomial (n.shiftNat j) (1 : ℂ)) ≠ 0 :=
    fun hz ↦ hj (by rw [LinearMap.map_smul, hz, smul_zero])
  rw [coarmould_eq_sum_betaPoly] at hmono
  obtain ⟨i, hi⟩ : ∃ i : Fin F.sortedTrees.length → Fin ν,
      zShiftDeltaOp F.weight i (MvPowerSeries.monomial (n.shiftNat j) (1 : ℂ)) ≠ 0 := by
    by_contra! hall; exact hmono (by simp [hall])
  have hw : ∀ k : Fin ν, 0 ≤ F.weight k + (pderivCount i k : ℤ) := by
    by_contra hnot
    exact hi (by rw [zShiftDeltaOp_eq_zero_of_not_nonneg hnot, LinearMap.zero_apply])
  rw [zShiftDeltaOp_monomial hw] at hi
  have hgamma : gammaCoeff i (n.shiftNat j) ≠ 0 :=
    fun hg ↦ hi (by rw [hg, Nat.cast_zero, zero_smul])
  have hle : ∀ k : Fin ν, pderivCount i k ≤ n.shiftNat j k := fun k ↦ by
    by_contra! hlt; exact hgamma (gammaCoeff_eq_zero_of_lt hlt)
  have hsum_count : ∑ k : Fin ν, pderivCount i k = F.deg := by
    simp_rw [pderivCount_eq]
    rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _), Finset.card_fin,
      F.sortedTrees_length]
  have hsum_deg : ((n.shiftNat j).degree : ℤ) = (n.absWeight : ℤ) + 1 := by
    rw [Finsupp.degree_eq_sum, Nat.cast_sum,
      Finset.sum_congr rfl fun k _ ↦ n.shiftNat_apply_of_nonneg hnonneg k,
      Finset.sum_add_distrib, ← vecSum_def, ← vecSum_def, vecSum_basisVec, n.natCast_absWeight]
  have hle_sum := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hle k
  rw [hsum_count, ← Finsupp.degree_eq_sum] at hle_sum; omega

/-- Proposition `prop:annul1` (iv): if `n ▷ F` is non-vanishing, then `F.deg - 1 ≤ |n|`
(`§5.1`, `L3947`). -/
theorem prop_annul1_iv {ν : ℕ} {n : NIndex ν} {F : NForest ν}
    (hT : NForest.NonVanishingForest (NForest.singleton (NTree.attach n F))) :
    F.deg - 1 ≤ n.absWeight :=
  Nat.sub_le_iff_le_add.mpr (prop_annul1_iv_le_add_one hT)

/-- Corollary of `prop_annul1_iv` under the explicit `1 ≤ F.deg` standing assumption of
Proposition `prop:annul1` (`§5.1`, `L3947`). -/
theorem prop_annul1_iv_of_deg_pos {ν : ℕ} {n : NIndex ν} {F : NForest ν}
    (hT : NForest.NonVanishingForest (NForest.singleton (NTree.attach n F)))
    (hF : 1 ≤ F.deg) :
    F.deg - 1 ≤ n.absWeight := by
  have h1 := prop_annul1_iv_le_add_one hT; omega

private lemma pderiv_monomial_eq_zero_of_apply_eq_zero {ν : ℕ} (j : Fin ν)
    {e : Fin ν →₀ ℕ} (he : e j = 0) :
    MvPowerSeries.pderiv (R := ℂ) j (MvPowerSeries.monomial e (1 : ℂ)) = 0 := by
  ext d; rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_zero]
  split_ifs with h
  · have hj := congrArg (· j) h; simp [he] at hj
  · exact zero_mul _

/-- Example `exampleNV`: any length-`2` bamboo tree `[n', n]` with `n j = -1`, `n' k = -1`, and
`n' j = 0` for distinct coordinates `j ≠ k` is universally vanishing (`§5.1`, `L3886`). -/
theorem isUnivVanishing_bamboo_two {ν : ℕ} {j k : Fin ν} (hjk : j ≠ k) {n n' : NIndex ν}
    (hn : n j = -1) (hn'k : n' k = -1) (hn'j : n' j = 0) :
    NForest.IsUnivVanishing (NForest.singleton (NTree.bambooTree n' [n])) := by
  rw [NForest.isUnivVanishing_def]; intro a
  rw [NTree.bambooTree_cons, NForest.coarmould_attach]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hik : i = k
  · subst hik
    have hinner : NForest.coarmould a (NForest.singleton (NTree.bambooTree n []))
        (a.aCoeff i n' • MvPowerSeries.monomial (n'.shiftNat i) (1 : ℂ)) = 0 := by
      rw [NTree.bambooTree_nil, NForest.coarmould_attach]
      simp only [LinearMap.sum_apply, LinearMap.comp_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hrj : r = j
      · subst hrj
        by_cases hnonneg : n'.isShiftNonneg i
        · have hej : n'.shiftNat i r = 0 := by
            have hj := n'.shiftNat_apply_of_nonneg hnonneg r
            rw [hn'j, basisVec_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hjk] at hj; omega
          change (Algebra.lsmul ℂ ℂ (FormalSeries ν) _)
            ((MvPowerSeries.pderiv (R := ℂ) r)
              (a.aCoeff i n' • MvPowerSeries.monomial (n'.shiftNat i) (1 : ℂ))) = 0
          rw [(MvPowerSeries.pderiv (R := ℂ) r).map_smul,
            pderiv_monomial_eq_zero_of_apply_eq_zero r hej, smul_zero, map_zero]
        · rw [a.aCoeff_eq_zero_of_not_nonneg i n' hnonneg, zero_smul, map_zero, map_zero]
      · have hnot : ¬ n.isShiftNonneg r := fun hpos ↦ by
          have := hpos j
          rw [hn, basisVec_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hrj] at this; omega
        rw [a.aCoeff_eq_zero_of_not_nonneg r n hnot, zero_smul, map_zero, map_zero,
          LinearMap.zero_apply]
    rw [hinner, map_zero, LinearMap.zero_comp]
  · have hnot : ¬ n'.isShiftNonneg i := fun hpos ↦ by
      have := hpos k
      rw [hn'k, basisVec_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hik] at this; omega
    rw [a.aCoeff_eq_zero_of_not_nonneg i n' hnot, zero_smul, map_zero, map_zero,
      LinearMap.zero_comp]

private lemma bambooCoords {ν : ℕ} (hν : 3 ≤ ν) :
    ∃ (j k l : Fin ν), j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩ <;>
    simp [Fin.ext_iff]

/-- Example `exampleNV` existence statement: for `ν ≥ 3`, there exist distinct coordinates `j, k`
and indices `n, n' ∈ 𝒩` such that `[n', n]` is universally vanishing (`§5.1`, `L3886`). -/
theorem exampleNV {ν : ℕ} (hν : 3 ≤ ν) :
    ∃ (j k : Fin ν) (n n' : NIndex ν),
      j ≠ k ∧ n j = -1 ∧ n' k = -1 ∧ n' j = 0 ∧
        NForest.IsUnivVanishing (NForest.singleton (NTree.bambooTree n' [n])) := by
  obtain ⟨j, k, l, hjk, hjl, hkl⟩ := bambooCoords hν
  let n : NIndex ν := NIndex.ofNatSub (Finsupp.single k 2) j (by simp)
  let n' : NIndex ν := NIndex.ofNatSub (Finsupp.single l 2) k (by simp)
  exact ⟨j, k, n, n', hjk, by simp [n, hjk.symm], by simp [n', hkl.symm],
    by simp [n', hjl, hjk], isUnivVanishing_bamboo_two hjk (by simp [n, hjk.symm])
      (by simp [n', hkl.symm]) (by simp [n', hjl, hjk])⟩

/-- Strict inclusion `NV(𝒩) ⊊ F⁺(𝒩)` for `ν ≥ 3` (`§5.3`, `L4264–4282`). -/
theorem exists_isUnivVanishing_and_fPlus {ν : ℕ} (hν : 3 ≤ ν) :
    ∃ F : NForest ν, NForest.IsUnivVanishing F ∧ NForest.FPlus F := by
  obtain ⟨j, k, l, hjk, hjl, hkl⟩ := bambooCoords hν
  let n : NIndex ν := NIndex.ofNatSub (Finsupp.single k 2) j (by simp)
  let n' : NIndex ν := NIndex.ofNatSub (Finsupp.single l 2) k (by simp)
  refine ⟨NForest.singleton (NTree.bambooTree n' [n]),
    isUnivVanishing_bamboo_two hjk (by simp [n, hjk.symm]) (by simp [n', hkl.symm])
      (by simp [n', hjl, hjk]), ?_⟩
  rw [NTree.bambooTree_cons, NTree.bambooTree_nil, NForest.fPlus_singleton_attach,
    NForest.fPlus_singleton_attach]
  refine ⟨⟨NForest.fPlus_one ν, by simp [n.prop]⟩, ?_⟩
  simp only [NForest.weight_singleton, NForest.weight_attach, NForest.weight_one, add_zero]
  refine ⟨Finsupp.single k 1 + Finsupp.single l 2, j,
    by rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; omega, ?_⟩
  ext r
  simp only [Pi.add_apply, Pi.sub_apply, natToIntVec_apply, Finsupp.add_apply,
    Finsupp.single_apply, basisVec_apply, n, n', NIndex.ofNatSub_apply]
  by_cases rj : r = j <;> by_cases rk : r = k <;> by_cases rl : r = l <;>
    simp_all [hjk.symm, hjl.symm, hkl.symm]; omega

/-! ### §5.2 Admissible cuts and the product rule (`eqdefprodrule`) -/

/-- Finite set of source forests `F` admitting an admissible cut `c` with `P^c(F) = F₁` and
`R^c(F) = F₂` (`§5.2`, `L4077`). -/
noncomputable def cutSourceFinset {ν : ℕ} (F₁ F₂ : NForest ν) : Finset (NForest ν) :=
  (NForest.finite_cut_source_forests F₁ F₂).toFinset

/-- Membership in `cutSourceFinset F₁ F₂` characterizes realizable source forests (`§5.2`,
`L4077`). -/
theorem mem_cutSourceFinset_iff {ν : ℕ} {F₁ F₂ F : NForest ν} :
    F ∈ cutSourceFinset F₁ F₂ ↔
      ∃ c : NForest.AdmCut F, NForest.prunedForest F c = F₁ ∧ NForest.remainderForest F c = F₂ :=
  Set.Finite.mem_toFinset _

private lemma cutMult_eq {ν : ℕ} (F₁ F₂ F : NForest ν) :
    NForest.cutMult F₁ F₂ F = (NForest.cutPairs F₁ F₂ F).card := rfl

private lemma multFactor_eq {ν : ℕ} (F : NForest ν) :
    F.multFactor = ∏ T ∈ F.trees.toFinset, (F.trees.count T).factorial := rfl

private lemma deg_eq {ν : ℕ} (F : NForest ν) : F.deg = F.trees.card := rfl

private lemma cutMult_eq_zero_of_not_mem {ν : ℕ} {F₁ F₂ F : NForest ν}
    (hF : F ∉ cutSourceFinset F₁ F₂) : NForest.cutMult F₁ F₂ F = 0 := by
  rw [cutMult_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro c hc; exact hF (mem_cutSourceFinset_iff.mpr ⟨c, NForest.mem_cutPairs_iff.mp hc⟩)

private lemma pderiv_pderiv_comm {ν : ℕ} (i j : Fin ν) (φ : FormalSeries ν) :
    MvPowerSeries.pderiv (R := ℂ) i (MvPowerSeries.pderiv (R := ℂ) j φ) =
      MvPowerSeries.pderiv (R := ℂ) j (MvPowerSeries.pderiv (R := ℂ) i φ) := by
  ext d; simp only [MvPowerSeries.coeff_pderiv]
  rw [show d + Finsupp.single j (1 : ℕ) + Finsupp.single i (1 : ℕ) =
    d + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ) by ac_rfl]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [Finsupp.add_apply, hij, Ne.symm hij]; ring

private lemma orderedForestOp_swap {ν : ℕ}
    (op : NTree ν → FormalSeries ν → FormalSeries ν)
    (U V : NTree ν) (rest : List (NTree ν)) :
    NForest.orderedForestOp op (U :: V :: rest) =
      NForest.orderedForestOp op (V :: U :: rest) := by
  refine LinearMap.ext fun φ ↦ ?_
  simp only [NForest.orderedForestOp_cons, LinearMap.sum_apply, LinearMap.comp_apply,
    Algebra.lsmul_coe, smul_eq_mul, Finset.mul_sum, Derivation.coeFn_coe]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pderiv_pderiv_comm j i φ]; exact mul_left_comm _ _ _

private lemma orderedForestOp_perm {ν : ℕ}
    (op : NTree ν → FormalSeries ν → FormalSeries ν)
    {l₁ l₂ : List (NTree ν)} (h : l₁.Perm l₂) :
    NForest.orderedForestOp op l₁ = NForest.orderedForestOp op l₂ := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [NForest.orderedForestOp_cons, ih]
  | swap _ _ _ => exact orderedForestOp_swap op _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma multFactor_singleton_mul {ν : ℕ} (U : NTree ν) (W : NForest ν) :
    (NForest.singleton U * W).multFactor =
      (NForest.singleton U * W).trees.count U * W.multFactor := by
  let F := NForest.singleton U * W
  have hFt : F.trees = U ::ₘ W.trees := by simp [F, NForest.trees_mul, NForest.trees_singleton]
  have hcntU : F.trees.count U = W.trees.count U + 1 := by rw [hFt, Multiset.count_cons_self]
  have hne : ∀ T, T ≠ U → F.trees.count T = W.trees.count T :=
    fun T hTU ↦ by rw [hFt, Multiset.count_cons_of_ne hTU]
  rw [multFactor_eq F, multFactor_eq W,
    show F.trees.toFinset = insert U W.trees.toFinset by rw [hFt, Multiset.toFinset_cons]]
  by_cases hmem : U ∈ W.trees.toFinset
  · rw [Finset.insert_eq_of_mem hmem,
      ← Finset.mul_prod_erase W.trees.toFinset (fun T ↦ (F.trees.count T).factorial) hmem,
      ← Finset.mul_prod_erase W.trees.toFinset (fun T ↦ (W.trees.count T).factorial) hmem,
      Finset.prod_congr rfl fun T hT ↦ by rw [hne T (Finset.ne_of_mem_erase hT)],
      hcntU, Nat.factorial_succ, mul_assoc]
  · have hcnt1 : F.trees.count U = 1 := by
      rw [hcntU, Multiset.count_eq_zero.mpr (by simpa using hmem)]
    rw [Finset.prod_insert hmem, hcnt1, Nat.factorial_one, one_mul,
      Finset.prod_congr rfl fun T hT ↦ by rw [hne T fun h ↦ hmem (h ▸ hT)], one_mul]

private lemma count_smul_coarmould_singleton_mul {ν : ℕ} (a : NonlinPart ν)
    (U : NTree ν) (W : NForest ν) :
    ((NForest.singleton U * W).trees.count U) • NForest.coarmould a (NForest.singleton U * W) =
      ∑ i : Fin ν,
        (Algebra.lsmul ℂ ℂ (FormalSeries ν) (NForest.coarmouldTree a U (MvPowerSeries.X i))) ∘ₗ
          NForest.coarmould a W ∘ₗ (MvPowerSeries.pderiv (R := ℂ) i).toLinearMap := by
  let F := NForest.singleton U * W
  have hperm : F.sortedTrees.Perm (U :: W.sortedTrees) := by
    rw [← Multiset.coe_eq_coe, F.multiset_sortedTrees, ← Multiset.cons_coe, W.multiset_sortedTrees]
    simp [F, NForest.trees_mul, NForest.trees_singleton]
  have hcnt0 : (F.trees.count U : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by simp [F, NForest.trees_mul, NForest.trees_singleton])
  have hsc : (F.trees.count U : ℂ) * (F.multFactor : ℂ)⁻¹ = (W.multFactor : ℂ)⁻¹ := by
    rw [multFactor_singleton_mul, Nat.cast_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hcnt0,
      one_mul]
  rw [← Nat.cast_smul_eq_nsmul ℂ, NForest.coarmould_def, smul_smul, hsc,
    orderedForestOp_perm _ hperm, NForest.orderedForestOp_cons, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [NForest.coarmould_def]; ext φ
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, Algebra.lsmul_coe, smul_eq_mul,
    mul_smul_comm]

private lemma coarmouldTree_attach_X {ν : ℕ} (a : NonlinPart ν) (n : NIndex ν) (H : NForest ν)
    (j : Fin ν) :
    NForest.coarmouldTree a (NTree.attach n H) (MvPowerSeries.X j) =
      NForest.coarmould a H (a.aCoeff j n • MvPowerSeries.monomial (n.shiftNat j) (1 : ℂ)) := by
  rw [← NForest.coarmould_singleton, NForest.coarmould_attach]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, Algebra.lsmul_apply, smul_eq_mul,
    Derivation.coeFn_coe, MvPowerSeries.pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma trees_prod {ν : ℕ} {ι : Type*} (s : Finset ι) (f : ι → NForest ν) :
    (∏ i ∈ s, f i).trees = ∑ i ∈ s, (f i).trees := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, NForest.trees_mul, ih, Finset.sum_insert ha]

private lemma prod_eq_one_iff {ν : ℕ} {ι : Type*} {s : Finset ι} {f : ι → NForest ν} :
    (∏ i ∈ s, f i) = 1 ↔ ∀ i ∈ s, f i = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine ⟨fun h i hi ↦ ?_, fun h ↦ by
      rw [h a (Finset.mem_insert_self a s), one_mul,
        ih.mpr fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]⟩
    have ht : (f a).trees + (∏ i ∈ s, f i).trees = 0 := by
      simpa [NForest.trees_mul] using congrArg NForest.trees h
    have ha1 : f a = 1 := NForest.ext (by simp [(add_eq_zero.mp ht).1])
    have hs1 : ∏ i ∈ s, f i = 1 := NForest.ext (by simp [(add_eq_zero.mp ht).2])
    rcases Finset.mem_insert.mp hi with rfl | his <;> [exact ha1; exact ih.mp hs1 i his]

private lemma deg_eq_one_iff {ν : ℕ} {F : NForest ν} :
    F.deg = 1 ↔ ∃ T : NTree ν, F = NForest.singleton T := by
  refine ⟨fun h ↦ ?_, fun ⟨T, h⟩ ↦ by subst h; simp⟩
  rcases List.length_eq_one_iff.mp (by rw [F.sortedTrees_length, h] : F.sortedTrees.length = 1)
    with ⟨T, hT⟩
  exact ⟨T, NForest.ext (by rw [← F.multiset_sortedTrees, hT]; simp)⟩

private lemma vertex_singleton_path {ν : ℕ} {T : NTree ν}
    (v : NForest.Vertex (NForest.singleton T)) :
    v.path = 0 :: v.path.tail ∧ (T.subtreeAt? v.path.tail).isSome := by
  rcases List.exists_cons_of_ne_nil (NForest.vertex_path_ne_nil v) with ⟨k, q, hkq⟩
  have hval := v.valid
  rw [hkq, NForest.valid_cons_iff, NForest.sortedTrees_singleton] at hval
  have hk0 : k = 0 := by simp at hval; omega
  subst hk0; simpa [hkq] using hval.2

private def embedVertex {ν : ℕ} (F : NForest ν) (r : Fin F.sortedTrees.length)
    (v : NForest.Vertex (NForest.singleton (F.sortedTrees[r]))) : NForest.Vertex F where
  path := r.1 :: v.path.tail
  valid := by rw [NForest.valid_cons_iff]; exact ⟨r.2, (vertex_singleton_path v).2⟩

private lemma embedVertex_eq_fst {ν : ℕ} (F : NForest ν) {r₁ r₂ : Fin F.sortedTrees.length}
    {v₁ : NForest.Vertex (NForest.singleton (F.sortedTrees[r₁]))}
    {v₂ : NForest.Vertex (NForest.singleton (F.sortedTrees[r₂]))}
    (h : embedVertex F r₁ v₁ = embedVertex F r₂ v₂) : r₁ = r₂ :=
  Fin.ext (List.cons.inj (congrArg NForest.Vertex.path h)).1

private lemma embedVertex_inj {ν : ℕ} (F : NForest ν) (r : Fin F.sortedTrees.length) :
    Function.Injective (embedVertex F r) := fun v₁ v₂ h ↦ NForest.Vertex.ext <| by
  rw [(vertex_singleton_path v₁).1, (vertex_singleton_path v₂).1,
    (List.cons.inj (congrArg NForest.Vertex.path h)).2]

private lemma embedVertex_le_iff {ν : ℕ} (F : NForest ν) {r₁ r₂ : Fin F.sortedTrees.length}
    {v₁ : NForest.Vertex (NForest.singleton (F.sortedTrees[r₁]))}
    {v₂ : NForest.Vertex (NForest.singleton (F.sortedTrees[r₂]))} :
    embedVertex F r₁ v₁ ≤ embedVertex F r₂ v₂ ↔
      ∃ _ : r₁ = r₂, v₁.path.tail <+: v₂.path.tail := by
  rw [NForest.vertex_le_iff]
  change r₁.1 :: v₁.path.tail <+: r₂.1 :: v₂.path.tail ↔ _
  rw [List.cons_prefix_iff]
  refine ⟨fun ⟨_, hl', hpre⟩ ↦ ?_, fun ⟨hr, hpre⟩ ↦ by subst hr; exact ⟨_, rfl, hpre⟩⟩
  obtain ⟨hk, htail⟩ := List.cons.inj hl'
  exact ⟨Fin.ext hk.symm, by simpa [htail] using hpre⟩

private lemma embedVertex_le_same_iff {ν : ℕ} (F : NForest ν) (r : Fin F.sortedTrees.length)
    {v₁ v₂ : NForest.Vertex (NForest.singleton (F.sortedTrees[r]))} :
    embedVertex F r v₁ ≤ embedVertex F r v₂ ↔ v₁ ≤ v₂ := by
  rw [embedVertex_le_iff, NForest.vertex_le_iff]
  conv_rhs => rw [(vertex_singleton_path v₁).1, (vertex_singleton_path v₂).1, List.cons_prefix_iff]
  simp

private lemma vertexSubtree_embedVertex {ν : ℕ} (F : NForest ν) (r : Fin F.sortedTrees.length)
    (v : NForest.Vertex (NForest.singleton (F.sortedTrees[r]))) :
    NForest.vertexSubtree (embedVertex F r v) = NForest.vertexSubtree v := by
  rw [NForest.vertexSubtree_def, NForest.vertexSubtree_def]
  have heq : F.subtreeAt? (embedVertex F r v).path =
      (NForest.singleton (F.sortedTrees[r])).subtreeAt? v.path := by
    change F.subtreeAt? (r.1 :: v.path.tail) = _
    rw [NForest.subtreeAt?_cons, List.getElem?_eq_getElem r.2]
    conv_rhs => rw [(vertex_singleton_path v).1, NForest.subtreeAt?_singleton_zero]
    rfl
  have hget : ∀ (o₁ o₂ : Option (NTree ν)) (_ : o₁ = o₂) (hv₁ : o₁.isSome) (hv₂ : o₂.isSome),
      o₁.get hv₁ = o₂.get hv₂ := by rintro _ _ rfl _ _; rfl
  exact hget _ _ heq _ _

private lemma multiset_bind_eq_sum {α β : Type*} (s : Finset α) (t : α → Multiset β) :
    s.val.bind t = ∑ a ∈ s, t a := by
  rw [Finset.sum_eq_multiset_sum]
  induction s.val using Multiset.induction_on with | empty => simp | cons a m ih => simp [ih]

private lemma embedVertex_pairwiseDisjoint {ν : ℕ} (F : NForest ν)
    (f : ∀ r : Fin F.sortedTrees.length, NForest.AdmCut (NForest.singleton (F.sortedTrees[r]))) :
    ((Finset.univ : Finset (Fin F.sortedTrees.length)) :
        Set (Fin F.sortedTrees.length)).PairwiseDisjoint
      (fun r ↦ (f r).support.map ⟨embedVertex F r, embedVertex_inj F r⟩) := by
  intro r₁ _ r₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; rintro σ h₁ h₂
  rcases Finset.mem_map.mp h₁ with ⟨v₁, _, rfl⟩; rcases Finset.mem_map.mp h₂ with ⟨v₂, _, heq⟩
  exact hne (embedVertex_eq_fst F heq.symm)

private noncomputable def splitCutEquiv {ν : ℕ} (F : NForest ν) :
    NForest.AdmCut F ≃
      ∀ r : Fin F.sortedTrees.length, NForest.AdmCut (NForest.singleton (F.sortedTrees[r])) where
  toFun c r :=
    { support := Finset.univ.filter fun v ↦ embedVertex F r v ∈ c.support
      antichain := fun u hu v hv huv ↦ embedVertex_inj F r <|
        c.antichain _ (Finset.mem_filter.mp hu).2 _ (Finset.mem_filter.mp hv).2
          ((embedVertex_le_same_iff F r).mpr huv) }
  invFun f :=
    { support := (Finset.univ : Finset (Fin F.sortedTrees.length)).disjiUnion
        (fun r ↦ (f r).support.map ⟨embedVertex F r, embedVertex_inj F r⟩)
        (embedVertex_pairwiseDisjoint F f)
      antichain := fun u hu v hv huv ↦ by
        rcases Finset.mem_disjiUnion.mp hu with ⟨r₁, _, hu⟩
        rcases Finset.mem_disjiUnion.mp hv with ⟨r₂, _, hv⟩
        rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
        rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
        obtain ⟨rfl, _⟩ := (embedVertex_le_iff F).mp huv
        rw [(f r₁).antichain u' hu' v' hv' ((embedVertex_le_same_iff F r₁).mp huv)] }
  left_inv c := NForest.AdmCut.ext <| Finset.ext fun σ ↦ by
    simp only [Finset.mem_disjiUnion, Finset.mem_univ, Finset.mem_map, Finset.mem_filter,
      Function.Embedding.coeFn_mk, true_and]
    refine ⟨by rintro ⟨r, v, hv, rfl⟩; exact hv, fun hσ ↦ ?_⟩
    rcases List.exists_cons_of_ne_nil (NForest.vertex_path_ne_nil σ) with ⟨k, q, hkq⟩
    have hval := (NForest.valid_cons_iff F k q).mp (hkq ▸ σ.valid)
    let r : Fin F.sortedTrees.length := ⟨k, hval.1⟩
    let v : NForest.Vertex (NForest.singleton F.sortedTrees[r]) :=
      ⟨0 :: q, by rw [NForest.subtreeAt?_singleton_zero]; exact hval.2⟩
    have heq : embedVertex F r v = σ := NForest.Vertex.ext (by simp [embedVertex, r, v, hkq])
    exact ⟨r, v, heq ▸ hσ, heq⟩
  right_inv f := funext fun r ↦ NForest.AdmCut.ext <| Finset.ext fun v ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_disjiUnion, Finset.mem_map,
      Function.Embedding.coeFn_mk, true_and]
    refine ⟨fun ⟨r', v', hv', heq⟩ ↦ ?_, fun hv ↦ ⟨r, v, hv, rfl⟩⟩
    obtain rfl := embedVertex_eq_fst F heq; obtain rfl := embedVertex_inj F r' heq; exact hv'

private lemma prunedForest_eq_prod_splitCutEquiv {ν : ℕ} (F : NForest ν) (c : NForest.AdmCut F) :
    NForest.prunedForest F c =
      ∏ r : Fin F.sortedTrees.length,
        NForest.prunedForest (NForest.singleton (F.sortedTrees[r])) (splitCutEquiv F c r) := by
  apply NForest.ext; rw [trees_prod, NForest.prunedForest_def]
  conv_lhs => rw [← (splitCutEquiv F).symm_apply_apply c]
  have hval : ((splitCutEquiv F).symm (splitCutEquiv F c)).support.val =
      (Finset.univ : Finset (Fin F.sortedTrees.length)).val.bind
        (fun r ↦ ((splitCutEquiv F c r).support.map
          ⟨embedVertex F r, embedVertex_inj F r⟩).val) :=
    Finset.disjiUnion_val _ _ (embedVertex_pairwiseDisjoint F (splitCutEquiv F c))
  dsimp only; rw [hval, Multiset.map_bind, multiset_bind_eq_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [NForest.prunedForest_def, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun v _ ↦ vertexSubtree_embedVertex F r v

private lemma shiftPaths_splitCutEquiv {ν : ℕ} (F : NForest ν) (c : NForest.AdmCut F)
    (r : Fin F.sortedTrees.length) :
    NForest.shiftPaths r.1 (c.support.image NForest.Vertex.path) =
      NForest.shiftPaths 0 ((splitCutEquiv F c r).support.image NForest.Vertex.path) := by
  ext p
  simp only [NForest.mem_shiftPaths_iff, Finset.mem_image, splitCutEquiv, Equiv.coe_fn_mk,
    Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨σ, hσ, hp⟩ ↦ ?_, fun ⟨v, hv, hp⟩ ↦ ⟨embedVertex F r v, hv, ?_⟩⟩
  · have hval := (NForest.valid_cons_iff F r.1 p).mp (hp ▸ σ.valid)
    let v : NForest.Vertex (NForest.singleton F.sortedTrees[r]) :=
      ⟨0 :: p, by rw [NForest.subtreeAt?_singleton_zero]; exact hval.2⟩
    have heq : embedVertex F r v = σ := NForest.Vertex.ext (by simp [embedVertex, v, hp])
    exact ⟨v, heq ▸ hσ, rfl⟩
  · change r.1 :: v.path.tail = r.1 :: p
    rw [show v.path.tail = p by simpa using congrArg List.tail hp]

private lemma remainderForest_eq_prod_splitCutEquiv {ν : ℕ} (F : NForest ν) (c : NForest.AdmCut F) :
    NForest.remainderForest F c =
      ∏ r : Fin F.sortedTrees.length,
        NForest.remainderForest (NForest.singleton (F.sortedTrees[r]))
          (splitCutEquiv F c r) := by
  rw [NForest.remainderForest_def]; refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [NForest.remainderForest_def, shiftPaths_splitCutEquiv F c r]
  let e : Fin (NForest.singleton (F.sortedTrees[r])).sortedTrees.length ≃ Fin 1 :=
    finCongr (by simp)
  rw [← Equiv.prod_comp e.symm, Fin.prod_univ_one]; simp [e]

private lemma card_support_eq_sum_splitCutEquiv {ν : ℕ} (F : NForest ν) (c : NForest.AdmCut F) :
    c.support.card = ∑ r : Fin F.sortedTrees.length, (splitCutEquiv F c r).support.card := by
  conv_lhs => rw [← (splitCutEquiv F).symm_apply_apply c]
  change ((Finset.univ : Finset (Fin F.sortedTrees.length)).disjiUnion
    (fun r ↦ (splitCutEquiv F c r).support.map ⟨embedVertex F r, embedVertex_inj F r⟩)
    (embedVertex_pairwiseDisjoint F (splitCutEquiv F c))).card = _
  rw [Finset.card_disjiUnion]; exact Finset.sum_congr rfl fun r _ ↦ Finset.card_map _

private lemma splitCutEquiv_rootsCut {ν : ℕ} (F : NForest ν) (r : Fin F.sortedTrees.length) :
    splitCutEquiv F (NForest.rootsCut F) r =
      NForest.rootsCut (NForest.singleton (F.sortedTrees[r])) := by
  apply NForest.admCut_singleton_eq_rootsCut
  simp only [splitCutEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
  have heq : embedVertex F r (NForest.singletonRoot (F.sortedTrees[r])) = NForest.rootVertex F r :=
    NForest.Vertex.ext (by simp [embedVertex])
  rw [heq]; change NForest.rootVertex F r ∈ F.roots
  rw [NForest.mem_roots_iff_exists_rootVertex]; exact ⟨r, rfl⟩

private lemma eq_rootsCut_iff_forall_splitCutEquiv {ν : ℕ} {F : NForest ν}
    {c : NForest.AdmCut F} :
    c = NForest.rootsCut F ↔
      ∀ r : Fin F.sortedTrees.length,
        splitCutEquiv F c r = NForest.rootsCut (NForest.singleton (F.sortedTrees[r])) :=
  ⟨fun h r ↦ h ▸ splitCutEquiv_rootsCut F r, fun h ↦
    (splitCutEquiv F).injective (funext fun r ↦ (h r).trans (splitCutEquiv_rootsCut F r).symm)⟩

private noncomputable def castCut {ν : ℕ} {F₁ F₂ : NForest ν} (h : F₁ = F₂) :
    NForest.AdmCut F₁ ≃ NForest.AdmCut F₂ := Equiv.cast (congrArg NForest.AdmCut h)

@[simp]
private lemma prunedForest_castCut {ν : ℕ} {F₁ F₂ : NForest ν} (h : F₁ = F₂)
    (c : NForest.AdmCut F₁) :
    NForest.prunedForest F₂ (castCut h c) = NForest.prunedForest F₁ c := by subst h; rfl

@[simp]
private lemma remainderForest_castCut {ν : ℕ} {F₁ F₂ : NForest ν} (h : F₁ = F₂)
    (c : NForest.AdmCut F₁) :
    NForest.remainderForest F₂ (castCut h c) = NForest.remainderForest F₁ c := by subst h; rfl

@[simp]
private lemma castCut_trans {ν : ℕ} {A B C : NForest ν} (h₁ : A = B) (h₂ : B = C)
    (c : NForest.AdmCut A) :
    castCut h₂ (castCut h₁ c) = castCut (h₁.trans h₂) c := by subst h₁ h₂; rfl

private lemma castCut_eq {α : Type*} {ν : ℕ} {P : α → NForest ν} {a b : α}
    (h : a = b) (hP : P a = P b) (f : ∀ x, NForest.AdmCut (P x)) :
    castCut hP (f a) = f b := by subst h; rfl

private lemma castCut_card {ν : ℕ} {A B : NForest ν} (h : A = B) (c : NForest.AdmCut A) :
    (castCut h c).support.card = c.support.card := by subst h; rfl

private lemma singletonRoot_mem_castCut_iff {ν : ℕ} {T₁ T₂ : NTree ν} (h : T₁ = T₂)
    (c : NForest.AdmCut (NForest.singleton T₁)) :
    NForest.singletonRoot T₂ ∈ (castCut (congrArg NForest.singleton h) c).support ↔
      NForest.singletonRoot T₁ ∈ c.support := by subst h; rfl

private lemma cut_singleton_nonroot_eq {ν : ℕ} (T : NTree ν)
    (c : NForest.AdmCut (NForest.singleton T)) (hroot : NForest.singletonRoot T ∉ c.support) :
    ∃ c' : NForest.AdmCut T.children,
      c'.support.card = c.support.card ∧
      NForest.prunedForest (NForest.singleton T) c = NForest.prunedForest T.children c' ∧
      NForest.remainderForest (NForest.singleton T) c =
        NForest.singleton (NTree.attach T.rootLabel (NForest.remainderForest T.children c')) := by
  have hTeq : T = NTree.attach T.rootLabel T.children := (NTree.attach_rootLabel_children T).symm
  let c₀ := castCut (congrArg NForest.singleton hTeq) c
  have hnot : NForest.singletonRoot (NTree.attach T.rootLabel T.children) ∉ c₀.support :=
    fun hm ↦ hroot ((singletonRoot_mem_castCut_iff hTeq c).mp hm)
  refine ⟨NForest.restrictAttachCut c₀ hnot,
    by rw [NForest.card_restrictAttachCut, castCut_card],
    by rw [← NForest.prunedForest_singleton_attach c₀ hnot, prunedForest_castCut],
    by rw [← remainderForest_castCut (congrArg NForest.singleton hTeq) c,
         NForest.remainderForest_singleton_attach c₀ hnot]⟩

private lemma remainderForest_singleton_eq_one_iff {ν : ℕ} {T : NTree ν}
    {c : NForest.AdmCut (NForest.singleton T)} :
    NForest.remainderForest (NForest.singleton T) c = 1 ↔
      c = NForest.rootsCut (NForest.singleton T) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ NForest.remainderForest_rootsCut _⟩
  by_cases hroot : NForest.singletonRoot T ∈ c.support
  · exact NForest.admCut_singleton_eq_rootsCut hroot
  · obtain ⟨_, _, _, hrem⟩ := cut_singleton_nonroot_eq T c hroot
    have hd := congrArg NForest.deg (h.symm.trans hrem); simp at hd

private lemma deg_le_one_remainderForest_singleton {ν : ℕ} (T : NTree ν)
    (c : NForest.AdmCut (NForest.singleton T)) :
    (NForest.remainderForest (NForest.singleton T) c).deg ≤ 1 := by
  by_cases hroot : NForest.singletonRoot T ∈ c.support
  · rw [NForest.remainderForest_singleton_of_root_mem hroot, NForest.deg_one]; omega
  · obtain ⟨_, _, _, hrem⟩ := cut_singleton_nonroot_eq T c hroot; rw [hrem, NForest.deg_singleton]

private lemma remainderForest_eq_one_iff {ν : ℕ} {F : NForest ν} {c : NForest.AdmCut F} :
    NForest.remainderForest F c = 1 ↔ c = NForest.rootsCut F := by
  rw [remainderForest_eq_prod_splitCutEquiv, prod_eq_one_iff, eq_rootsCut_iff_forall_splitCutEquiv]
  exact ⟨fun h r ↦ remainderForest_singleton_eq_one_iff.mp (h r (Finset.mem_univ r)),
    fun h r _ ↦ remainderForest_singleton_eq_one_iff.mpr (h r)⟩

private lemma card_filter_sortedTrees_eq_count {ν : ℕ} (F : NForest ν) (T : NTree ν) :
    (Finset.univ.filter fun r : Fin F.sortedTrees.length ↦ F.sortedTrees[r] = T).card =
      F.trees.count T := by
  have hlist : ∀ l : List (NTree ν),
      (Finset.univ.filter fun r : Fin l.length ↦ l[r] = T).card = l.count T := fun l ↦ by
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.count_cons, Finset.card_filter]
      change (∑ r : Fin (xs.length + 1), if (x :: xs)[r] = T then 1 else 0) = _
      rw [Fin.sum_univ_succ, ← Finset.card_filter]
      simp_rw [show (x :: xs)[(0 : Fin (xs.length + 1))] = x from rfl,
        show ∀ r : Fin xs.length, (x :: xs)[r.succ] = xs[r] from fun _ ↦ rfl, ih]
      by_cases hxa : x = T <;> simp only [beq_iff_eq, hxa, ↓reduceIte, add_comm]
  rw [hlist, ← F.multiset_sortedTrees]; convert (Multiset.coe_count T F.sortedTrees).symm

private lemma list_perm_cons_eraseIdx {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l.Perm (l[i] :: l.eraseIdx i) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ((ih (by simp at hi; omega)).cons x).trans (List.Perm.swap _ _ _)

private lemma exists_cutMulEquiv {ν : ℕ} (F : NForest ν) (r₀ : Fin F.sortedTrees.length) :
    ∃ e : NForest.AdmCut F ≃ NForest.AdmCut (NForest.singleton F.sortedTrees[r₀]) ×
          NForest.AdmCut (⟨F.trees.erase F.sortedTrees[r₀]⟩ : NForest ν),
      ∀ c : NForest.AdmCut F,
        NForest.prunedForest F c =
          NForest.prunedForest (NForest.singleton F.sortedTrees[r₀]) (e c).1 *
            NForest.prunedForest ⟨F.trees.erase F.sortedTrees[r₀]⟩ (e c).2 ∧
        NForest.remainderForest F c =
          NForest.remainderForest (NForest.singleton F.sortedTrees[r₀]) (e c).1 *
            NForest.remainderForest ⟨F.trees.erase F.sortedTrees[r₀]⟩ (e c).2 ∧
        (e c).1 = splitCutEquiv F c r₀ := by
  let W : NForest ν := ⟨F.trees.erase F.sortedTrees[r₀]⟩
  have hmult_er : (F.sortedTrees.eraseIdx r₀.1 : Multiset (NTree ν)) = W.trees := by
    have hms := Multiset.coe_eq_coe.mpr (list_perm_cons_eraseIdx F.sortedTrees r₀.2)
    rw [F.multiset_sortedTrees, ← Multiset.cons_coe] at hms
    change _ = F.trees.erase F.sortedTrees[r₀]
    rw [hms]; exact (Multiset.erase_cons_head _ _).symm
  have hW_eq : W.sortedTrees = F.sortedTrees.eraseIdx r₀.1 :=
    (Multiset.coe_eq_coe.mp (W.multiset_sortedTrees.trans hmult_er.symm)).eq_of_pairwise
      (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂) W.pairwise_sortedTrees
      (F.pairwise_sortedTrees.eraseIdx r₀.1)
  let idx (j : Fin W.sortedTrees.length) : Fin F.sortedTrees.length :=
    ⟨if j.1 < r₀.1 then j.1 else j.1 + 1, by
      have hj : j.1 < (F.sortedTrees.eraseIdx r₀.1).length := hW_eq ▸ j.2
      rw [List.length_eraseIdx, ite_eq_left_iff.mpr fun h ↦ absurd r₀.2 h] at hj
      split_ifs <;> omega⟩
  have hidx_ne : ∀ j, idx j ≠ r₀ := fun j h ↦ by
    simp only [idx, Fin.ext_iff] at h; split_ifs at h <;> omega
  have hidx_inj : Function.Injective idx := fun j₁ j₂ h ↦ Fin.ext (by
    simp only [idx, Fin.ext_iff] at h; split_ifs at h <;> omega)
  let inv (r : Fin F.sortedTrees.length) (hr : r ≠ r₀) : Fin W.sortedTrees.length :=
    ⟨if r.1 < r₀.1 then r.1 else r.1 - 1, by
      have : r.1 ≠ r₀.1 := Fin.val_ne_of_ne hr
      rw [hW_eq, List.length_eraseIdx, ite_eq_left_iff.mpr fun h ↦ absurd r₀.2 h]
      have := r.2; split_ifs <;> omega⟩
  have hinv : ∀ r hr, idx (inv r hr) = r := fun r hr ↦ Fin.ext (by
    have : r.1 ≠ r₀.1 := Fin.val_ne_of_ne hr; dsimp [idx, inv]; split_ifs <;> omega)
  have hget : ∀ j : Fin W.sortedTrees.length, F.sortedTrees[idx j] = W.sortedTrees[j] := fun j ↦ by
    have hw : W.sortedTrees[j.1] = (F.sortedTrees.eraseIdx r₀.1)[j.1]'(hW_eq ▸ j.2) :=
      List.getElem_of_eq hW_eq j.2
    change F.sortedTrees[if j.1 < r₀.1 then j.1 else j.1 + 1]'(idx j).2 = W.sortedTrees[j.1]
    rw [hw, List.getElem_eraseIdx]; split_ifs <;> rfl
  let mid :
      (∀ r : Fin F.sortedTrees.length, NForest.AdmCut (NForest.singleton F.sortedTrees[r])) ≃
      NForest.AdmCut (NForest.singleton F.sortedTrees[r₀]) × NForest.AdmCut W :=
    { toFun := fun f ↦ (f r₀, (splitCutEquiv W).symm fun j ↦
        castCut (congrArg NForest.singleton (hget j)) (f (idx j)))
      invFun := fun p r ↦ if hr : r = r₀ then
          castCut (congrArg (fun i ↦ NForest.singleton F.sortedTrees[i]) hr.symm) p.1
        else
          castCut (congrArg NForest.singleton (hinv r hr ▸ hget (inv r hr)).symm)
            (splitCutEquiv W p.2 (inv r hr))
      left_inv := fun f ↦ funext fun r ↦ by
        dsimp only; by_cases hr : r = r₀
        · rw [dite_eq_left hr]
          exact castCut_eq (P := fun i ↦ NForest.singleton F.sortedTrees[i]) hr.symm _ f
        · rw [dite_eq_right hr, (splitCutEquiv W).apply_symm_apply, castCut_trans]
          exact castCut_eq (P := fun i ↦ NForest.singleton F.sortedTrees[i]) (hinv r hr) _ f
      right_inv := fun ⟨c₁, c₂⟩ ↦ Prod.ext (by dsimp only; exact dite_eq_left rfl) <|
        (splitCutEquiv W).injective <| funext fun j ↦ by
          dsimp only; rw [(splitCutEquiv W).apply_symm_apply, dite_eq_right (hidx_ne j),
            castCut_trans]
          exact castCut_eq (P := fun k ↦ NForest.singleton W.sortedTrees[k])
            (Fin.ext (by dsimp [idx, inv]; split_ifs <;> omega)) _ (splitCutEquiv W c₂) }
  let e := (splitCutEquiv F).trans mid
  have hprod : ∀ (c : NForest.AdmCut F)
      (g : ∀ T : NTree ν, NForest.AdmCut (NForest.singleton T) → NForest ν),
      (∀ {T₁ T₂ : NTree ν} (h : T₁ = T₂) (d : NForest.AdmCut (NForest.singleton T₁)),
        g T₂ (castCut (congrArg NForest.singleton h) d) = g T₁ d) →
      (∏ r : Fin F.sortedTrees.length, g F.sortedTrees[r] (splitCutEquiv F c r)) =
        g F.sortedTrees[r₀] (e c).1 *
          ∏ j : Fin W.sortedTrees.length, g W.sortedTrees[j] (splitCutEquiv W (e c).2 j) := by
    intro c g hg
    rw [Finset.prod_eq_mul_prod_sdiff_singleton r₀ _ (fun h ↦ absurd (Finset.mem_univ r₀) h)]
    refine congrArg (_ * ·) <| (Finset.prod_bij (fun j _ ↦ idx j)
      (fun j _ ↦ Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, Finset.notMem_singleton.mpr (hidx_ne j)⟩)
      (fun _ _ _ _ h ↦ hidx_inj h) (fun r hr ↦
        let hr' := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hr).2
        ⟨inv r hr', Finset.mem_univ _, hinv r hr'⟩) fun j _ ↦ ?_).symm
    change g W.sortedTrees[j] (splitCutEquiv W ((splitCutEquiv W).symm fun j ↦
        castCut (congrArg NForest.singleton (hget j)) (splitCutEquiv F c (idx j))) j) = _
    rw [(splitCutEquiv W).apply_symm_apply, hg (hget j)]
  refine ⟨e, fun c ↦ ⟨?_, ?_, rfl⟩⟩
  · rw [prunedForest_eq_prod_splitCutEquiv F c, prunedForest_eq_prod_splitCutEquiv W (e c).2]
    exact hprod c (fun T d ↦ NForest.prunedForest (NForest.singleton T) d)
      fun h d ↦ prunedForest_castCut _ d
  · rw [remainderForest_eq_prod_splitCutEquiv F c, remainderForest_eq_prod_splitCutEquiv W (e c).2]
    exact hprod c (fun T d ↦ NForest.remainderForest (NForest.singleton T) d)
      fun h d ↦ remainderForest_castCut _ d

private def liftAttachVertex {ν : ℕ} (n : NIndex ν) {G : NForest ν} (v : NForest.Vertex G) :
    NForest.Vertex (NForest.singleton (NTree.attach n G)) where
  path := 0 :: v.path
  valid := by
    rw [NForest.subtreeAt?_singleton_zero]
    rcases List.exists_cons_of_ne_nil (NForest.vertex_path_ne_nil v) with ⟨i, p, hp⟩
    rw [hp, NForest.subtreeAt?_attach_cons, ← hp]; exact v.valid

private noncomputable def liftAttachCut {ν : ℕ} (n : NIndex ν) (G : NForest ν)
    (c' : NForest.AdmCut G) :
    { c : NForest.AdmCut (NForest.singleton (NTree.attach n G)) //
      NForest.singletonRoot (NTree.attach n G) ∉ c.support } :=
  let lift : NForest.Vertex G ↪ NForest.Vertex (NForest.singleton (NTree.attach n G)) :=
    ⟨liftAttachVertex n, fun _ _ h ↦
      NForest.Vertex.ext (List.cons.inj (congrArg NForest.Vertex.path h)).2⟩
  ⟨{ support := c'.support.map lift
     antichain := fun u hu v hv huv ↦ by
       rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
       rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
       have huv' : u' ≤ v' := by
         rw [NForest.vertex_le_iff] at huv ⊢
         rcases List.cons_prefix_iff.mp huv with ⟨_, hl, hp⟩
         simpa [(List.cons.inj hl).2] using hp
       rw [c'.antichain u' hu' v' hv' huv'] }, by
    simp only [Finset.mem_map]; rintro ⟨v, _, hv⟩
    have hp := congrArg NForest.Vertex.path hv
    rw [NForest.path_singletonRoot] at hp
    exact NForest.vertex_path_ne_nil v (List.cons.inj hp).2⟩

private lemma mem_restrictAttachCut_iff {ν : ℕ} {n : NIndex ν} {G : NForest ν}
    (c : NForest.AdmCut (NForest.singleton (NTree.attach n G)))
    (hroot : NForest.singletonRoot (NTree.attach n G) ∉ c.support) (v : NForest.Vertex G) :
    v ∈ (NForest.restrictAttachCut c hroot).support ↔
      ∃ σ ∈ c.support, σ.path = 0 :: v.path := by
  change v ∈ c.support.attach.image (fun ⟨σ, hσ⟩ ↦
    NForest.restrictAttachPath n G σ fun h ↦ hroot (h ▸ hσ)) ↔ _
  rw [Finset.mem_image]
  refine ⟨fun ⟨⟨σ, hσ⟩, _, hv⟩ ↦ ⟨σ, hσ, ?_⟩, fun ⟨σ, hσ, hpath⟩ ↦
    ⟨⟨σ, hσ⟩, Finset.mem_attach _ _, NForest.Vertex.ext (by
      change σ.path.tail = v.path; rw [hpath]; rfl)⟩⟩
  conv_rhs => rw [congrArg NForest.Vertex.path hv.symm]
  exact (vertex_singleton_path σ).1

private lemma restrictAttachCut_inj {ν : ℕ} {n : NIndex ν} {G : NForest ν}
    {c₁ c₂ : NForest.AdmCut (NForest.singleton (NTree.attach n G))}
    {h₁ : NForest.singletonRoot (NTree.attach n G) ∉ c₁.support}
    {h₂ : NForest.singletonRoot (NTree.attach n G) ∉ c₂.support}
    (heq : NForest.restrictAttachCut c₁ h₁ = NForest.restrictAttachCut c₂ h₂) : c₁ = c₂ := by
  apply NForest.AdmCut.ext; ext σ
  by_cases hσ : σ = NForest.singletonRoot (NTree.attach n G)
  · subst hσ; exact iff_of_false h₁ h₂
  · have hmem : ∀ {c : NForest.AdmCut (NForest.singleton (NTree.attach n G))}
        (hc : NForest.singletonRoot (NTree.attach n G) ∉ c.support),
        σ ∈ c.support ↔ NForest.restrictAttachPath n G σ hσ ∈
          (NForest.restrictAttachCut c hc).support := fun hc ↦ by
      rw [mem_restrictAttachCut_iff]
      exact ⟨fun hs ↦ ⟨σ, hs, (vertex_singleton_path σ).1⟩, fun ⟨τ, ht, htp⟩ ↦
        NForest.Vertex.ext ((vertex_singleton_path σ).1.trans htp.symm) ▸ ht⟩
    rw [hmem h₁, hmem h₂, heq]

private lemma restrictAttachCut_liftAttachCut {ν : ℕ} {n : NIndex ν} {G : NForest ν}
    (c' : NForest.AdmCut G) :
    NForest.restrictAttachCut (liftAttachCut n G c').1 (liftAttachCut n G c').2 = c' := by
  apply NForest.AdmCut.ext; ext v
  rw [mem_restrictAttachCut_iff]
  simp only [liftAttachCut, Finset.mem_map]
  exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, hp⟩ ↦ NForest.Vertex.ext (List.cons.inj hp).2 ▸ hu,
    fun hv ↦ ⟨liftAttachVertex n v, ⟨v, hv, rfl⟩, rfl⟩⟩

private lemma nforest_mul_left_cancel {ν : ℕ} {A B C : NForest ν} (h : A * B = A * C) : B = C :=
  NForest.ext <| add_left_cancel (a := A.trees)
    (by simpa [NForest.trees_mul] using congrArg NForest.trees h)

private lemma attach_inj_iff {ν : ℕ} {n₁ n₂ : NIndex ν} {H₁ H₂ : NForest ν} :
    NTree.attach n₁ H₁ = NTree.attach n₂ H₂ ↔ n₁ = n₂ ∧ H₁ = H₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg NTree.rootLabel h, by simpa using congrArg NTree.children h⟩,
    fun ⟨h₁, h₂⟩ ↦ by subst h₁ h₂; rfl⟩

private lemma singleton_mul_eq_iff {ν : ℕ} {U : NTree ν} {B F : NForest ν} :
    NForest.singleton U * B = F ↔ U ∈ F.trees ∧ B = ⟨F.trees.erase U⟩ := by
  refine ⟨fun h ↦ ?_, fun ⟨hmem, hB⟩ ↦ ?_⟩
  · have ht : U ::ₘ B.trees = F.trees := by
      simpa [NForest.trees_mul, NForest.trees_singleton] using congrArg NForest.trees h
    exact ⟨ht ▸ Multiset.mem_cons_self U B.trees,
      NForest.ext (by rw [← ht, Multiset.erase_cons_head])⟩
  · subst hB; ext1
    simpa [NForest.trees_mul, NForest.trees_singleton] using Multiset.cons_erase hmem

private lemma cutMult_one_right {ν : ℕ} (F₁ B : NForest ν) :
    NForest.cutMult F₁ 1 B = if B = F₁ then 1 else 0 := by
  rw [cutMult_eq]
  by_cases hB : B = F₁
  · subst hB
    have hp : NForest.cutPairs B 1 B = {NForest.rootsCut B} := by
      ext c; rw [NForest.mem_cutPairs_iff, Finset.mem_singleton]
      exact ⟨fun ⟨_, hc1⟩ ↦ remainderForest_eq_one_iff.mp hc1,
        fun hc ↦ hc ▸ ⟨NForest.prunedForest_rootsCut B, NForest.remainderForest_rootsCut B⟩⟩
    simp [hp]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hB, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro c hc; obtain ⟨h1, h2⟩ := NForest.mem_cutPairs_iff.mp hc
    obtain rfl := remainderForest_eq_one_iff.mp h2
    rw [NForest.prunedForest_rootsCut] at h1; exact hB h1

private lemma count_prod_deg_le_one {ν : ℕ} {n : ℕ} (R : Fin n → NForest ν)
    (hdeg : ∀ r, (R r).deg ≤ 1) (U : NTree ν) :
    (Finset.univ.filter fun r : Fin n ↦ R r = NForest.singleton U).card =
      (∏ r : Fin n, R r).trees.count U := by
  rw [trees_prod, Multiset.count_sum', Finset.card_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hU : R r = NForest.singleton U
  · simp [hU, NForest.trees_singleton]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hU]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hdeg r) with hr0 | hr1
    · have hR1 : R r = 1 := NForest.ext (Multiset.card_eq_zero.mp hr0); simp [hR1]
    · obtain ⟨V, hV⟩ := deg_eq_one_iff.mp hr1
      have hVU : V ≠ U := fun h ↦ hU (hV.trans (congrArg NForest.singleton h))
      rw [hV, NForest.trees_singleton, Multiset.count_singleton,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hVU]

private lemma cutMult_mul_singleton_eq {ν : ℕ} (U : NTree ν) (W F₁ F : NForest ν) :
    NForest.cutMult F₁ (NForest.singleton U * W) F * (NForest.singleton U * W).trees.count U =
      ∑ V ∈ F.trees.toFinset, ∑ p ∈ forestSplits F₁,
        NForest.cutMult p.1 (NForest.singleton U) (NForest.singleton V) *
          NForest.cutMult p.2 W ⟨F.trees.erase V⟩ * F.trees.count V := by
  let F₂ := NForest.singleton U * W
  let S := ((NForest.cutPairs F₁ F₂ F) ×ˢ (Finset.univ : Finset (Fin F.sortedTrees.length))).filter
    fun x ↦ NForest.remainderForest (NForest.singleton F.sortedTrees[x.2])
      (splitCutEquiv F x.1 x.2) = NForest.singleton U
  have hS1 : S.card = NForest.cutMult F₁ F₂ F * F₂.trees.count U := by
    rw [cutMult_eq, Finset.card_filter, Finset.sum_product]
    have hrow : ∀ c ∈ NForest.cutPairs F₁ F₂ F,
        (∑ r : Fin F.sortedTrees.length,
          if NForest.remainderForest (NForest.singleton F.sortedTrees[r])
              (splitCutEquiv F c r) = NForest.singleton U then 1 else 0) = F₂.trees.count U :=
      fun c hc ↦ by
        rw [← Finset.card_filter, count_prod_deg_le_one _
          (fun r ↦ deg_le_one_remainderForest_singleton _ _),
          ← remainderForest_eq_prod_splitCutEquiv F c, (NForest.mem_cutPairs_iff.mp hc).2]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
  have hS2 : S.card = ∑ r₀ : Fin F.sortedTrees.length,
      ∑ p ∈ forestSplits F₁,
        NForest.cutMult p.1 (NForest.singleton U) (NForest.singleton F.sortedTrees[r₀]) *
          NForest.cutMult p.2 W ⟨F.trees.erase F.sortedTrees[r₀]⟩ := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
    let V := F.sortedTrees[r₀]; let B : NForest ν := ⟨F.trees.erase V⟩
    obtain ⟨e, he⟩ := exists_cutMulEquiv F r₀
    let R := (forestSplits F₁).sigma fun p ↦
      (NForest.cutPairs p.1 (NForest.singleton U) (NForest.singleton V)) ×ˢ
        (NForest.cutPairs p.2 W B)
    have hLR : ((NForest.cutPairs F₁ F₂ F).filter fun c ↦
        NForest.remainderForest (NForest.singleton V) (splitCutEquiv F c r₀) =
          NForest.singleton U).card = R.card := by
      refine Finset.card_bij
        (fun c _ ↦ ⟨(NForest.prunedForest (NForest.singleton V) (e c).1,
          NForest.prunedForest B (e c).2), (e c).1, (e c).2⟩) ?_ ?_ ?_
      · intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hcP, hremU⟩
        obtain ⟨hpF, hrF⟩ := NForest.mem_cutPairs_iff.mp hcP
        obtain ⟨hP, hR, h1⟩ := he c
        have hrem1 : NForest.remainderForest (NForest.singleton V) (e c).1 =
            NForest.singleton U := by rwa [h1]
        have hrem2 : NForest.remainderForest B (e c).2 = W :=
          nforest_mul_left_cancel (A := NForest.singleton U)
            (by rw [hrem1] at hR; rw [← hR]; exact hrF)
        exact Finset.mem_sigma.mpr ⟨mem_forestSplits_iff.mpr (hP.symm.trans hpF),
          Finset.mem_product.mpr ⟨NForest.mem_cutPairs_iff.mpr ⟨rfl, hrem1⟩,
            NForest.mem_cutPairs_iff.mpr ⟨rfl, hrem2⟩⟩⟩
      · intro c₁ _ c₂ _ heq
        have hprod := eq_of_heq (Sigma.ext_iff.mp heq).2
        exact e.injective (Prod.ext (congrArg Prod.fst hprod) (congrArg Prod.snd hprod))
      · rintro ⟨p, c₁, c₂⟩ hmem
        rcases Finset.mem_sigma.mp hmem with ⟨hp, hc⟩
        rcases Finset.mem_product.mp hc with ⟨hc₁, hc₂⟩
        rw [mem_forestSplits_iff] at hp; rw [NForest.mem_cutPairs_iff] at hc₁ hc₂
        let c := e.symm (c₁, c₂); obtain ⟨hP, hR, h1⟩ := he c
        have hec : e c = (c₁, c₂) := e.apply_symm_apply (c₁, c₂)
        exact ⟨c, Finset.mem_filter.mpr ⟨NForest.mem_cutPairs_iff.mpr
            ⟨by rw [hP, hec, hc₁.1, hc₂.1, hp], by rw [hR, hec, hc₁.2, hc₂.2]⟩,
            by rw [← h1, hec, hc₁.2]⟩,
          Sigma.ext (by rw [hec, hc₁.1, hc₂.1]) (heq_of_eq (by rw [hec]))⟩
    rw [← Finset.card_filter]; refine hLR.trans ?_; simp [R, V, B, Finset.card_sigma, cutMult_eq]
  rw [← hS1, hS2]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := F.trees.toFinset)
    (g := fun r₀ : Fin F.sortedTrees.length ↦ F.sortedTrees[r₀])
    (fun r₀ _ ↦ Multiset.mem_toFinset.mpr (F.mem_sortedTrees_iff.mp (List.getElem_mem r₀.2)))]
  refine Finset.sum_congr rfl fun V _ ↦ ?_
  rw [Finset.sum_congr rfl (fun r₀ hr₀ ↦ by rw [(Finset.mem_filter.mp hr₀).2]),
    Finset.sum_const, smul_eq_mul, card_filter_sortedTrees_eq_count, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

private lemma cutMult_singleton_attach_eq {ν : ℕ} (F₁ G : NForest ν) (n : NIndex ν) (V : NTree ν) :
    NForest.cutMult F₁ (NForest.singleton (NTree.attach n G)) (NForest.singleton V) =
      if V.rootLabel = n then NForest.cutMult F₁ G V.children else 0 := by
  by_cases hVn : V.rootLabel = n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hVn h, cutMult_eq, cutMult_eq]
    have hV : V = NTree.attach n V.children := by
      conv_lhs => rw [← V.attach_rootLabel_children, hVn]
    have hF := congrArg NForest.singleton hV
    have hnr : ∀ {c : NForest.AdmCut (NForest.singleton V)},
        NForest.remainderForest (NForest.singleton V) c =
          NForest.singleton (NTree.attach n G) →
        NForest.singletonRoot (NTree.attach n V.children) ∉ (castCut hF c).support := by
      intro c hr hm
      rw [← remainderForest_castCut hF c, NForest.remainderForest_singleton_of_root_mem hm] at hr
      have hd := congrArg NForest.deg hr; simp at hd
    refine Finset.card_bij (fun c hc ↦ NForest.restrictAttachCut (castCut hF c)
        (hnr (NForest.mem_cutPairs_iff.mp hc).2)) ?_ ?_ ?_
    · intro c hc; obtain ⟨hp, hr⟩ := NForest.mem_cutPairs_iff.mp hc
      rw [NForest.mem_cutPairs_iff]
      refine ⟨?_, ?_⟩
      · rw [← NForest.prunedForest_singleton_attach (castCut hF c) (hnr hr),
          prunedForest_castCut, hp]
      · have hrem := NForest.remainderForest_singleton_attach (castCut hF c) (hnr hr)
        rw [remainderForest_castCut, hr] at hrem
        have hrem' := congrArg NForest.trees hrem
        simp only [NForest.trees_singleton, Multiset.singleton_inj] at hrem'
        exact (attach_inj_iff.mp hrem').2.symm
    · intro c₁ _ c₂ _ heq; exact (castCut hF).injective (restrictAttachCut_inj heq)
    · intro c' hc'; obtain ⟨hp', hr'⟩ := NForest.mem_cutPairs_iff.mp hc'
      let x := liftAttachCut n V.children c'; let c := (castCut hF).symm x.1
      have hcx : castCut hF c = x.1 := (castCut hF).apply_symm_apply x.1
      have hres := restrictAttachCut_liftAttachCut (n := n) c'
      refine ⟨c, NForest.mem_cutPairs_iff.mpr
        ⟨by rw [← prunedForest_castCut hF c, hcx,
              NForest.prunedForest_singleton_attach x.1 x.2, hres, hp'],
         by rw [← remainderForest_castCut hF c, hcx,
              NForest.remainderForest_singleton_attach x.1 x.2, hres, hr']⟩, ?_⟩
      have hsub : ∀ {d₁ d₂ : NForest.AdmCut (NForest.singleton (NTree.attach n V.children))}
          (_ : d₁ = d₂) (h₁ : _) (h₂ : _),
          NForest.restrictAttachCut d₁ h₁ = NForest.restrictAttachCut d₂ h₂ := by
        rintro _ _ rfl _ _; rfl
      exact (hsub hcx _ x.2).trans hres
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hVn, cutMult_eq, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro c hc; have hr := (NForest.mem_cutPairs_iff.mp hc).2
    have hnot : NForest.singletonRoot V ∉ c.support := fun hm ↦ by
      rw [NForest.remainderForest_singleton_of_root_mem hm] at hr
      have hd := congrArg NForest.deg hr; simp at hd
    obtain ⟨_, _, _, hrem⟩ := cut_singleton_nonroot_eq V c hnot
    rw [hrem] at hr
    have hr' := congrArg NForest.trees hr
    simp only [NForest.trees_singleton, Multiset.singleton_inj] at hr'
    exact hVn (attach_inj_iff.mp hr').1

private lemma cutSourceFinset_one_right {ν : ℕ} (F₁ : NForest ν) :
    cutSourceFinset F₁ 1 = {F₁} := by
  ext F; rw [mem_cutSourceFinset_iff, Finset.mem_singleton]
  refine ⟨fun ⟨c, h1, hc1⟩ ↦ ?_, fun h ↦
    h ▸ ⟨NForest.rootsCut F, NForest.prunedForest_rootsCut F, NForest.remainderForest_rootsCut F⟩⟩
  obtain rfl := remainderForest_eq_one_iff.mp hc1; rw [← h1, NForest.prunedForest_rootsCut]

private lemma coarmould_comp_one {ν : ℕ} (a : NonlinPart ν) (F₁ : NForest ν) :
    NForest.coarmould a F₁ ∘ₗ NForest.coarmould a 1 =
      ∑ F ∈ cutSourceFinset F₁ 1, NForest.cutMult F₁ 1 F • NForest.coarmould a F := by
  rw [cutSourceFinset_one_right, Finset.sum_singleton, cutMult_one_right,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_smul, NForest.coarmould_one, LinearMap.comp_id]

private lemma singleton_headD_of_deg_eq_one {ν : ℕ} {A : NForest ν} (U : NTree ν)
    (h : A.deg = 1) : A = NForest.singleton (A.sortedTrees.headD U) := by
  obtain ⟨V, rfl⟩ := deg_eq_one_iff.mp h; simp

private lemma mul_mem_cutSourceFinset {ν : ℕ} {U : NTree ν} {W F₁ A B : NForest ν}
    {p : NForest ν × NForest ν} (hp : p ∈ forestSplits F₁)
    (hA : A ∈ cutSourceFinset p.1 (NForest.singleton U)) (hA1 : A.deg = 1)
    (hB : B ∈ cutSourceFinset p.2 W) :
    A * B ∈ cutSourceFinset F₁ (NForest.singleton U * W) := by
  obtain ⟨V, rfl⟩ := deg_eq_one_iff.mp hA1; let F := NForest.singleton V * B
  obtain ⟨c₁, hc₁⟩ := mem_cutSourceFinset_iff.mp hA
  obtain ⟨c₂, hc₂⟩ := mem_cutSourceFinset_iff.mp hB
  have hmemV : V ∈ F.trees.toFinset := Multiset.mem_toFinset.mpr (singleton_mul_eq_iff.mp rfl).1
  have hprod_pos : 0 < NForest.cutMult F₁ (NForest.singleton U * W) F *
      (NForest.singleton U * W).trees.count U := by
    rw [cutMult_mul_singleton_eq U W F₁ F]
    have hterm : 0 < NForest.cutMult p.1 (NForest.singleton U) (NForest.singleton V) *
        NForest.cutMult p.2 W ⟨F.trees.erase V⟩ * F.trees.count V := by
      rw [show (⟨F.trees.erase V⟩ : NForest ν) = B from (singleton_mul_eq_iff.mp rfl).2.symm]
      exact Nat.mul_pos (Nat.mul_pos (Finset.card_pos.mpr ⟨c₁, NForest.mem_cutPairs_iff.mpr hc₁⟩)
        (Finset.card_pos.mpr ⟨c₂, NForest.mem_cutPairs_iff.mpr hc₂⟩))
        (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hmemV))
    refine lt_of_lt_of_le hterm (le_trans (Finset.single_le_sum
      (f := fun p' : NForest ν × NForest ν ↦
        NForest.cutMult p'.1 (NForest.singleton U) (NForest.singleton V) *
          NForest.cutMult p'.2 W ⟨F.trees.erase V⟩ * F.trees.count V)
      (fun _ _ ↦ Nat.zero_le _) hp) (Finset.single_le_sum (f := fun V' : NTree ν ↦
        ∑ p' ∈ forestSplits F₁, NForest.cutMult p'.1 (NForest.singleton U) (NForest.singleton V') *
          NForest.cutMult p'.2 W ⟨F.trees.erase V'⟩ * F.trees.count V')
      (fun _ _ ↦ Nat.zero_le _) hmemV))
  have hpos := Nat.pos_of_mul_pos_right hprod_pos
  by_contra hnot; rw [cutMult_eq_zero_of_not_mem hnot] at hpos; omega

private lemma sum_comp_mul_formula {ν : ℕ} (a : NonlinPart ν) (F₁ : NForest ν)
    (U : NTree ν) (W : NForest ν) :
    ∑ p ∈ forestSplits F₁,
      ∑ A ∈ (cutSourceFinset p.1 (NForest.singleton U)).filter (fun A ↦ A.deg = 1),
        ∑ B ∈ cutSourceFinset p.2 W,
          (NForest.cutMult p.1 (NForest.singleton U) A * NForest.cutMult p.2 W B *
            (A * B).trees.count (A.sortedTrees.headD U)) • NForest.coarmould a (A * B) =
      (NForest.singleton U * W).trees.count U •
        ∑ F ∈ cutSourceFinset F₁ (NForest.singleton U * W),
          NForest.cutMult F₁ (NForest.singleton U * W) F • NForest.coarmould a F := by
  let F₂ := NForest.singleton U * W
  let T₃ := (forestSplits F₁).sigma fun p ↦
    ((cutSourceFinset p.1 (NForest.singleton U)).filter fun A ↦ A.deg = 1) ×ˢ
      cutSourceFinset p.2 W
  have hmaps : ∀ x ∈ T₃, x.2.1 * x.2.2 ∈ cutSourceFinset F₁ F₂ := by
    rintro ⟨p, A, B⟩ hx; rcases Finset.mem_sigma.mp hx with ⟨hp, hAB⟩
    rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
    exact mul_mem_cutSourceFinset hp (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2 hB
  have hsig :
      (∑ p ∈ forestSplits F₁,
        ∑ A ∈ (cutSourceFinset p.1 (NForest.singleton U)).filter (fun A ↦ A.deg = 1),
          ∑ B ∈ cutSourceFinset p.2 W,
            (NForest.cutMult p.1 (NForest.singleton U) A * NForest.cutMult p.2 W B *
              (A * B).trees.count (A.sortedTrees.headD U)) • NForest.coarmould a (A * B)) =
        ∑ x ∈ T₃, (NForest.cutMult x.1.1 (NForest.singleton U) x.2.1 *
          NForest.cutMult x.1.2 W x.2.2 *
          (x.2.1 * x.2.2).trees.count (x.2.1.sortedTrees.headD U)) •
          NForest.coarmould a (x.2.1 * x.2.2) := by
    simp_rw [← Finset.sum_product']; exact Finset.sum_sigma' (forestSplits F₁) _ _
  rw [hsig, Finset.smul_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [Finset.sum_congr rfl (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]),
    ← Finset.sum_smul, smul_smul, mul_comm (F₂.trees.count U)]
  congr 1
  have hmult := cutMult_mul_singleton_eq U W F₁ F
  rw [Finset.sum_comm, ← Finset.sum_product'] at hmult
  let R₃ := ((forestSplits F₁) ×ˢ F.trees.toFinset).filter fun y ↦
    NForest.singleton y.2 ∈ cutSourceFinset y.1.1 (NForest.singleton U) ∧
      (⟨F.trees.erase y.2⟩ : NForest ν) ∈ cutSourceFinset y.1.2 W
  have hR₃ : ∑ y ∈ R₃,
      NForest.cutMult y.1.1 (NForest.singleton U) (NForest.singleton y.2) *
        NForest.cutMult y.1.2 W ⟨F.trees.erase y.2⟩ * F.trees.count y.2 =
      NForest.cutMult F₁ F₂ F * F₂.trees.count U := by
    rw [hmult]; refine Finset.sum_filter_of_ne fun ⟨p, V⟩ _ hne ↦ ⟨?_, ?_⟩ <;>
      · by_contra hnot; rw [cutMult_eq_zero_of_not_mem hnot] at hne; simp at hne
  rw [← hR₃]; symm
  refine Finset.sum_bij (κ := (_ : NForest ν × NForest ν) × NForest ν × NForest ν)
    (fun y _ ↦ ⟨y.1, (NForest.singleton y.2, ⟨F.trees.erase y.2⟩)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨p, V⟩ hy; rcases Finset.mem_filter.mp hy with ⟨hyP, hV, hB⟩
    rcases Finset.mem_product.mp hyP with ⟨hp, hVm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hp, Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hV, NForest.deg_singleton V⟩, hB⟩⟩,
      singleton_mul_eq_iff.mpr ⟨Multiset.mem_toFinset.mp hVm, rfl⟩⟩
  · rintro ⟨p₁, V₁⟩ _ ⟨p₂, V₂⟩ _ heq
    have : V₁ = V₂ := by
      simpa using congrArg NForest.trees (Prod.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp heq).2)).1
    rcases Sigma.ext_iff.mp heq with ⟨rfl, _⟩; subst this; rfl
  · rintro ⟨p, ⟨A, B⟩⟩ hx; rcases Finset.mem_filter.mp hx with ⟨hxT, heq⟩
    rcases Finset.mem_sigma.mp hxT with ⟨hp, hAB⟩; rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
    obtain ⟨V, rfl⟩ := deg_eq_one_iff.mp (Finset.mem_filter.mp hA).2
    obtain ⟨hmem, rfl⟩ := singleton_mul_eq_iff.mp heq
    exact ⟨(p, V), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hp, Multiset.mem_toFinset.mpr hmem⟩, (Finset.mem_filter.mp hA).1, hB⟩, rfl⟩
  · rintro ⟨p, V⟩ _; simp

private lemma coarmould_comp_attach {ν : ℕ} (a : NonlinPart ν) (F₁ : NForest ν)
    (n : NIndex ν) (G : NForest ν)
    (ih : ∀ A : NForest ν, NForest.coarmould a A ∘ₗ NForest.coarmould a G =
      ∑ H ∈ cutSourceFinset A G, NForest.cutMult A G H • NForest.coarmould a H) :
    NForest.coarmould a F₁ ∘ₗ NForest.coarmould a (NForest.singleton (NTree.attach n G)) =
      ∑ F ∈ cutSourceFinset F₁ (NForest.singleton (NTree.attach n G)),
        NForest.cutMult F₁ (NForest.singleton (NTree.attach n G)) F • NForest.coarmould a F := by
  let U₀ := NTree.attach n G
  have hlhs : NForest.coarmould a F₁ ∘ₗ NForest.coarmould a (NForest.singleton U₀) =
      ∑ p ∈ forestSplits F₁, ∑ H ∈ cutSourceFinset p.1 G,
        (NForest.cutMult p.1 G H *
          (NForest.singleton (NTree.attach n H) * p.2).trees.count (NTree.attach n H)) •
          NForest.coarmould a (NForest.singleton (NTree.attach n H) * p.2) := by
    refine LinearMap.ext fun φ ↦ ?_
    rw [LinearMap.comp_apply, NForest.coarmould_attach, LinearMap.sum_apply, map_sum]
    simp only [LinearMap.comp_apply, Algebra.lsmul_coe, smul_eq_mul, Derivation.coeFn_coe]
    have hterm : ∀ i : Fin ν, NForest.coarmould a F₁
        (NForest.coarmould a G (a.aCoeff i n • MvPowerSeries.monomial (n.shiftNat i) 1) *
          MvPowerSeries.pderiv (R := ℂ) i φ) =
        ∑ p ∈ forestSplits F₁, ∑ H ∈ cutSourceFinset p.1 G, NForest.cutMult p.1 G H •
          (NForest.coarmouldTree a (NTree.attach n H) (MvPowerSeries.X i) *
            NForest.coarmould a p.2 (MvPowerSeries.pderiv (R := ℂ) i φ)) := fun i ↦ by
      rw [coarmould_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hih := LinearMap.congr_fun (ih p.1)
        (a.aCoeff i n • MvPowerSeries.monomial (n.shiftNat i) 1)
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply] at hih
      rw [hih, Finset.sum_mul]; refine Finset.sum_congr rfl fun H _ ↦ by
        rw [coarmouldTree_attach_X, ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ,
          Algebra.smul_mul_assoc]
    simp_rw [hterm]; rw [Finset.sum_comm]; simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    have hcnt := LinearMap.congr_fun
      (count_smul_coarmould_singleton_mul a (NTree.attach n H) p.2) φ
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, Algebra.lsmul_coe, smul_eq_mul,
      LinearMap.smul_apply, Derivation.coeFn_coe] at hcnt
    rw [← Finset.smul_sum, ← hcnt, smul_smul, mul_comm (NForest.cutMult p.1 G H)]
  have hbridge :
      ∑ p ∈ forestSplits F₁, ∑ H ∈ cutSourceFinset p.1 G,
        (NForest.cutMult p.1 G H *
          (NForest.singleton (NTree.attach n H) * p.2).trees.count (NTree.attach n H)) •
          NForest.coarmould a (NForest.singleton (NTree.attach n H) * p.2) =
      ∑ p ∈ forestSplits F₁,
        ∑ A ∈ (cutSourceFinset p.1 (NForest.singleton U₀)).filter (fun A ↦ A.deg = 1),
          ∑ B ∈ cutSourceFinset p.2 1,
            (NForest.cutMult p.1 (NForest.singleton U₀) A * NForest.cutMult p.2 1 B *
              (A * B).trees.count (A.sortedTrees.headD U₀)) • NForest.coarmould a (A * B) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    conv_rhs =>
      arg 2; ext A
      rw [cutSourceFinset_one_right, Finset.sum_singleton, cutMult_one_right,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
    refine Finset.sum_bij (fun H _ ↦ NForest.singleton (NTree.attach n H)) ?_ ?_ ?_ ?_
    · intro H hH; obtain ⟨c, hc⟩ := mem_cutSourceFinset_iff.mp hH
      have hpos : 0 < NForest.cutMult p.1 (NForest.singleton U₀)
          (NForest.singleton (NTree.attach n H)) := by
        rw [cutMult_singleton_attach_eq, NTree.rootLabel_attach,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), NTree.children_attach, cutMult_eq]
        exact Finset.card_pos.mpr ⟨c, NForest.mem_cutPairs_iff.mpr hc⟩
      exact Finset.mem_filter.mpr
        ⟨(by by_contra hnot; rw [cutMult_eq_zero_of_not_mem hnot] at hpos; omega),
         NForest.deg_singleton _⟩
    · intro H₁ _ H₂ _ heq
      have ht := congrArg NForest.trees heq
      simp only [NForest.trees_singleton, Multiset.singleton_inj] at ht
      exact (attach_inj_iff.mp ht).2
    · intro A hA; rcases Finset.mem_filter.mp hA with ⟨hAmem, hA1⟩
      obtain ⟨V, rfl⟩ := deg_eq_one_iff.mp hA1
      obtain ⟨c, hc⟩ := mem_cutSourceFinset_iff.mp hAmem
      have hpos : 0 < NForest.cutMult p.1 (NForest.singleton U₀) (NForest.singleton V) :=
        Finset.card_pos.mpr ⟨c, NForest.mem_cutPairs_iff.mpr hc⟩
      have hVn : V.rootLabel = n := by
        by_contra hne
        rw [cutMult_singleton_attach_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hpos
        omega
      have hVmem : V.children ∈ cutSourceFinset p.1 G := by
        rw [cutMult_singleton_attach_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hVn h)] at hpos
        by_contra hnot; rw [cutMult_eq_zero_of_not_mem hnot] at hpos; omega
      exact ⟨V.children, hVmem, congrArg NForest.singleton
        (by conv_rhs => rw [← V.attach_rootLabel_children, hVn])⟩
    · intro H _; rw [cutMult_singleton_attach_eq, NTree.rootLabel_attach,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), NTree.children_attach]; simp
  have hform := sum_comp_mul_formula a F₁ U₀ 1
  simp only [mul_one, NForest.trees_singleton, Multiset.count_singleton_self, one_smul] at hform
  exact hlhs.trans (hbridge.trans hform)

private lemma coarmould_comp_mul {ν : ℕ} (a : NonlinPart ν) (F₁ : NForest ν)
    (U : NTree ν) (W : NForest ν)
    (ihU : ∀ A : NForest ν, NForest.coarmould a A ∘ₗ NForest.coarmould a (NForest.singleton U) =
      ∑ B ∈ cutSourceFinset A (NForest.singleton U),
        NForest.cutMult A (NForest.singleton U) B • NForest.coarmould a B)
    (ihW : ∀ A : NForest ν, NForest.coarmould a A ∘ₗ NForest.coarmould a W =
      ∑ B ∈ cutSourceFinset A W, NForest.cutMult A W B • NForest.coarmould a B) :
    NForest.coarmould a F₁ ∘ₗ NForest.coarmould a (NForest.singleton U * W) =
      ∑ F ∈ cutSourceFinset F₁ (NForest.singleton U * W),
        NForest.cutMult F₁ (NForest.singleton U * W) F • NForest.coarmould a F := by
  let F₂ := NForest.singleton U * W
  have hcnt_pos : 0 < F₂.trees.count U :=
    Multiset.count_pos.mpr (singleton_mul_eq_iff.mp rfl).1
  have hlhs : F₂.trees.count U • (NForest.coarmould a F₁ ∘ₗ NForest.coarmould a F₂) =
      ∑ p ∈ forestSplits F₁,
        ∑ A ∈ (cutSourceFinset p.1 (NForest.singleton U)).filter (fun A ↦ A.deg = 1),
          ∑ B ∈ cutSourceFinset p.2 W,
            (NForest.cutMult p.1 (NForest.singleton U) A * NForest.cutMult p.2 W B *
              (A * B).trees.count (A.sortedTrees.headD U)) • NForest.coarmould a (A * B) := by
    refine LinearMap.ext fun φ ↦ ?_
    rw [LinearMap.smul_apply, LinearMap.comp_apply, ← map_nsmul,
      ← LinearMap.smul_apply (F₂.trees.count U) (NForest.coarmould a F₂) φ,
      show F₂ = NForest.singleton U * W from rfl,
      count_smul_coarmould_singleton_mul a U W, LinearMap.sum_apply, map_sum]
    simp only [LinearMap.comp_apply, Algebra.lsmul_coe, smul_eq_mul, Derivation.coeFn_coe]
    have hterm : ∀ i : Fin ν, NForest.coarmould a F₁
        (NForest.coarmouldTree a U (MvPowerSeries.X i) *
          NForest.coarmould a W (MvPowerSeries.pderiv (R := ℂ) i φ)) =
        ∑ p ∈ forestSplits F₁,
          ∑ A ∈ (cutSourceFinset p.1 (NForest.singleton U)).filter (fun A ↦ A.deg = 1),
            ∑ B ∈ cutSourceFinset p.2 W,
              (NForest.cutMult p.1 (NForest.singleton U) A * NForest.cutMult p.2 W B) •
                (NForest.coarmould a A (MvPowerSeries.X i) *
                  NForest.coarmould a B (MvPowerSeries.pderiv (R := ℂ) i φ)) := fun i ↦ by
      rw [coarmould_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hihU := LinearMap.congr_fun (ihU p.1) (MvPowerSeries.X i)
      have hihW := LinearMap.congr_fun (ihW p.2) (MvPowerSeries.pderiv (R := ℂ) i φ)
      simp only [LinearMap.comp_apply, NForest.coarmould_singleton, LinearMap.sum_apply,
        LinearMap.smul_apply] at hihU hihW
      rw [hihU, hihW]
      have hfiltA :
          (∑ A ∈ cutSourceFinset p.1 (NForest.singleton U), NForest.cutMult p.1
            (NForest.singleton U) A • NForest.coarmould a A (MvPowerSeries.X i)) =
          ∑ A ∈ (cutSourceFinset p.1 (NForest.singleton U)).filter (fun A ↦ A.deg = 1),
            NForest.cutMult p.1 (NForest.singleton U) A •
              NForest.coarmould a A (MvPowerSeries.X i) := by
        refine (Finset.sum_filter_of_ne fun A hA hne ↦ ?_).symm
        rcases Nat.lt_trichotomy A.deg 1 with h0 | h1 | h2
        · have hA1 : A = 1 := NForest.ext (Multiset.card_eq_zero.mp (by change A.deg = 0; omega))
          subst hA1; obtain ⟨c, _, hc⟩ := mem_cutSourceFinset_iff.mp hA
          rw [NForest.remainderForest_one] at hc; have hd := congrArg NForest.deg hc; simp at hd
        · exact h1
        · exfalso; rw [coarmould_X_eq_zero_of_two_le_deg a h2 i, smul_zero] at hne; exact hne rfl
      rw [hfiltA, Finset.sum_mul]; refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ,
        Algebra.smul_mul_assoc, mul_smul_comm, smul_smul, Nat.cast_mul]
    simp_rw [hterm]; rw [Finset.sum_comm]; simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun B _ ↦ ?_
    let hd := A.sortedTrees.headD U
    have hAsing : A = NForest.singleton hd :=
      singleton_headD_of_deg_eq_one U (Finset.mem_filter.mp hA).2
    have hcnt := LinearMap.congr_fun (count_smul_coarmould_singleton_mul a hd B) φ
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, Algebra.lsmul_coe, smul_eq_mul,
      LinearMap.smul_apply, Derivation.coeFn_coe] at hcnt
    have hsing_coe : ∀ i : Fin ν, NForest.coarmould a A (MvPowerSeries.X i) =
        NForest.coarmouldTree a hd (MvPowerSeries.X i) := fun i ↦ by
      rw [hAsing, NForest.coarmould_singleton]
    simp_rw [hsing_coe]
    rw [← Finset.smul_sum, ← hcnt, ← hAsing, smul_smul, mul_comm (NForest.cutMult p.1 _ A * _)]
  have hk0 : (F₂.trees.count U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcnt_pos.ne'
  have hC : (F₂.trees.count U : ℂ) • (NForest.coarmould a F₁ ∘ₗ NForest.coarmould a F₂) =
      (F₂.trees.count U : ℂ) •
        ∑ F ∈ cutSourceFinset F₁ F₂, NForest.cutMult F₁ F₂ F • NForest.coarmould a F := by
    simpa only [Nat.cast_smul_eq_nsmul] using hlhs.trans (sum_comp_mul_formula a F₁ U W)
  simpa only [smul_smul, inv_mul_cancel₀ hk0, one_smul] using
    congrArg ((F₂.trees.count U : ℂ)⁻¹ • ·) hC

/-- Composition product rule for coarmould operators `D_{F₁}(a) ∘ D_{F₂}(a)` (`§5.2`,
`eqdefprodrule`). -/
theorem coarmould_comp_coarmould {ν : ℕ} (a : NonlinPart ν) (F₁ F₂ : NForest ν) :
    NForest.coarmould a F₁ ∘ₗ NForest.coarmould a F₂ =
      ∑ F ∈ cutSourceFinset F₁ F₂, NForest.cutMult F₁ F₂ F • NForest.coarmould a F := by
  have hstrong : ∀ k : ℕ, ∀ F₂ F₁ : NForest ν, F₂.size ≤ k →
      NForest.coarmould a F₁ ∘ₗ NForest.coarmould a F₂ =
        ∑ F ∈ cutSourceFinset F₁ F₂, NForest.cutMult F₁ F₂ F • NForest.coarmould a F := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro F₂ F₁ hF₂
      rcases Nat.lt_trichotomy F₂.deg 1 with h0 | h1 | h2
      · have hF2_1 : F₂ = 1 := NForest.ext (Multiset.card_eq_zero.mp (by change F₂.deg = 0; omega))
        subst hF2_1; exact coarmould_comp_one a F₁
      · obtain ⟨T, rfl⟩ := deg_eq_one_iff.mp h1
        have hGlt : T.children.size < k := lt_of_lt_of_le (by
          have := NForest.size_children_lt T; rw [NForest.size_singleton]; exact this) hF₂
        conv_lhs => rw [← T.attach_rootLabel_children]
        conv_rhs => rw [← T.attach_rootLabel_children]
        exact coarmould_comp_attach a F₁ T.rootLabel T.children fun A ↦
          ih T.children.size hGlt T.children A le_rfl
      · have hne : F₂.trees ≠ 0 := fun h ↦ by
          have : F₂.deg = 0 := by rw [deg_eq, h, Multiset.card_zero]
          omega
        obtain ⟨U, hU⟩ := Multiset.exists_mem_of_ne_zero hne
        let W : NForest ν := ⟨F₂.trees.erase U⟩
        have hF₂eq : F₂ = NForest.singleton U * W := (singleton_mul_eq_iff.mpr ⟨hU, rfl⟩).symm
        have hWsz : 1 ≤ W.size := le_trans (by
          have := congrArg NForest.deg hF₂eq; rw [NForest.deg_mul, NForest.deg_singleton] at this
          omega) W.deg_le_size
        have hUsz := U.size_pos
        have hsz : F₂.size = U.size + W.size := by
          rw [hF₂eq, NForest.size_mul, NForest.size_singleton]
        rw [hF₂eq]
        exact coarmould_comp_mul a F₁ U W
          (fun A ↦ ih (NForest.singleton U).size (by rw [NForest.size_singleton]; omega)
            (NForest.singleton U) A le_rfl)
          (fun A ↦ ih W.size (by omega) W A le_rfl)
  exact hstrong F₂.size F₂ F₁ le_rfl

/-! ### §5.3 Admissible cuts and non-vanishing forests (`th:cutvanish`, `prop:annul2`) -/

/-- Theorem `th:cutvanish`: if `F` is non-vanishing and `c` is an admissible cut of `F`, then both
`P^c(F)` and `R^c(F)` are non-vanishing (`§5.3`, `L4099`). -/
theorem th_cutvanish {ν : ℕ} {F : NForest ν} (hF : NForest.NonVanishingForest F)
    (c : NForest.AdmCut F) :
    NForest.NonVanishingForest (NForest.prunedForest F c) ∧
      NForest.NonVanishingForest (NForest.remainderForest F c) := by
  rw [NForest.nonVanishingForest_def, NForest.isUnivVanishing_def] at hF; push Not at hF
  obtain ⟨a, ha⟩ := hF
  let b : NonlinPart ν :=
    ⟨fun i m ↦ ((‖MvPowerSeries.coeff m (a i)‖ : ℝ) : ℂ), fun i ↦
      MvPowerSeries.nat_le_order (n := 2) fun d hd ↦ by
        have hc := a.coeff_eq_zero_of_degree_le_one i (Nat.lt_succ_iff.mp (by omega : d.degree < 2))
        change ((‖MvPowerSeries.coeff d (a i)‖ : ℝ) : ℂ) = 0; simp [hc]⟩
  have hab : ∀ (i : Fin ν) (n : NIndex ν),
      ‖a.aCoeff i n‖ ≤ (b.aCoeff i n).re ∧ (b.aCoeff i n).im = 0 := fun i n ↦ by
    by_cases hnn : n.isShiftNonneg i
    · have ha' : a.aCoeff i n = MvPowerSeries.coeff (n.shiftNat i) (a i) := by
        rw [NonlinPart.aCoeff_def, dite_eq_left hnn]
      have hb' : b.aCoeff i n = ((‖MvPowerSeries.coeff (n.shiftNat i) (a i)‖ : ℝ) : ℂ) := by
        rw [NonlinPart.aCoeff_def, dite_eq_left hnn]; rfl
      rw [ha', hb', Complex.ofReal_re, Complex.ofReal_im]; exact ⟨le_rfl, rfl⟩
    · rw [NonlinPart.aCoeff_eq_zero_of_not_nonneg _ _ _ hnn,
        NonlinPart.aCoeff_eq_zero_of_not_nonneg _ _ _ hnn]; simp
  have hb_nn : ∀ (i : Fin ν) (n : NIndex ν), 0 ≤ (b.aCoeff i n).re ∧ (b.aCoeff i n).im = 0 :=
    fun i n ↦ ⟨le_trans (norm_nonneg _) (hab i n).1, (hab i n).2⟩
  obtain ⟨m, hm⟩ := exists_pos_coeff_of_coarmould_ne_zero hab ha
  let F₁ := NForest.prunedForest F c; let F₂ := NForest.remainderForest F c
  have hcomp_ne : NForest.coarmould b F₁ ∘ₗ NForest.coarmould b F₂ ≠ 0 := fun hzero ↦ by
    have hre : ∀ (k : ℕ) (G : NForest ν), (MvPowerSeries.coeff (shiftExponent m F.weight)
        ((k • NForest.coarmould b G) (MvPowerSeries.monomial m 1))).re =
        k * (MvPowerSeries.coeff (shiftExponent m F.weight)
          (NForest.coarmould b G (MvPowerSeries.monomial m 1))).re := fun k G ↦ by
      rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℂ, map_smul, smul_eq_mul,
        Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    have hsum_pos : 0 < (MvPowerSeries.coeff (shiftExponent m F.weight)
        ((NForest.coarmould b F₁ ∘ₗ NForest.coarmould b F₂)
          (MvPowerSeries.monomial m 1))).re := by
      rw [coarmould_comp_coarmould b F₁ F₂, LinearMap.sum_apply, map_sum, Complex.re_sum]
      exact lt_of_lt_of_le (by
          rw [hre]; exact mul_pos (Nat.cast_pos.mpr (NForest.pos_cutMult_self F c)) hm)
        (Finset.single_le_sum (fun G _ ↦ by
            rw [hre]
            exact mul_nonneg (Nat.cast_nonneg _) (coarmould_monomial_nonneg hb_nn G m _).1)
          (mem_cutSourceFinset_iff.mpr ⟨c, rfl, rfl⟩))
    rw [hzero, LinearMap.zero_apply, map_zero, Complex.zero_re] at hsum_pos
    exact lt_irrefl _ hsum_pos
  rw [NForest.nonVanishingForest_def, NForest.isUnivVanishing_def,
    NForest.nonVanishingForest_def, NForest.isUnivVanishing_def]; push Not
  exact ⟨⟨b, fun h1 ↦ hcomp_ne (by rw [h1, LinearMap.zero_comp])⟩,
    ⟨b, fun h2 ↦ hcomp_ne (by rw [h2, LinearMap.comp_zero])⟩⟩

/-- Proposition `prop:annul2` (i): every subtree weight of a non-vanishing forest belongs to `𝒩`
(`§5.3`, `L4155`). -/
theorem prop_annul2_i {ν : ℕ} {F : NForest ν} (hF : NForest.NonVanishingForest F)
    (σ : NForest.Vertex F) : IsNonlinIndex ν (NForest.subtreeWeight σ) := by
  have hpr := (th_cutvanish hF (NForest.singletonCut F σ)).1
  rw [NForest.prunedForest_singletonCut] at hpr; rw [NForest.subtreeWeight_def]
  exact prop_annul1_iii hpr

/-- Proposition `prop:annul2` (ii): for any non-root admissible cut `c ≠ {ρ_T}` of a non-vanishing
tree `T`, the remainder forest `R^c(T)` has weight in `𝒩` (`§5.3`, `L4157`). -/
theorem prop_annul2_ii {ν : ℕ} {T : NTree ν} (hT : NForest.NonVanishingForest (NForest.singleton T))
    {c : NForest.AdmCut (NForest.singleton T)} (hc : c ≠ NForest.rootsCut (NForest.singleton T)) :
    IsNonlinIndex ν (NForest.remainderForest (NForest.singleton T) c).weight := by
  have hnot : NForest.singletonRoot T ∉ c.support :=
    fun h ↦ hc (NForest.admCut_singleton_eq_rootsCut h)
  obtain ⟨c', _, _, hrem⟩ := cut_singleton_nonroot_eq T c hnot
  have hnv := (th_cutvanish hT c).2
  rw [hrem] at hnv ⊢; rw [NForest.weight_singleton]; exact prop_annul1_iii hnv

private lemma absWeight_prod {ν : ℕ} {ι : Type*} (s : Finset ι) (f : ι → NForest ν) :
    (∏ i ∈ s, f i).absWeight = ∑ i ∈ s, (f i).absWeight := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, NForest.absWeight_mul, ih, Finset.sum_insert ha]

/-- Proposition `prop:annul2` (iii): `#c - deg(F) ≤ |‖R^c(F)‖|` for every admissible cut `c` of a
non-vanishing forest `F` (`§5.3`, `eq:cutdeg`, `L4159`). -/
theorem prop_annul2_iii {ν : ℕ} {F : NForest ν} (hF : NForest.NonVanishingForest F)
    (c : NForest.AdmCut F) :
    (c.support.card : ℤ) - (F.deg : ℤ) ≤ ((NForest.remainderForest F c).absWeight : ℤ) := by
  have hstrong : ∀ k : ℕ, ∀ F : NForest ν, F.size ≤ k → NForest.NonVanishingForest F →
      ∀ c : NForest.AdmCut F,
        (c.support.card : ℤ) - (F.deg : ℤ) ≤ ((NForest.remainderForest F c).absWeight : ℤ) := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro F hFk hFnv c
      by_cases hroots : c = NForest.rootsCut F
      · subst hroots
        rw [show (NForest.rootsCut F).support.card = F.deg from F.roots_card, sub_self,
          NForest.remainderForest_rootsCut, NForest.absWeight_one]
        exact le_rfl
      · rcases Nat.lt_trichotomy F.deg 1 with h0 | h1 | h2
        · have hF1 : F = 1 := NForest.ext (Multiset.card_eq_zero.mp (by change F.deg = 0; omega))
          exfalso; apply hroots; subst hF1; apply NForest.AdmCut.ext; ext σ
          rcases List.exists_cons_of_ne_nil (NForest.vertex_path_ne_nil σ) with ⟨j, q, hq⟩
          simpa using ((NForest.valid_cons_iff (1 : NForest ν) j q).mp (hq ▸ σ.valid)).1
        · obtain ⟨T, rfl⟩ := deg_eq_one_iff.mp h1
          have hnot : NForest.singletonRoot T ∉ c.support :=
            fun h ↦ hroots (NForest.admCut_singleton_eq_rootsCut h)
          obtain ⟨c', hcard, _, hrem⟩ := cut_singleton_nonroot_eq T c hnot
          have hT := congrArg NForest.singleton T.attach_rootLabel_children.symm
          have hGn : (T.children.deg : ℤ) - 1 ≤ (T.rootLabel.absWeight : ℤ) := by
            have := prop_annul1_iv_le_add_one (hT ▸ hFnv); omega
          have hih := ih T.children.size (lt_of_lt_of_le (by
              have := NForest.size_children_lt T; rw [NForest.size_singleton]; exact this) hFk)
            T.children le_rfl (prop_annul1_ii (hT ▸ hFnv)) c'
          rw [hrem, NForest.absWeight_attach, NForest.deg_singleton, ← hcard]; omega
        · rw [card_support_eq_sum_splitCutEquiv, Nat.cast_sum,
            show (F.deg : ℤ) = ∑ _ : Fin F.sortedTrees.length, (1 : ℤ) by
              simp [F.sortedTrees_length],
            remainderForest_eq_prod_splitCutEquiv, absWeight_prod, Nat.cast_sum,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hlen2 : 2 ≤ F.sortedTrees.length := by rw [F.sortedTrees_length]; exact h2
          let r' : Fin F.sortedTrees.length := ⟨if r.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
          have hne : r ≠ r' := fun h ↦ by
            have := congrArg Fin.val h; dsimp [r'] at this; split_ifs at this <;> omega
          have hsum_ge : F.sortedTrees[r].size + F.sortedTrees[r'].size ≤ F.size := by
            rw [NForest.size_eq_sum_sortedTrees]
            simpa [Finset.sum_pair hne] using Finset.sum_le_sum_of_subset
              (f := fun i : Fin F.sortedTrees.length ↦ F.sortedTrees[i].size)
              (Finset.subset_univ {r, r'})
          have hr'pos := F.sortedTrees[r'].size_pos
          have hih := ih (NForest.singleton F.sortedTrees[r]).size
            (by rw [NForest.size_singleton]; omega) (NForest.singleton F.sortedTrees[r]) le_rfl
            (prop_annul1_i hFnv F.sortedTrees[r] (F.mem_sortedTrees_iff.mp (List.getElem_mem r.2)))
            (splitCutEquiv F c r)
          rwa [NForest.deg_singleton, Nat.cast_one] at hih
  exact hstrong F.size F le_rfl hF c

/-- Inclusion `NV(𝒩) ⊂ ℱ^+(𝒩)` (`§5.3`, `eqFpincludesNV`, `L4258`). -/
theorem nonVanishingForest_subset_fPlus {ν : ℕ} {F : NForest ν}
    (hF : NForest.NonVanishingForest F) : NForest.FPlus F :=
  NForest.fPlus_iff_forall_subtreeWeight.mpr fun σ ↦ prop_annul2_i hF σ

end

end Papers.arxiv_2507_13216
