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

public import Papers.arxiv_2507_13216.TreeExpansions
import all Papers.arxiv_2507_13216.Defs
import all Papers.arxiv_2507_13216.TreeDefs

/-!
# Canonical Armoulds `I`, `J` and the Geometric Armould Theorem

This module defines the canonical armoulds `armouldI` ($I^\bullet$) and `armouldJ` ($J^\bullet$),
proves `treeExpansion a armouldI = C_{id + a}` and `treeExpansion a armouldJ = X_a`, and proves
the geometric armould theorem `prop:geomexpansion` realizing `∑ A^{#F} B^{|‖F‖|} D_F(a)` as the
composition operator of the formal inverse of `g_i(z) = z_i - (A/B) a_i(B z)`.

## Main declarations

- `armouldI`, `isSeparative_armouldI`, `treeExpansion_armouldI`: unit-height separative armould.
- `armouldJ`, `isAntiseparative_armouldJ`, `treeExpansion_armouldJ`: singleton antiseparative
  armould.
- `geomArmould`, `isSeparative_geomArmould`, `geomInverseCoordAuto`: geometric armould `K^F` and
  inverse diffeomorphism `g` (`eqdefg`).
- `prop_geomexpansion`: geometric armould inversion formula (`prop:geomexpansion`).

## Source correspondence

Compiled source: `FMS_ArbolinMulti_2025_07_17.tex`.

- §3.4 (`L2613–2640`): `armouldI`, `treeExpansion_armouldI`, `armouldJ`,
  `treeExpansion_armouldJ`.
- §3.4: `geomArmould`, `geomInverseCoordAuto`,
  `prop_geomexpansion`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2507_13216

public section

open scoped MvPowerSeries.WithPiTopology

/-- Canonical armould `I^F` equal to `1` when `F.height ≤ 1` and `0` otherwise (`§3.4`, `L2613`). -/
def armouldI {ν : ℕ} (F : NForest ν) : ℂ :=
  if F.height ≤ 1 then 1 else 0

@[simp]
theorem armouldI_apply {ν : ℕ} (F : NForest ν) :
    armouldI F = if F.height ≤ 1 then 1 else 0 := by
  rw [armouldI]

theorem isSeparative_armouldI (ν : ℕ) : IsSeparative (armouldI (ν := ν)) := by
  rw [isSeparative_def]
  refine ⟨by simp [armouldI], fun F₁ F₂ ↦ ?_⟩
  by_cases h1 : F₁.height ≤ 1 <;> by_cases h2 : F₂.height ≤ 1 <;>
    simp [armouldI, NForest.height_mul, h1, h2]

private lemma height_le_one_iff_exists_bamboo {ν : ℕ} (T : NTree ν) :
    T.height ≤ 1 ↔ ∃ n : NIndex ν, T = NTree.bambooTree n [] := by
  constructor
  · intro hT
    have hht : (NTree.attach T.rootLabel T.children).height ≤ 1 := by
      rwa [T.attach_rootLabel_children]
    rw [NForest.height_attach] at hht
    have hc0 : T.children.height = 0 := by omega
    have hnil : T.children = 1 := by
      ext1
      by_contra hne
      rcases Multiset.exists_mem_of_ne_zero hne with ⟨U, hU⟩
      have h1 : 1 ≤ U.height := U.height_pos
      have h2 : U.height ≤ T.children.height :=
        Finset.le_sup (f := NTree.height) (Multiset.mem_toFinset.mpr hU)
      omega
    refine ⟨T.rootLabel, ?_⟩
    rw [NTree.bambooTree_nil, ← hnil, T.attach_rootLabel_children]
  · rintro ⟨n, rfl⟩
    rw [NTree.bambooTree_nil, NForest.height_attach, NForest.height_one]

private lemma tsum_bamboo_aCoeff_eq {ν : ℕ} (a : NonlinPart ν) (i : Fin ν) :
    (∑' n : NIndex ν, a.aCoeff i n • MvPowerSeries.monomial (n.shiftNat i) (1 : ℂ)) = a i := by
  have hsumN : Summable fun n : NIndex ν ↦
      a.aCoeff i n • MvPowerSeries.monomial (n.shiftNat i) (1 : ℂ) := by
    have h1 := (treeExpansion_summable a armouldI (MvPowerSeries.X i)).comp_injective
      (fun (n₁ n₂ : NIndex ν) (h : NForest.singleton (NTree.bambooTree n₁ []) =
          NForest.singleton (NTree.bambooTree n₂ [])) ↦ by
        have ht := congrArg NForest.trees h
        rw [NForest.trees_singleton, NForest.trees_singleton] at ht
        simpa [NTree.bambooTree_nil] using congrArg NTree.rootLabel (Multiset.singleton_inj.mp ht))
    refine h1.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [coarmould_bamboo_one_X, armouldI_apply, NForest.height_singleton, NTree.bambooTree_nil,
      NForest.height_attach, NForest.height_one]
    simp
  refine MvPowerSeries.ext fun e ↦ ?_
  have hmap : HasSum
      (fun n : NIndex ν ↦
        a.aCoeff i n * MvPowerSeries.coeff e (MvPowerSeries.monomial (n.shiftNat i) 1))
      (MvPowerSeries.coeff e
        (∑' n : NIndex ν, a.aCoeff i n • MvPowerSeries.monomial (n.shiftNat i) (1 : ℂ))) := by
    simpa [Function.comp_def, map_smul, smul_eq_mul] using
      hsumN.hasSum.map (MvPowerSeries.coeff (R := ℂ) e).toAddMonoidHom
        (MvPowerSeries.WithPiTopology.continuous_coeff ℂ e)
  rw [← hmap.tsum_eq]
  by_cases he : 2 ≤ e.degree
  · let n₀ := NIndex.ofNatSub e i he
    have heq : ∀ n : NIndex ν, n ≠ n₀ →
        a.aCoeff i n * MvPowerSeries.coeff e (MvPowerSeries.monomial (n.shiftNat i) 1) = 0 := by
      intro n hne
      classical
      rw [MvPowerSeries.coeff_monomial]
      by_cases hnn : n.isShiftNonneg i
      · have hne' : e ≠ n.shiftNat i := fun h ↦
          hne (by subst h; exact (NIndex.ofNatSub_shiftNat hnn).symm)
        simp [hne']
      · rw [a.aCoeff_eq_zero_of_not_nonneg i n hnn, zero_mul]
    rw [tsum_eq_single n₀ heq]
    classical
    simp [n₀]
  · rw [a.coeff_eq_zero_of_degree_le_one i (by omega)]
    have hz : (fun n : NIndex ν ↦
        a.aCoeff i n * MvPowerSeries.coeff e (MvPowerSeries.monomial (n.shiftNat i) 1)) =
        fun _ ↦ 0 := funext fun n ↦ by
      classical
      rw [MvPowerSeries.coeff_monomial]
      by_cases hnn : n.isShiftNonneg i
      · have h2 := NIndex.two_le_degree_shiftNat hnn
        have hne : e ≠ n.shiftNat i := fun h ↦ by subst h; omega
        simp [hne]
      · rw [a.aCoeff_eq_zero_of_not_nonneg i n hnn, zero_mul]
    rw [hz, tsum_zero]

/-- The tree expansion for `I^•` equals the composition operator `C_{id + a}` (`L2623`). -/
theorem treeExpansion_armouldI {ν : ℕ} (a : NonlinPart ν) :
    treeExpansion a armouldI =
      (compAlgHom a.toCoordAuto a.toCoordAuto.constantCoeff_apply).toLinearMap := by
  rw [prop_arex_separative a (isSeparative_armouldI ν)]
  congr 1
  refine AlgHom.ext fun φ ↦ ?_
  rw [compAlgHom_apply, compAlgHom_apply]
  congr 1
  funext i
  rw [treeExpansionCoordAuto_eq_tsum a armouldI (isSeparative_armouldI ν) i,
    NonlinPart.toCoordAuto_apply]
  congr 1
  let f : NIndex ν → FormalSeries ν :=
    fun n ↦ a.aCoeff i n • MvPowerSeries.monomial (n.shiftNat i) 1
  have hinj : Function.Injective (fun n : NIndex ν ↦ NTree.bambooTree n []) := fun n₁ n₂ h ↦ by
    simpa [NTree.bambooTree_nil] using congrArg NTree.rootLabel h
  have htsum : (∑' T : NTree ν,
      armouldI (NForest.singleton T) • NForest.coarmouldTree a T (MvPowerSeries.X i)) =
      ∑' n : NIndex ν, f n := by
    have h1 : ∀ T : NTree ν,
        armouldI (NForest.singleton T) • NForest.coarmouldTree a T (MvPowerSeries.X i) =
          if T.height ≤ 1 then f T.rootLabel else 0 := by
      intro T
      by_cases hT : T.height ≤ 1
      · rcases (height_le_one_iff_exists_bamboo T).mp hT with ⟨n, rfl⟩
        have hrl : (NTree.bambooTree n []).rootLabel = n := NTree.rootLabel_attach n 1
        rw [← NForest.coarmould_singleton, coarmould_bamboo_one_X, armouldI,
          NForest.height_singleton, hrl]
        simp [f]
      · simp [armouldI, NForest.height_singleton, hT]
    simp_rw [h1]
    rw [← tsum_subtype_eq_of_support_subset
        (f := fun T : NTree ν ↦ if T.height ≤ 1 then f T.rootLabel else 0)
        (s := Set.range (fun n : NIndex ν ↦ NTree.bambooTree n []))]
    · have hT_eq : ∀ T : ↑(Set.range (fun n : NIndex ν ↦ NTree.bambooTree n [])),
          (if T.1.height ≤ 1 then f T.1.rootLabel else 0) = f T.1.rootLabel := fun T ↦ by
        rcases T.2 with ⟨n, hn⟩
        have hT1 : T.1.height ≤ 1 := (height_le_one_iff_exists_bamboo T.1).mpr ⟨n, hn.symm⟩
        simp [hT1]
      rw [tsum_congr hT_eq,
        ← (Equiv.ofInjective (fun n : NIndex ν ↦ NTree.bambooTree n []) hinj).tsum_eq
          (fun T ↦ f T.1.rootLabel)]
      refine tsum_congr fun n ↦ ?_
      simp only [Equiv.ofInjective_apply]
      rw [NTree.bambooTree_nil, NTree.rootLabel_attach]
    · intro T hT
      by_contra hn
      have hnot : ¬ T.height ≤ 1 := fun hh ↦ by
        rcases (height_le_one_iff_exists_bamboo T).mp hh with ⟨n, hn'⟩
        exact hn ⟨n, hn'.symm⟩
      simp [hnot] at hT
  rw [htsum, tsum_bamboo_aCoeff_eq]

/-- Canonical armould `J^F` equal to `1` when `F.size = 1` and `0` otherwise (`§3.4`, `L2631`). -/
def armouldJ {ν : ℕ} (F : NForest ν) : ℂ :=
  if F.size = 1 then 1 else 0

@[simp]
theorem armouldJ_apply {ν : ℕ} (F : NForest ν) :
    armouldJ F = if F.size = 1 then 1 else 0 := by
  rw [armouldJ]

theorem isAntiseparative_armouldJ (ν : ℕ) : IsAntiseparative (armouldJ (ν := ν)) := by
  rw [isAntiseparative_def]
  refine ⟨by simp [armouldJ], fun F hF ↦ ?_⟩
  have hs := F.deg_le_size
  have hne : F.size ≠ 1 := by omega
  simp [armouldJ, hne]

/-- The tree expansion for `J^•` equals the vector field derivation `X_a` (`L2638`). -/
theorem treeExpansion_armouldJ {ν : ℕ} (a : NonlinPart ν) :
    treeExpansion a armouldJ = (derivOp a).toLinearMap := by
  rcases prop_arex_antiseparative a (isAntiseparative_armouldJ ν) with ⟨v, hv, _, hEq⟩
  rw [hEq]
  congr 1
  ext1 φ
  simp only [derivOp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [hv i]
  have h1 : ∀ T : NTree ν,
      armouldJ (NForest.singleton T) • NForest.coarmouldTree a T (MvPowerSeries.X i) =
        armouldI (NForest.singleton T) • NForest.coarmouldTree a T (MvPowerSeries.X i) := by
    intro T
    by_cases hT : T.size = 1
    · have hc : T.children = 1 := by
        rw [← NForest.size_eq_zero_iff]
        have hs := NForest.size_attach T.rootLabel T.children
        rw [T.attach_rootLabel_children] at hs
        omega
      have hh : T.height ≤ 1 := by
        rw [← T.attach_rootLabel_children, NForest.height_attach, hc, NForest.height_one]
      simp [armouldJ, armouldI, hT, hh]
    · have hh : ¬ T.height ≤ 1 := by
        intro hh
        rcases (height_le_one_iff_exists_bamboo T).mp hh with ⟨n, rfl⟩
        apply hT
        rw [NTree.bambooTree_nil, NForest.size_attach, NForest.size_one]
      simp [armouldJ, armouldI, hT, hh]
  simp_rw [h1]
  have hX := treeExpansion_X_eq_sum_trees a (isSeparative_armouldI ν).map_one i
  have heq2 : treeExpansion a armouldI (MvPowerSeries.X i) = MvPowerSeries.X i + a i := by
    have h2 := congrArg (fun T : FormalOp ν ↦ T (MvPowerSeries.X i)) (treeExpansion_armouldI a)
    simpa [compAlgHom_apply, MvPowerSeries.subst_X
      (MvPowerSeries.hasSubst_of_constantCoeff_zero a.toCoordAuto.constantCoeff_apply),
      NonlinPart.toCoordAuto_apply] using h2
  exact add_left_cancel (hX.symm.trans heq2)

/-- Geometric armould `K^F = A^{#F} B^{|‖F‖|}` (`prop:geomexpansion`). -/
noncomputable def geomArmould {ν : ℕ} (A B : ℂ) (F : NForest ν) : ℂ :=
  A ^ F.size * B ^ F.absWeight

@[simp]
theorem geomArmould_apply {ν : ℕ} (A B : ℂ) (F : NForest ν) :
    geomArmould A B F = A ^ F.size * B ^ F.absWeight := by
  rw [geomArmould]

theorem isSeparative_geomArmould {ν : ℕ} (A B : ℂ) :
    IsSeparative (geomArmould (ν := ν) A B) := by
  rw [isSeparative_def]
  refine ⟨by simp [geomArmould], fun F₁ F₂ ↦ ?_⟩
  simp only [geomArmould, NForest.size_mul, NForest.absWeight_mul, pow_add]
  ring

/-- Tangent-to-identity formal diffeomorphism `g_i(z) = z_i - (A/B) a_i(Bz)` (`eqdefg`). -/
noncomputable def geomInverseCoordAuto {ν : ℕ} (a : NonlinPart ν) (A B : ℂ) :
    MvPowerSeries.CoordAuto (Fin ν) ℂ :=
  let b : NonlinPart ν :=
    ⟨fun i ↦ -((A / B) • MvPowerSeries.subst (diagLinearFamily (fun _ ↦ B)) (a i)), fun i ↦ by
      have hha : MvPowerSeries.HasSubst (diagLinearFamily (fun _ : Fin ν ↦ B)) :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by
          simp [diagLinearFamily_apply]
      have hord1 : (1 : ℕ∞) ≤ ⨅ j : Fin ν, (diagLinearFamily (fun _ ↦ B) j).order :=
        le_iInf fun j ↦ MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (by
          simp [diagLinearFamily_apply])
      have hsub := MvPowerSeries.le_order_subst hha (a i)
      have h2 : (2 : ℕ∞) ≤
          (MvPowerSeries.subst (diagLinearFamily (fun _ ↦ B)) (a i)).order := by
        calc
          (2 : ℕ∞) = 1 * 2 := (one_mul 2).symm
          _ ≤ (⨅ j, (diagLinearFamily (fun _ ↦ B) j).order) * (a i).order :=
            mul_le_mul' hord1 (a.order_ge_two i)
          _ ≤ (MvPowerSeries.subst (diagLinearFamily (fun _ ↦ B)) (a i)).order := hsub
      exact MvPowerSeries.nat_le_order fun d hd ↦ by
        rw [map_neg, map_smul, MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hd)
          h2), smul_zero, neg_zero]⟩
  b.toCoordAuto

@[simp]
theorem geomInverseCoordAuto_apply {ν : ℕ} (a : NonlinPart ν) (A B : ℂ) (i : Fin ν) :
    geomInverseCoordAuto a A B i =
      MvPowerSeries.X i - (A / B) • MvPowerSeries.subst (diagLinearFamily (fun _ ↦ B)) (a i) := by
  simp [geomInverseCoordAuto, NonlinPart.toCoordAuto_apply, sub_eq_add_neg]

private lemma coeff_subst_diag_const {ν : ℕ} (B : ℂ) (f : FormalSeries ν) (e : Fin ν →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.subst (diagLinearFamily (fun _ ↦ B)) f) =
      B ^ e.degree * MvPowerSeries.coeff e f := by
  classical
  have ha : MvPowerSeries.HasSubst (diagLinearFamily (fun _ : Fin ν ↦ B)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by simp [diagLinearFamily_apply]
  rw [MvPowerSeries.coeff_subst ha]
  have hprod : ∀ d : Fin ν →₀ ℕ,
      (d.prod fun s k ↦ (diagLinearFamily (fun _ ↦ B) s) ^ k) =
        MvPowerSeries.C (B ^ d.degree) * MvPowerSeries.monomial d (1 : ℂ) := by
    intro d
    rw [Finsupp.prod]
    simp_rw [diagLinearFamily_apply, mul_pow, ← map_pow]
    rw [Finset.prod_mul_distrib]
    congr 1
    · rw [← map_prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
      congr 2
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
        Finsupp.notMem_support_iff.mp hi
    · have hmon : ∀ s : Finset (Fin ν),
          (∏ i ∈ s, (MvPowerSeries.X i : FormalSeries ν) ^ d i) =
            MvPowerSeries.monomial (∑ i ∈ s, Finsupp.single i (d i)) (1 : ℂ) := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha, MvPowerSeries.X_pow_eq, ih,
            MvPowerSeries.monomial_mul_monomial, mul_one, Finset.sum_insert ha]
      rw [Finset.prod_subset (Finset.subset_univ d.support) fun i _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi], hmon Finset.univ, Finsupp.univ_sum_single]
  have hterm : ∀ d : Fin ν →₀ ℕ,
      MvPowerSeries.coeff d f • MvPowerSeries.coeff e
          (d.prod fun s k ↦ (diagLinearFamily (fun _ ↦ B) s) ^ k) =
        if d = e then B ^ e.degree * MvPowerSeries.coeff e f else 0 := by
    intro d
    rw [hprod d, MvPowerSeries.coeff_C_mul, smul_eq_mul, MvPowerSeries.coeff_monomial]
    by_cases hde : d = e
    · subst hde; simp [mul_comm]
    · simp [hde, Ne.symm hde]
  simp_rw [hterm]
  rw [finsum_eq_single _ e (fun d hd ↦ ite_eq_right_of_eq_false _ _ (eq_false hd)),
    ite_eq_left_of_eq_true _ _ (eq_true rfl)]

/-- Geometric armould theorem: `∑ K^F D_F(a) = C_w` where `w` is the formal composition inverse of
`g_i(z) = z_i - (A/B) a_i(Bz)` (`prop:geomexpansion`). -/
theorem prop_geomexpansion {ν : ℕ} (a : NonlinPart ν) {A B : ℂ} (hB : B ≠ 0) :
    let g := geomInverseCoordAuto a A B
    let w : MvPowerSeries.CoordAuto (Fin ν) ℂ :=
      ⟨MvPowerSeries.formalCoordInv g, g.isFormalCoordAuto.formalCoordInv⟩
    treeExpansion a (geomArmould A B) = (compAlgHom w w.constantCoeff_apply).toLinearMap := by
  intro g w
  let K := geomArmould (ν := ν) A B
  let w' := treeExpansionCoordAuto a K (isSeparative_geomArmould A B)
  have hsep := prop_arex_separative a (isSeparative_geomArmould A B)
  have hw'_eq : ∀ i : Fin ν,
      w' i = MvPowerSeries.X i +
        treeExpansion a K ((A / B) • MvPowerSeries.subst (diagLinearFamily (fun _ ↦ B)) (a i)) := by
    intro i
    rw [treeExpansionCoordAuto_eq_tsum a K (isSeparative_geomArmould A B) i]
    congr 1
    let rhs := (A / B) • MvPowerSeries.subst (diagLinearFamily (fun _ ↦ B)) (a i)
    have hsumN : Summable fun n : NIndex ν ↦
        (A * B ^ n.absWeight * a.aCoeff i n) • MvPowerSeries.monomial (n.shiftNat i) (1 : ℂ) := by
      refine MvPowerSeries.WithPiTopology.summable_iff_summable_coeff.mpr fun e ↦ ?_
      refine summable_of_hasFiniteSupport ?_
      refine (NForest.finite_nIndex_absWeight_le e.degree).subset fun n hn ↦ ?_
      rw [Set.mem_ofPred_eq] at hn ⊢
      by_contra hlt
      push Not at hlt
      apply hn
      dsimp only
      classical
      rw [map_smul, MvPowerSeries.coeff_monomial]
      by_cases hnn : n.isShiftNonneg i
      · have hne : e ≠ n.shiftNat i := fun h ↦ by
          have hd : (n.shiftNat i).degree = n.absWeight + 1 := by
            have h2 : ((n.shiftNat i).degree : ℤ) = vecSum n + 1 := by
              rw [← vecSum_natToIntVec, vecSum_def]
              simp_rw [natToIntVec_apply, NIndex.shiftNat_apply_of_nonneg hnn]
              rw [Finset.sum_add_distrib, ← vecSum_def (n : Fin ν → ℤ),
                ← vecSum_def (basisVec ν i), vecSum_basisVec]
            rw [← n.natCast_absWeight] at h2
            omega
          subst h; omega
        simp [hne]
      · rw [a.aCoeff_eq_zero_of_not_nonneg i n hnn, mul_zero, zero_smul]
    have hrhs : rhs = ∑' n : NIndex ν,
        (A * B ^ n.absWeight * a.aCoeff i n) • MvPowerSeries.monomial (n.shiftNat i) 1 := by
      refine MvPowerSeries.ext fun e ↦ ?_
      have hmap : HasSum
          (fun n : NIndex ν ↦
            (A * B ^ n.absWeight * a.aCoeff i n) *
              MvPowerSeries.coeff e (MvPowerSeries.monomial (n.shiftNat i) 1))
          (MvPowerSeries.coeff e
            (∑' n : NIndex ν,
              (A * B ^ n.absWeight * a.aCoeff i n) • MvPowerSeries.monomial (n.shiftNat i) 1)) := by
        simpa [Function.comp_def, map_smul, smul_eq_mul] using
          hsumN.hasSum.map (MvPowerSeries.coeff (R := ℂ) e).toAddMonoidHom
            (MvPowerSeries.WithPiTopology.continuous_coeff ℂ e)
      rw [← hmap.tsum_eq]
      simp only [rhs, map_smul, smul_eq_mul, coeff_subst_diag_const]
      by_cases he : 2 ≤ e.degree
      · let n₀ := NIndex.ofNatSub e i he
        have hdeg : n₀.absWeight + 1 = e.degree := by
          have h1 : (e.degree : ℤ) = (n₀.absWeight : ℤ) + 1 := by
            rw [← vecSum_natToIntVec e, n₀.natCast_absWeight, vecSum_def, vecSum_def]
            simp only [natToIntVec_apply]
            have hsum1 : ∑ r : Fin ν, (n₀ r + basisVec ν i r) =
                ∑ r : Fin ν, (e r : ℤ) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              simp [n₀]
            rw [Finset.sum_add_distrib, ← vecSum_def (n₀ : Fin ν → ℤ),
              ← vecSum_def (basisVec ν i), vecSum_basisVec] at hsum1
            exact hsum1.symm
          omega
        have hzero : ∀ n : NIndex ν, n ≠ n₀ →
            (A * B ^ n.absWeight * a.aCoeff i n) *
              MvPowerSeries.coeff e (MvPowerSeries.monomial (n.shiftNat i) 1) = 0 := by
          intro n hne
          classical
          rw [MvPowerSeries.coeff_monomial]
          by_cases hnn : n.isShiftNonneg i
          · have hne' : e ≠ n.shiftNat i := fun h ↦
              hne (by subst h; exact (NIndex.ofNatSub_shiftNat hnn).symm)
            simp [hne']
          · rw [a.aCoeff_eq_zero_of_not_nonneg i n hnn, mul_zero, zero_mul]
        rw [tsum_eq_single n₀ hzero]
        classical
        simp only [n₀, NIndex.shiftNat_ofNatSub, MvPowerSeries.coeff_monomial, ↓reduceIte, mul_one,
          NonlinPart.aCoeff_ofNatSub]
        rw [← hdeg, pow_succ]
        field_simp [hB]
        dsimp only [n₀]
        ring
      · rw [a.coeff_eq_zero_of_degree_le_one i (by omega), mul_zero, mul_zero]
        symm
        have hz : (fun n : NIndex ν ↦
            (A * B ^ n.absWeight * a.aCoeff i n) *
              MvPowerSeries.coeff e (MvPowerSeries.monomial (n.shiftNat i) 1)) =
            fun _ ↦ 0 := funext fun n ↦ by
          classical
          rw [MvPowerSeries.coeff_monomial]
          by_cases hnn : n.isShiftNonneg i
          · have h2 := NIndex.two_le_degree_shiftNat hnn
            have hne : e ≠ n.shiftNat i := fun h ↦ by subst h; omega
            simp [hne]
          · rw [a.aCoeff_eq_zero_of_not_nonneg i n hnn, mul_zero, zero_mul]
        rw [hz, tsum_zero]
    refine MvPowerSeries.ext fun e ↦ ?_
    have hsumT : Summable fun T : NTree ν ↦
        K (NForest.singleton T) • NForest.coarmouldTree a T (MvPowerSeries.X i) := by
      have h1 := (treeExpansion_summable a K (MvPowerSeries.X i)).comp_injective
        (fun T₁ T₂ (h : NForest.singleton T₁ = NForest.singleton T₂) ↦ by
          have := congrArg NForest.trees h; simpa [NForest.trees_singleton] using this)
      simpa [Function.comp_def, NForest.coarmould_singleton] using h1
    have hmapT : HasSum
        (fun T : NTree ν ↦
          K (NForest.singleton T) *
            MvPowerSeries.coeff e (NForest.coarmouldTree a T (MvPowerSeries.X i)))
        (MvPowerSeries.coeff e
          (∑' T : NTree ν,
            K (NForest.singleton T) • NForest.coarmouldTree a T (MvPowerSeries.X i))) := by
      simpa [Function.comp_def, map_smul, smul_eq_mul] using
        hsumT.hasSum.map (MvPowerSeries.coeff (R := ℂ) e).toAddMonoidHom
          (MvPowerSeries.WithPiTopology.continuous_coeff ℂ e)
    let attachEquiv : NIndex ν × NForest ν ≃ NTree ν :=
      { toFun := fun p ↦ NTree.attach p.1 p.2
        invFun := fun T ↦ (T.rootLabel, T.children)
        left_inv := fun p ↦
          Prod.ext (NTree.rootLabel_attach p.1 p.2) (NTree.children_attach p.1 p.2)
        right_inv := fun T ↦ T.attach_rootLabel_children }
    let SF := (NForest.finite_nForest_absWeight_le (ν := ν) e.degree).toFinset
    let SN := (NForest.finite_nIndex_absWeight_le (ν := ν) e.degree).toFinset
    rw [← hmapT.tsum_eq, ← attachEquiv.tsum_eq]
    have hT_fin :
        (∑' p : NIndex ν × NForest ν,
            K (NForest.singleton (attachEquiv p)) *
              MvPowerSeries.coeff e
                (NForest.coarmouldTree a (attachEquiv p) (MvPowerSeries.X i))) =
          ∑ p ∈ SN ×ˢ SF,
            K (NForest.singleton (NTree.attach p.1 p.2)) *
              MvPowerSeries.coeff e
                (NForest.coarmouldTree a (NTree.attach p.1 p.2) (MvPowerSeries.X i)) := by
      refine tsum_eq_sum fun p hp ↦ ?_
      have hgt : e.degree < p.1.absWeight + p.2.absWeight := by
        by_contra hle
        apply hp
        simp only [Finset.mem_product, SN, SF, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        omega
      have hge := coarmould_order_ge a (NForest.singleton (NTree.attach p.1 p.2))
        (MvPowerSeries.X i)
      rw [NForest.coarmould_singleton, NForest.absWeight_attach] at hge
      have hord : (e.degree : ℕ∞) <
          (NForest.coarmouldTree a (NTree.attach p.1 p.2) (MvPowerSeries.X i)).order :=
        lt_of_lt_of_le (lt_of_lt_of_le (Nat.cast_lt.mpr hgt) le_add_self) hge
      change K (NForest.singleton (NTree.attach p.1 p.2)) *
          MvPowerSeries.coeff e
            (NForest.coarmouldTree a (NTree.attach p.1 p.2) (MvPowerSeries.X i)) = 0
      rw [MvPowerSeries.coeff_of_lt_order hord, mul_zero]
    rw [hT_fin, Finset.sum_product_right, coeff_treeExpansion_eq_sum]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    have hcoarm_n : MvPowerSeries.coeff e (NForest.coarmould a F rhs) =
        ∑ n ∈ SN, (A * B ^ n.absWeight * a.aCoeff i n) *
          MvPowerSeries.coeff e
            (NForest.coarmould a F (MvPowerSeries.monomial (n.shiftNat i) 1)) := by
      have hhas :=
        (hsumN.hasSum.map (NForest.coarmould a F).toAddMonoidHom
          (coarmould_continuous a F)).map
            (MvPowerSeries.coeff (R := ℂ) e).toAddMonoidHom
            (MvPowerSeries.WithPiTopology.continuous_coeff ℂ e)
      have hts : (∑' n : NIndex ν, (A * B ^ n.absWeight * a.aCoeff i n) *
            MvPowerSeries.coeff e
              (NForest.coarmould a F (MvPowerSeries.monomial (n.shiftNat i) 1))) =
          MvPowerSeries.coeff e (NForest.coarmould a F rhs) := by
        simpa [hrhs, Function.comp_def, map_smul, smul_eq_mul] using hhas.tsum_eq
      rw [← hts]
      refine tsum_eq_sum fun n hn ↦ ?_
      have hgt : e.degree < n.absWeight := by
        by_contra hle; apply hn
        simpa [SN, Set.Finite.mem_toFinset] using hle
      by_cases hnn : n.isShiftNonneg i
      · have hdeg : (n.shiftNat i).degree = n.absWeight + 1 := by
          have h2 : ((n.shiftNat i).degree : ℤ) = vecSum n + 1 := by
            rw [← vecSum_natToIntVec, vecSum_def]
            simp_rw [natToIntVec_apply, NIndex.shiftNat_apply_of_nonneg hnn]
            rw [Finset.sum_add_distrib, ← vecSum_def (n : Fin ν → ℤ),
              ← vecSum_def (basisVec ν i), vecSum_basisVec]
          rw [← n.natCast_absWeight] at h2; omega
        have hmon : (MvPowerSeries.monomial (n.shiftNat i) (1 : ℂ)).order =
            ((n.absWeight + 1 : ℕ) : ℕ∞) := by
          rw [MvPowerSeries.order_monomial_of_ne_zero one_ne_zero, hdeg]
        have hord : (e.degree : ℕ∞) <
            (NForest.coarmould a F (MvPowerSeries.monomial (n.shiftNat i) 1)).order := by
          have hge := coarmould_order_ge a F (MvPowerSeries.monomial (n.shiftNat i) 1)
          rw [hmon] at hge
          have hlt : (e.degree : ℕ∞) < ((n.absWeight + 1 : ℕ) : ℕ∞) :=
            Nat.cast_lt.mpr (by omega)
          exact lt_of_lt_of_le (lt_of_lt_of_le hlt le_self_add) hge
        rw [MvPowerSeries.coeff_of_lt_order hord, mul_zero]
      · rw [a.aCoeff_eq_zero_of_not_nonneg i n hnn, mul_zero, zero_mul]
    rw [hcoarm_n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hK : K (NForest.singleton (NTree.attach n F)) = K F * (A * B ^ n.absWeight) := by
      simp only [K, geomArmould, NForest.size_singleton, NForest.size_attach,
        NForest.absWeight_attach]
      rw [add_comm 1 F.size, pow_succ, pow_add]
      ring
    have hcoarm_attach :
        NForest.coarmouldTree a (NTree.attach n F) (MvPowerSeries.X i) =
          a.aCoeff i n • NForest.coarmould a F (MvPowerSeries.monomial (n.shiftNat i) 1) := by
      rw [← NForest.coarmould_singleton, NForest.coarmould_attach, LinearMap.sum_apply]
      classical
      have hterm : ∀ j : Fin ν,
          ((Algebra.lsmul ℂ ℂ (FormalSeries ν)
              (NForest.coarmould a F
                (a.aCoeff j n • MvPowerSeries.monomial (n.shiftNat j) 1))) ∘ₗ
              (MvPowerSeries.pderiv j).toLinearMap) (MvPowerSeries.X i) =
            if j = i then
              a.aCoeff i n • NForest.coarmould a F (MvPowerSeries.monomial (n.shiftNat i) 1)
            else 0 := by
        intro j
        simp only [LinearMap.comp_apply, Algebra.lsmul_apply, smul_eq_mul, Derivation.coeFn_coe,
          MvPowerSeries.pderiv_X, Pi.single_apply]
        by_cases hji : j = i
        · subst hji; simp [map_smul]
        · simp [hji, Ne.symm hji]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hK, hcoarm_attach, map_smul, smul_eq_mul]
    ring
  have hcomp_g : MvPowerSeries.substComp g w' = MvPowerSeries.X := by
    funext i
    have hsw : MvPowerSeries.HasSubst (w' : Fin ν → FormalSeries ν) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero w'.constantCoeff_apply
    rw [MvPowerSeries.substComp_apply, geomInverseCoordAuto_apply,
      ← MvPowerSeries.substAlgHom_apply hsw, map_sub, MvPowerSeries.substAlgHom_X, map_smul,
      MvPowerSeries.substAlgHom_apply]
    have heq := hw'_eq i
    rw [hsep, AlgHom.toLinearMap_apply, compAlgHom_apply] at heq
    rw [← MvPowerSeries.substAlgHom_apply hsw, map_smul, MvPowerSeries.substAlgHom_apply] at heq
    exact sub_eq_iff_eq_add.mpr heq
  have hw_eq : (w' : Fin ν → FormalSeries ν) = (w : Fin ν → FormalSeries ν) :=
    MvPowerSeries.eq_formalCoordInv_of_substComp_right g.constantCoeff_apply
      w'.constantCoeff_apply hcomp_g
  rw [hsep]
  ext1 φ
  simp only [AlgHom.toLinearMap_apply, compAlgHom_apply]
  change MvPowerSeries.subst w' φ = MvPowerSeries.subst w φ
  rw [hw_eq]

end

end Papers.arxiv_2507_13216
