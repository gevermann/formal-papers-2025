module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Arnault, Philippe Gaborit, Wouter
   Rozendaal, Nicolas Saussay, Gilles Zémor, "A Variant of the Bravyi–Terhal Bound for Arbitrary
   Boundary Conditions", arXiv:2502.04995, https://arxiv.org/abs/2502.04995, DOI:
   https://doi.org/10.1109/tit.2025.3629670. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.StabilizerCode.Basic
public import PaperLib.MeasureTheory.Integral.PeriodicCube
public import PaperLib.NumberTheory.GeometryOfNumbers.HermiteRankin.Basic

import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Group.FundamentalDomain
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Bravyi–Terhal Bound on Lattice Quotients

Formalization of Section 3 of Arnault, Gaborit, Rozendaal, Saussay, and Zémor,
"A Variant of the Bravyi–Terhal Bound for Arbitrary Boundary Conditions" (`arXiv:2502.04995`).

## Main declarations

* `Papers.arxiv_2502_04995.latticeQuotientVertices`
* `Papers.arxiv_2502_04995.covolume_eq_natCard_latticeQuotientVertices`
* `Papers.arxiv_2502_04995.cleaning_lemma`
* `Papers.arxiv_2502_04995.exists_good_lattice_basis`
* `Papers.arxiv_2502_04995.norm_gramSchmidt_last_ge`
* `Papers.arxiv_2502_04995.sliceRegion`
* `Papers.arxiv_2502_04995.sliceQubits`
* `Papers.arxiv_2502_04995.cycAdj`
* `Papers.arxiv_2502_04995.minDist_le_sliceQubits_card`
* `Papers.arxiv_2502_04995.centeredHalfOpenCube`
* `Papers.arxiv_2502_04995.ncard_zLattice_inter_sliceRegion_le`
* `Papers.arxiv_2502_04995.cycAdj_of_ball_support`
* `Papers.arxiv_2502_04995.btMu`, `Papers.arxiv_2502_04995.btLambda`
* `Papers.arxiv_2502_04995.btMu_even_and_btLambda_lt`
* `Papers.arxiv_2502_04995.bravyiTerhal_bound`

## Source correspondence

* `main.tex`: Section 3,
  Theorem 3.6, Lemma 3.7,
  Lemma 3.8,
  Lemma 3.9,
  Lemma 3.10, Lemma 3.11,
  Lemma 3.12, Lemma 3.13.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped RealInnerProductSpace BigOperators Pointwise ENNReal

namespace Papers.arxiv_2502_04995

open InformationTheory.Coding

private lemma mem_of_mem_span_ofZLatticeBasis {D : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin D))} [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} (b : Module.Basis ι ℤ L) {v : EuclideanSpace ℝ (Fin D)}
    (hv : v ∈ Submodule.span ℤ (Set.range (b.ofZLatticeBasis ℝ L))) : v ∈ L := by
  rwa [b.ofZLatticeBasis_span ℝ L] at hv

/-! ### 1. Quotient vertices $\mathbb{Z}^D / \Lambda$ and covolume -/

section QuotientVertices

/-- Vertices of the lattice quotient $\mathbb{Z}^D / \Lambda$ inside $\mathbb{R}^D / \Lambda$. -/
def latticeQuotientVertices {D : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin D))) :
    AddSubgroup (EuclideanSpace ℝ (Fin D) ⧸ L.toAddSubgroup) :=
  (MeasureTheory.zLattice D).map (QuotientAddGroup.mk' L.toAddSubgroup)

theorem latticeQuotientVertices_def {D : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin D))) :
    latticeQuotientVertices L =
      (MeasureTheory.zLattice D).map (QuotientAddGroup.mk' L.toAddSubgroup) := (rfl)

@[simp, grind =]
theorem mem_latticeQuotientVertices_iff {D : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin D))}
    {v : EuclideanSpace ℝ (Fin D) ⧸ L.toAddSubgroup} :
    v ∈ latticeQuotientVertices L ↔
      ∃ x ∈ MeasureTheory.zLattice D, QuotientAddGroup.mk x = v :=
  ⟨fun h ↦ h, fun h ↦ h⟩

private abbrev zLatticeSubmodule (D : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin D)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin D) ℝ).toBasis)

private lemma zLatticeSubmodule_toAddSubgroup (D : ℕ) :
    (zLatticeSubmodule D).toAddSubgroup = MeasureTheory.zLattice D := by
  ext v
  change v ∈ Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin D) ℝ).toBasis) ↔
    v ∈ MeasureTheory.zLattice D
  constructor
  · intro hv
    rw [Module.Basis.mem_span_iff_repr_mem] at hv
    have hcoord : ∀ i : Fin D, ∃ k : ℤ,
        (k : ℝ) = ((EuclideanSpace.basisFun (Fin D) ℝ).toBasis).repr v i := fun i ↦ by
      simpa [eq_intCast] using hv i
    choose k hk using hcoord
    refine ⟨k, ?_⟩
    ext i
    simp only [MeasureTheory.zLatticeVec_apply, hk]
    change (EuclideanSpace.basisFun (Fin D) ℝ).repr v i = v i
    simp
  · rintro ⟨k, rfl⟩
    have hsum : MeasureTheory.zLatticeVec k =
        ∑ i : Fin D, k i • (EuclideanSpace.basisFun (Fin D) ℝ).toBasis i := by
      conv_lhs =>
        rw [← (EuclideanSpace.basisFun (Fin D) ℝ).toBasis.sum_repr
          (MeasureTheory.zLatticeVec k)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : ((EuclideanSpace.basisFun (Fin D) ℝ).toBasis).repr
          (MeasureTheory.zLatticeVec k) i = (k i : ℝ) := by
        change (EuclideanSpace.basisFun (Fin D) ℝ).repr (MeasureTheory.zLatticeVec k) i = _
        simp
      rw [hi, Int.cast_smul_eq_zsmul ℝ]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma covolume_zLatticeSubmodule (D : ℕ) :
    ZLattice.covolume (zLatticeSubmodule D) volume = 1 := by
  have hsq : ZLattice.covolume (zLatticeSubmodule D) volume ^ 2 = 1 := by
    have h1 := ZLattice.covolume_span_sq_eq_det_gram
      (EuclideanSpace.basisFun (Fin D) ℝ).toBasis
    change ZLattice.covolume (zLatticeSubmodule D) volume ^ 2 = _ at h1
    have hgram : Matrix.gram ℝ (⇑(EuclideanSpace.basisFun (Fin D) ℝ).toBasis) = 1 := by
      ext i j
      simp only [Matrix.gram_apply, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_inner, Matrix.one_apply]
      split_ifs with hij
      · subst hij; simp
      · simp [hij]
    rw [h1, hgram, Matrix.det_one]
  exact (pow_eq_one_iff_of_nonneg (ZLattice.covolume_pos _ volume).le two_ne_zero).mp hsq

/-- The quotient vertex group $\mathbb{Z}^D / \Lambda$ is finite whenever $\Lambda$ is a full
discrete sublattice of $\mathbb{Z}^D$. -/
theorem finite_latticeQuotientVertices {D : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin D))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : L.toAddSubgroup ≤ MeasureTheory.zLattice D) :
    Finite (latticeQuotientVertices L) := by
  let b := Free.chooseBasis ℤ L
  let B := b.ofZLatticeBasis ℝ L
  have hfin : (ZSpan.fundamentalDomain B ∩ (zLatticeSubmodule D : Set _)).Finite :=
    ZSpan.setFinite_inter (EuclideanSpace.basisFun (Fin D) ℝ).toBasis
      (ZSpan.fundamentalDomain_isBounded B)
  have hfinZ : (ZSpan.fundamentalDomain B ∩ (MeasureTheory.zLattice D : Set _)).Finite := by
    have hset : (zLatticeSubmodule D : Set (EuclideanSpace ℝ (Fin D))) =
        (MeasureTheory.zLattice D : Set (EuclideanSpace ℝ (Fin D))) := by
      rw [← Submodule.coe_toAddSubgroup, zLatticeSubmodule_toAddSubgroup]
    rwa [← hset]
  have : Finite ↥(ZSpan.fundamentalDomain B ∩ (MeasureTheory.zLattice D : Set _)) :=
    hfinZ.to_subtype
  let f : ↥(ZSpan.fundamentalDomain B ∩ (MeasureTheory.zLattice D : Set _)) →
      latticeQuotientVertices L := fun p ↦
    ⟨QuotientAddGroup.mk p.1, p.1, p.2.2, rfl⟩
  refine Finite.of_surjective f fun ⟨v, x, hxZ, hxmk⟩ ↦ ?_
  have hflL : (ZSpan.floor B x : EuclideanSpace ℝ (Fin D)) ∈ L :=
    mem_of_mem_span_ofZLatticeBasis b (ZSpan.floor B x).2
  have hflZ : (ZSpan.floor B x : EuclideanSpace ℝ (Fin D)) ∈ MeasureTheory.zLattice D :=
    hL hflL
  have hrxZ : ZSpan.fract B x ∈ MeasureTheory.zLattice D := by
    rw [ZSpan.fract_apply]
    exact (MeasureTheory.zLattice D).sub_mem hxZ hflZ
  have hrxF : ZSpan.fract B x ∈ ZSpan.fundamentalDomain B :=
    ZSpan.fract_mem_fundamentalDomain B x
  refine ⟨⟨ZSpan.fract B x, ⟨hrxF, hrxZ⟩⟩, Subtype.ext ?_⟩
  change QuotientAddGroup.mk (ZSpan.fract B x) = v
  rw [← hxmk]
  change QuotientAddGroup.mk (ZSpan.fract B x) = QuotientAddGroup.mk x
  rw [QuotientAddGroup.eq, ZSpan.fract_apply]
  have hdiff : -(x - (ZSpan.floor B x : EuclideanSpace ℝ (Fin D))) + x =
      (ZSpan.floor B x : EuclideanSpace ℝ (Fin D)) := by abel
  simpa [hdiff] using hflL

/-- The cardinality $n = |\mathbb{Z}^D / \Lambda|$ is strictly positive. -/
theorem natCard_latticeQuotientVertices_pos {D : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin D))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : L.toAddSubgroup ≤ MeasureTheory.zLattice D) :
    0 < Nat.card (latticeQuotientVertices L) := by
  have : Finite (latticeQuotientVertices L) := finite_latticeQuotientVertices L hL
  exact Nat.card_pos

/-- For a full discrete sublattice $\Lambda \le \mathbb{Z}^D$, the covolume of $\Lambda$ equals
$n = |\mathbb{Z}^D / \Lambda|$. -/
theorem covolume_eq_natCard_latticeQuotientVertices {D : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin D))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : L.toAddSubgroup ≤ MeasureTheory.zLattice D) :
    ZLattice.covolume L volume = (Nat.card (latticeQuotientVertices L) : ℝ) := by
  have hLsub : L ≤ zLatticeSubmodule D := fun x hx ↦ by
    change x ∈ (zLatticeSubmodule D).toAddSubgroup
    rw [zLatticeSubmodule_toAddSubgroup]
    exact hL hx
  have hrel := ZLattice.covolume_div_covolume_eq_relIndex' L (zLatticeSubmodule D) hLsub
  rw [covolume_zLatticeSubmodule, div_one] at hrel
  rw [hrel]
  congr 1
  let φ : (zLatticeSubmodule D).toAddSubgroup →+
      (EuclideanSpace ℝ (Fin D) ⧸ L.toAddSubgroup) :=
    (QuotientAddGroup.mk' L.toAddSubgroup).comp (zLatticeSubmodule D).toAddSubgroup.subtype
  have hrange : φ.range = latticeQuotientVertices L := by
    ext v
    simp only [AddMonoidHom.mem_range, AddMonoidHom.coe_comp,
      Function.comp_apply, AddSubgroup.coe_subtype, Subtype.exists,
      mem_latticeQuotientVertices_iff, φ]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, ?_, rfl⟩
      rwa [← zLatticeSubmodule_toAddSubgroup]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, ?_, rfl⟩
      rwa [zLatticeSubmodule_toAddSubgroup]
  have hker : φ.ker = L.toAddSubgroup.addSubgroupOf (zLatticeSubmodule D).toAddSubgroup := by
    ext ⟨x, hx⟩
    simp [φ, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  have hcard : Nat.card (latticeQuotientVertices L) =
      L.toAddSubgroup.relIndex (zLatticeSubmodule D).toAddSubgroup := by
    rw [← hrange, ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv, hker]
    rfl
  exact hcard.symm

end QuotientVertices

/-! ### 2. Bravyi–Terhal cleaning lemma -/

section Cleaning

/-- **Bravyi–Terhal Cleaning Lemma** (Lemma 3.7): if no nontrivial logical operator is supported
in `M`, then every centralizer element can be cleaned off `M` by a stabilizer element. -/
theorem cleaning_lemma {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : StabilizerCode ι} {M : Finset ι} (hM : C.IsCorrectable M)
    {L : PauliOp ι} (hL : L ∈ C.centralizer) :
    ∃ S ∈ C.stabilizer, Disjoint (L * S).support M :=
  StabilizerCode.exists_mul_mem_disjoint_support_of_isCorrectable hM hL

end Cleaning

/-! ### 3. Good lattice basis and Gram–Schmidt lower bound -/

section GoodBasis

/-- **Good lattice basis** (Lemma 3.8): there exists a $\mathbb{Z}$-basis of $\Lambda$ whose
first $d = D - 1$ vectors attain the $(D - 1)$-th Rankin invariant $\gamma_{D, D-1}(\Lambda)$,
bounded above by Hermite's constant $\gamma_D$. -/
theorem exists_good_lattice_basis {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (d + 1)))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : L.toAddSubgroup ≤ MeasureTheory.zLattice (d + 1)) :
    ∃ b : Module.Basis (Fin (d + 1)) ℤ L,
      0 < (ZLattice.sublatticeVolume
        (fun i : Fin d ↦ (b i.castSucc : EuclideanSpace ℝ (Fin (d + 1)))) /
          (Nat.card (latticeQuotientVertices L) : ℝ) ^
            ((d : ℝ) / ((d : ℝ) + 1))) ^ 2 ∧
      (ZLattice.sublatticeVolume
        (fun i : Fin d ↦ (b i.castSucc : EuclideanSpace ℝ (Fin (d + 1)))) /
          (Nat.card (latticeQuotientVertices L) : ℝ) ^
            ((d : ℝ) / ((d : ℝ) + 1))) ^ 2 = ZLattice.rankinInvariant L d ∧
      ZLattice.rankinInvariant L d ≤ ZLattice.latticeHermite (d + 1) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 :=
    finrank_euclideanSpace_fin
  obtain ⟨b, _, hvol⟩ := ZLattice.exists_basis_gramSchmidt_last_ge L hdim
  have hcov : ZLattice.covolume L volume = (Nat.card (latticeQuotientVertices L) : ℝ) :=
    covolume_eq_natCard_latticeQuotientVertices L hL
  have hnpos : (0 : ℝ) < (Nat.card (latticeQuotientVertices L) : ℝ) :=
    Nat.cast_pos.mpr (natCard_latticeQuotientVertices_pos L hL)
  have hrpos : 0 < ZLattice.rankinInvariant L d := by
    refine ZLattice.rankinInvariant_pos L ?_
    rw [hdim]
    omega
  have hle : ZLattice.rankinInvariant L d ≤ ZLattice.latticeHermite (d + 1) := by
    simpa [hdim] using ZLattice.rankinInvariant_sub_one_le_latticeHermite L (by rw [hdim]; omega)
  have hsq :
      (ZLattice.sublatticeVolume
        (fun i : Fin d ↦ (b i.castSucc : EuclideanSpace ℝ (Fin (d + 1)))) /
          (Nat.card (latticeQuotientVertices L) : ℝ) ^
            ((d : ℝ) / ((d : ℝ) + 1))) ^ 2 = ZLattice.rankinInvariant L d := by
    rw [hvol, hcov, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hnpos _).ne',
      Real.sq_sqrt hrpos.le]
  exact ⟨b, hsq.symm ▸ hrpos, hsq, hle⟩

/-- **Last Gram–Schmidt vector lower bound** (Lemma 3.9): for a $\mathbb{Z}$-basis of
$\Lambda$ satisfying the Rankin volume equality of Lemma 3.8, the final Gram–Schmidt vector
satisfies $\|u_D^*\| \ge n^{1/D} / \sqrt{\gamma_D}$. -/
theorem norm_gramSchmidt_last_ge {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (d + 1)))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : L.toAddSubgroup ≤ MeasureTheory.zLattice (d + 1))
    (b : Module.Basis (Fin (d + 1)) ℤ L)
    (hb : (ZLattice.sublatticeVolume
      (fun i : Fin d ↦ (b i.castSucc : EuclideanSpace ℝ (Fin (d + 1)))) /
        (Nat.card (latticeQuotientVertices L) : ℝ) ^
          ((d : ℝ) / ((d : ℝ) + 1))) ^ 2 = ZLattice.rankinInvariant L d) :
    (Nat.card (latticeQuotientVertices L) : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) /
        Real.sqrt (ZLattice.latticeHermite (d + 1)) ≤
      ‖InnerProductSpace.gramSchmidt ℝ
        (fun i ↦ (b i : EuclideanSpace ℝ (Fin (d + 1)))) (Fin.last d)‖ := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 :=
    finrank_euclideanSpace_fin
  have hcov : ZLattice.covolume L volume = (Nat.card (latticeQuotientVertices L) : ℝ) :=
    covolume_eq_natCard_latticeQuotientVertices L hL
  set nR : ℝ := (Nat.card (latticeQuotientVertices L) : ℝ)
  have hnpos : 0 < nR := Nat.cast_pos.mpr (natCard_latticeQuotientVertices_pos L hL)
  have hrpos : 0 < ZLattice.rankinInvariant L d :=
    ZLattice.rankinInvariant_pos L (by rw [hdim]; omega)
  have hrle : ZLattice.rankinInvariant L d ≤ ZLattice.latticeHermite (d + 1) := by
    simpa [hdim] using ZLattice.rankinInvariant_sub_one_le_latticeHermite L (by rw [hdim]; omega)
  have hhpos : 0 < ZLattice.latticeHermite (d + 1) := ZLattice.latticeHermite_pos (by omega)
  have hpowd : 0 < nR ^ ((d : ℝ) / ((d : ℝ) + 1)) := Real.rpow_pos_of_pos hnpos _
  have hdiv_eq : ZLattice.sublatticeVolume
      (fun i : Fin d ↦ (b i.castSucc : EuclideanSpace ℝ (Fin (d + 1)))) /
        nR ^ ((d : ℝ) / ((d : ℝ) + 1)) = Real.sqrt (ZLattice.rankinInvariant L d) := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq hrpos.le
      (div_nonneg (ZLattice.sublatticeVolume_nonneg _) hpowd.le)]
    exact hb.symm
  have hsub_eq : ZLattice.sublatticeVolume
      (fun i : Fin d ↦ (b i.castSucc : EuclideanSpace ℝ (Fin (d + 1)))) =
      Real.sqrt (ZLattice.rankinInvariant L d) * nR ^ ((d : ℝ) / ((d : ℝ) + 1)) :=
    (div_eq_iff hpowd.ne').mp hdiv_eq
  have hfact := ZLattice.covolume_eq_sqrt_det_gram_init_mul_gramSchmidt_last L b
  rw [← ZLattice.sublatticeVolume_def, hcov, hsub_eq] at hfact
  have hsplit : nR = nR ^ ((1 : ℝ) / ((d : ℝ) + 1)) * nR ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
    rw [← Real.rpow_add hnpos]
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    rw [show (1 : ℝ) / ((d : ℝ) + 1) + (d : ℝ) / ((d : ℝ) + 1) = 1 by
      field_simp [hd1]; ring, Real.rpow_one]
  have hsqrt_le : Real.sqrt (ZLattice.rankinInvariant L d) ≤
      Real.sqrt (ZLattice.latticeHermite (d + 1)) := Real.sqrt_le_sqrt hrle
  have hprod_le : nR ^ ((1 : ℝ) / ((d : ℝ) + 1)) * nR ^ ((d : ℝ) / ((d : ℝ) + 1)) ≤
      (Real.sqrt (ZLattice.latticeHermite (d + 1)) *
        ‖InnerProductSpace.gramSchmidt ℝ
          (fun i ↦ (b i : EuclideanSpace ℝ (Fin (d + 1)))) (Fin.last d)‖) *
        nR ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
    calc nR ^ ((1 : ℝ) / ((d : ℝ) + 1)) * nR ^ ((d : ℝ) / ((d : ℝ) + 1))
        = nR := hsplit.symm
      _ = (Real.sqrt (ZLattice.rankinInvariant L d) * nR ^ ((d : ℝ) / ((d : ℝ) + 1))) *
            ‖InnerProductSpace.gramSchmidt ℝ
              (fun i ↦ (b i : EuclideanSpace ℝ (Fin (d + 1)))) (Fin.last d)‖ := hfact
      _ = (Real.sqrt (ZLattice.rankinInvariant L d) *
            ‖InnerProductSpace.gramSchmidt ℝ
              (fun i ↦ (b i : EuclideanSpace ℝ (Fin (d + 1)))) (Fin.last d)‖) *
            nR ^ ((d : ℝ) / ((d : ℝ) + 1)) := by ring
      _ ≤ (Real.sqrt (ZLattice.latticeHermite (d + 1)) *
            ‖InnerProductSpace.gramSchmidt ℝ
              (fun i ↦ (b i : EuclideanSpace ℝ (Fin (d + 1)))) (Fin.last d)‖) *
            nR ^ ((d : ℝ) / ((d : ℝ) + 1)) := by gcongr
  have hcancel : nR ^ ((1 : ℝ) / ((d : ℝ) + 1)) ≤
      Real.sqrt (ZLattice.latticeHermite (d + 1)) *
        ‖InnerProductSpace.gramSchmidt ℝ
          (fun i ↦ (b i : EuclideanSpace ℝ (Fin (d + 1)))) (Fin.last d)‖ :=
    (mul_le_mul_iff_left₀ hpowd).mp hprod_le
  rwa [div_le_iff₀' (Real.sqrt_pos.mpr hhpos)]

end GoodBasis

/-! ### 4. Parallelotope slice partition -/

section SlicePartition

/-- The $k$-th parallelotope slice $T_k$ obtained by partitioning the fundamental domain of `B`
along its final coordinate into $\mu$ equal half-open intervals. -/
def sliceRegion {d : ℕ}
    (B : Module.Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (μ : ℕ) (k : Fin μ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {x | (∀ i : Fin d, B.repr x i.castSucc ∈ Set.Ico (0 : ℝ) 1) ∧
    B.repr x (Fin.last d) ∈ Set.Ico ((k : ℝ) / μ) (((k : ℝ) + 1) / μ)}

theorem sliceRegion_def {d : ℕ}
    (B : Module.Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (μ : ℕ) (k : Fin μ) :
    sliceRegion B μ k =
      {x | (∀ i : Fin d, B.repr x i.castSucc ∈ Set.Ico (0 : ℝ) 1) ∧
        B.repr x (Fin.last d) ∈ Set.Ico ((k : ℝ) / μ) (((k : ℝ) + 1) / μ)} := (rfl)

@[simp, grind =]
theorem mem_sliceRegion_iff {d : ℕ}
    {B : Module.Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1)))}
    {μ : ℕ} {k : Fin μ} {x : EuclideanSpace ℝ (Fin (d + 1))} :
    x ∈ sliceRegion B μ k ↔
      (∀ i : Fin d, B.repr x i.castSucc ∈ Set.Ico (0 : ℝ) 1) ∧
        B.repr x (Fin.last d) ∈ Set.Ico ((k : ℝ) / μ) (((k : ℝ) + 1) / μ) :=
  ⟨fun h ↦ h, fun h ↦ h⟩

theorem sliceRegion_subset_fundamentalDomain {d : ℕ}
    (B : Module.Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (μ : ℕ) (k : Fin μ) :
    sliceRegion B μ k ⊆ ZSpan.fundamentalDomain B := by
  intro x hx
  rw [mem_sliceRegion_iff] at hx
  rw [ZSpan.mem_fundamentalDomain]
  intro i
  induction i using Fin.lastCases with
  | last =>
    have hμpos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Fin.pos k).ne'
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / μ := by positivity
    have hk1 : ((k : ℝ) + 1) / μ ≤ 1 := by
      rw [div_le_one hμpos]
      exact_mod_cast Nat.succ_le_of_lt k.isLt
    exact ⟨hk0.trans hx.2.1, hx.2.2.trans_le hk1⟩
  | cast j => exact hx.1 j

theorem pairwiseDisjoint_sliceRegion {d : ℕ}
    (B : Module.Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1)))) (μ : ℕ) :
    (Set.univ : Set (Fin μ)).PairwiseDisjoint (sliceRegion B μ) := by
  intro i _ j _ hij
  change Disjoint (sliceRegion B μ i) (sliceRegion B μ j)
  rw [Set.disjoint_left]
  intro x hxi hxj
  rw [mem_sliceRegion_iff] at hxi hxj
  have hμpos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Fin.pos i).ne'
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have h1 : B.repr x (Fin.last d) < ((i : ℝ) + 1) / μ := hxi.2.2
    have h2 : ((j : ℝ) : ℝ) / μ ≤ B.repr x (Fin.last d) := hxj.2.1
    have h3 : ((i : ℝ) + 1) / μ ≤ (j : ℝ) / μ := div_le_div_of_nonneg_right hle hμpos.le
    linarith
  · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have h1 : B.repr x (Fin.last d) < ((j : ℝ) + 1) / μ := hxj.2.2
    have h2 : ((i : ℝ) : ℝ) / μ ≤ B.repr x (Fin.last d) := hxi.2.1
    have h3 : ((j : ℝ) + 1) / μ ≤ (i : ℝ) / μ := div_le_div_of_nonneg_right hle hμpos.le
    linarith

theorem iUnion_sliceRegion_eq_fundamentalDomain {d : ℕ}
    (B : Module.Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    {μ : ℕ} (hμ : 0 < μ) :
    (⋃ k : Fin μ, sliceRegion B μ k) = ZSpan.fundamentalDomain B := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun k ↦ sliceRegion_subset_fundamentalDomain B μ k)
    fun x hx ↦ ?_
  rw [ZSpan.mem_fundamentalDomain] at hx
  have hμpos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast hμ
  set t : ℝ := B.repr x (Fin.last d)
  have ht0 : 0 ≤ t := (hx (Fin.last d)).1
  have ht1 : t < 1 := (hx (Fin.last d)).2
  set kNat : ℕ := Nat.floor (μ * t)
  have hk_lt : kNat < μ := by
    rw [Nat.floor_lt (mul_nonneg hμpos.le ht0)]
    exact (mul_lt_iff_lt_one_right hμpos).mpr ht1
  refine Set.mem_iUnion.mpr ⟨⟨kNat, hk_lt⟩, fun i ↦ hx i.castSucc, ?_⟩
  rw [Set.mem_Ico]
  refine ⟨(div_le_iff₀' hμpos).mpr (Nat.floor_le (mul_nonneg hμpos.le ht0)),
    (lt_div_iff₀' hμpos).mpr ?_⟩
  simpa [kNat] using Nat.lt_floor_add_one ((μ : ℝ) * t)

theorem injOn_mk_zLattice_inter_sliceRegion {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (d + 1)))) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin (d + 1)) ℤ L) (μ : ℕ) (k : Fin μ) :
    Set.InjOn (QuotientAddGroup.mk' L.toAddSubgroup)
      ((MeasureTheory.zLattice (d + 1) : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∩
        sliceRegion (b.ofZLatticeBasis ℝ L) μ k) := by
  intro x hx y hy hxy
  have hsub : x - y ∈ L.toAddSubgroup := by
    have h1 := QuotientAddGroup.eq.mp hxy.symm
    have h2 : x - y = -y + x := by abel
    rwa [h2]
  have hdiff_mem : x - y ∈ Submodule.span ℤ (Set.range (b.ofZLatticeBasis ℝ L)) := by
    rwa [b.ofZLatticeBasis_span ℝ L]
  let g : Submodule.span ℤ (Set.range (b.ofZLatticeBasis ℝ L)) := ⟨x - y, hdiff_mem⟩
  have hxF := sliceRegion_subset_fundamentalDomain _ μ k hx.2
  have hyF := sliceRegion_subset_fundamentalDomain _ μ k hy.2
  have hvy : (-g) +ᵥ x ∈ ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L) := by
    convert hyF using 1
    change (-(x - y)) + x = y
    abel
  have h0 : (0 : Submodule.span ℤ (Set.range (b.ofZLatticeBasis ℝ L))) +ᵥ x ∈
      ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L) := by
    simpa [zero_vadd] using hxF
  have hg0 : -g = 0 :=
    (ZSpan.exist_unique_vadd_mem_fundamentalDomain (b.ofZLatticeBasis ℝ L) x).unique hvy h0
  have hval : x - y = 0 := congrArg Subtype.val (neg_eq_zero.mp hg0)
  exact sub_eq_zero.mp hval

/-- The finset of physical qubits whose lattice-quotient coordinates lie in the $k$-th slice
$T_k / \Lambda$. -/
def sliceQubits {d : ℕ} {ι : Type*} [Fintype ι]
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (d + 1))))
    (B : Module.Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (idx : ι → EuclideanSpace ℝ (Fin (d + 1)) ⧸ L.toAddSubgroup)
    (μ : ℕ) (k : Fin μ) : Finset ι := by
  classical
  exact Finset.univ.filter fun q ↦
    ∃ x ∈ sliceRegion B μ k, QuotientAddGroup.mk x = idx q

@[simp, grind =]
theorem mem_sliceQubits_iff {d : ℕ} {ι : Type*} [Fintype ι]
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin (d + 1)))}
    {B : Module.Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1)))}
    {idx : ι → EuclideanSpace ℝ (Fin (d + 1)) ⧸ L.toAddSubgroup}
    {μ : ℕ} {k : Fin μ} {q : ι} :
    q ∈ sliceQubits L B idx μ k ↔
      ∃ x ∈ sliceRegion B μ k, QuotientAddGroup.mk x = idx q := by
  classical
  simp [sliceQubits]

theorem pairwiseDisjoint_sliceQubits {d : ℕ} {ι : Type*} [Fintype ι]
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (d + 1)))) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin (d + 1)) ℤ L)
    (idx : ι → EuclideanSpace ℝ (Fin (d + 1)) ⧸ L.toAddSubgroup) (μ : ℕ) :
    (Set.univ : Set (Fin μ)).PairwiseDisjoint
      (sliceQubits L (b.ofZLatticeBasis ℝ L) idx μ) := by
  intro i _ j _ hij
  change Disjoint (sliceQubits L (b.ofZLatticeBasis ℝ L) idx μ i)
    (sliceQubits L (b.ofZLatticeBasis ℝ L) idx μ j)
  rw [Finset.disjoint_left]
  intro q hqi hqj
  obtain ⟨xi, hxi, hqxi⟩ := mem_sliceQubits_iff.mp hqi
  obtain ⟨xj, hxj, hqxj⟩ := mem_sliceQubits_iff.mp hqj
  have hdiff : xi - xj ∈ L := by
    have h1 := QuotientAddGroup.eq.mp (hqxi.trans hqxj.symm).symm
    have h2 : xi - xj = -xj + xi := by abel
    rwa [h2]
  rw [← b.ofZLatticeBasis_span ℝ L] at hdiff
  let g : Submodule.span ℤ (Set.range (b.ofZLatticeBasis ℝ L)) := ⟨xi - xj, hdiff⟩
  have hxF := sliceRegion_subset_fundamentalDomain _ μ i hxi
  have hyF := sliceRegion_subset_fundamentalDomain _ μ j hxj
  have h1 : (-g) +ᵥ xi ∈ ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L) := by
    convert hyF using 1
    change (-(xi - xj)) + xi = xj
    abel
  have h0 : (0 : Submodule.span ℤ (Set.range (b.ofZLatticeBasis ℝ L))) +ᵥ xi ∈
      ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L) := by
    simpa [zero_vadd] using hxF
  have hg0 : -g = 0 :=
    (ZSpan.exist_unique_vadd_mem_fundamentalDomain (b.ofZLatticeBasis ℝ L) xi).unique h1 h0
  have heq : xi = xj := sub_eq_zero.mp (congrArg Subtype.val (neg_eq_zero.mp hg0))
  subst heq
  exact (Set.disjoint_left.mp
    (pairwiseDisjoint_sliceRegion (b.ofZLatticeBasis ℝ L) μ (Set.mem_univ i)
      (Set.mem_univ j) hij)) hxi hxj

theorem biUnion_sliceQubits_eq_univ {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (d + 1)))) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin (d + 1)) ℤ L)
    (idx : ι → EuclideanSpace ℝ (Fin (d + 1)) ⧸ L.toAddSubgroup)
    {μ : ℕ} (hμ : 0 < μ) :
    Finset.univ.biUnion (sliceQubits L (b.ofZLatticeBasis ℝ L) idx μ) = Finset.univ := by
  ext q
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_sliceQubits_iff, iff_true]
  obtain ⟨x, hxmk⟩ := QuotientAddGroup.mk_surjective (idx q)
  let r := ZSpan.fract (b.ofZLatticeBasis ℝ L) x
  have hrF : r ∈ ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L) :=
    ZSpan.fract_mem_fundamentalDomain _ x
  rw [← iUnion_sliceRegion_eq_fundamentalDomain (b.ofZLatticeBasis ℝ L) hμ,
    Set.mem_iUnion] at hrF
  obtain ⟨k, hk⟩ := hrF
  refine ⟨k, r, hk, hxmk ▸ QuotientAddGroup.eq.mpr ?_⟩
  have hfl : (ZSpan.floor (b.ofZLatticeBasis ℝ L) x : EuclideanSpace ℝ (Fin (d + 1))) ∈ L :=
    mem_of_mem_span_ofZLatticeBasis b (ZSpan.floor _ x).2
  have hdiff : -r + x = (ZSpan.floor (b.ofZLatticeBasis ℝ L) x : _) := by
    change -(x - _) + x = _; abel
  simpa [hdiff] using hfl

theorem sliceQubits_card_le {d m : ℕ} {ι : Type*} [Fintype ι]
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (d + 1)))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : L.toAddSubgroup ≤ MeasureTheory.zLattice (d + 1))
    (b : Module.Basis (Fin (d + 1)) ℤ L)
    (idx : ι → EuclideanSpace ℝ (Fin (d + 1)) ⧸ L.toAddSubgroup)
    (hidx_mem : ∀ q, idx q ∈ latticeQuotientVertices L)
    (hfiber : ∀ v ∈ latticeQuotientVertices L, {q : ι | idx q = v}.ncard ≤ m)
    (μ : ℕ) (k : Fin μ) :
    (sliceQubits L (b.ofZLatticeBasis ℝ L) idx μ k).card ≤
      m * ((MeasureTheory.zLattice (d + 1) : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∩
        sliceRegion (b.ofZLatticeBasis ℝ L) μ k).ncard := by
  classical
  have hfin_int :
      ((MeasureTheory.zLattice (d + 1) : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∩
        sliceRegion (b.ofZLatticeBasis ℝ L) μ k).Finite := by
    have hfinZ : (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L) ∩
        (zLatticeSubmodule (d + 1) : Set _)).Finite :=
      ZSpan.setFinite_inter (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis
        (ZSpan.fundamentalDomain_isBounded _)
    have hset : (zLatticeSubmodule (d + 1) : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
        (MeasureTheory.zLattice (d + 1) : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
      rw [← Submodule.coe_toAddSubgroup, zLatticeSubmodule_toAddSubgroup]
    rw [hset, Set.inter_comm] at hfinZ
    exact hfinZ.subset (Set.inter_subset_inter Set.Subset.rfl
      (sliceRegion_subset_fundamentalDomain _ μ k))
  let S := sliceQubits L (b.ofZLatticeBasis ℝ L) idx μ k
  have hcard_map : S.card ≤ m * (S.image idx).card := by
    refine Finset.card_le_mul_card_image S m fun v hv ↦ ?_
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv
    have hsub : (S.filter fun q' ↦ idx q' = idx q) ⊆
        (Finset.univ.filter fun q' ↦ idx q' = idx q) :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    have hnc : (Finset.univ.filter fun q' ↦ idx q' = idx q).card =
        {q' : ι | idx q' = idx q}.ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext q'
      simp
    exact (Finset.card_le_card hsub).trans (hnc ▸ hfiber (idx q) (hidx_mem q))
  have himg_le : (S.image idx).card ≤
      ((MeasureTheory.zLattice (d + 1) : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∩
        sliceRegion (b.ofZLatticeBasis ℝ L) μ k).ncard := by
    have hrep : ∀ v ∈ S.image idx,
        ∃ x ∈ (MeasureTheory.zLattice (d + 1) : Set _) ∩
          sliceRegion (b.ofZLatticeBasis ℝ L) μ k,
          QuotientAddGroup.mk x = v := by
      intro v hv
      obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨x, hxR, hxmk⟩ := mem_sliceQubits_iff.mp hqS
      obtain ⟨z, hzZ, hzmk⟩ := mem_latticeQuotientVertices_iff.mp (hidx_mem q)
      have hdiffL : x - z ∈ L.toAddSubgroup := by
        have h1 := QuotientAddGroup.eq.mp (hxmk.trans hzmk.symm).symm
        have h2 : x - z = -z + x := by abel
        rwa [h2]
      have hxZ : x ∈ MeasureTheory.zLattice (d + 1) := by
        have hxz : x = (x - z) + z := by abel
        rw [hxz]
        exact (MeasureTheory.zLattice (d + 1)).add_mem (hL hdiffL) hzZ
      exact ⟨x, ⟨hxZ, hxR⟩, hxmk⟩
    choose rep hrep_mem hrep_mk using hrep
    let g : EuclideanSpace ℝ (Fin (d + 1)) ⧸ L.toAddSubgroup →
        EuclideanSpace ℝ (Fin (d + 1)) := fun v ↦
      if hv : v ∈ S.image idx then rep v hv else 0
    have hinj : Set.InjOn g ((S.image idx : Finset _) : Set _) := by
      intro v₁ hv₁ v₂ hv₂ heq
      simp only [Finset.mem_coe] at hv₁ hv₂
      have h1 : g v₁ = rep v₁ hv₁ := by dsimp only [g]; split_ifs; rfl
      have h2 : g v₂ = rep v₂ hv₂ := by dsimp only [g]; split_ifs; rfl
      have hrep_eq : rep v₁ hv₁ = rep v₂ hv₂ := h1.symm.trans (heq.trans h2)
      rw [← hrep_mk v₁ hv₁, ← hrep_mk v₂ hv₂, hrep_eq]
    have hmaps : Set.MapsTo g ((S.image idx : Finset _) : Set _)
        ((MeasureTheory.zLattice (d + 1) : Set _) ∩
          sliceRegion (b.ofZLatticeBasis ℝ L) μ k) := by
      intro v hv
      simp only [Finset.mem_coe] at hv
      rw [show g v = rep v hv by dsimp only [g]; split_ifs; rfl]
      exact hrep_mem v hv
    have hnc := Set.ncard_le_ncard_of_injOn g hmaps hinj hfin_int
    simpa only [Set.ncard_coe_finset] using hnc
  exact hcard_map.trans (Nat.mul_le_mul_left m himg_le)

end SlicePartition

/-! ### 5. Cyclic adjacency and distance bound on slice qubits (Lemma 3.10) -/

section CyclicDistanceBound

/-- Cyclic adjacency on `Fin μ`: two slice indices are equal or differ by `±1 (mod μ)`. -/
def cycAdj (μ : ℕ) (i j : Fin μ) : Prop :=
  i = j ∨ (i.1 + 1) % μ = j.1 ∨ (j.1 + 1) % μ = i.1

theorem cycAdj_def (μ : ℕ) (i j : Fin μ) :
    cycAdj μ i j ↔ i = j ∨ (i.1 + 1) % μ = j.1 ∨ (j.1 + 1) % μ = i.1 :=
  ⟨fun h ↦ h, fun h ↦ h⟩

theorem cycAdj_symm {μ : ℕ} {i j : Fin μ} : cycAdj μ i j → cycAdj μ j i := by
  rintro (rfl | h | h)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- When `μ` is even, distinct indices of the same parity are never cyclically adjacent. -/
theorem not_cycAdj_of_same_parity {μ : ℕ} (hμ : Even μ) {i j : Fin μ}
    (hne : i ≠ j) (hpar : (Odd i.1 ∧ Odd j.1) ∨ (Even i.1 ∧ Even j.1)) :
    ¬ cycAdj μ i j := by
  have hdvd : 2 ∣ μ := even_iff_two_dvd.mp hμ
  rintro (rfl | hij | hji)
  · exact hne rfl
  · have hmod := congrArg (· % 2) hij
    rw [Nat.mod_mod_of_dvd _ hdvd] at hmod
    rcases hpar with ⟨⟨ai, hai⟩, ⟨aj, haj⟩⟩ | ⟨⟨ai, hai⟩, ⟨aj, haj⟩⟩ <;> omega
  · have hmod := congrArg (· % 2) hji
    rw [Nat.mod_mod_of_dvd _ hdvd] at hmod
    rcases hpar with ⟨⟨ai, hai⟩, ⟨aj, haj⟩⟩ | ⟨⟨ai, hai⟩, ⟨aj, haj⟩⟩ <;> omega

/-- **Slice-localized nontrivial logical operator** (Lemma 3.10, logical existence): under an
even cyclic-slice partition where every generator acts on at most two adjacent slices, some slice
contains the support of a nontrivial logical Pauli operator whenever `0 < C.numLogicalQubits`. -/
theorem exists_isNontrivialLogical_support_subset_sliceQubits
    {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : StabilizerCode ι) (hk : 0 < C.numLogicalQubits)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (d + 1)))) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin (d + 1)) ℤ L)
    (idx : ι → EuclideanSpace ℝ (Fin (d + 1)) ⧸ L.toAddSubgroup)
    {μ : ℕ} (hμ_pos : 0 < μ) (hμ_even : Even μ)
    (gen : Set (PauliOp ι)) (hcl : Subgroup.closure gen = C.stabilizer)
    (hsep : ∀ g ∈ gen, ∀ i j : Fin μ,
      (g.support ∩ sliceQubits L (b.ofZLatticeBasis ℝ L) idx μ i).Nonempty →
      (g.support ∩ sliceQubits L (b.ofZLatticeBasis ℝ L) idx μ j).Nonempty → cycAdj μ i j) :
    ∃ k : Fin μ, ∃ P : PauliOp ι, C.IsNontrivialLogical P ∧
      P.support ⊆ sliceQubits L (b.ofZLatticeBasis ℝ L) idx μ k := by
  let R := sliceQubits L (b.ofZLatticeBasis ℝ L) idx μ
  by_cases hex : ∃ k : Fin μ, ¬ C.IsCorrectable (R k)
  · obtain ⟨k, hk_not⟩ := hex
    rw [StabilizerCode.isCorrectable_def, not_not] at hk_not
    exact ⟨k, hk_not⟩
  · exfalso
    push Not at hex
    let sOdd : Finset (Fin μ) := Finset.univ.filter fun k ↦ Odd k.1
    let sEven : Finset (Fin μ) := Finset.univ.filter fun k ↦ Even k.1
    have hdisj : (Set.univ : Set (Fin μ)).PairwiseDisjoint R :=
      pairwiseDisjoint_sliceQubits L b idx μ
    have hOdd_corr : C.IsCorrectable (sOdd.biUnion R) := by
      refine StabilizerCode.isCorrectable_biUnion_of_generator_separated hcl
        (fun a _ ↦ hex a) (hdisj.subset (Set.subset_univ _)) fun g hg a ha b hb hga hgb ↦ ?_
      rw [Finset.mem_filter] at ha hb
      by_contra hne
      exact not_cycAdj_of_same_parity hμ_even hne (.inl ⟨ha.2, hb.2⟩) (hsep g hg a b hga hgb)
    have hEven_corr : C.IsCorrectable (sEven.biUnion R) := by
      refine StabilizerCode.isCorrectable_biUnion_of_generator_separated hcl
        (fun a _ ↦ hex a) (hdisj.subset (Set.subset_univ _)) fun g hg a ha b hb hga hgb ↦ ?_
      rw [Finset.mem_filter] at ha hb
      by_contra hne
      exact not_cycAdj_of_same_parity hμ_even hne (.inr ⟨ha.2, hb.2⟩) (hsep g hg a b hga hgb)
    obtain ⟨P, hP⟩ := C.exists_isNontrivialLogical_iff.mpr hk
    obtain ⟨S, hS, hdisjS⟩ := cleaning_lemma hOdd_corr ((C.isNontrivialLogical_def P).mp hP).1
    have hPS_log : C.IsNontrivialLogical (P * S) :=
      (StabilizerCode.isNontrivialLogical_mul_right hS).mpr hP
    have hPS_supp : (P * S).support ⊆ sEven.biUnion R := by
      intro q hq
      have hq_univ : q ∈ Finset.univ.biUnion R := by
        rw [biUnion_sliceQubits_eq_univ L b idx hμ_pos]
        exact Finset.mem_univ q
      obtain ⟨k, _, hqk⟩ := Finset.mem_biUnion.mp hq_univ
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩, hqk⟩
      rcases Nat.even_or_odd k.1 with hk_even | hk_odd
      · exact hk_even
      · exfalso
        have hq_odd : q ∈ sOdd.biUnion R :=
          Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_odd⟩, hqk⟩
        exact Finset.disjoint_left.mp hdisjS hq hq_odd
    exact StabilizerCode.isCorrectable_iff.mp hEven_corr (P * S) hPS_log hPS_supp

/-- **Minimum distance bound by a slice** (Lemma 3.10): under an even cyclic-slice partition
where every generator acts on at most two adjacent slices, `C.minDist ≤ (sliceQubits ... k).card`
for some slice `k`. -/
theorem minDist_le_sliceQubits_card {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : StabilizerCode ι)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (d + 1)))) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin (d + 1)) ℤ L)
    (idx : ι → EuclideanSpace ℝ (Fin (d + 1)) ⧸ L.toAddSubgroup)
    {μ : ℕ} (hμ_pos : 0 < μ) (hμ_even : Even μ)
    (gen : Set (PauliOp ι)) (hcl : Subgroup.closure gen = C.stabilizer)
    (hsep : ∀ g ∈ gen, ∀ i j : Fin μ,
      (g.support ∩ sliceQubits L (b.ofZLatticeBasis ℝ L) idx μ i).Nonempty →
      (g.support ∩ sliceQubits L (b.ofZLatticeBasis ℝ L) idx μ j).Nonempty → cycAdj μ i j) :
    ∃ k : Fin μ, C.minDist ≤ (sliceQubits L (b.ofZLatticeBasis ℝ L) idx μ k).card := by
  rcases Nat.eq_zero_or_pos C.numLogicalQubits with hk0 | hk
  · refine ⟨⟨0, hμ_pos⟩, ?_⟩
    rw [C.minDist_eq_zero_of_numLogicalQubits_eq_zero hk0]
    exact Nat.zero_le _
  · obtain ⟨k, P, hP, hsupp⟩ :=
      exists_isNontrivialLogical_support_subset_sliceQubits C hk L b idx hμ_pos hμ_even
        gen hcl hsep
    exact ⟨k, (C.minDist_le_weight hP).trans (PauliOp.weight_def P ▸ Finset.card_le_card hsupp)⟩

end CyclicDistanceBound

/-! ### 6. Integral points bound on parallelotope slices (Lemma 3.11) -/

section IntegralPointsBound

/-- Centered half-open unit cube $[-1/2, 1/2)^D \subset \mathbb{R}^D$. -/
def centeredHalfOpenCube (D : ℕ) : Set (EuclideanSpace ℝ (Fin D)) :=
  {t | ∀ i, t i ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2)}

theorem centeredHalfOpenCube_def (D : ℕ) :
    centeredHalfOpenCube D = {t | ∀ i, t i ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2)} := (rfl)

@[simp, grind =]
theorem mem_centeredHalfOpenCube_iff {D : ℕ} {t : EuclideanSpace ℝ (Fin D)} :
    t ∈ centeredHalfOpenCube D ↔ ∀ i, t i ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2) :=
  ⟨fun h ↦ h, fun h ↦ h⟩

private lemma centeredHalfOpenCube_eq_vadd (D : ℕ) :
    centeredHalfOpenCube D =
      (WithLp.toLp 2 (fun _ : Fin D ↦ -(1 / 2 : ℝ))) +ᵥ MeasureTheory.unitCubeIco D := by
  ext x
  simp only [mem_centeredHalfOpenCube_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    MeasureTheory.mem_unitCubeIco_iff, PiLp.add_apply, PiLp.neg_apply, Set.mem_Ico]
  refine forall_congr' fun i ↦ ?_
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

private lemma measurableSet_centeredHalfOpenCube (D : ℕ) :
    MeasurableSet (centeredHalfOpenCube D) := by
  have hpre : centeredHalfOpenCube D =
      (EuclideanSpace.equiv (Fin D) ℝ) ⁻¹'
        (Set.univ.pi fun _ : Fin D ↦ Set.Ico (-(1 / 2 : ℝ)) (1 / 2)) := by
    ext t
    simp only [mem_centeredHalfOpenCube_iff, Set.mem_preimage, Set.mem_univ_pi]
    rfl
  rw [hpre]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (EuclideanSpace.equiv (Fin D) ℝ).continuous.measurable

theorem volume_centeredHalfOpenCube (D : ℕ) : volume (centeredHalfOpenCube D) = 1 := by
  rw [centeredHalfOpenCube_eq_vadd, measure_vadd, MeasureTheory.volume_unitCubeIco]

theorem isAddFundamentalDomain_centeredHalfOpenCube (D : ℕ) :
    IsAddFundamentalDomain (MeasureTheory.zLattice D) (centeredHalfOpenCube D) volume := by
  rw [centeredHalfOpenCube_eq_vadd]
  exact MeasureTheory.isAddFundamentalDomain_vadd_unitCubeIco _

private lemma norm_le_of_mem_centeredHalfOpenCube {D : ℕ} {t : EuclideanSpace ℝ (Fin D)}
    (ht : t ∈ centeredHalfOpenCube D) : ‖t‖ ≤ Real.sqrt (D : ℝ) / 2 := by
  rw [mem_centeredHalfOpenCube_iff] at ht
  have hsq : ‖t‖ ^ 2 ≤ (D : ℝ) / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin D, ‖t i‖ ^ 2
        ≤ ∑ _ : Fin D, (1 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hti := ht i
          rw [Real.norm_eq_abs, sq_abs]
          nlinarith [hti.1, hti.2]
      _ = (D : ℝ) / 4 := by simp; ring
  have hsq' : ‖t‖ ^ 2 ≤ (Real.sqrt (D : ℝ) / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq
  exact (abs_le_of_sq_le_sq' hsq' (by positivity)).2

private lemma inner_gramSchmidt_last_eq {d : ℕ}
    (B : Module.Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪InnerProductSpace.gramSchmidt ℝ (⇑B) (Fin.last d), x⟫ =
      B.repr x (Fin.last d) *
        ‖InnerProductSpace.gramSchmidt ℝ (⇑B) (Fin.last d)‖ ^ 2 := by
  have hinit : ∀ i : Fin d,
      ⟪InnerProductSpace.gramSchmidt ℝ (⇑B) (Fin.last d), B i.castSucc⟫ = 0 := fun i ↦
    InnerProductSpace.gramSchmidt_inv_triangular (𝕜 := ℝ) (⇑B) (Fin.castSucc_lt_last i)
  have hlast : ⟪InnerProductSpace.gramSchmidt ℝ (⇑B) (Fin.last d), B (Fin.last d)⟫ =
      ‖InnerProductSpace.gramSchmidt ℝ (⇑B) (Fin.last d)‖ ^ 2 := by
    conv_lhs => rw [InnerProductSpace.gramSchmidt_def'' ℝ (⇑B) (Fin.last d)]
    rw [inner_add_right, inner_sum, real_inner_self_eq_norm_sq, add_eq_left]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [inner_smul_right,
        InnerProductSpace.gramSchmidt_orthogonal ℝ (⇑B) (Finset.mem_Iio.mp hj).ne', mul_zero]
  conv_lhs => rw [← B.sum_repr x]
  rw [inner_sum, Fin.sum_univ_castSucc]
  have h0 : ∑ i : Fin d,
      ⟪InnerProductSpace.gramSchmidt ℝ (⇑B) (Fin.last d),
        (B.repr x i.castSucc) • B i.castSucc⟫ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [inner_smul_right, hinit i, mul_zero]
  rw [h0, zero_add, inner_smul_right, hlast]

private lemma abs_repr_last_le {d : ℕ}
    (B : Module.Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    |B.repr x (Fin.last d)| ≤
      ‖x‖ / ‖InnerProductSpace.gramSchmidt ℝ (⇑B) (Fin.last d)‖ := by
  let u := InnerProductSpace.gramSchmidt ℝ (⇑B) (Fin.last d)
  have hu_pos : 0 < ‖u‖ :=
    norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero (Fin.last d) B.linearIndependent)
  have hid := inner_gramSchmidt_last_eq B x
  change ⟪u, x⟫ = B.repr x (Fin.last d) * ‖u‖ ^ 2 at hid
  have hcs : |⟪u, x⟫| ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
  rw [hid, abs_mul, abs_of_nonneg (sq_nonneg ‖u‖)] at hcs
  rw [le_div_iff₀ hu_pos]
  nlinarith [hu_pos]

private lemma disjoint_vadd_centeredHalfOpenCube {D : ℕ} {z₁ z₂ : EuclideanSpace ℝ (Fin D)}
    (hz₁ : z₁ ∈ MeasureTheory.zLattice D) (hz₂ : z₂ ∈ MeasureTheory.zLattice D)
    (hne : z₁ ≠ z₂) :
    Disjoint (z₁ +ᵥ centeredHalfOpenCube D) (z₂ +ᵥ centeredHalfOpenCube D) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_centeredHalfOpenCube_iff] at hx₁ hx₂
  obtain ⟨k₁, rfl⟩ := hz₁
  obtain ⟨k₂, rfl⟩ := hz₂
  apply hne
  congr 1
  ext i
  have h1 := hx₁ i
  have h2 := hx₂ i
  simp only [PiLp.add_apply, PiLp.neg_apply, MeasureTheory.zLatticeVec_apply,
    Set.mem_Ico] at h1 h2
  have hk1 : k₁ i - k₂ i < 1 := by exact_mod_cast (by linarith : (k₁ i : ℝ) - k₂ i < 1)
  have hk2 : -1 < k₁ i - k₂ i := by exact_mod_cast (by linarith : (-1 : ℝ) < k₁ i - k₂ i)
  omega

/-- **Integral points bound on a slice** (Lemma 3.11): the number of integer lattice points in
$T_k$ satisfies $|(\mathbb{Z}^D \cap T_k)/\Lambda| \le (n / \|u_D^*\|)(\lambda + \sqrt{D})$. -/
theorem ncard_zLattice_inter_sliceRegion_le {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (d + 1)))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : L.toAddSubgroup ≤ MeasureTheory.zLattice (d + 1))
    (b : Module.Basis (Fin (d + 1)) ℤ L)
    {μ : ℕ} (hμ : 0 < μ) (k : Fin μ) :
    (((MeasureTheory.zLattice (d + 1) : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∩
        sliceRegion (b.ofZLatticeBasis ℝ L) μ k).ncard : ℝ) ≤
      ((Nat.card (latticeQuotientVertices L) : ℝ) /
        ‖InnerProductSpace.gramSchmidt ℝ
          (fun i ↦ (b i : EuclideanSpace ℝ (Fin (d + 1)))) (Fin.last d)‖) *
        (‖InnerProductSpace.gramSchmidt ℝ
          (fun i ↦ (b i : EuclideanSpace ℝ (Fin (d + 1)))) (Fin.last d)‖ / μ +
          Real.sqrt ((d : ℝ) + 1)) := by
  classical
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let B := b.ofZLatticeBasis ℝ L
  let F := ZSpan.fundamentalDomain B
  let C₀ := centeredHalfOpenCube (d + 1)
  have hB_eq : (fun i ↦ (b i : E)) = ⇑B := (funext fun i ↦ (b.ofZLatticeBasis_apply ℝ L i).symm)
  let uStar := InnerProductSpace.gramSchmidt ℝ (⇑B) (Fin.last d)
  have huStar_eq : InnerProductSpace.gramSchmidt ℝ (fun i ↦ (b i : E)) (Fin.last d) = uStar := by
    rw [hB_eq]
  have hu_pos : 0 < ‖uStar‖ :=
    norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero (Fin.last d) B.linearIndependent)
  have hfin_int : ((MeasureTheory.zLattice (d + 1) : Set E) ∩ sliceRegion B μ k).Finite := by
    have hfinZ : (F ∩ (zLatticeSubmodule (d + 1) : Set _)).Finite :=
      ZSpan.setFinite_inter (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis
        (ZSpan.fundamentalDomain_isBounded B)
    have hset : (zLatticeSubmodule (d + 1) : Set E) = (MeasureTheory.zLattice (d + 1) : Set E) := by
      rw [← Submodule.coe_toAddSubgroup, zLatticeSubmodule_toAddSubgroup]
    rw [hset, Set.inter_comm] at hfinZ
    exact hfinZ.subset (Set.inter_subset_inter Set.Subset.rfl
      (sliceRegion_subset_fundamentalDomain B μ k))
  let Ik : Finset E := hfin_int.toFinset
  have hIk_ncard : ((MeasureTheory.zLattice (d + 1) : Set E) ∩ sliceRegion B μ k).ncard =
      Ik.card :=
    Set.ncard_eq_toFinset_card _ hfin_int
  let S : Set E := ⋃ p ∈ Ik, (p +ᵥ C₀)
  let A : E → Set E := fun p ↦ F ∩ ⋃ g : L.toAddSubgroup, (g : E) +ᵥ (p +ᵥ C₀)
  have hSA_eq : (F ∩ ⋃ g : L.toAddSubgroup, (g : E) +ᵥ S) = ⋃ p ∈ Ik, A p := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_vadd_set_iff_neg_vadd_mem, S, A]
    constructor
    · rintro ⟨hxF, g, p, hp, hxp⟩
      exact ⟨p, hp, hxF, g, hxp⟩
    · rintro ⟨p, hp, hxF, g, hxp⟩
      exact ⟨hxF, g, p, hp, hxp⟩
  have hA_disj : (Ik : Set E).PairwiseDisjoint A := by
    intro p₁ hp₁ p₂ hp₂ hpne
    change Disjoint (A p₁) (A p₂)
    rw [Set.disjoint_left]
    rintro x ⟨_, hx₁⟩ ⟨_, hx₂⟩
    rw [Set.mem_iUnion] at hx₁ hx₂
    obtain ⟨g₁, hx₁⟩ := hx₁
    obtain ⟨g₂, hx₂⟩ := hx₂
    have hp₁m : p₁ ∈ (MeasureTheory.zLattice (d + 1) : Set E) ∩ sliceRegion B μ k :=
      hfin_int.mem_toFinset.mp hp₁
    have hp₂m : p₂ ∈ (MeasureTheory.zLattice (d + 1) : Set E) ∩ sliceRegion B μ k :=
      hfin_int.mem_toFinset.mp hp₂
    have hz₁ : (g₁ : E) + p₁ ∈ MeasureTheory.zLattice (d + 1) :=
      (MeasureTheory.zLattice (d + 1)).add_mem (hL g₁.2) hp₁m.1
    have hz₂ : (g₂ : E) + p₂ ∈ MeasureTheory.zLattice (d + 1) :=
      (MeasureTheory.zLattice (d + 1)).add_mem (hL g₂.2) hp₂m.1
    have hx₁' : x ∈ ((g₁ : E) + p₁) +ᵥ C₀ := by simpa [vadd_vadd] using hx₁
    have hx₂' : x ∈ ((g₂ : E) + p₂) +ᵥ C₀ := by simpa [vadd_vadd] using hx₂
    have heq : (g₁ : E) + p₁ = (g₂ : E) + p₂ := by
      by_contra hne'
      exact (Set.disjoint_left.mp (disjoint_vadd_centeredHalfOpenCube hz₁ hz₂ hne')) hx₁' hx₂'
    have hdiffL : -p₁ + p₂ ∈ L.toAddSubgroup := by
      have h1 : -p₁ + p₂ = (g₁ : E) - (g₂ : E) := by
        apply eq_sub_of_add_eq
        calc -p₁ + p₂ + (g₂ : E) = -p₁ + ((g₂ : E) + p₂) := by abel
          _ = -p₁ + ((g₁ : E) + p₁) := by rw [heq]
          _ = (g₁ : E) := by abel
      rw [h1]
      exact L.toAddSubgroup.sub_mem g₁.2 g₂.2
    have hmk : QuotientAddGroup.mk' L.toAddSubgroup p₁ =
        QuotientAddGroup.mk' L.toAddSubgroup p₂ :=
      QuotientAddGroup.eq.mpr hdiffL
    exact hpne (injOn_mk_zLattice_inter_sliceRegion L b μ k hp₁m hp₂m hmk)
  have hfundL0 : IsAddFundamentalDomain L F volume := by
    simpa [F, B] using ZLattice.isAddFundamentalDomain b volume
  have hfundL : IsAddFundamentalDomain L.toAddSubgroup F volume :=
    ⟨hfundL0.nullMeasurableSet, hfundL0.ae_covers, fun x y hxy ↦
      hfundL0.aedisjoint (i := ⟨x.1, x.2⟩) (j := ⟨y.1, y.2⟩)
        fun h ↦ hxy (Subtype.ext (congrArg Subtype.val h))⟩
  have hcntL : Countable L.toAddSubgroup :=
    (Equiv.countable_iff ⟨fun x : L.toAddSubgroup ↦ (⟨x.1, x.2⟩ : L),
      fun x : L ↦ (⟨x.1, x.2⟩ : L.toAddSubgroup), fun _ ↦ rfl, fun _ ↦ rfl⟩).mpr inferInstance
  have hmeasF : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet B
  have hmeasC₀ : MeasurableSet C₀ := measurableSet_centeredHalfOpenCube (d + 1)
  have hA_meas : ∀ p : E, MeasurableSet (A p) := fun p ↦
    hmeasF.inter (MeasurableSet.iUnion fun g : L.toAddSubgroup ↦
      (hmeasC₀.const_vadd p).const_vadd g)
  have hvol_A : ∀ p ∈ Ik, volume (A p) = 1 := fun p hp ↦ by
    have hpm : p ∈ (MeasureTheory.zLattice (d + 1) : Set E) ∩ sliceRegion B μ k :=
      hfin_int.mem_toFinset.mp hp
    have hdisj_g : Pairwise fun g₁ g₂ : L.toAddSubgroup ↦
        Disjoint (F ∩ ((g₁ : E) +ᵥ (p +ᵥ C₀))) (F ∩ ((g₂ : E) +ᵥ (p +ᵥ C₀))) := by
      intro g₁ g₂ hne
      rw [Set.disjoint_left]
      rintro x ⟨_, hx₁⟩ ⟨_, hx₂⟩
      have hz₁ : (g₁ : E) + p ∈ MeasureTheory.zLattice (d + 1) :=
        (MeasureTheory.zLattice (d + 1)).add_mem (hL g₁.2) hpm.1
      have hz₂ : (g₂ : E) + p ∈ MeasureTheory.zLattice (d + 1) :=
        (MeasureTheory.zLattice (d + 1)).add_mem (hL g₂.2) hpm.1
      have hz_ne : (g₁ : E) + p ≠ (g₂ : E) + p := fun h ↦
        hne (Subtype.ext (add_right_cancel h))
      exact (Set.disjoint_left.mp (disjoint_vadd_centeredHalfOpenCube hz₁ hz₂ hz_ne))
        (by simpa [vadd_vadd] using hx₁) (by simpa [vadd_vadd] using hx₂)
    have hA_un : A p = ⋃ g : L.toAddSubgroup, F ∩ ((g : E) +ᵥ (p +ᵥ C₀)) := by
      ext x; simp [A]
    rw [hA_un, measure_iUnion hdisj_g fun g ↦ hmeasF.inter ((hmeasC₀.const_vadd p).const_vadd g)]
    have hshift : ∀ g : L.toAddSubgroup,
        volume (F ∩ ((g : E) +ᵥ (p +ᵥ C₀))) =
          volume ((p +ᵥ C₀) ∩ ((-g : L.toAddSubgroup) +ᵥ F)) := fun g ↦ by
      have hmv : volume ((-(g : E)) +ᵥ (F ∩ ((g : E) +ᵥ (p +ᵥ C₀)))) =
          volume (F ∩ ((g : E) +ᵥ (p +ᵥ C₀))) :=
        measure_vadd volume (-(g : E)) (F ∩ ((g : E) +ᵥ (p +ᵥ C₀)))
      rw [← hmv]; congr 1; ext y
      simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg,
        neg_add_cancel_left]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
    have htsum : (∑' g : L.toAddSubgroup, volume ((p +ᵥ C₀) ∩ ((-g : L.toAddSubgroup) +ᵥ F))) =
        ∑' g : L.toAddSubgroup, volume ((p +ᵥ C₀) ∩ (g +ᵥ F)) :=
      (Equiv.neg L.toAddSubgroup).tsum_eq
        (fun g : L.toAddSubgroup ↦ volume ((p +ᵥ C₀) ∩ (g +ᵥ F)))
    simp_rw [hshift]
    rw [htsum, ← hfundL.measure_eq_tsum' (p +ᵥ C₀), measure_vadd, volume_centeredHalfOpenCube]
  have hvol_lhs : volume (F ∩ ⋃ g : L.toAddSubgroup, (g : E) +ᵥ S) = (Ik.card : ℝ≥0∞) := by
    rw [hSA_eq, measure_biUnion_finset hA_disj fun p _ ↦ hA_meas p]
    simp [Finset.sum_congr rfl hvol_A]
  let δ : ℝ := Real.sqrt ((d : ℝ) + 1) / (2 * ‖uStar‖)
  let Γ : Set E :=
    {y | (∀ i : Fin d, B.repr y i.castSucc ∈ Set.Ico (0 : ℝ) 1) ∧
      B.repr y (Fin.last d) ∈
        Set.Ico ((k : ℝ) / μ - δ) (((k : ℝ) + 1) / μ + δ)}
  have hsub_Γ : (F ∩ ⋃ g : L.toAddSubgroup, (g : E) +ᵥ S) ⊆
      F ∩ ⋃ h : L.toAddSubgroup, (h : E) +ᵥ Γ := by
    rintro x ⟨hxF, hxU⟩
    rw [Set.mem_iUnion] at hxU
    obtain ⟨g, t₁, ht₁, hxt₁⟩ := hxU
    dsimp only [S] at ht₁
    rw [Set.mem_iUnion₂] at ht₁
    obtain ⟨p, hp, t, htC₀, hpt⟩ := ht₁
    have hx_eq : x = (g : E) + (p + t) := by
      change (g : E) + t₁ = x at hxt₁; change p + t = t₁ at hpt
      exact hxt₁.symm.trans (congrArg ((g : E) + ·) hpt.symm)
    refine ⟨hxF, ?_⟩
    have hpm : p ∈ (MeasureTheory.zLattice (d + 1) : Set E) ∩ sliceRegion B μ k :=
      hfin_int.mem_toFinset.mp hp
    let g₀ : E := ∑ i : Fin d, ⌊B.repr (p + t) i.castSucc⌋ • B i.castSucc
    have hg₀L : g₀ ∈ L.toAddSubgroup := by
      change g₀ ∈ L
      refine Submodule.sum_mem L fun i _ ↦ L.smul_mem _ ?_
      rw [b.ofZLatticeBasis_apply ℝ L]; exact (b i.castSucc).2
    let y : E := (p + t) - g₀
    have hyΓ : y ∈ Γ := by
      have hg₀_eq : ∀ m : Fin (d + 1),
          B.repr g₀ m = ∑ i : Fin d, (⌊B.repr (p + t) i.castSucc⌋ : ℝ) *
            if m = i.castSucc then 1 else 0 := fun m ↦ by
        change B.equivFun g₀ m = _
        dsimp only [g₀]
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, B.equivFun_apply, B.repr_self,
          Finsupp.single_apply]
        simp only [eq_comm]
      have hg₀_cast : ∀ j : Fin d, B.repr g₀ j.castSucc = (⌊B.repr (p + t) j.castSucc⌋ : ℝ) :=
        fun j ↦ by
          rw [hg₀_eq, Finset.sum_eq_single j]
          · simp
          · intro i _ hij
            have hne : j.castSucc ≠ i.castSucc := fun h ↦ hij (Fin.castSucc_injective _ h).symm
            simp [hne]
          · intro h; exact (h (Finset.mem_univ j)).elim
      have hg₀_last : B.repr g₀ (Fin.last d) = 0 := by
        rw [hg₀_eq]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [(Fin.castSucc_lt_last i).ne']
      refine ⟨fun j ↦ ?_, ?_⟩
      · rw [show y = (p + t) - g₀ from rfl, map_sub, Finsupp.coe_sub, Pi.sub_apply, hg₀_cast j,
          ← Int.fract]
        exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      · rw [show y = (p + t) - g₀ from rfl, map_sub, Finsupp.coe_sub, Pi.sub_apply, hg₀_last,
          sub_zero, map_add, Finsupp.coe_add, Pi.add_apply]
        have hp_last := (mem_sliceRegion_iff.mp hpm.2).2
        have ht_norm : ‖t‖ ≤ Real.sqrt ((d : ℝ) + 1) / 2 := by
          simpa using norm_le_of_mem_centeredHalfOpenCube htC₀
        have ht_abs : |B.repr t (Fin.last d)| ≤ δ := by
          refine (abs_repr_last_le B t).trans ?_
          rw [div_le_iff₀ hu_pos]
          calc ‖t‖ ≤ Real.sqrt ((d : ℝ) + 1) / 2 := ht_norm
            _ = δ * ‖uStar‖ := by dsimp only [δ]; field_simp [hu_pos.ne']
        have ht_bounds := abs_le.mp ht_abs
        exact ⟨by linarith [hp_last.1, ht_bounds.1], by linarith [hp_last.2, ht_bounds.2]⟩
    refine Set.mem_iUnion.mpr ⟨⟨(g : E) + g₀, L.toAddSubgroup.add_mem g.2 hg₀L⟩, y, hyΓ, ?_⟩
    change (g : E) + g₀ + ((p + t) - g₀) = x; rw [hx_eq]; abel
  have hvol_le_Γ : volume (F ∩ ⋃ g : L.toAddSubgroup, (g : E) +ᵥ S) ≤ volume Γ := by
    have hshiftΓ : ∀ h : L.toAddSubgroup,
        volume (F ∩ ((h : E) +ᵥ Γ)) = volume (Γ ∩ ((-h : L.toAddSubgroup) +ᵥ F)) := fun h ↦ by
      have hmv : volume ((-(h : E)) +ᵥ (F ∩ ((h : E) +ᵥ Γ))) =
          volume (F ∩ ((h : E) +ᵥ Γ)) :=
        measure_vadd volume (-(h : E)) (F ∩ ((h : E) +ᵥ Γ))
      rw [← hmv]; congr 1; ext y
      simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg,
        neg_add_cancel_left]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
    have htsumΓ : (∑' h : L.toAddSubgroup, volume (Γ ∩ ((-h : L.toAddSubgroup) +ᵥ F))) =
        ∑' h : L.toAddSubgroup, volume (Γ ∩ (h +ᵥ F)) :=
      (Equiv.neg L.toAddSubgroup).tsum_eq (fun h : L.toAddSubgroup ↦ volume (Γ ∩ (h +ᵥ F)))
    calc volume (F ∩ ⋃ g : L.toAddSubgroup, (g : E) +ᵥ S)
        ≤ volume (F ∩ ⋃ h : L.toAddSubgroup, (h : E) +ᵥ Γ) := measure_mono hsub_Γ
      _ = volume (⋃ h : L.toAddSubgroup, F ∩ ((h : E) +ᵥ Γ)) := by rw [Set.inter_iUnion]
      _ ≤ ∑' h : L.toAddSubgroup, volume (F ∩ ((h : E) +ᵥ Γ)) := measure_iUnion_le _
      _ = ∑' h : L.toAddSubgroup, volume (Γ ∩ ((-h : L.toAddSubgroup) +ᵥ F)) :=
          tsum_congr hshiftΓ
      _ = ∑' h : L.toAddSubgroup, volume (Γ ∩ (h +ᵥ F)) := htsumΓ
      _ = volume Γ := (hfundL.measure_eq_tsum' Γ).symm
  let box : Set (Fin (d + 1) → ℝ) :=
    Set.univ.pi fun j : Fin (d + 1) ↦
      if h : j.1 < d then Set.Ico (0 : ℝ) 1 else Set.Ico ((k : ℝ) / μ - δ) (((k : ℝ) + 1) / μ + δ)
  have hΓ_pre : Γ = B.equivFun ⁻¹' box := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Γ, box]
    constructor
    · rintro ⟨hyi, hyl⟩ j; split_ifs with hj
      · exact hyi ⟨j.1, hj⟩
      · have hjlast : j = Fin.last d := Fin.ext (by rw [Fin.val_last]; have := j.isLt; omega)
        simpa [hjlast] using hyl
    · intro h; refine ⟨fun i ↦ ?_, ?_⟩
      · have hi := h i.castSucc; simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte] at hi; exact hi
      · have hl := h (Fin.last d)
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte] at hl; exact hl
  have hΓ_meas : MeasurableSet Γ := by
    rw [hΓ_pre]
    refine MeasurableSet.preimage (MeasurableSet.univ_pi fun j ↦ ?_)
      B.equivFun.toLinearMap.continuous_of_finiteDimensional.measurable
    split_ifs <;> exact measurableSet_Ico
  have hvol_img := ZLattice.volume_image_eq_volume_div_covolume' L b hΓ_meas.nullMeasurableSet
  have himg_eq : B.equivFun '' Γ = box := by
    rw [hΓ_pre, Set.image_preimage_eq _ B.equivFun.surjective]
  have hvol_box : volume box = ENNReal.ofReal (1 / (μ : ℝ) + 2 * δ) := by
    rw [volume_pi_pi, Fin.prod_univ_castSucc]
    have hprod1 : ∏ i : Fin d, volume
        (if h : (i.castSucc : Fin (d + 1)).1 < d then Set.Ico (0 : ℝ) 1
          else Set.Ico ((k : ℝ) / μ - δ) (((k : ℝ) + 1) / μ + δ)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by simp [i.isLt]
    have hlast : volume
        (if h : (Fin.last d : Fin (d + 1)).1 < d then Set.Ico (0 : ℝ) 1
          else Set.Ico ((k : ℝ) / μ - δ) (((k : ℝ) + 1) / μ + δ)) =
        ENNReal.ofReal (1 / (μ : ℝ) + 2 * δ) := by
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Real.volume_Ico]; congr 1; ring
    rw [hprod1, one_mul, hlast]
  have hvol_Γ : volume Γ =
      ENNReal.ofReal ((Nat.card (latticeQuotientVertices L) : ℝ) * (1 / (μ : ℝ) + 2 * δ)) := by
    have hcov_pos : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
    have hdiv_eq : ENNReal.ofReal (1 / (μ : ℝ) + 2 * δ) =
        volume Γ / ENNReal.ofReal (ZLattice.covolume L volume) := by
      rw [← hvol_box, ← himg_eq]; exact hvol_img
    have hmul : volume Γ =
        ENNReal.ofReal (1 / (μ : ℝ) + 2 * δ) * ENNReal.ofReal (ZLattice.covolume L volume) := by
      rw [hdiv_eq,
        ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hcov_pos).ne' ENNReal.ofReal_ne_top]
    rw [hmul, ← ENNReal.ofReal_mul (by positivity),
      covolume_eq_natCard_latticeQuotientVertices L hL, mul_comm]
  have hIk_le : (Ik.card : ℝ≥0∞) ≤
      ENNReal.ofReal ((Nat.card (latticeQuotientVertices L) : ℝ) * (1 / (μ : ℝ) + 2 * δ)) := by
    rw [← hvol_lhs, ← hvol_Γ]; exact hvol_le_Γ
  have hIk_real : (Ik.card : ℝ) ≤
      (Nat.card (latticeQuotientVertices L) : ℝ) * (1 / (μ : ℝ) + 2 * δ) := by
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hIk_le
    exact hIk_le
  rw [hIk_ncard]; refine hIk_real.trans_eq ?_; dsimp only [δ]; rw [← huStar_eq]
  have hμ_ne : (μ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hμ).ne'
  have hu_ne : ‖uStar‖ ≠ 0 := hu_pos.ne'; rw [← huStar_eq] at hu_ne
  field_simp [hu_ne, hμ_ne]

end IntegralPointsBound

/-! ### 7. Geometric locality condition, parameter choice, and Bravyi–Terhal bound (Theorem 3.6) -/

section BravyiTerhalTheorem

/-- **Geometric locality implies cyclic slice adjacency** (Lemma 3.12): if every generator has
support inside a quotient ball of radius `ρ` and `2 * ρ ≤ ‖u_D^*‖ / μ`, then no generator's support
meets two non-adjacent slices. -/
theorem cycAdj_of_ball_support {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (d + 1)))) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin (d + 1)) ℤ L)
    (idx : ι → EuclideanSpace ℝ (Fin (d + 1)) ⧸ L.toAddSubgroup)
    {μ : ℕ} (hμ : 0 < μ) {ρ : ℝ}
    (hwidth : 2 * ρ ≤ ‖InnerProductSpace.gramSchmidt ℝ
      (fun i ↦ (b i : EuclideanSpace ℝ (Fin (d + 1)))) (Fin.last d)‖ / μ)
    {g : PauliOp ι}
    (hball : ∃ c : EuclideanSpace ℝ (Fin (d + 1)) ⧸ L.toAddSubgroup,
      ∀ q ∈ g.support, idx q ∈ Metric.closedBall c ρ)
    {i j : Fin μ}
    (hi : (g.support ∩ sliceQubits L (b.ofZLatticeBasis ℝ L) idx μ i).Nonempty)
    (hj : (g.support ∩ sliceQubits L (b.ofZLatticeBasis ℝ L) idx μ j).Nonempty) :
    cycAdj μ i j := by
  by_cases hμ3 : μ < 3
  · rcases i with ⟨i, hi_lt⟩; rcases j with ⟨j, hj_lt⟩; interval_cases μ
    · left; ext; omega
    · rw [cycAdj_def]; interval_cases i <;> interval_cases j <;> simp
  · have hμ_ge3 : 3 ≤ μ := Nat.le_of_not_lt hμ3
    let E := EuclideanSpace ℝ (Fin (d + 1)); let B := b.ofZLatticeBasis ℝ L
    have hB_eq : (fun i ↦ (b i : E)) = ⇑B :=
      (funext fun i ↦ (b.ofZLatticeBasis_apply ℝ L i).symm)
    let uStar := InnerProductSpace.gramSchmidt ℝ (⇑B) (Fin.last d)
    have huStar_eq :
        InnerProductSpace.gramSchmidt ℝ (fun i ↦ (b i : E)) (Fin.last d) = uStar := by rw [hB_eq]
    rw [huStar_eq] at hwidth
    have hu_pos : 0 < ‖uStar‖ :=
      norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero (Fin.last d) B.linearIndependent)
    obtain ⟨c, hc⟩ := hball; obtain ⟨q₁, hq₁⟩ := hi; obtain ⟨q₂, hq₂⟩ := hj
    rw [Finset.mem_inter, mem_sliceQubits_iff] at hq₁ hq₂
    obtain ⟨x₁, hx₁R, hmk₁⟩ := hq₁.2; obtain ⟨x₂, hx₂R, hmk₂⟩ := hq₂.2
    have hdist_q : dist (idx q₁) (idx q₂) ≤ 2 * ρ := by
      have h1 : dist (idx q₁) c ≤ ρ := Metric.mem_closedBall.mp (hc q₁ hq₁.1)
      have h2 : dist c (idx q₂) ≤ ρ := by
        rw [dist_comm]; exact Metric.mem_closedBall.mp (hc q₂ hq₂.1)
      exact (dist_triangle (idx q₁) c (idx q₂)).trans (by linarith)
    have hdisc : DiscreteTopology L.toAddSubgroup :=
      discreteTopology_iff_isOpen_singleton.mpr fun x ↦ by
        rw [show ({x} : Set L.toAddSubgroup) =
            (fun y : L.toAddSubgroup ↦ (⟨y.1, y.2⟩ : L)) ⁻¹' {⟨x.1, x.2⟩} by
          ext y
          exact ⟨fun h ↦ Subtype.ext (congrArg Subtype.val h),
            fun h ↦ Subtype.ext (congrArg Subtype.val h)⟩]
        exact (isOpen_discrete ({⟨x.1, x.2⟩} : Set L)).preimage
          (continuous_subtype_val.subtype_mk fun y ↦ y.2)
    obtain ⟨v₀, hv₀L, hv₀_eq⟩ := QuotientAddGroup.exists_dist_mk_eq_norm_sub L.toAddSubgroup x₁ x₂
    have hv_norm : ‖x₁ - (x₂ + v₀)‖ ≤ ‖uStar‖ / μ := by
      have hdist_eq : dist (idx q₁) (idx q₂) = ‖x₁ - (x₂ + v₀)‖ := by
        rw [← hmk₁, ← hmk₂]; exact hv₀_eq
      exact hdist_eq ▸ hdist_q.trans hwidth
    have hrepr_le : |B.repr (x₁ - (x₂ + v₀)) (Fin.last d)| ≤ 1 / (μ : ℝ) := by
      refine (abs_repr_last_le B (x₁ - (x₂ + v₀))).trans ?_
      calc ‖x₁ - (x₂ + v₀)‖ / ‖InnerProductSpace.gramSchmidt ℝ (⇑B) (Fin.last d)‖
          = ‖x₁ - (x₂ + v₀)‖ / ‖uStar‖ := rfl
        _ ≤ (‖uStar‖ / μ) / ‖uStar‖ := div_le_div_of_nonneg_right hv_norm hu_pos.le
        _ = 1 / (μ : ℝ) := by
          rw [div_div, mul_comm (μ : ℝ), div_mul_cancel_left₀ hu_pos.ne', one_div]
    let m₀ : ℤ := b.repr ⟨v₀, hv₀L⟩ (Fin.last d)
    have hdiff_repr : B.repr (x₁ - (x₂ + v₀)) (Fin.last d) =
        B.repr x₁ (Fin.last d) - B.repr x₂ (Fin.last d) - (m₀ : ℝ) := by
      rw [map_sub, map_add, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
        b.ofZLatticeBasis_repr_apply ℝ L ⟨v₀, hv₀L⟩ (Fin.last d)]; ring
    rw [hdiff_repr] at hrepr_le
    have hμpos : (0 : ℝ) < (μ : ℝ) := Nat.cast_pos.mpr hμ
    have hbounds := abs_le.mp hrepr_le
    have hmul_bounds : -1 ≤ (μ : ℝ) * B.repr x₁ (Fin.last d) -
        (μ : ℝ) * B.repr x₂ (Fin.last d) - (μ : ℝ) * (m₀ : ℝ) ∧
        (μ : ℝ) * B.repr x₁ (Fin.last d) - (μ : ℝ) * B.repr x₂ (Fin.last d) -
          (μ : ℝ) * (m₀ : ℝ) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hbounds.1 hμpos.le
      have h2 := mul_le_mul_of_nonneg_left hbounds.2 hμpos.le
      rw [mul_neg, mul_one_div_cancel hμpos.ne'] at h1; rw [mul_one_div_cancel hμpos.ne'] at h2
      exact ⟨by linarith, by linarith⟩
    have hx₁_last := (mem_sliceRegion_iff.mp hx₁R).2
    have hx₂_last := (mem_sliceRegion_iff.mp hx₂R).2
    have hx₁_mul : (i.1 : ℝ) ≤ (μ : ℝ) * B.repr x₁ (Fin.last d) ∧
        (μ : ℝ) * B.repr x₁ (Fin.last d) < (i.1 : ℝ) + 1 :=
      ⟨(div_le_iff₀' hμpos).mp hx₁_last.1, (lt_div_iff₀' hμpos).mp hx₁_last.2⟩
    have hx₂_mul : (j.1 : ℝ) ≤ (μ : ℝ) * B.repr x₂ (Fin.last d) ∧
        (μ : ℝ) * B.repr x₂ (Fin.last d) < (j.1 : ℝ) + 1 :=
      ⟨(div_le_iff₀' hμpos).mp hx₂_last.1, (lt_div_iff₀' hμpos).mp hx₂_last.2⟩
    have hZ1 : (i.1 : ℤ) - (j.1 : ℤ) - 2 < (μ : ℤ) * m₀ := by
      exact_mod_cast (by push_cast; linarith [hmul_bounds.2, hx₁_mul.1, hx₂_mul.2] :
        ((i.1 : ℤ) - (j.1 : ℤ) - 2 : ℝ) < ((μ : ℤ) * m₀ : ℝ))
    have hZ2 : (μ : ℤ) * m₀ < (i.1 : ℤ) - (j.1 : ℤ) + 2 := by
      exact_mod_cast (by push_cast; linarith [hmul_bounds.1, hx₁_mul.2, hx₂_mul.1] :
        ((μ : ℤ) * m₀ : ℝ) < ((i.1 : ℤ) - (j.1 : ℤ) + 2 : ℝ))
    have hm₀_gt : -2 < m₀ := by nlinarith [i.isLt, j.isLt]
    have hm₀_lt : m₀ < 2 := by nlinarith [i.isLt, j.isLt]
    have hm₀_cases : m₀ = -1 ∨ m₀ = 0 ∨ m₀ = 1 := by omega
    rw [cycAdj_def]
    rcases hm₀_cases with hm₀ | hm₀ | hm₀ <;> simp only [hm₀] at hZ1 hZ2
    · right; right
      have hj_eq : j.1 + 1 = μ := by omega
      have hi_eq : i.1 = 0 := by omega
      rw [hj_eq, hi_eq, Nat.mod_self]
    · simp only [mul_zero] at hZ1 hZ2
      by_cases hij : i = j
      · exact Or.inl hij
      · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · right; left; have hij1 : i.1 + 1 = j.1 := by omega
          rw [hij1, Nat.mod_eq_of_lt j.isLt]
        · right; right; have hji1 : j.1 + 1 = i.1 := by omega
          rw [hji1, Nat.mod_eq_of_lt i.isLt]
    · right; left
      have hi_eq : i.1 + 1 = μ := by omega
      have hj_eq : j.1 = 0 := by omega
      rw [hi_eq, hj_eq, Nat.mod_self]

/-- Number of parallelotope slices $\mu$ chosen in Section 3.3 of the paper. -/
def btMu (ℓ ρ : ℝ) : ℕ :=
  let m := Nat.floor (ℓ / (2 * ρ))
  if Even m then m else m - 1

theorem btMu_def (ℓ ρ : ℝ) :
    btMu ℓ ρ =
      let m := Nat.floor (ℓ / (2 * ρ))
      if Even m then m else m - 1 := (rfl)

/-- Width $\lambda = \ell / \mu$ of each parallelotope slice. -/
def btLambda (ℓ ρ : ℝ) : ℝ := ℓ / btMu ℓ ρ

theorem btLambda_def (ℓ ρ : ℝ) : btLambda ℓ ρ = ℓ / btMu ℓ ρ := (rfl)

/-- **Slice-parameter bounds** (Lemma 3.13): whenever $0 < \rho$ and $8\rho \le \ell$, the integer
`btMu ℓ ρ` is even and at least `4`, and `btLambda ℓ ρ` lies in `[2ρ, 4ρ)`. -/
theorem btMu_even_and_btLambda_lt {ℓ ρ : ℝ} (hρ : 0 < ρ) (hℓ : 8 * ρ ≤ ℓ) :
    Even (btMu ℓ ρ) ∧ 4 ≤ btMu ℓ ρ ∧ 2 * ρ ≤ btLambda ℓ ρ ∧ btLambda ℓ ρ < 4 * ρ := by
  have hℓ_pos : 0 < ℓ := by linarith
  let m : ℕ := Nat.floor (ℓ / (2 * ρ))
  have hm_ge4 : 4 ≤ m := by
    refine Nat.le_floor ?_; rw [le_div_iff₀ (by positivity)]; push_cast; linarith
  have hm_gt : ℓ / (2 * ρ) - 1 < (m : ℝ) := by
    have := Nat.lt_floor_add_one (ℓ / (2 * ρ)); linarith
  have hm_le : (m : ℝ) ≤ ℓ / (2 * ρ) := Nat.floor_le (by positivity)
  have hμ_even : Even (btMu ℓ ρ) := by
    dsimp only [btMu]; change Even (if Even m then m else m - 1); split_ifs with he
    · exact he
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he; exact ⟨k, by omega⟩
  have hμ_ge4 : 4 ≤ btMu ℓ ρ := by
    dsimp only [btMu]; change 4 ≤ (if Even m then m else m - 1); split_ifs with he
    · exact hm_ge4
    · have hm4 : m ≠ 4 := fun h4 ↦ he (h4 ▸ by decide); omega
  have hμ_pos : (0 : ℝ) < (btMu ℓ ρ : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide) hμ_ge4
  have hμ_le_m : btMu ℓ ρ ≤ m := by
    dsimp only [btMu]; change (if Even m then m else m - 1) ≤ m; split_ifs <;> omega
  have hμ_ge_sub : (m : ℝ) - 1 ≤ (btMu ℓ ρ : ℝ) := by
    dsimp only [btMu]; change (m : ℝ) - 1 ≤ ((if Even m then m else m - 1 : ℕ) : ℝ)
    split_ifs with he
    · linarith
    · rw [Nat.cast_sub (by omega)]; simp
  have hlam_ge : 2 * ρ ≤ btLambda ℓ ρ := by
    rw [btLambda_def, le_div_iff₀ hμ_pos]
    have h1 : (btMu ℓ ρ : ℝ) ≤ ℓ / (2 * ρ) := (by exact_mod_cast hμ_le_m : (_ : ℝ) ≤ m).trans hm_le
    linarith [(le_div_iff₀ (by positivity)).mp h1]
  have hlam_lt : btLambda ℓ ρ < 4 * ρ := by
    rw [btLambda_def, div_lt_iff₀ hμ_pos]
    have hmul := mul_lt_mul_of_pos_left (by linarith : ℓ / (2 * ρ) - 2 < (btMu ℓ ρ : ℝ))
      (by positivity : 0 < 2 * ρ)
    have hsimp : 2 * ρ * (ℓ / (2 * ρ) - 2) = ℓ - 4 * ρ := by
      have h2ρ : 2 * ρ ≠ 0 := by positivity
      field_simp [h2ρ]; ring
    rw [hsimp] at hmul; nlinarith
  exact ⟨hμ_even, hμ_ge4, hlam_ge, hlam_lt⟩

/-- **Variant of the Bravyi–Terhal bound for arbitrary boundary conditions** (Theorem 3.6):
for a stabilizer code `C` whose qubits are mapped onto vertices of $\mathbb{Z}^D / \Lambda$
with at most `m` qubits per vertex (`0 < m`), if every generator in `gen` is supported inside a
quotient ball of radius `ρ > 0` and $n^{1/D} \ge 8\rho\sqrt{\gamma_D}$, then
$d < m\sqrt{\gamma_D}(\sqrt{D} + 4\rho)n^{(D-1)/D}$. -/
theorem bravyiTerhal_bound {D m : ℕ} (hD : 0 < D) (hm : 0 < m)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin D))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : L.toAddSubgroup ≤ MeasureTheory.zLattice D)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (C : StabilizerCode ι)
    (idx : ι → EuclideanSpace ℝ (Fin D) ⧸ L.toAddSubgroup)
    (hidx_mem : ∀ q, idx q ∈ latticeQuotientVertices L)
    (hfiber : ∀ v ∈ latticeQuotientVertices L, {q : ι | idx q = v}.ncard ≤ m)
    (gen : Set (PauliOp ι)) (hcl : Subgroup.closure gen = C.stabilizer)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hloc : ∀ g ∈ gen, ∃ c : EuclideanSpace ℝ (Fin D) ⧸ L.toAddSubgroup,
      ∀ q ∈ g.support, idx q ∈ Metric.closedBall c ρ)
    (hn : 8 * ρ * Real.sqrt (ZLattice.latticeHermite D) ≤
      (Nat.card (latticeQuotientVertices L) : ℝ) ^ ((1 : ℝ) / D)) :
    (C.minDist : ℝ) < (m : ℝ) * Real.sqrt (ZLattice.latticeHermite D) *
      (Real.sqrt D + 4 * ρ) *
      (Nat.card (latticeQuotientVertices L) : ℝ) ^ (((D : ℝ) - 1) / D) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
  obtain ⟨b, -, hrankin, -⟩ := exists_good_lattice_basis L hL
  let E := EuclideanSpace ℝ (Fin (d + 1)); let B := b.ofZLatticeBasis ℝ L
  let ℓ : ℝ := ‖InnerProductSpace.gramSchmidt ℝ (fun i ↦ (b i : E)) (Fin.last d)‖
  have hℓ_ge : (Nat.card (latticeQuotientVertices L) : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) /
      Real.sqrt (ZLattice.latticeHermite (d + 1)) ≤ ℓ :=
    norm_gramSchmidt_last_ge L hL b hrankin
  have hhpos : 0 < ZLattice.latticeHermite (d + 1) := ZLattice.latticeHermite_pos (by omega)
  have hsqrt_hpos : 0 < Real.sqrt (ZLattice.latticeHermite (d + 1)) := Real.sqrt_pos.mpr hhpos
  have hℓ_8ρ : 8 * ρ ≤ ℓ := by
    have h1 : 8 * ρ ≤ (Nat.card (latticeQuotientVertices L) : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) /
        Real.sqrt (ZLattice.latticeHermite (d + 1)) := by
      rw [le_div_iff₀ hsqrt_hpos]; simpa [Nat.cast_add, Nat.cast_one] using hn
    exact h1.trans hℓ_ge
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ_8ρ
  obtain ⟨hμ_even, hμ_ge4, hlam_ge, hlam_lt⟩ := btMu_even_and_btLambda_lt hρ hℓ_8ρ
  let μ : ℕ := btMu ℓ ρ
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by decide) hμ_ge4
  have hsep : ∀ g ∈ gen, ∀ i j : Fin μ,
      (g.support ∩ sliceQubits L B idx μ i).Nonempty →
      (g.support ∩ sliceQubits L B idx μ j).Nonempty → cycAdj μ i j :=
    fun g hg i j hi hj ↦
      cycAdj_of_ball_support L b idx hμ_pos (by simpa [btLambda_def, μ] using hlam_ge)
        (hloc g hg) hi hj
  obtain ⟨k, hk_dist⟩ := minDist_le_sliceQubits_card C L b idx hμ_pos hμ_even gen hcl hsep
  have hcard_le : (sliceQubits L B idx μ k).card ≤
      m * ((MeasureTheory.zLattice (d + 1) : Set E) ∩ sliceRegion B μ k).ncard :=
    sliceQubits_card_le L hL b idx hidx_mem hfiber μ k
  have hdist_ncard : (C.minDist : ℝ) ≤
      (m : ℝ) * (((MeasureTheory.zLattice (d + 1) : Set E) ∩ sliceRegion B μ k).ncard : ℝ) := by
    exact_mod_cast hk_dist.trans hcard_le
  have hpts := ncard_zLattice_inter_sliceRegion_le L hL b hμ_pos k
  change (((MeasureTheory.zLattice (d + 1) : Set E) ∩ sliceRegion B μ k).ncard : ℝ) ≤
    ((Nat.card (latticeQuotientVertices L) : ℝ) / ℓ) * (ℓ / μ + Real.sqrt ((d : ℝ) + 1)) at hpts
  set nR : ℝ := (Nat.card (latticeQuotientVertices L) : ℝ)
  have hnpos : 0 < nR := Nat.cast_pos.mpr (natCard_latticeQuotientVertices_pos L hL)
  have hd_cast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; rfl
  have hdiv_le : nR / ℓ ≤
      Real.sqrt (ZLattice.latticeHermite (d + 1)) *
        nR ^ ((((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ)) := by
    have hsplit : nR =
        nR ^ ((1 : ℝ) / ((d : ℝ) + 1)) *
          nR ^ ((((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hnpos, hd_cast]
      have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
      rw [show (1 : ℝ) / ((d : ℝ) + 1) + ((d : ℝ) + 1 - 1) / ((d : ℝ) + 1) = 1 by
        field_simp [hd1]; ring, Real.rpow_one]
    have hdiv_ge : nR ^ ((1 : ℝ) / ((d : ℝ) + 1)) / ℓ ≤
        Real.sqrt (ZLattice.latticeHermite (d + 1)) := by
      rw [div_le_iff₀ hℓ_pos]
      have hmul := mul_le_mul_of_nonneg_left hℓ_ge hsqrt_hpos.le
      rwa [mul_div_cancel₀ _ hsqrt_hpos.ne'] at hmul
    calc nR / ℓ
        = (nR ^ ((1 : ℝ) / ((d : ℝ) + 1)) *
            nR ^ ((((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ))) / ℓ := by rw [← hsplit]
      _ = (nR ^ ((1 : ℝ) / ((d : ℝ) + 1)) / ℓ) *
            nR ^ ((((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ)) := by ring
      _ ≤ Real.sqrt (ZLattice.latticeHermite (d + 1)) *
            nR ^ ((((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ)) := by gcongr
  have hstep1 : (C.minDist : ℝ) ≤ (m : ℝ) * ((nR / ℓ) * (ℓ / μ + Real.sqrt ((d : ℝ) + 1))) :=
    hdist_ncard.trans (mul_le_mul_of_nonneg_left hpts (Nat.cast_nonneg m))
  have hstep2 : (m : ℝ) * ((nR / ℓ) * (ℓ / μ + Real.sqrt ((d : ℝ) + 1))) ≤
      (m : ℝ) * ((Real.sqrt (ZLattice.latticeHermite (d + 1)) *
        nR ^ ((((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ))) *
        (ℓ / μ + Real.sqrt ((d : ℝ) + 1))) := by
    have hnonneg : 0 ≤ ℓ / μ + Real.sqrt ((d : ℝ) + 1) := by positivity
    gcongr
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrpow_pos : 0 < nR ^ ((((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ)) :=
    Real.rpow_pos_of_pos hnpos _
  have hsum_lt : ℓ / μ + Real.sqrt ((d : ℝ) + 1) < Real.sqrt ((d + 1 : ℕ) : ℝ) + 4 * ρ := by
    rw [hd_cast]; have hlam : ℓ / μ < 4 * ρ := by simpa [btLambda_def, μ] using hlam_lt
    linarith
  have hstep3 : (m : ℝ) * ((Real.sqrt (ZLattice.latticeHermite (d + 1)) *
        nR ^ ((((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ))) *
        (ℓ / μ + Real.sqrt ((d : ℝ) + 1))) <
      (m : ℝ) * ((Real.sqrt (ZLattice.latticeHermite (d + 1)) *
        nR ^ ((((d + 1 : ℕ) : ℝ) - 1) / ((d + 1 : ℕ) : ℝ))) *
        (Real.sqrt ((d + 1 : ℕ) : ℝ) + 4 * ρ)) := by gcongr
  exact ((hstep1.trans hstep2).trans_lt hstep3).trans_eq (by ring)

end BravyiTerhalTheorem

end Papers.arxiv_2502_04995
