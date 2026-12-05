module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Blecher, Amartya Goswami,
   "M-ideals: from Banach spaces to rings", arXiv:2504.14829, https://arxiv.org/abs/2504.14829v3,
   DOI: https://doi.org/10.1016/j.jpaa.2026.108389. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskAlgebra
public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import PaperLib.RingTheory.NonUnitalSubring.LocalUnits
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Matrix.Basis
public import Papers.arxiv_2504_14829.Defs
public import TauCeti.Analysis.CStarAlgebra.Ideal

import PaperLib.Analysis.CStarAlgebra.IdealLattice
import PaperLib.Analysis.OperatorIdeal.FiniteRank
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Ring M-Ideals in C*-Algebras, Regular Rings, and Nonselfadjoint Operator Algebras

Complete formalization of Section 4 (*In C\*-algebras*) of Blecher & Goswami, *M-ideals: from
Banach spaces to rings* (`arXiv:2504.14829v3`, `paper.tex`,
lines 413–524): closure of binary intersections of ideals, algebraic versus `C*`-essentiality,
prime `C*`-algebras and relatively irreducible ideals, classification of nonzero ring `M`-ideals,
descent along `I ⊆ B ⊆ A` in `C*`-algebras and von Neumann regular rings, and universal `M`-ideal
theorems for `𝒯_n`, `H^∞(𝔻)`, and `A(𝔻)`.

## Main declarations

* `Papers.arxiv_2504_14829.topologicalClosure_inf_eq`,
  `isEssential_iff_topologicalClosure_isEssential`, `isEssential_iff_forall_isClosed_inf_ne_bot`.
* `Papers.arxiv_2504_14829.IsPrimeCStarAlgebra`, `isPrimeCStarAlgebra_iff_mul_ne_zero`,
  `isPrimeCStarAlgebra_iff_forall_isEssential`, `isPrimeCStarAlgebra_iff_isPrimeRing`,
  `isPrimeCStarAlgebra_continuousLinearMap`, `isPrimeCStarAlgebra_continuousLinearMap_l2`,
  `not_isPrimeCStarAlgebra_complex_prod`, `isRelativelyIrreducible_cstar_iff_isPrimeRing`,
  `tfae_isRelativelyIrreducible_cstar`.
* `Papers.arxiv_2504_14829.isMIdeal_cstar_iff_isEssential_or_isPrimeCStarAlgebra`,
  `isMIdeal_cstar_iff_isEssential_or_mul_ne_zero`,
  `isMIdeal_cstar_iff_isEssential_or_isPrimeRing`.
* `Papers.arxiv_2504_14829.IsMIdeal.comap_nonUnitalSubring_cstar`,
  `IsMIdeal.comap_subalgebra_cstar`, `IsMIdeal.comap_nonUnitalSubring_of_isVonNeumannRegular`,
  `IsMIdeal.comap_subring_of_isVonNeumannRegular`.
* `Papers.arxiv_2504_14829.single_topRight_mem_of_ne_bot`,
  `isEssential_of_ne_bot_upperTriangularSubring`, `isMIdeal_upperTriangularSubring` (on
  `Matrix.upperTriangularSubring`), `isMIdeal_hInftyBanachAlg_ball`, `isMIdeal_diskAlgebra`.

## Source correspondence

* Algebraic vs `C*`-essentiality (lines 419–420) & `Lemma \ref{l2i}` (lines 421–431):
  `topologicalClosure_inf_eq`, `isEssential_iff_topologicalClosure_isEssential`,
  `isEssential_iff_forall_isClosed_inf_ne_bot`.
* Prime `C*`-algebras (lines 436–438) & `Proposition \ref{proC}` (lines 440–468):
  `IsPrimeCStarAlgebra`, `isPrimeCStarAlgebra_continuousLinearMap`,
  `isPrimeCStarAlgebra_continuousLinearMap_l2`, `not_isPrimeCStarAlgebra_complex_prod`,
  `isPrimeCStarAlgebra_iff_mul_ne_zero`, `isPrimeCStarAlgebra_iff_isPrimeRing`,
  `isPrimeCStarAlgebra_iff_forall_isEssential`,
  `isRelativelyIrreducible_cstar_iff_isPrimeCStarAlgebra`,
  `isPrimeCStarAlgebra_topologicalClosure_iff_mul_ne_zero`,
  `isRelativelyIrreducible_cstar_iff_mul_ne_zero`, `isRelativelyIrreducible_cstar_iff_isPrimeRing`,
  `tfae_isRelativelyIrreducible_cstar`.
* `Corollary \ref{nck}` (lines 472–475), `Corollary \ref{ncs}` (lines 477–491), &
  `Corollary \ref{ncs2}` (lines 497–508):
  `isMIdeal_cstar_iff_isEssential_or_isPrimeCStarAlgebra`,
  `isMIdeal_cstar_iff_isEssential_or_mul_ne_zero`, `isMIdeal_cstar_iff_isEssential_or_isPrimeRing`,
  `IsMIdeal.comap_nonUnitalSubring_cstar`, `IsMIdeal.comap_subalgebra_cstar`,
  `IsMIdeal.comap_nonUnitalSubring_of_isVonNeumannRegular`,
  `IsMIdeal.comap_subring_of_isVonNeumannRegular`.
* `Proposition` on `𝒯_n`, `A(𝔻)`, and `H^∞(𝔻)` (lines 512–524):
  `single_topRight_mem_of_ne_bot`, `isEssential_of_ne_bot_upperTriangularSubring`,
  `isMIdeal_upperTriangularSubring` (using canonical `Matrix.upperTriangularSubring`),
  `noZeroDivisors_hInftyBanachAlg_ball`, `isDomain_hInftyBanachAlg_ball`,
  `isEssential_of_ne_bot_hInftyBanachAlg_ball`, `isMIdeal_hInftyBanachAlg_ball`,
  `noZeroDivisors_diskAlgebra`, `isDomain_diskAlgebra`,
  `isEssential_of_ne_bot_diskAlgebra`, `isMIdeal_diskAlgebra`.
-/

public section

namespace Papers.arxiv_2504_14829

open Set Metric Topology
open TwoSidedIdeal hiding mul_assoc

/-- Scoped closedness instance for `I.topologicalClosure`, enabling automatic synthesis of
`NonUnitalCStarAlgebra I.topologicalClosure` inside this namespace. -/
scoped instance instIsClosedTopologicalClosure {A : Type*} [NonUnitalRing A]
    [TopologicalSpace A] [IsTopologicalRing A] (I : TwoSidedIdeal A) :
    IsClosed (I.topologicalClosure : Set A) :=
  I.isClosed_topologicalClosure

private theorem exists_mem_ne_zero {R : Type*} [NonUnitalNonAssocRing R] {I : TwoSidedIdeal R}
    (hI : I ≠ ⊥) : ∃ x ∈ I, x ≠ 0 := by
  by_contra! hall; exact hI (le_bot_iff.mp fun x hx ↦ by rw [mem_bot]; exact hall x hx)

private def leftAnnihilatorIdeal {R : Type*} [NonUnitalRing R] (I : TwoSidedIdeal R) :
    TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {a : R | ∀ x ∈ I, a * x = 0} (fun x _ ↦ zero_mul x)
    (fun {a b} ha hb x hx ↦ by rw [add_mul, ha x hx, hb x hx, add_zero])
    (fun {a} ha x hx ↦ by rw [neg_mul, ha x hx, neg_zero])
    (fun {r a} ha x hx ↦ by rw [mul_assoc, ha x hx, mul_zero])
    (fun {a r} ha x hx ↦ by rw [mul_assoc]; exact ha (r * x) (I.mul_mem_left r x hx))

private theorem mem_leftAnnihilatorIdeal_iff {R : Type*} [NonUnitalRing R] {I : TwoSidedIdeal R}
    {a : R} : a ∈ leftAnnihilatorIdeal I ↔ ∀ x ∈ I, a * x = 0 := by
  rw [← SetLike.mem_coe, leftAnnihilatorIdeal, coe_mk']; rfl

private theorem leftAnnihilatorIdeal_eq_bot_of_isEssential {A : Type*} [NonUnitalCStarAlgebra A]
    {I : TwoSidedIdeal A} (hI : IsEssential I) : leftAnnihilatorIdeal I = ⊥ :=
  hI.eq_bot_of_inf_eq_bot <| le_bot_iff.mp fun a ⟨haI, haK⟩ ↦ by
    rw [mem_bot]
    exact mul_star_self_eq_zero.mp <| closure_minimal
      (fun x hx ↦ mem_leftAnnihilatorIdeal_iff.mp haK x hx)
      (isClosed_eq (continuous_const_mul a) continuous_const)
      (mem_topologicalClosure.mp
        (I.topologicalClosure.star_mem_of_isClosed (I.le_topologicalClosure haI)))

/-! ### 1. Closure of ideal intersections and algebraic vs `C*`-essentiality -/

section ClosureAndEssentiality

variable {B : Type*} [NonUnitalCStarAlgebra B]

/-- In a `C*`-algebra `B`, `I.topologicalClosure = ⊥` holds if and only if `I = ⊥`. -/
theorem topologicalClosure_eq_bot_iff {I : TwoSidedIdeal B} :
    I.topologicalClosure = ⊥ ↔ I = ⊥ := by
  refine ⟨fun h ↦ le_bot_iff.mp (I.le_topologicalClosure.trans_eq h), fun h ↦ ?_⟩
  subst h
  have : IsClosed ((⊥ : TwoSidedIdeal B) : Set B) :=
    (show ((⊥ : TwoSidedIdeal B) : Set B) = {0} by ext; simp) ▸ isClosed_singleton
  exact TwoSidedIdeal.topologicalClosure_eq_self ⊥

/-- **Closure of Binary Ideal Intersections in `C*`-Algebras**: `(I ⊓ J).topologicalClosure =
I.topologicalClosure ⊓ J.topologicalClosure` for any two-sided ideals `I, J` of `B`. -/
theorem topologicalClosure_inf_eq (I J : TwoSidedIdeal B) :
    (I ⊓ J).topologicalClosure = I.topologicalClosure ⊓ J.topologicalClosure := by
  refine le_antisymm
    (le_inf (topologicalClosure_mono inf_le_left) (topologicalClosure_mono inf_le_right))
    fun x ⟨hxI, hxJ⟩ ↦ mem_topologicalClosure.mpr <| Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  let Ibar := I.topologicalClosure
  let _ : PartialOrder Ibar := CStarAlgebra.spectralOrder Ibar
  have _ : StarOrderedRing Ibar := CStarAlgebra.spectralOrderedRing Ibar
  let l : Filter Ibar := CStarAlgebra.approximateUnit Ibar
  have hl : l.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit Ibar
  have : l.NeBot := hl.neBot
  have hlim : Filter.Tendsto (fun e : Ibar ↦ (e : B) * x) l (𝓝 x) :=
    (continuous_subtype_val.tendsto ⟨x, hxI⟩).comp (hl.tendsto_mul_right ⟨x, hxI⟩)
  obtain ⟨e, he⟩ := (Metric.tendsto_nhds.mp hlim (ε / 3) (by positivity)).exists
  obtain ⟨δ₁, hδ₁, hmul_x⟩ :=
    Metric.continuousAt_iff.mp (continuous_mul_const x).continuousAt (ε / 3) (by positivity)
  obtain ⟨u, huI, heu⟩ := Metric.mem_closure_iff.mp (mem_topologicalClosure.mp e.2) δ₁ hδ₁
  obtain ⟨δ₂, hδ₂, hmul_u⟩ :=
    Metric.continuousAt_iff.mp (continuous_const_mul u).continuousAt (ε / 3) (by positivity)
  obtain ⟨v, hvJ, hxv⟩ := Metric.mem_closure_iff.mp (mem_topologicalClosure.mp hxJ) δ₂ hδ₂
  refine ⟨u * v, ⟨I.mul_mem_right u v huI, J.mul_mem_left u v hvJ⟩, ?_⟩
  have hux : dist (u * x) ((e : B) * x) < ε / 3 := hmul_x (by rwa [dist_comm])
  have huv : dist (u * v) (u * x) < ε / 3 := hmul_u (by rwa [dist_comm])
  linarith [dist_triangle4 x ((e : B) * x) (u * x) (u * v), dist_comm x ((e : B) * x),
    dist_comm ((e : B) * x) (u * x), dist_comm (u * x) (u * v)]

/-- Two two-sided ideals in `B` are orthogonal iff their norm closures are orthogonal. -/
theorem topologicalClosure_inf_eq_bot_iff {I J : TwoSidedIdeal B} :
    I.topologicalClosure ⊓ J.topologicalClosure = ⊥ ↔ I ⊓ J = ⊥ := by
  rw [← topologicalClosure_inf_eq, topologicalClosure_eq_bot_iff]

/-- A two-sided ideal `J` of `B` is essential iff `J.topologicalClosure` is essential. -/
theorem isEssential_iff_topologicalClosure_isEssential {J : TwoSidedIdeal B} :
    IsEssential J ↔ IsEssential J.topologicalClosure :=
  ⟨fun hJ ↦ hJ.mono J.le_topologicalClosure, fun hJbar ↦ isEssential_def.mpr
    ⟨fun h0 ↦ hJbar.ne_bot (topologicalClosure_eq_bot_iff.mpr h0), fun _ hK hJK ↦
      hJbar.inf_ne_bot (topologicalClosure_eq_bot_iff.not.mpr hK)
        (topologicalClosure_inf_eq_bot_iff.mpr hJK)⟩⟩

/-- Equivalence between algebraic essentiality of `J` and `C*`-essentiality of
`J.topologicalClosure` against closed nonzero two-sided ideals of `B`. -/
theorem isEssential_iff_forall_isClosed_inf_ne_bot {J : TwoSidedIdeal B} :
    IsEssential J ↔
      J.topologicalClosure ≠ ⊥ ∧
        ∀ ⦃K : TwoSidedIdeal B⦄, IsClosed (K : Set B) → K ≠ ⊥ → J.topologicalClosure ⊓ K ≠ ⊥ := by
  rw [isEssential_iff_topologicalClosure_isEssential]
  refine ⟨fun h ↦ ⟨h.ne_bot, fun _ _ hK ↦ h.inf_ne_bot hK⟩,
    fun ⟨hne, hcl⟩ ↦ isEssential_def.mpr ⟨hne, fun K hK hJK ↦ ?_⟩⟩
  have hbot : J.topologicalClosure ⊓ K.topologicalClosure = ⊥ := by
    rw [← J.topologicalClosure_idem, topologicalClosure_inf_eq_bot_iff]; exact hJK
  exact hcl K.isClosed_topologicalClosure (topologicalClosure_eq_bot_iff.not.mpr hK) hbot

end ClosureAndEssentiality

/-! ### 2. Prime `C*`-algebras and relatively irreducible ideals -/

/-- A (not necessarily unital) `C*`-algebra `A` is *prime* if `A` is nontrivial and contains no pair
of nonzero orthogonal norm-closed two-sided ideals. -/
def IsPrimeCStarAlgebra (A : Type*) [NonUnitalCStarAlgebra A] : Prop :=
  Nontrivial A ∧ ∀ ⦃I K : TwoSidedIdeal A⦄,
    IsClosed (I : Set A) → IsClosed (K : Set A) → I ⊓ K = ⊥ → I = ⊥ ∨ K = ⊥

section PrimeCStarAlgebras

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Definitional expansion of `IsPrimeCStarAlgebra`. -/
theorem isPrimeCStarAlgebra_def :
    IsPrimeCStarAlgebra A ↔ Nontrivial A ∧ ∀ ⦃I K : TwoSidedIdeal A⦄,
      IsClosed (I : Set A) → IsClosed (K : Set A) → I ⊓ K = ⊥ → I = ⊥ ∨ K = ⊥ := by rfl

/-- Equivalence characterization of `IsPrimeCStarAlgebra`. -/
@[grind =]
theorem isPrimeCStarAlgebra_iff :
    IsPrimeCStarAlgebra A ↔ Nontrivial A ∧ ∀ ⦃I K : TwoSidedIdeal A⦄,
      IsClosed (I : Set A) → IsClosed (K : Set A) → I ⊓ K = ⊥ → I = ⊥ ∨ K = ⊥ := by rfl

/-- `A` is prime iff `A` is nontrivial and every nonzero two-sided ideal of `A` is essential. -/
theorem isPrimeCStarAlgebra_iff_forall_isEssential :
    IsPrimeCStarAlgebra A ↔ Nontrivial A ∧ ∀ ⦃I : TwoSidedIdeal A⦄, I ≠ ⊥ → IsEssential I := by
  rw [isPrimeCStarAlgebra_iff]
  refine ⟨fun ⟨hnt, hp⟩ ↦ ⟨hnt, fun I hI ↦ isEssential_def.mpr ⟨hI, fun K hK hIK ↦ ?_⟩⟩,
    fun ⟨hnt, hall⟩ ↦ ⟨hnt, fun I K _ _ hIK ↦
      (eq_or_ne I ⊥).imp_right fun hI ↦ (hall hI).eq_bot_of_inf_eq_bot hIK⟩⟩
  exact (hp I.isClosed_topologicalClosure K.isClosed_topologicalClosure
    (topologicalClosure_inf_eq_bot_iff.mpr hIK)).elim
    (fun hI0 ↦ hI (topologicalClosure_eq_bot_iff.mp hI0))
    (fun hK0 ↦ hK (topologicalClosure_eq_bot_iff.mp hK0))

/-- Elementwise characterization of prime `C*`-algebras: `A` is prime iff `A` is nontrivial and
`x A y ≠ {0}` for all nonzero `x, y ∈ A`. -/
theorem isPrimeCStarAlgebra_iff_mul_ne_zero :
    IsPrimeCStarAlgebra A ↔
      Nontrivial A ∧ ∀ ⦃x y : A⦄, x ≠ 0 → y ≠ 0 → ∃ z : A, x * z * y ≠ 0 := by
  rw [isPrimeCStarAlgebra_iff_forall_isEssential]
  refine ⟨fun ⟨hnt, hall⟩ ↦ ⟨hnt, fun x y hx hy ↦ ?_⟩,
    fun ⟨hnt, hmul⟩ ↦ ⟨hnt, fun I hI ↦ isEssential_def.mpr ⟨hI, fun K hK hIK ↦ ?_⟩⟩⟩
  · by_contra! hzero
    have hxy0 : x * y = 0 := by
      let _ : PartialOrder A := CStarAlgebra.spectralOrder A
      have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
      let l : Filter A := CStarAlgebra.approximateUnit A
      have hl : l.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit A
      have : l.NeBot := hl.neBot
      have h1 : Filter.Tendsto (fun e : A ↦ x * e * y) l (𝓝 (x * y)) :=
        (continuous_mul_const y).tendsto x |>.comp (hl.tendsto_mul_left x)
      have h2 : Filter.Tendsto (fun e : A ↦ x * e * y) l (𝓝 0) := by
        simpa only [hzero] using (tendsto_const_nhds (x := (0 : A)))
      exact tendsto_nhds_unique h1 h2
    let Sy := TwoSidedIdeal.span ({y} : Set A)
    have hSy_ne : Sy ≠ ⊥ := fun h0 ↦ hy (by
      have hy0 : y ∈ (⊥ : TwoSidedIdeal A) := h0 ▸ TwoSidedIdeal.subset_span rfl
      rwa [mem_bot] at hy0)
    have hx_mem : x ∈ leftAnnihilatorIdeal Sy := mem_leftAnnihilatorIdeal_iff.mpr fun w hw ↦ by
      suffices h : x * w = 0 ∧ ∀ z : A, x * z * w = 0 from h.1
      induction hw using TwoSidedIdeal.span_induction with
      | mem _ hm => rw [Set.mem_singleton_iff] at hm; subst hm; exact ⟨hxy0, hzero⟩
      | zero => exact ⟨mul_zero x, fun z ↦ mul_zero (x * z)⟩
      | add _ _ _ _ ih₁ ih₂ =>
        exact ⟨by rw [mul_add, ih₁.1, ih₂.1, add_zero],
          fun z ↦ by rw [mul_add, ih₁.2 z, ih₂.2 z, add_zero]⟩
      | neg _ _ ih =>
        exact ⟨by rw [mul_neg, ih.1, neg_zero], fun z ↦ by rw [mul_neg, ih.2 z, neg_zero]⟩
      | left_absorb a w₁ _ ih =>
        exact ⟨by rw [← mul_assoc]; exact ih.2 a,
          fun z ↦ by rw [← mul_assoc (x * z) a w₁, mul_assoc x z a]; exact ih.2 (z * a)⟩
      | right_absorb b w₁ _ ih =>
        exact ⟨by rw [← mul_assoc, ih.1, zero_mul],
          fun z ↦ by rw [← mul_assoc (x * z) w₁ b, ih.2 z, zero_mul]⟩
    rw [leftAnnihilatorIdeal_eq_bot_of_isEssential (hall hSy_ne), mem_bot] at hx_mem
    exact hx hx_mem
  · obtain ⟨x, hxI, hx0⟩ := exists_mem_ne_zero hI
    obtain ⟨y, hyK, hy0⟩ := exists_mem_ne_zero hK
    obtain ⟨z, hz⟩ := hmul hx0 hy0
    have hmem : x * z * y ∈ (⊥ : TwoSidedIdeal A) := hIK ▸
      (⟨I.mul_mem_right (x * z) y (I.mul_mem_right x z hxI),
        K.mul_mem_left (x * z) y hyK⟩ : x * z * y ∈ I ⊓ K)
    rw [mem_bot] at hmem; exact hz hmem

/-- A (possibly non-unital) `C*`-algebra `A` is prime as a `C*`-algebra if and only if it is a
prime ring (`IsPrimeRing A`). -/
theorem isPrimeCStarAlgebra_iff_isPrimeRing :
    IsPrimeCStarAlgebra A ↔ IsPrimeRing A := by
  rw [isPrimeCStarAlgebra_iff_mul_ne_zero, NonUnitalRing.isPrimeRing_iff_forall_mul_mul_eq_zero]
  refine and_congr_right fun _ ↦ ⟨fun h a b hab ↦ ?_, fun h x y hx hy ↦ ?_⟩
  · by_contra! hne
    obtain ⟨z, hz⟩ := h hne.1 hne.2
    exact hz (hab z)
  · by_contra! hzero
    exact (h x y hzero).elim hx hy

end PrimeCStarAlgebras

/-- The algebra `E →L[ℂ] E` of bounded linear operators on any nontrivial complex Hilbert space
`E` is a prime `C*`-algebra. -/
theorem isPrimeCStarAlgebra_continuousLinearMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E] :
    IsPrimeCStarAlgebra (E →L[ℂ] E) :=
  isPrimeCStarAlgebra_iff_isPrimeRing.mpr (ContinuousLinearMap.isPrimeRing ℂ E)

/-- The algebra `B(ℓ²(ℕ, ℂ))` of bounded linear operators on the sequence Hilbert space
`lp (fun _ : ℕ ↦ ℂ) 2` is a prime `C*`-algebra. -/
theorem isPrimeCStarAlgebra_continuousLinearMap_l2 :
    IsPrimeCStarAlgebra (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := ⟨⟨lp.single 2 0 (1 : ℂ), 0, fun h ↦ by
    have heval := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f 0) h
    simp [lp.single_apply] at heval⟩⟩
  exact isPrimeCStarAlgebra_continuousLinearMap

/-- The product `C*`-algebra `ℂ × ℂ` is not prime: `(1, 0)` and `(0, 1)` are nonzero central
elements with `(1, 0) * z * (0, 1) = 0` for all `z : ℂ × ℂ`. -/
theorem not_isPrimeCStarAlgebra_complex_prod : ¬ IsPrimeCStarAlgebra (ℂ × ℂ) := fun h ↦ by
  obtain ⟨z, hz⟩ := (isPrimeCStarAlgebra_iff_mul_ne_zero.mp h).2
    (x := ((1 : ℂ), (0 : ℂ))) (y := ((0 : ℂ), (1 : ℂ))) (by simp) (by simp)
  exact hz (by ext <;> simp)

section RelativeIrreducibilityInCStar

variable {B : Type*} [NonUnitalCStarAlgebra B]

private theorem nontrivial_topologicalClosure_of_ne_bot {J : TwoSidedIdeal B} (hJ : J ≠ ⊥) :
    Nontrivial J.topologicalClosure := by
  obtain ⟨x, hxJ, hx0⟩ := exists_mem_ne_zero hJ
  exact ⟨⟨x, J.le_topologicalClosure hxJ⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩

private theorem toAmbient_inf_ne_bot {J : TwoSidedIdeal B}
    (I : TwoSidedIdeal J.topologicalClosure) [IsClosed (I : Set J.topologicalClosure)]
    (hI : I ≠ ⊥) : I.toAmbient ⊓ J ≠ ⊥ := fun h0 ↦ by
  have hcl : I.toAmbient.topologicalClosure ⊓ J.topologicalClosure = ⊥ :=
    topologicalClosure_inf_eq_bot_iff.mpr h0
  rw [I.toAmbient.topologicalClosure_eq_self,
    inf_eq_left.mpr (fun _ ha ↦ I.mem_of_mem_toAmbient ha)] at hcl
  exact hI (I.toAmbient_eq_bot_iff.mp hcl)

/-- A nonzero ideal `J` of `B` is relatively irreducible iff `J.topologicalClosure` is prime. -/
theorem isRelativelyIrreducible_cstar_iff_isPrimeCStarAlgebra {J : TwoSidedIdeal B} (hJ : J ≠ ⊥) :
    IsRelativelyIrreducible J ↔ IsPrimeCStarAlgebra J.topologicalClosure := by
  let Jbar := J.topologicalClosure
  rw [isRelativelyIrreducible_def, isPrimeCStarAlgebra_def]
  refine ⟨fun hirr ↦ ⟨nontrivial_topologicalClosure_of_ne_bot hJ, fun I K hIcl hKcl hIK ↦ ?_⟩,
    fun ⟨_, hp⟩ I K hIJ hKJ hIK ↦ ?_⟩
  · by_contra! hne
    have : IsClosed (I : Set Jbar) := hIcl
    have : IsClosed (K : Set Jbar) := hKcl
    have hIB_KB : I.toAmbient ⊓ K.toAmbient = ⊥ := le_bot_iff.mp fun a ⟨haI, haK⟩ ↦ by
      rw [mem_bot]
      have hmem : (⟨a, I.mem_of_mem_toAmbient haI⟩ : Jbar) ∈ (⊥ : TwoSidedIdeal Jbar) := hIK ▸
        (⟨I.coe_mem_toAmbient_iff.mp haI, K.coe_mem_toAmbient_iff.mp haK⟩ : _ ∈ I ⊓ K)
      rw [mem_bot] at hmem; exact congrArg Subtype.val hmem
    exact (hirr inf_le_right inf_le_right
      (le_bot_iff.mp ((inf_le_inf inf_le_left inf_le_left).trans_eq hIB_KB))).elim
      (toAmbient_inf_ne_bot I hne.1) (toAmbient_inf_ne_bot K hne.2)
  · have hbot_of : ∀ {L : TwoSidedIdeal B}, L ≤ J →
        L.topologicalClosure.comap Jbar.starAlgHom = ⊥ → L = ⊥ := fun {L} hLJ h0 ↦
      le_bot_iff.mp fun a haL ↦ by
        rw [mem_bot]
        have hw0 : (⟨a, J.le_topologicalClosure (hLJ haL)⟩ : Jbar) ∈ (⊥ : TwoSidedIdeal Jbar) :=
          h0 ▸ (mem_comap Jbar.starAlgHom).mpr
            (by rw [Jbar.starAlgHom_apply]; exact L.le_topologicalClosure haL)
        rw [mem_bot] at hw0; exact congrArg Subtype.val hw0
    let I' : TwoSidedIdeal Jbar := I.topologicalClosure.comap Jbar.starAlgHom
    let K' : TwoSidedIdeal Jbar := K.topologicalClosure.comap Jbar.starAlgHom
    have hI'K' : I' ⊓ K' = ⊥ := le_bot_iff.mp fun w ⟨hwI, hwK⟩ ↦ by
      rw [mem_bot]
      have hwI' := (mem_comap Jbar.starAlgHom).mp hwI; rw [Jbar.starAlgHom_apply] at hwI'
      have hwK' := (mem_comap Jbar.starAlgHom).mp hwK; rw [Jbar.starAlgHom_apply] at hwK'
      have hw_cl : (w : B) ∈ I.topologicalClosure ⊓ K.topologicalClosure := ⟨hwI', hwK'⟩
      rw [topologicalClosure_inf_eq_bot_iff.mpr hIK, mem_bot] at hw_cl
      exact Subtype.ext hw_cl
    exact (hp (inferInstance : IsClosed (I' : Set Jbar))
      (inferInstance : IsClosed (K' : Set Jbar)) hI'K').imp (hbot_of hIJ) (hbot_of hKJ)

/-- For nonzero `J`, `J.topologicalClosure` is prime iff `x J y ≠ {0}` for nonzero `x, y ∈ J`. -/
theorem isPrimeCStarAlgebra_topologicalClosure_iff_mul_ne_zero {J : TwoSidedIdeal B} (hJ : J ≠ ⊥) :
    IsPrimeCStarAlgebra J.topologicalClosure ↔
      ∀ ⦃x y : B⦄, x ∈ J → y ∈ J → x ≠ 0 → y ≠ 0 → ∃ z ∈ J, x * z * y ≠ 0 := by
  let Jbar := J.topologicalClosure
  refine ⟨fun hp x y hxJ hyJ hx0 hy0 ↦ ?_, fun hmul ↦ isPrimeCStarAlgebra_def.mpr
    ⟨nontrivial_topologicalClosure_of_ne_bot hJ, fun I K hIcl hKcl hIK ↦ ?_⟩⟩
  · obtain ⟨w, hw⟩ := (isPrimeCStarAlgebra_iff_mul_ne_zero.mp hp).2
      (x := (⟨x, J.le_topologicalClosure hxJ⟩ : Jbar))
      (y := (⟨y, J.le_topologicalClosure hyJ⟩ : Jbar))
      (fun h ↦ hx0 (congrArg Subtype.val h)) (fun h ↦ hy0 (congrArg Subtype.val h))
    by_contra! hall
    exact hw (Subtype.ext (closure_minimal (fun z hz ↦ hall z hz)
      (isClosed_eq ((continuous_const_mul x).mul continuous_const) continuous_const)
      (mem_topologicalClosure.mp w.2)))
  · by_contra! hne
    have : IsClosed (I : Set Jbar) := hIcl
    have : IsClosed (K : Set Jbar) := hKcl
    obtain ⟨x, ⟨hxIB, hxJ⟩, hx0⟩ := exists_mem_ne_zero (toAmbient_inf_ne_bot I hne.1)
    obtain ⟨y, ⟨hyKB, hyJ⟩, hy0⟩ := exists_mem_ne_zero (toAmbient_inf_ne_bot K hne.2)
    obtain ⟨z, hzJ, hxyz⟩ := hmul hxJ hyJ hx0 hy0
    let x' : Jbar := ⟨x, J.le_topologicalClosure hxJ⟩
    let y' : Jbar := ⟨y, J.le_topologicalClosure hyJ⟩
    let z' : Jbar := ⟨z, J.le_topologicalClosure hzJ⟩
    have hmem : x' * z' * y' ∈ (⊥ : TwoSidedIdeal Jbar) := hIK ▸
      (⟨I.mul_mem_right (x' * z') y' (I.mul_mem_right x' z' (I.coe_mem_toAmbient_iff.mp hxIB)),
        K.mul_mem_left (x' * z') y' (K.coe_mem_toAmbient_iff.mp hyKB)⟩ : x' * z' * y' ∈ I ⊓ K)
    rw [mem_bot] at hmem; exact hxyz (congrArg Subtype.val hmem)

/-- Nonzero `J` in `B` is relatively irreducible iff `x J y ≠ {0}` for nonzero `x, y ∈ J`. -/
theorem isRelativelyIrreducible_cstar_iff_mul_ne_zero {J : TwoSidedIdeal B} (hJ : J ≠ ⊥) :
    IsRelativelyIrreducible J ↔
      ∀ ⦃x y : B⦄, x ∈ J → y ∈ J → x ≠ 0 → y ≠ 0 → ∃ z ∈ J, x * z * y ≠ 0 :=
  (isRelativelyIrreducible_cstar_iff_isPrimeCStarAlgebra hJ).trans
    (isPrimeCStarAlgebra_topologicalClosure_iff_mul_ne_zero hJ)

/-- A nonzero two-sided ideal `J` of `B` is relatively irreducible iff `J.toNonUnitalSubring`
is a prime ring (`IsPrimeRing`). -/
theorem isRelativelyIrreducible_cstar_iff_isPrimeRing {J : TwoSidedIdeal B} (hJ : J ≠ ⊥) :
    IsRelativelyIrreducible J ↔ IsPrimeRing J.toNonUnitalSubring := by
  rw [isRelativelyIrreducible_cstar_iff_mul_ne_zero hJ,
    NonUnitalRing.isPrimeRing_iff_forall_mul_mul_eq_zero]
  have hnt : Nontrivial J.toNonUnitalSubring := by
    obtain ⟨x, hxJ, hx0⟩ := exists_mem_ne_zero hJ
    exact ⟨⟨⟨x, J.mem_toNonUnitalSubring.mpr hxJ⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩
  refine ⟨fun hmul ↦ ⟨hnt, fun a b hab ↦ ?_⟩, fun ⟨_, hp⟩ x y hxJ hyJ hx0 hy0 ↦ ?_⟩
  · by_contra! hne
    obtain ⟨z, hzJ, hxyz⟩ := hmul (J.mem_toNonUnitalSubring.mp a.2)
      (J.mem_toNonUnitalSubring.mp b.2) (fun h ↦ hne.1 (Subtype.ext h))
      (fun h ↦ hne.2 (Subtype.ext h))
    exact hxyz (congrArg Subtype.val (hab ⟨z, J.mem_toNonUnitalSubring.mpr hzJ⟩))
  · by_contra! hall
    have hor := hp ⟨x, J.mem_toNonUnitalSubring.mpr hxJ⟩ ⟨y, J.mem_toNonUnitalSubring.mpr hyJ⟩
      fun r ↦ Subtype.ext (hall (r : B) (J.mem_toNonUnitalSubring.mp r.2))
    exact hor.elim (fun h ↦ hx0 (congrArg Subtype.val h)) (fun h ↦ hy0 (congrArg Subtype.val h))

/-- **Four-Way Characterization of Nonzero Relatively Irreducible Ideals in `C*`-Algebras**. -/
theorem tfae_isRelativelyIrreducible_cstar {J : TwoSidedIdeal B} (hJ : J ≠ ⊥) :
    [IsRelativelyIrreducible J, IsPrimeCStarAlgebra J.topologicalClosure,
     ∀ ⦃x y : B⦄, x ∈ J → y ∈ J → x ≠ 0 → y ≠ 0 → ∃ z ∈ J, x * z * y ≠ 0,
     IsPrimeRing J.toNonUnitalSubring].TFAE := by
  tfae_have 1 ↔ 2 := isRelativelyIrreducible_cstar_iff_isPrimeCStarAlgebra hJ
  tfae_have 2 ↔ 3 := isPrimeCStarAlgebra_topologicalClosure_iff_mul_ne_zero hJ
  tfae_have 1 ↔ 4 := isRelativelyIrreducible_cstar_iff_isPrimeRing hJ
  tfae_finish

/-! ### 3. Classification of nonzero ring `M`-ideals in `C*`-algebras -/

/-- **Classification of Nonzero Ring `M`-Ideals in `C*`-Algebras (Prime Closure Form)**. -/
theorem isMIdeal_cstar_iff_isEssential_or_isPrimeCStarAlgebra {J : TwoSidedIdeal B} (hJ : J ≠ ⊥) :
    IsMIdeal J ↔ IsEssential J ∨ IsPrimeCStarAlgebra J.topologicalClosure := by
  rw [isMIdeal_iff_isEssential_or_isRelativelyIrreducible,
    isRelativelyIrreducible_cstar_iff_isPrimeCStarAlgebra hJ]

/-- **Classification of Nonzero Ring `M`-Ideals in `C*`-Algebras (Elementwise Form)**. -/
theorem isMIdeal_cstar_iff_isEssential_or_mul_ne_zero {J : TwoSidedIdeal B} (hJ : J ≠ ⊥) :
    IsMIdeal J ↔
      IsEssential J ∨ ∀ ⦃x y : B⦄, x ∈ J → y ∈ J → x ≠ 0 → y ≠ 0 → ∃ z ∈ J, x * z * y ≠ 0 := by
  rw [isMIdeal_iff_isEssential_or_isRelativelyIrreducible,
    isRelativelyIrreducible_cstar_iff_mul_ne_zero hJ]

/-- **Classification of Nonzero Ring `M`-Ideals in `C*`-Algebras (Prime Ring Form)**. -/
theorem isMIdeal_cstar_iff_isEssential_or_isPrimeRing {J : TwoSidedIdeal B} (hJ : J ≠ ⊥) :
    IsMIdeal J ↔ IsEssential J ∨ IsPrimeRing J.toNonUnitalSubring := by
  rw [isMIdeal_iff_isEssential_or_isRelativelyIrreducible,
    isRelativelyIrreducible_cstar_iff_isPrimeRing hJ]

end RelativeIrreducibilityInCStar

/-! ### 4. Descent of ring `M`-ideals to intermediate subalgebras and subrings -/

section SubalgebraAndRegularDescent

private theorem comap_subtype_bot {R : Type*} [NonUnitalRing R] (B : NonUnitalSubring R) :
    (⊥ : TwoSidedIdeal R).comap B.subtype = ⊥ :=
  le_bot_iff.mp fun x hx ↦ by
    rw [mem_comap, NonUnitalSubring.subtype_apply, mem_bot] at hx
    rw [mem_bot]; exact Subtype.ext hx

private theorem isEssential_comap_of_leftAnnihilator_eq_bot {R : Type*} [NonUnitalRing R]
    {I : TwoSidedIdeal R} (hI0 : I ≠ ⊥) (B : NonUnitalSubring R) (hIB : (I : Set R) ⊆ (B : Set R))
    (hann : leftAnnihilatorIdeal I = ⊥) : IsEssential (I.comap B.subtype) := by
  refine isEssential_def.mpr ⟨?_, fun J hJ ↦ ?_⟩
  · obtain ⟨x, hxI, hx0⟩ := exists_mem_ne_zero hI0
    intro hbot
    have hx_bot : (⟨x, hIB hxI⟩ : B) ∈ (⊥ : TwoSidedIdeal B) :=
      hbot ▸ (mem_comap B.subtype).mpr hxI
    rw [mem_bot] at hx_bot; exact hx0 (congrArg Subtype.val hx_bot)
  · obtain ⟨b', hb'J, hb'0⟩ := exists_mem_ne_zero hJ
    have ⟨x, hxI, hbx_ne⟩ : ∃ x ∈ I, (b' : R) * x ≠ 0 := by
      by_contra! hall
      have hb_bot : (b' : R) ∈ (⊥ : TwoSidedIdeal R) :=
        hann ▸ mem_leftAnnihilatorIdeal_iff.mpr hall
      rw [mem_bot] at hb_bot; exact hb'0 (Subtype.ext hb_bot)
    let x' : B := ⟨x, hIB hxI⟩
    intro hbot
    have hmem : b' * x' ∈ (⊥ : TwoSidedIdeal B) := hbot ▸
      (⟨(I.comap B.subtype).mul_mem_left b' x' ((mem_comap B.subtype).mpr hxI),
        J.mul_mem_right b' x' hb'J⟩ : b' * x' ∈ I.comap B.subtype ⊓ J)
    rw [mem_bot] at hmem; exact hbx_ne (congrArg Subtype.val hmem)

/-- **Descent of Ring `M`-Ideals to Intermediate Subrings in `C*`-Algebras**: if `I` is a ring
`M`-ideal of `A` and `B` is a non-unital subring with `I ⊆ B`, then `I.comap B.subtype` is a ring
`M`-ideal of `B`. -/
theorem IsMIdeal.comap_nonUnitalSubring_cstar {A : Type*} [NonUnitalCStarAlgebra A]
    {I : TwoSidedIdeal A} (hI : IsMIdeal I) (B : NonUnitalSubring A)
    (hIB : (I : Set A) ⊆ (B : Set A)) : IsMIdeal (I.comap B.subtype) := by
  by_cases hI0 : I = ⊥
  · rw [hI0, comap_subtype_bot]; exact isMIdeal_bot
  · rcases isMIdeal_iff_isEssential_or_isRelativelyIrreducible.mp hI with hess | hirr
    · exact (isEssential_comap_of_leftAnnihilator_eq_bot hI0 B hIB
        (leftAnnihilatorIdeal_eq_bot_of_isEssential hess)).isMIdeal
    · have hmul := (isRelativelyIrreducible_cstar_iff_mul_ne_zero hI0).mp hirr
      refine (isRelativelyIrreducible_iff_inf_ne_bot.mpr fun J₁ J₂ h₁ h₂ hJ₁ hJ₂ ↦ ?_).isMIdeal
      obtain ⟨x', hx'J₁, hx'0⟩ := exists_mem_ne_zero hJ₁
      obtain ⟨y', hy'J₂, hy'0⟩ := exists_mem_ne_zero hJ₂
      obtain ⟨z, hzI, hxyz⟩ := hmul ((mem_comap B.subtype).mp (h₁ hx'J₁))
        ((mem_comap B.subtype).mp (h₂ hy'J₂))
        (fun h ↦ hx'0 (Subtype.ext h)) (fun h ↦ hy'0 (Subtype.ext h))
      let z' : B := ⟨z, hIB hzI⟩
      intro hbot
      have hmem : x' * z' * y' ∈ (⊥ : TwoSidedIdeal B) := hbot ▸
        (⟨J₁.mul_mem_right (x' * z') y' (J₁.mul_mem_right x' z' hx'J₁),
          J₂.mul_mem_left (x' * z') y' hy'J₂⟩ : x' * z' * y' ∈ J₁ ⊓ J₂)
      rw [mem_bot] at hmem; exact hxyz (congrArg Subtype.val hmem)

/-- **Descent of Ring `M`-Ideals to Intermediate Subalgebras in Unital `C*`-Algebras**. -/
theorem IsMIdeal.comap_subalgebra_cstar {A : Type*} [CStarAlgebra A] {I : TwoSidedIdeal A}
    (hI : IsMIdeal I) (B : Subalgebra ℂ A) (hIB : (I : Set A) ⊆ (B : Set A)) :
    IsMIdeal (I.comap B.val) := by
  rw [show I.comap B.val = I.comap B.toSubring.toNonUnitalSubring.subtype by ext x; rfl]
  exact hI.comap_nonUnitalSubring_cstar B.toSubring.toNonUnitalSubring hIB

private def liftRegularSubideal {A : Type*} [NonUnitalRing A]
    (hreg : Ring.IsNonUnitalVonNeumannRegular A)
    {I : TwoSidedIdeal A} {B : NonUnitalSubring A} (hIB : (I : Set A) ⊆ (B : Set A))
    (J : TwoSidedIdeal B) (hJle : J ≤ I.comap B.subtype) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' (((↑) : B → A) '' (J : Set B))
    (Set.mem_image_of_mem Subtype.val J.zero_mem)
    (by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, J.add_mem hx hy, rfl⟩)
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, J.neg_mem hx, rfl⟩)
    (by
      rintro a _ ⟨x, hx, rfl⟩; obtain ⟨r, hr⟩ := hreg (x : A)
      have haxr : a * (x : A) * r ∈ I := I.mul_mem_right (a * (x : A)) r
        (I.mul_mem_left a (x : A) ((mem_comap B.subtype).mp (hJle hx)))
      refine ⟨⟨a * (x : A) * r, hIB haxr⟩ * x, J.mul_mem_left _ x hx, ?_⟩
      change (a * (x : A) * r) * (x : A) = a * (x : A)
      rw [mul_assoc a (x : A) r, mul_assoc a ((x : A) * r) (x : A), hr.eq])
    (by
      rintro _ a ⟨x, hx, rfl⟩; obtain ⟨r, hr⟩ := hreg (x : A)
      have hrxa : r * (x : A) * a ∈ I := I.mul_mem_right (r * (x : A)) a
        (I.mul_mem_left r (x : A) ((mem_comap B.subtype).mp (hJle hx)))
      refine ⟨x * ⟨r * (x : A) * a, hIB hrxa⟩, J.mul_mem_right x _ hx, ?_⟩
      change (x : A) * (r * (x : A) * a) = (x : A) * a
      rw [← mul_assoc (x : A) (r * (x : A)) a, ← mul_assoc (x : A) r (x : A), hr.eq])

private theorem mem_liftRegularSubideal_iff {A : Type*} [NonUnitalRing A]
    (hreg : Ring.IsNonUnitalVonNeumannRegular A) {I : TwoSidedIdeal A} {B : NonUnitalSubring A}
    (hIB : (I : Set A) ⊆ (B : Set A)) (J : TwoSidedIdeal B) (hJle : J ≤ I.comap B.subtype)
    {w : A} : w ∈ liftRegularSubideal hreg hIB J hJle ↔ ∃ x : B, x ∈ J ∧ (x : A) = w := by
  rw [← SetLike.mem_coe, liftRegularSubideal, coe_mk', Set.mem_image]; rfl

/-- **Descent of Ring `M`-Ideals to Intermediate Non-Unital Subrings in Regular Rings**. -/
theorem IsMIdeal.comap_nonUnitalSubring_of_isVonNeumannRegular {A : Type*} [NonUnitalRing A]
    (hreg : Ring.IsNonUnitalVonNeumannRegular A) {I : TwoSidedIdeal A} (hI : IsMIdeal I)
    (B : NonUnitalSubring A) (hIB : (I : Set A) ⊆ (B : Set A)) : IsMIdeal (I.comap B.subtype) := by
  by_cases hI0 : I = ⊥
  · rw [hI0, comap_subtype_bot]; exact isMIdeal_bot
  · rcases isMIdeal_iff_isEssential_or_isRelativelyIrreducible.mp hI with hess | hirr
    · refine (isEssential_comap_of_leftAnnihilator_eq_bot hI0 B hIB ?_).isMIdeal
      refine hess.eq_bot_of_inf_eq_bot (le_bot_iff.mp fun a ⟨haI, haK⟩ ↦ ?_)
      rw [mem_bot]; obtain ⟨r, hr⟩ := hreg a
      have h0 := mem_leftAnnihilatorIdeal_iff.mp haK (r * a) (I.mul_mem_left r a haI)
      rwa [← mul_assoc, hr.eq] at h0
    · refine (isRelativelyIrreducible_def.mpr fun J₁ J₂ h₁ h₂ h₁₂ ↦ ?_).isMIdeal
      have hle : ∀ (J : TwoSidedIdeal B) (h : J ≤ I.comap B.subtype),
          liftRegularSubideal hreg hIB J h ≤ I := fun J h _ hw ↦ by
        obtain ⟨x, hx, rfl⟩ := (mem_liftRegularSubideal_iff hreg hIB J h).mp hw
        exact (mem_comap B.subtype).mp (h hx)
      have hbot_of : ∀ (J : TwoSidedIdeal B) (h : J ≤ I.comap B.subtype),
          liftRegularSubideal hreg hIB J h = ⊥ → J = ⊥ := fun J h hL0 ↦
        le_bot_iff.mp fun x hx ↦ by
          rw [mem_bot]
          have hx0 : (x : A) ∈ (⊥ : TwoSidedIdeal A) :=
            hL0 ▸ (mem_liftRegularSubideal_iff hreg hIB J h).mpr ⟨x, hx, rfl⟩
          rw [mem_bot] at hx0; exact Subtype.ext hx0
      have hL₁₂ : liftRegularSubideal hreg hIB J₁ h₁ ⊓ liftRegularSubideal hreg hIB J₂ h₂ = ⊥ :=
        le_bot_iff.mp fun w ⟨hw₁, hw₂⟩ ↦ by
          rw [mem_bot]
          obtain ⟨x, hx, rfl⟩ := (mem_liftRegularSubideal_iff hreg hIB J₁ h₁).mp hw₁
          obtain ⟨y, hy, hyx⟩ := (mem_liftRegularSubideal_iff hreg hIB J₂ h₂).mp hw₂
          have hx0 : x ∈ (⊥ : TwoSidedIdeal B) :=
            h₁₂ ▸ (⟨hx, Subtype.ext hyx.symm ▸ hy⟩ : x ∈ J₁ ⊓ J₂)
          rw [mem_bot] at hx0; exact congrArg Subtype.val hx0
      exact (isRelativelyIrreducible_def.mp hirr (hle J₁ h₁) (hle J₂ h₂) hL₁₂).imp
        (hbot_of J₁ h₁) (hbot_of J₂ h₂)

/-- **Descent of Ring `M`-Ideals to Intermediate Subrings in Unital Regular Rings**. -/
theorem IsMIdeal.comap_subring_of_isVonNeumannRegular {A : Type*} [Ring A]
    (hreg : Ring.IsNonUnitalVonNeumannRegular A) {I : TwoSidedIdeal A} (hI : IsMIdeal I)
    (B : Subring A) (hIB : (I : Set A) ⊆ (B : Set A)) : IsMIdeal (I.comap B.subtype) := by
  rw [show I.comap B.subtype = I.comap B.toNonUnitalSubring.subtype by ext x; rfl]
  exact hI.comap_nonUnitalSubring_of_isVonNeumannRegular hreg B.toNonUnitalSubring hIB

end SubalgebraAndRegularDescent

/-! ### 5. Nonselfadjoint operator and function algebras: `𝒯_n`, `H^∞(𝔻)`, and `A(𝔻)` -/

section NonselfadjointAlgebras

/-- Over a division ring `k` with `n ≥ 1` (`[NeZero n]`), every nonzero two-sided ideal of
`Matrix.upperTriangularSubring (Fin n) k` contains the top-right matrix unit `e_{1, n}`. -/
theorem single_topRight_mem_of_ne_bot {n : ℕ} [NeZero n] {k : Type*} [DivisionRing k]
    {J : TwoSidedIdeal (Matrix.upperTriangularSubring (Fin n) k)} (hJ : J ≠ ⊥) :
    (⟨Matrix.single 0 ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ (1 : k),
      Matrix.single_mem_upperTriangularSubring (Fin.zero_le _) (1 : k)⟩ :
        Matrix.upperTriangularSubring (Fin n) k) ∈ J := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩
  obtain ⟨M, hMJ, hM0⟩ := exists_mem_ne_zero hJ
  have ⟨i, j, hMij⟩ : ∃ i j : Fin n, M.1 i j ≠ 0 := by
    by_contra! hall; exact hM0 (Subtype.ext (Matrix.ext hall))
  let L : Matrix.upperTriangularSubring (Fin n) k :=
    ⟨Matrix.single 0 i (1 : k), Matrix.single_mem_upperTriangularSubring (Fin.zero_le i) (1 : k)⟩
  let R : Matrix.upperTriangularSubring (Fin n) k :=
    ⟨Matrix.single j lastIdx (M.1 i j)⁻¹,
      Matrix.single_mem_upperTriangularSubring (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.2)) _⟩
  have hprod : L * M * R = ⟨Matrix.single 0 lastIdx (1 : k),
      Matrix.single_mem_upperTriangularSubring (Fin.zero_le lastIdx) (1 : k)⟩ :=
    Subtype.ext <| by
      change Matrix.single 0 i (1 : k) * M.1 * Matrix.single j lastIdx (M.1 i j)⁻¹ =
        Matrix.single 0 lastIdx (1 : k)
      rw [Matrix.single_mul_mul_single, one_mul, mul_inv_cancel₀ hMij]
  exact hprod ▸ J.mul_mem_right (L * M) R (J.mul_mem_left L M hMJ)

/-- Over a division ring `k` with `[NeZero n]`, every nonzero ideal of `𝒯_n(k)` is essential. -/
theorem isEssential_of_ne_bot_upperTriangularSubring {n : ℕ} [NeZero n] {k : Type*}
    [DivisionRing k] {J : TwoSidedIdeal (Matrix.upperTriangularSubring (Fin n) k)}
    (hJ : J ≠ ⊥) : IsEssential J := by
  refine isEssential_def.mpr ⟨hJ, fun I hI hbot ↦ ?_⟩
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩
  let e : Matrix.upperTriangularSubring (Fin n) k :=
    ⟨Matrix.single 0 lastIdx (1 : k),
      Matrix.single_mem_upperTriangularSubring (Fin.zero_le lastIdx) (1 : k)⟩
  have he0 : e ∈ (⊥ : TwoSidedIdeal (Matrix.upperTriangularSubring (Fin n) k)) := hbot ▸
    (⟨single_topRight_mem_of_ne_bot hJ, single_topRight_mem_of_ne_bot hI⟩ : e ∈ J ⊓ I)
  rw [mem_bot] at he0
  have hval : Matrix.single (0 : Fin n) lastIdx (1 : k) 0 lastIdx = 0 :=
    congrArg (fun M : Matrix.upperTriangularSubring (Fin n) k ↦ M.1 0 lastIdx) he0
  rw [Matrix.single_apply_same] at hval; exact one_ne_zero hval

/-- **Every Two-Sided Ideal in `𝒯_n(k)` Is a Ring `M`-Ideal**. -/
theorem isMIdeal_upperTriangularSubring {n : ℕ} {k : Type*} [DivisionRing k]
    (J : TwoSidedIdeal (Matrix.upperTriangularSubring (Fin n) k)) : IsMIdeal J := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (Matrix.upperTriangularSubring (Fin 0) k) :=
      ⟨fun _ _ ↦ Subtype.ext (Matrix.ext fun i ↦ Fin.elim0 i)⟩
    have hbot : J = ⊥ := le_bot_iff.mp fun x _ ↦ by rw [mem_bot]; exact Subsingleton.elim x 0
    rw [hbot]; exact isMIdeal_bot
  · have : NeZero n := ⟨hn.ne'⟩
    exact (eq_or_ne J ⊥).elim (fun h ↦ h ▸ isMIdeal_bot)
      fun hJ ↦ (isEssential_of_ne_bot_upperTriangularSubring hJ).isMIdeal

private theorem isEssential_of_ne_bot_noZeroDivisors {R : Type*} [CommRing R] [NoZeroDivisors R]
    {J : TwoSidedIdeal R} (hJ : J ≠ ⊥) : IsEssential J := by
  refine isEssential_def.mpr ⟨hJ, fun I hI hbot ↦ ?_⟩
  obtain ⟨f, hfJ, hf0⟩ := exists_mem_ne_zero hJ
  obtain ⟨g, hgI, hg0⟩ := exists_mem_ne_zero hI
  have hfg0 : f * g ∈ (⊥ : TwoSidedIdeal R) :=
    hbot ▸ (⟨J.mul_mem_right f g hfJ, I.mul_mem_left f g hgI⟩ : f * g ∈ J ⊓ I)
  rw [mem_bot] at hfg0; exact mul_ne_zero hf0 hg0 hfg0

/-- `H^∞(𝔻)` has no nonzero zero divisors, by the holomorphic identity principle on `𝔻`. -/
theorem noZeroDivisors_hInftyBanachAlg_ball :
    NoZeroDivisors (Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) where
  eq_zero_or_eq_zero_of_mul_eq_zero {F G} hFG := by
    by_cases hF : F = 0
    · exact Or.inl hF
    · right
      have ⟨z₀, hz₀⟩ : ∃ z₀ : Metric.ball (0 : ℂ) 1, F.1 z₀ ≠ 0 := by
        by_contra! hall; exact hF (Subtype.ext (BoundedContinuousFunction.ext hall))
      have hF_cont : ContinuousAt (Complex.bcfZeroExtend F.1) z₀.1 :=
        (F.2.differentiableAt (Metric.isOpen_ball.mem_nhds z₀.2)).continuousAt
      have hF_z₀ : Complex.bcfZeroExtend F.1 z₀.1 ≠ 0 := by
        rwa [Complex.bcfZeroExtend_of_mem F.1 z₀.2]
      have hG_ev : Complex.bcfZeroExtend G.1 =ᶠ[𝓝 z₀.1] 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds z₀.2, hF_cont.eventually_ne hF_z₀] with w hw hFw
        have hmul0 : Complex.bcfZeroExtend F.1 w * Complex.bcfZeroExtend G.1 w = 0 := by
          rw [← Complex.bcfZeroExtend_mul_of_mem F G hw, hFG, Complex.bcfZeroExtend_of_mem _ hw]
          rfl
        exact (mul_eq_zero.mp hmul0).resolve_left hFw
      have hG_zero : Set.EqOn (Complex.bcfZeroExtend G.1) 0 (Metric.ball (0 : ℂ) 1) :=
        (G.2.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
          Metric.isPreconnected_ball z₀.2 hG_ev
      apply Subtype.ext; ext w
      have hGw : Complex.bcfZeroExtend G.1 w.1 = 0 := hG_zero w.2
      rwa [Complex.bcfZeroExtend_of_mem G.1 w.2] at hGw

/-- The Banach algebra `H^∞(𝔻)` is a commutative integral domain (`IsDomain`). -/
theorem isDomain_hInftyBanachAlg_ball :
    IsDomain (Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :=
  have := noZeroDivisors_hInftyBanachAlg_ball
  have : Nontrivial (Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :=
    ⟨1, 0, fun h10 ↦ one_ne_zero (congrArg
      (fun F : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) ↦
        F.1 ⟨0, Metric.mem_ball_self zero_lt_one⟩) h10)⟩
  NoZeroDivisors.to_isDomain _

/-- Every nonzero two-sided ideal in `H^∞(𝔻)` is essential. -/
theorem isEssential_of_ne_bot_hInftyBanachAlg_ball
    {J : TwoSidedIdeal (Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))} (hJ : J ≠ ⊥) :
    IsEssential J :=
  have := noZeroDivisors_hInftyBanachAlg_ball
  isEssential_of_ne_bot_noZeroDivisors hJ

/-- **Every Two-Sided Ideal in `H^∞(𝔻)` Is a Ring `M`-Ideal**. -/
theorem isMIdeal_hInftyBanachAlg_ball
    (J : TwoSidedIdeal (Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))) : IsMIdeal J :=
  (eq_or_ne J ⊥).elim (fun h ↦ h ▸ isMIdeal_bot)
    fun hJ ↦ (isEssential_of_ne_bot_hInftyBanachAlg_ball hJ).isMIdeal

/-- The complex disc algebra `A(𝔻)` (`Complex.DiskAlgebra`) has no nonzero zero divisors. -/
theorem noZeroDivisors_diskAlgebra : NoZeroDivisors Complex.DiskAlgebra where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} hfg := by
    have := noZeroDivisors_hInftyBanachAlg_ball
    have hmul : Complex.diskAlgebraToHInfty f * Complex.diskAlgebraToHInfty g = 0 := by
      rw [← map_mul, hfg, map_zero]
    rcases mul_eq_zero.mp hmul with hf | hg
    · exact Or.inl (Complex.diskAlgebraToHInfty_injective (hf.trans (map_zero _).symm))
    · exact Or.inr (Complex.diskAlgebraToHInfty_injective (hg.trans (map_zero _).symm))

/-- The complex disc algebra `A(𝔻)` is a commutative integral domain (`IsDomain`). -/
theorem isDomain_diskAlgebra : IsDomain Complex.DiskAlgebra :=
  have := noZeroDivisors_diskAlgebra
  have : Nontrivial Complex.DiskAlgebra :=
    ⟨1, 0, fun h10 ↦ one_ne_zero (congrArg
      (fun f : Complex.DiskAlgebra ↦ f.1 ⟨0, Metric.mem_closedBall_self zero_le_one⟩) h10)⟩
  NoZeroDivisors.to_isDomain _

/-- Every nonzero two-sided ideal in the complex disc algebra `A(𝔻)` is essential. -/
theorem isEssential_of_ne_bot_diskAlgebra {J : TwoSidedIdeal Complex.DiskAlgebra} (hJ : J ≠ ⊥) :
    IsEssential J :=
  have := noZeroDivisors_diskAlgebra
  isEssential_of_ne_bot_noZeroDivisors hJ

/-- **Every Two-Sided Ideal in the Disc Algebra `A(𝔻)` Is a Ring `M`-Ideal**. -/
theorem isMIdeal_diskAlgebra (J : TwoSidedIdeal Complex.DiskAlgebra) : IsMIdeal J :=
  (eq_or_ne J ⊥).elim (fun h ↦ h ▸ isMIdeal_bot)
    fun hJ ↦ (isEssential_of_ne_bot_diskAlgebra hJ).isMIdeal

end NonselfadjointAlgebras

end Papers.arxiv_2504_14829
