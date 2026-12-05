module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajlaxmi Mukherjee, Tuhin Manna, Kamalika
   Chakraborty, Sujit Kumar Sardar, "On Union of Regular Near-rings", arXiv:2507.06572,
   https://arxiv.org/abs/2507.06572. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.InverseSemigroup
public import PaperLib.Algebra.Nearring.Basic
public import PaperLib.Algebra.Nearring.Decomposition
public import PaperLib.Algebra.Nearring.Regular
public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import PaperLib.GroupTheory.Semigroup.Stability
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Data.Set.Pairwise.Basic
public import Papers.arxiv_2507_06572.AdditiveGreens
public import Papers.arxiv_2507_06572.Defs

/-!
# Multiplicative Regularity and Seminearring Foundations (`arXiv:2507.06572`)

This module develops the multiplicative semigroup and seminearring foundations for Rajlaxmi
Mukherjee, Tuhin Manna, Kamalika Chakraborty, and Sujit Kumar Sardar, *On Union of Regular
Near-rings* (`arXiv:2507.06572`), building on `Papers.arxiv_2507_06572.Defs` and
`Papers.arxiv_2507_06572.AdditiveGreens` (which provides the additive Green's relations, additive
regularity, `greensHClassZero`, `greensHClassAddGroup`, and Note 2.2) and bridging to canonical
Mathlib and `PaperLib` carriers (`Nearring`, `Nearring.IsZeroSymmetric`, `Nearring.IsRegular`,
`Semigroup.IsRegular`, `Semigroup.HasUniqueInverses`, `InverseSemigroup`,
`Semigroup.IsUnionOfGroups`, `Semigroup.IsCliffordSemigroup`). All results are proved under
standard Lean axioms.

## Main declarations

- Additive Green's relations, additive regularity, `greensHClassZero`, `greensHClassAddGroup`,
  and Note 2.2 are provided via `Papers.arxiv_2507_06572.AdditiveGreens`.
- Multiplicative regularity, inverse, completely regular, and Clifford bridges:
  `isMulRegular_iff_semigroupIsRegular`, `isMulInverse_iff_hasUniqueInverses`,
  `IsMulCompletelyRegular.existsUnique_comm_inverse`,
  `isMulCompletelyRegular_iff_isUnionOfGroups`, `IsMulClifford.commute_of_isIdempotentElem`,
  `isMulClifford_iff_isCliffordSemigroup`, `isMulClifford_iff_exists_isCliffordSemigroup`.
- Canonical `Nearring` carrier bridges for `IsSubNearRing`: `IsSubNearRing.toNearring`,
  `IsSubNearRing.toNearring_add_val`, `IsSubNearRing.toNearring_mul_val`,
  `IsSubNearRing.nonempty_nearring`, `isZeroSymmetricNearRing_iff_nearring`,
  `isRegularNearRing_iff_nearring`, `isInverseNearRing_iff_nearring`,
  `isCompletelyRegularNearRing_iff_nearring`, `isCliffordNearRing_iff_nearring`,
  `IsCliffordNearRing.isZeroSymmetricNearRing`.
- GLCR/GRCR theory and Remark 2.7: `greensH_mul_right`,
  `existsUnique_glcrInv`, `glcrInv`, `subNearRing_eq_greensHClass_of_pairwiseDisjoint`,
  `isGLCR_tfae`, `isGLCR_and_isGRCR_tfae`.

## Source correspondence

- `Union_of_regular_near-rings_Mukherjee_Manna_Sardar.tex`
  (`arXiv:2507.06572`):
  - Definition 2.1:
    multiplicative bridges in `MultiplicativeSemigroups` (additive bridges in `AdditiveGreens`).
  - Note 2.2: additive properties in `AdditiveGreens`; near-ring bridges and
    `IsCliffordNearRing.isZeroSymmetricNearRing` in `Seminearrings`.
  - Notations 2.3: additive Green's relation properties and
    `greensHClassZero`/`greensHClassAddGroup` in `AdditiveGreens`.
  - Remark 2.7: `subNearRing_eq_greensHClass_of_pairwiseDisjoint`.
  - Cited background from Mukherjee (Pal), Manna, and Pal (2018): `greensH_mul_right`,
    `existsUnique_glcrInv`, `glcrInv`, `isGLCR_tfae`, `isGLCR_and_isGRCR_tfae`.

## Formalization notes

None in this module (see `Papers/arxiv_2507_06572/README.md`, sections `## Formalization Notes`
and `## Refuted Key Results`, for the converse direction of Theorems 2.10, 2.11, and 2.14 in
`MainTheorems.lean`).
-/

public section

namespace Papers.arxiv_2507_06572

section MultiplicativeSemigroups

variable {M : Type*} [Semigroup M]

/-- Bridge between `IsMulRegular` and `Semigroup.IsRegular`. -/
theorem isMulRegular_iff_semigroupIsRegular :
    IsMulRegular M ↔ Semigroup.IsRegular M := by
  simp only [isMulRegular_iff, Semigroup.isRegular_iff, isVonNeumannRegularElem_iff,
    isInnerInverse_iff]

/-- Equivalently, in a regular semigroup every $a \in M$ admits a mutual semigroup inverse $b$
(`IsSemigroupInverse a b`, i.e. $a b a = a$ and $b a b = b$). -/
theorem isMulRegular_iff_exists_isSemigroupInverse :
    IsMulRegular M ↔ ∀ a : M, ∃ b : M, IsSemigroupInverse a b := by
  refine ⟨fun h a ↦ ?_, fun h a ↦ let ⟨b, hb⟩ := h a; ⟨b, hb.1⟩⟩
  obtain ⟨b, hb⟩ := h a
  refine ⟨b * a * b, ?_, ?_⟩
  · calc a * (b * a * b) * a = (a * b * a) * (b * a) := by simp only [mul_assoc]
      _ = a * (b * a) := by rw [hb]
      _ = a * b * a := (mul_assoc a b a).symm
      _ = a := hb
  · calc (b * a * b) * a * (b * a * b) = b * (a * b * a) * (b * a * b) := by simp only [mul_assoc]
      _ = b * a * (b * a * b) := by rw [hb]
      _ = b * (a * b * a) * b := by simp only [mul_assoc]
      _ = b * a * b := by rw [hb]

/-- Bridge between `IsMulInverse` and `Semigroup.HasUniqueInverses`. -/
theorem isMulInverse_iff_hasUniqueInverses :
    IsMulInverse M ↔ Semigroup.HasUniqueInverses M := by
  rw [isMulInverse_iff, isMulRegular_iff_semigroupIsRegular,
    Semigroup.hasUniqueInverses_iff_isRegular_and_comm]

/-- Any `InverseSemigroup` instance from `PaperLib.Algebra.Group.InverseSemigroup` satisfies
`IsMulInverse`. -/
theorem IsMulInverse.of_inverseSemigroup {M : Type*} [InverseSemigroup M] : IsMulInverse M :=
  ⟨fun s ↦ ⟨star s, InverseSemigroup.mul_star_mul_self s⟩,
    fun _ _ he hf ↦ InverseSemigroup.comm_of_idempotent he.eq hf.eq⟩

/-- In an inverse semigroup (`IsMulInverse M`), every element has a unique semigroup inverse. -/
theorem IsMulInverse.existsUnique_isSemigroupInverse (h : IsMulInverse M) (a : M) :
    ∃! b : M, IsSemigroupInverse a b :=
  isMulInverse_iff_hasUniqueInverses.mp h a

/-- Every completely regular semigroup is regular. -/
theorem IsMulCompletelyRegular.isMulRegular (h : IsMulCompletelyRegular M) : IsMulRegular M :=
  fun a ↦ let ⟨c, hc, _⟩ := h a; ⟨c, hc⟩

/-- In a completely regular semigroup, every element $y \in M$ admits a unique commuting
semigroup inverse $c_y$ (`y * c_y * y = y`, `c_y * y * c_y = c_y`, `y * c_y = c_y * y`). -/
theorem IsMulCompletelyRegular.existsUnique_comm_inverse (h : IsMulCompletelyRegular M) (y : M) :
    ∃! c : M, IsSemigroupInverse y c ∧ Commute y c := by
  obtain ⟨c0, hc0_1, hc0_2⟩ := h y
  let c := c0 * y * c0
  have hcyc : y * c * y = y := by
    calc y * (c0 * y * c0) * y = (y * c0 * y) * (c0 * y) := by simp only [mul_assoc]
      _ = y * (c0 * y) := by rw [hc0_1]
      _ = y * c0 * y := (mul_assoc y c0 y).symm
      _ = y := hc0_1
  have hcomm : y * c = c * y := by
    calc y * (c0 * y * c0) = (y * c0 * y) * c0 := by simp only [mul_assoc]
      _ = y * c0 := by rw [hc0_1]
      _ = c0 * y := hc0_2
      _ = c0 * (y * c0 * y) := by rw [hc0_1]
      _ = (c0 * y * c0) * y := by simp only [mul_assoc]
  have hccy : c * y * c = c := by
    have hcy_eq : c * y = c0 * y := by
      calc (c0 * y * c0) * y = c0 * (y * c0 * y) := by simp only [mul_assoc]
        _ = c0 * y := by rw [hc0_1]
    calc c * y * c = (c0 * y) * (c0 * y * c0) := by rw [hcy_eq]
      _ = (c0 * (y * c0 * y)) * c0 := by simp only [mul_assoc]
      _ = c0 * y * c0 := by rw [hc0_1]
  refine ⟨c, ⟨⟨hcyc, hccy⟩, hcomm⟩, ?_⟩
  rintro d ⟨⟨hd1, hd2⟩, hdcomm⟩
  have heq_id : y * d = y * c := by
    calc y * d = (y * c * y) * d := by rw [hcyc]
      _ = y * c * (y * d) := by simp only [mul_assoc]
      _ = c * y * (y * d) := by rw [hcomm]
      _ = c * (y * (y * d)) := by simp only [mul_assoc]
      _ = c * (y * (d * y)) := by rw [hdcomm]
      _ = c * (y * d * y) := by simp only [mul_assoc]
      _ = c * y := by rw [hd1]
      _ = y * c := hcomm.symm
  calc d = d * y * d := hd2.symm
    _ = d * (y * d) := mul_assoc d y d
    _ = (d * y) * d := (mul_assoc d y d).symm
    _ = (y * d) * d := by rw [← hdcomm]
    _ = (y * c) * d := by rw [heq_id]
    _ = (c * y) * d := by rw [hcomm]
    _ = c * (y * d) := mul_assoc c y d
    _ = c * (y * c) := by rw [heq_id]
    _ = c * y * c := (mul_assoc c y c).symm
    _ = c := hccy

/-- Bridge between `IsMulCompletelyRegular` and `Semigroup.IsUnionOfGroups`. -/
theorem isMulCompletelyRegular_iff_isUnionOfGroups :
    IsMulCompletelyRegular M ↔ Semigroup.IsUnionOfGroups M := by
  rw [isMulCompletelyRegular_iff, Semigroup.isUnionOfGroups_iff_forall_exists_comm_inverse]
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨c, ⟨hc1, hc2⟩, _⟩ := IsMulCompletelyRegular.existsUnique_comm_inverse h a
    exact ⟨c, (isSemigroupInverse_iff.mp hc1).1, (isSemigroupInverse_iff.mp hc1).2, hc2.eq⟩
  · obtain ⟨x, h1, _, h3⟩ := h a
    exact ⟨x, h1, h3⟩

/-- Every Clifford semigroup is an inverse semigroup. -/
theorem IsMulClifford.isMulInverse (h : IsMulClifford M) : IsMulInverse M :=
  ⟨h.1.isMulRegular, h.2⟩

/-- In a Clifford semigroup, every idempotent is central ($e a = a e$ for all $e \in E(M)$ and
$a \in M$). -/
theorem IsMulClifford.commute_of_isIdempotentElem (h : IsMulClifford M) {e a : M}
    (he : IsIdempotentElem e) : Commute e a := by
  obtain ⟨c, ⟨⟨hac1, hcc⟩, hac2⟩, _⟩ := h.1.existsUnique_comm_inverse a
  have hu : IsIdempotentElem (a * c) := by
    change (a * c) * (a * c) = a * c
    calc (a * c) * (a * c) = (a * c * a) * c := by simp only [mul_assoc]
      _ = a * c := by rw [hac1]
  have heu : e * (a * c) = (a * c) * e := h.2 e (a * c) he hu
  have hy_inv : IsSemigroupInverse (a * e) (e * c) := by
    refine ⟨?_, ?_⟩
    · calc (a * e) * (e * c) * (a * e) = a * ((e * e) * (c * a)) * e := by simp only [mul_assoc]
        _ = a * (e * (a * c)) * e := by rw [he.eq, ← hac2]
        _ = a * ((a * c) * e) * e := by rw [heu]
        _ = (a * (a * c)) * (e * e) := by simp only [mul_assoc]
        _ = (a * (c * a)) * (e * e) := by rw [congrArg (a * ·) hac2]
        _ = (a * c * a) * (e * e) := by simp only [mul_assoc]
        _ = a * e := by rw [hac1, he.eq]
    · calc (e * c) * (a * e) * (e * c) = (e * (c * a)) * (e * e) * c := by simp only [mul_assoc]
        _ = (e * (a * c)) * e * c := by rw [← hac2, he.eq]
        _ = ((a * c) * e) * e * c := by rw [heu]
        _ = (a * c) * (e * e) * c := by simp only [mul_assoc]
        _ = ((a * c) * e) * c := by rw [he.eq]
        _ = (e * (a * c)) * c := by rw [heu]
        _ = e * (c * a * c) := by rw [hac2]; simp only [mul_assoc]
        _ = e * c := by rw [hcc]
  obtain ⟨d, hd_inv, _⟩ := h.1.existsUnique_comm_inverse (a * e)
  have hd_eq : d = e * c :=
    h.isMulInverse.existsUnique_isSemigroupInverse (a * e) |>.unique hd_inv.1 hy_inv
  have hy_comm : (a * e) * (e * c) = (e * c) * (a * e) := hd_eq ▸ hd_inv.2
  have hid_eq : a * e * c = e * (a * c) := by
    calc a * e * c = a * (e * c) := mul_assoc a e c
      _ = a * ((e * e) * c) := by rw [he.eq]
      _ = (a * e) * (e * c) := by simp only [mul_assoc]
      _ = (e * c) * (a * e) := hy_comm
      _ = e * (c * a) * e := by simp only [mul_assoc]
      _ = (e * (a * c)) * e := by rw [← hac2]
      _ = ((a * c) * e) * e := by rw [heu]
      _ = (a * c) * (e * e) := by simp only [mul_assoc]
      _ = (a * c) * e := by rw [he.eq]
      _ = e * (a * c) := heu.symm
  calc e * a = e * (a * c * a) := by rw [hac1]
    _ = (e * (a * c)) * a := by simp only [mul_assoc]
    _ = (a * e * c) * a := by rw [hid_eq]
    _ = a * (e * (c * a)) := by simp only [mul_assoc]
    _ = a * (e * (a * c)) := by rw [← hac2]
    _ = a * ((a * c) * e) := by rw [heu]
    _ = (a * (a * c)) * e := (mul_assoc a (a * c) e).symm
    _ = (a * (c * a)) * e := by rw [congrArg (a * ·) hac2]
    _ = (a * c * a) * e := by simp only [mul_assoc]
    _ = a * e := by rw [hac1]

/-- Bridge between `IsMulClifford` and `Semigroup.IsCliffordSemigroup` for an `InverseSemigroup`. -/
theorem isMulClifford_iff_isCliffordSemigroup {M : Type*} [InverseSemigroup M] :
    IsMulClifford M ↔ Semigroup.IsCliffordSemigroup M := by
  rw [Semigroup.isCliffordSemigroup_iff]
  refine ⟨fun h e he x ↦ h.commute_of_isIdempotentElem he, fun h ↦ ?_⟩
  have hC : Semigroup.IsCliffordSemigroup M := Semigroup.isCliffordSemigroup_iff.mpr h
  exact ⟨fun a ↦ ⟨star a, InverseSemigroup.mul_star_mul_self a, hC.mul_star_eq_star_mul a⟩,
    fun _ _ he hf ↦ InverseSemigroup.comm_of_idempotent he.eq hf.eq⟩

/-- Bridge between `IsMulClifford` and the existence of a `Semigroup.IsCliffordSemigroup`
structure on a general `Semigroup`. -/
theorem isMulClifford_iff_exists_isCliffordSemigroup :
    IsMulClifford M ↔
      ∃ h : Semigroup.HasUniqueInverses M, @Semigroup.IsCliffordSemigroup M h.toInverseSemigroup :=
  ⟨fun hC ↦
    let hU : Semigroup.HasUniqueInverses M := isMulInverse_iff_hasUniqueInverses.mp hC.isMulInverse
    ⟨hU, (@isMulClifford_iff_isCliffordSemigroup M hU.toInverseSemigroup).mp hC⟩,
   fun ⟨hU, hC⟩ ↦ (@isMulClifford_iff_isCliffordSemigroup M hU.toInverseSemigroup).mpr hC⟩

end MultiplicativeSemigroups

section Seminearrings

variable {S : Type*} [AddSemigroup S] [Semigroup S] [RightDistribClass S]

/-- Constructs the canonical `Nearring N` structure on a sub-near-ring $N \subseteq S$, whose
addition and multiplication restrict those of $S$. -/
@[instance_reducible]
noncomputable def IsSubNearRing.toNearring {N : Set S} (hN : IsSubNearRing N) : Nearring N :=
  let e : S := hN.exists_zero.choose
  have heN : e ∈ N := hN.exists_zero.choose_spec.1
  have he_id : ∀ a ∈ N, e + a = a ∧ a + e = a := hN.exists_zero.choose_spec.2.1
  have he_inv : ∀ a ∈ N, ∃ b ∈ N, a + b = e ∧ b + a = e := hN.exists_zero.choose_spec.2.2
  let instAdd : Add N := ⟨fun a b ↦ ⟨a.1 + b.1, hN.add_mem a.2 b.2⟩⟩
  let instZero : Zero N := ⟨⟨e, heN⟩⟩
  let instNeg : Neg N := ⟨fun a ↦ ⟨(he_inv a.1 a.2).choose, (he_inv a.1 a.2).choose_spec.1⟩⟩
  let instGrp : AddGroup N :=
    { add := instAdd.add
      add_assoc := fun a b c ↦ Subtype.ext (add_assoc a.1 b.1 c.1)
      zero := instZero.zero
      zero_add := fun a ↦ Subtype.ext (he_id a.1 a.2).1
      add_zero := fun a ↦ Subtype.ext (he_id a.1 a.2).2
      nsmul := @nsmulRec N instZero instAdd
      nsmul_zero := fun _ ↦ rfl
      nsmul_succ := fun _ _ ↦ rfl
      neg := instNeg.neg
      zsmul := @zsmulRec N instZero instAdd instNeg (@nsmulRec N instZero instAdd)
      zsmul_zero' := fun _ ↦ rfl
      zsmul_succ' := fun _ _ ↦ rfl
      zsmul_neg' := fun _ _ ↦ rfl
      neg_add_cancel := fun a ↦ Subtype.ext (he_inv a.1 a.2).choose_spec.2.2 }
  { toAddGroup := instGrp
    mul := fun a b ↦ ⟨a.1 * b.1, hN.mul_mem a.2 b.2⟩
    mul_assoc := fun a b c ↦ Subtype.ext (mul_assoc a.1 b.1 c.1)
    right_distrib := fun a b c ↦ Subtype.ext (right_distrib a.1 b.1 c.1) }

/-- Addition in `hN.toNearring` restricts the addition of `S`. -/
@[simp]
lemma IsSubNearRing.toNearring_add_val {N : Set S} (hN : IsSubNearRing N) (x y : N) :
    (@HAdd.hAdd N N N (@instHAdd N hN.toNearring.toAdd) x y).1 = x.1 + y.1 := by
  unfold IsSubNearRing.toNearring
  rfl

/-- Multiplication in `hN.toNearring` restricts the multiplication of `S`. -/
@[simp]
lemma IsSubNearRing.toNearring_mul_val {N : Set S} (hN : IsSubNearRing N) (x y : N) :
    (@HMul.hMul N N N (@instHMul N hN.toNearring.toMul) x y).1 = x.1 * y.1 := by
  unfold IsSubNearRing.toNearring
  rfl

/-- Every sub-near-ring $N \subseteq S$ carries a canonical `Nearring N` structure from
`PaperLib.Algebra.Nearring.Basic`. -/
theorem IsSubNearRing.nonempty_nearring {N : Set S} (hN : IsSubNearRing N) :
    Nonempty (Nearring N) :=
  ⟨hN.toNearring⟩

/-- In a sub-near-ring $N$, the additive identity $e$ satisfies $e \cdot a = e$ for all $a \in N$
by right distributivity. -/
theorem IsSubNearRing.zero_left_mul {N : Set S} (hN : IsSubNearRing N) {e a : S}
    (heN : e ∈ N) (he : ∀ x ∈ N, e + x = x ∧ x + e = x) (haN : a ∈ N) :
    e * a = e := by
  have heaN : e * a ∈ N := hN.mul_mem heN haN
  obtain ⟨z, hzN, hz_id, hz_inv⟩ := hN.exists_zero
  obtain ⟨b, _, hab, _⟩ := hz_inv (e * a) heaN
  have hz_eq : z = e := by
    calc z = e + z := (he z hzN).1.symm
      _ = e := (hz_id e heN).2
  rw [hz_eq] at hab
  have hsum : e * a + e * a = e * a := by
    calc e * a + e * a = (e + e) * a := (right_distrib e e a).symm
      _ = e * a := by rw [(he e heN).1]
  calc e * a = e * a + e := (he (e * a) heaN).2.symm
    _ = e * a + (e * a + b) := by rw [hab]
    _ = (e * a + e * a) + b := (add_assoc (e * a) (e * a) b).symm
    _ = e * a + b := by rw [hsum]
    _ = e := hab

/-- Bridge between `IsZeroSymmetricNearRing` and `Nearring.IsZeroSymmetric` on `hN.toNearring`. -/
theorem isZeroSymmetricNearRing_iff_nearring {N : Set S} :
    IsZeroSymmetricNearRing N ↔
      ∃ hN : IsSubNearRing N, @Nearring.IsZeroSymmetric N hN.toNearring := by
  constructor
  · rintro ⟨hN, hzs⟩
    let _ := hN.toNearring
    refine ⟨hN, (Nearring.isZeroSymmetric_iff N).mpr fun a ↦ Subtype.ext ?_⟩
    have h0_id : ∀ x ∈ N, (0 : N).1 + x = x ∧ x + (0 : N).1 = x := fun x hx ↦
      ⟨by simpa only [hN.toNearring_add_val] using congrArg Subtype.val (zero_add (⟨x, hx⟩ : N)),
       by simpa only [hN.toNearring_add_val] using congrArg Subtype.val (add_zero (⟨x, hx⟩ : N))⟩
    simpa only [hN.toNearring_mul_val] using hzs (0 : N).1 (0 : N).2 h0_id a.1 a.2
  · rintro ⟨hN, hzs⟩
    let _ := hN.toNearring
    refine ⟨hN, fun e heN he a haN ↦ ?_⟩
    have he0 : e = (0 : N).1 := by
      have h1 : e + (0 : N).1 = e := by
        simpa only [hN.toNearring_add_val] using congrArg Subtype.val (add_zero (⟨e, heN⟩ : N))
      exact h1.symm.trans (he (0 : N).1 (0 : N).2).1
    rw [he0]
    simpa only [hN.toNearring_mul_val] using
      congrArg Subtype.val (Nearring.mul_zero_of_isZeroSymmetric (⟨a, haN⟩ : N))

/-- Bridge between `IsRegularNearRing` and `Nearring.IsRegular` on `hN.toNearring`. -/
theorem isRegularNearRing_iff_nearring {N : Set S} :
    IsRegularNearRing N ↔ ∃ hN : IsSubNearRing N, @Nearring.IsRegular N hN.toNearring := by
  constructor
  · rintro ⟨hN, hreg⟩
    let _ := hN.toNearring
    refine ⟨hN, (Nearring.isRegular_iff N).mpr fun x ↦ ?_⟩
    obtain ⟨b, hbN, hb⟩ := hreg x.1 x.2
    exact ⟨⟨b, hbN⟩, Subtype.ext (by simpa only [hN.toNearring_mul_val] using hb)⟩
  · rintro ⟨hN, hreg⟩
    let _ := hN.toNearring
    refine ⟨hN, fun a haN ↦ ?_⟩
    obtain ⟨y, hy⟩ := (Nearring.isRegular_iff N).mp hreg ⟨a, haN⟩
    exact ⟨y.1, y.2, by simpa only [hN.toNearring_mul_val] using congrArg Subtype.val hy⟩

omit [RightDistribClass S] in
/-- Equivalently, a sub-near-ring $N \subseteq S$ is regular iff every $a \in N$ admits a mutual
semigroup inverse $b \in N$. -/
theorem isRegularNearRing_iff_exists_isSemigroupInverse {N : Set S} :
    IsRegularNearRing N ↔ IsSubNearRing N ∧ ∀ a ∈ N, ∃ b ∈ N, IsSemigroupInverse a b := by
  refine ⟨fun ⟨hN, hreg⟩ ↦ ⟨hN, fun a ha ↦ ?_⟩,
    fun ⟨hN, hinv⟩ ↦ ⟨hN, fun a ha ↦ let ⟨b, hbN, hb⟩ := hinv a ha; ⟨b, hbN, hb.1⟩⟩⟩
  obtain ⟨b, hbN, hb⟩ := hreg a ha
  refine ⟨b * a * b, hN.mul_mem (hN.mul_mem hbN ha) hbN, ?_, ?_⟩
  · calc a * (b * a * b) * a = (a * b * a) * (b * a) := by simp only [mul_assoc]
      _ = a * (b * a) := by rw [hb]
      _ = a * b * a := (mul_assoc a b a).symm
      _ = a := hb
  · calc (b * a * b) * a * (b * a * b) = b * (a * b * a) * (b * a * b) := by simp only [mul_assoc]
      _ = b * a * (b * a * b) := by rw [hb]
      _ = b * (a * b * a) * b := by simp only [mul_assoc]
      _ = b * a * b := by rw [hb]

/-- Bridge between `IsInverseNearRing` and `Semigroup.HasUniqueInverses` on
`hN.toNearring.toSemigroup`. -/
theorem isInverseNearRing_iff_nearring {N : Set S} :
    IsInverseNearRing N ↔
      ∃ hN : IsSubNearRing N, @Semigroup.HasUniqueInverses N hN.toNearring.toSemigroup := by
  constructor
  · rintro ⟨⟨hN, hreg⟩, hcomm⟩
    let _ := hN.toNearring
    refine ⟨hN, isMulInverse_iff_hasUniqueInverses.mp ⟨fun a ↦ ?_, fun e f he hf ↦ ?_⟩⟩
    · obtain ⟨b, hbN, hb⟩ := hreg a.1 a.2
      exact ⟨⟨b, hbN⟩, Subtype.ext (by simpa only [hN.toNearring_mul_val] using hb)⟩
    · refine Subtype.ext ?_
      simpa only [hN.toNearring_mul_val] using hcomm e.1 e.2 f.1 f.2
        (by change e.1 * e.1 = e.1
            simpa only [hN.toNearring_mul_val] using congrArg Subtype.val he.eq)
        (by change f.1 * f.1 = f.1
            simpa only [hN.toNearring_mul_val] using congrArg Subtype.val hf.eq)
  · rintro ⟨hN, hinv⟩
    let _ := hN.toNearring
    obtain ⟨hreg, hcomm⟩ := isMulInverse_iff_hasUniqueInverses.mpr hinv
    refine ⟨⟨hN, fun a haN ↦ ?_⟩, fun e heN f hfN he hf ↦ ?_⟩
    · obtain ⟨b, hb⟩ := hreg ⟨a, haN⟩
      exact ⟨b.1, b.2, by simpa only [hN.toNearring_mul_val] using congrArg Subtype.val hb⟩
    · have he' : IsIdempotentElem (⟨e, heN⟩ : N) :=
        Subtype.ext (by simpa only [hN.toNearring_mul_val] using he.eq)
      have hf' : IsIdempotentElem (⟨f, hfN⟩ : N) :=
        Subtype.ext (by simpa only [hN.toNearring_mul_val] using hf.eq)
      simpa only [hN.toNearring_mul_val] using congrArg Subtype.val (hcomm ⟨e, heN⟩ ⟨f,
        hfN⟩ he' hf')

/-- Bridge between `IsCompletelyRegularNearRing` and `Semigroup.IsUnionOfGroups` on
`hN.toNearring.toSemigroup`. -/
theorem isCompletelyRegularNearRing_iff_nearring {N : Set S} :
    IsCompletelyRegularNearRing N ↔
      ∃ hN : IsSubNearRing N, @Semigroup.IsUnionOfGroups N hN.toNearring.toSemigroup := by
  constructor
  · rintro ⟨hN, hcr⟩
    let _ := hN.toNearring
    refine ⟨hN, (@isMulCompletelyRegular_iff_isUnionOfGroups N hN.toNearring.toSemigroup).mp
      fun a ↦ ?_⟩
    obtain ⟨c, hcN, h1, h2⟩ := hcr a.1 a.2
    exact ⟨⟨c, hcN⟩, Subtype.ext (by simpa only [hN.toNearring_mul_val] using h1),
      Subtype.ext (by simpa only [hN.toNearring_mul_val] using h2)⟩
  · rintro ⟨hN, hU⟩
    let _ := hN.toNearring
    have hcr : @IsMulCompletelyRegular N hN.toNearring.toSemigroup :=
      (@isMulCompletelyRegular_iff_isUnionOfGroups N hN.toNearring.toSemigroup).mpr hU
    refine ⟨hN, fun a haN ↦ ?_⟩
    obtain ⟨c, h1, h2⟩ := hcr ⟨a, haN⟩
    exact ⟨c.1, c.2,
      by simpa only [hN.toNearring_mul_val] using congrArg Subtype.val h1,
      by simpa only [hN.toNearring_mul_val] using congrArg Subtype.val h2⟩

/-- Bridge between `IsCliffordNearRing` and `Semigroup.IsCliffordSemigroup` on
`hN.toNearring.toSemigroup`. -/
theorem isCliffordNearRing_iff_nearring {N : Set S} :
    IsCliffordNearRing N ↔
      ∃ hN : IsSubNearRing N, ∃ hU : @Semigroup.HasUniqueInverses N hN.toNearring.toSemigroup,
        @Semigroup.IsCliffordSemigroup N
          (@Semigroup.HasUniqueInverses.toInverseSemigroup N hN.toNearring.toSemigroup hU) := by
  constructor
  · rintro ⟨⟨hN, hcr⟩, hcomm⟩
    let _ := hN.toNearring
    refine ⟨hN, (@isMulClifford_iff_exists_isCliffordSemigroup N hN.toNearring.toSemigroup).mp
      ⟨fun a ↦ ?_, fun e f he hf ↦ ?_⟩⟩
    · obtain ⟨c, hcN, h1, h2⟩ := hcr a.1 a.2
      exact ⟨⟨c, hcN⟩, Subtype.ext (by simpa only [hN.toNearring_mul_val] using h1),
        Subtype.ext (by simpa only [hN.toNearring_mul_val] using h2)⟩
    · refine Subtype.ext ?_
      simpa only [hN.toNearring_mul_val] using hcomm e.1 e.2 f.1 f.2
        (by change e.1 * e.1 = e.1
            simpa only [hN.toNearring_mul_val] using congrArg Subtype.val he.eq)
        (by change f.1 * f.1 = f.1
            simpa only [hN.toNearring_mul_val] using congrArg Subtype.val hf.eq)
  · rintro ⟨hN, hU, hC⟩
    let _ := hN.toNearring
    obtain ⟨hcr, hcomm⟩ :=
      (@isMulClifford_iff_exists_isCliffordSemigroup N hN.toNearring.toSemigroup).mpr ⟨hU, hC⟩
    refine ⟨⟨hN, fun a haN ↦ ?_⟩, fun e heN f hfN he hf ↦ ?_⟩
    · obtain ⟨c, h1, h2⟩ := hcr ⟨a, haN⟩
      exact ⟨c.1, c.2,
        by simpa only [hN.toNearring_mul_val] using congrArg Subtype.val h1,
        by simpa only [hN.toNearring_mul_val] using congrArg Subtype.val h2⟩
    · have he' : IsIdempotentElem (⟨e, heN⟩ : N) :=
        Subtype.ext (by simpa only [hN.toNearring_mul_val] using he.eq)
      have hf' : IsIdempotentElem (⟨f, hfN⟩ : N) :=
        Subtype.ext (by simpa only [hN.toNearring_mul_val] using hf.eq)
      simpa only [hN.toNearring_mul_val] using
        congrArg Subtype.val (hcomm ⟨e, heN⟩ ⟨f, hfN⟩ he' hf')

/-- Every Clifford near-ring is zero-symmetric, because its additive identity $0_N$ satisfies
$0_N \cdot 0_N = 0_N$ and hence commutes multiplicatively with every element of $N$. -/
theorem IsCliffordNearRing.isZeroSymmetricNearRing {N : Set S} (hN : IsCliffordNearRing N) :
    IsZeroSymmetricNearRing N := by
  let M : Subsemigroup S := ⟨N, fun ha hb ↦ hN.1.1.mul_mem ha hb⟩
  have hcliff : IsMulClifford M := by
    refine ⟨fun x ↦ ?_, fun u v hu hv ↦ Subtype.ext ?_⟩
    · obtain ⟨c, hcN, h1, h2⟩ := hN.1.2 x.1 x.2
      exact ⟨⟨c, hcN⟩, Subtype.ext h1, Subtype.ext h2⟩
    · exact hN.2 u.1 u.2 v.1 v.2 (congrArg Subtype.val hu) (congrArg Subtype.val hv)
  refine ⟨hN.1.1, fun e heN he a haN ↦ ?_⟩
  have he0 : e * a = e := hN.1.1.zero_left_mul heN he haN
  have he_idem : IsIdempotentElem (⟨e, heN⟩ : M) :=
    Subtype.ext (hN.1.1.zero_left_mul heN he heN)
  have hcomm : e * a = a * e :=
    congrArg Subtype.val (hcliff.commute_of_isIdempotentElem (a := ⟨a, haN⟩) he_idem)
  exact hcomm.symm.trans he0

/-- In a right-distributive seminearring, Green's relation $\mathcal{H}^+$ on $(S, +)$ is a
right congruence with respect to multiplication (`Mukherjee–Manna–Pal 2018`, Lemma 2.20)
whenever $(S, +)$ is additively completely regular. -/
theorem greensH_mul_right (hcr : IsAddCompletelyRegular S) {a b : S}
    (hab : GreensAddH a b) (c : S) : GreensAddH (a * c) (b * c) := by
  rw [greensAddH_iff, greensAddL_iff, greensAddR_iff] at hab ⊢
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rcases hab.1.1 with rfl | ⟨x, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨x * c, (right_distrib x a c).symm⟩
  · rcases hab.1.2 with rfl | ⟨y, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y * c, (right_distrib y b c).symm⟩
  · obtain ⟨e, _, _, _, hid, hinv⟩ := greensHClass_group_structure hcr a
    obtain ⟨a', _, haa', _⟩ := hinv a (mem_greensHClass_self a)
    have hbH : b ∈ greensHClass a :=
      mem_greensHClass_iff.mpr (greensAddH_iff.mpr hab)
    have hbc : b = a + (a' + b) := by
      calc b = e + b := (hid b hbH).1.symm
        _ = (a + a') + b := by rw [haa']
        _ = a + (a' + b) := add_assoc a a' b
    exact Or.inr ⟨(a' + b) * c, by rw [← right_distrib, ← hbc]⟩
  · obtain ⟨e, _, _, _, hid, hinv⟩ := greensHClass_group_structure hcr a
    have hbH : b ∈ greensHClass a :=
      mem_greensHClass_iff.mpr (greensAddH_iff.mpr hab)
    obtain ⟨b', _, bb', _⟩ := hinv b hbH
    have hac : a = b + (b' + a) := by
      calc a = e + a := (hid a (mem_greensHClass_self a)).1.symm
        _ = (b + b') + a := by rw [bb']
        _ = b + (b' + a) := add_assoc b b' a
    exact Or.inr ⟨(b' + a) * c, by rw [← right_distrib, ← hac]⟩

end Seminearrings

section CompleteRegularity

variable {S : Type*} [AddSemigroup S] [Semigroup S]

/-- Every LCR seminearring is GLCR. -/
theorem IsLCR.isGLCR (h : IsLCR S) : IsGLCR S :=
  ⟨h.1, h.2.1⟩

/-- Every RCR seminearring is GRCR. -/
theorem IsRCR.isGRCR (h : IsRCR S) : IsGRCR S :=
  ⟨h.1, h.2.1⟩

/-- Lemma 2.22 of Mukherjee–Manna–Pal (2018): in a GLCR seminearring $S$, for each $a \in S$
there exists a unique $a^* \in \mathcal{H}^+_a$ satisfying $a + a^* + a = a$,
$a + a^* = a^* + a$, and $(a + a^*) a = a + a^*$. -/
theorem existsUnique_glcrInv (h : IsGLCR S) (a : S) :
    ∃! x ∈ greensHClass a, a + x + a = a ∧ a + x = x + a ∧ (a + x) * a = a + x := by
  obtain ⟨x0, hx0_1, hx0_2, hx0_mul⟩ := h.2 a
  obtain ⟨_, _, hy_comm, hy_eq, hyH⟩ := balanced_add_inv hx0_1 hx0_2
  refine ⟨x0 + a + x0, ⟨hyH, by rw [hy_eq, hx0_1], hy_comm, by rw [hy_eq, hx0_mul]⟩, ?_⟩
  rintro z ⟨hzH, hz1, hz2, _⟩
  exact (existsUnique_addGroupInverse h.1 a).unique ⟨hzH, hz1, hz2⟩
    ⟨hyH, by rw [hy_eq, hx0_1], hy_comm⟩

/-- The unique commuting inverse $a^* \in \mathcal{H}^+_a$ of $a$ in a GLCR seminearring $S$
(`Lemma 2.22` of Mukherjee–Manna–Pal 2018). -/
noncomputable def glcrInv (h : IsGLCR S) (a : S) : S :=
  (existsUnique_glcrInv h a).choose

/-- `glcrInv h a` belongs to $\mathcal{H}^+_a$. -/
lemma glcrInv_mem_greensHClass (h : IsGLCR S) (a : S) : glcrInv h a ∈ greensHClass a :=
  (existsUnique_glcrInv h a).choose_spec.1.1

/-- `a + glcrInv h a + a = a`. -/
@[simp]
lemma add_glcrInv_add (h : IsGLCR S) (a : S) : a + glcrInv h a + a = a :=
  (existsUnique_glcrInv h a).choose_spec.1.2.1

/-- `a + glcrInv h a = glcrInv h a + a`. -/
lemma add_glcrInv_comm (h : IsGLCR S) (a : S) : a + glcrInv h a = glcrInv h a + a :=
  (existsUnique_glcrInv h a).choose_spec.1.2.2.1

/-- `(a + glcrInv h a) * a = a + glcrInv h a`. -/
@[simp]
lemma add_glcrInv_mul_self (h : IsGLCR S) (a : S) :
    (a + glcrInv h a) * a = a + glcrInv h a :=
  (existsUnique_glcrInv h a).choose_spec.1.2.2.2

/-- Uniqueness characterization of `glcrInv h a`. -/
lemma glcrInv_eq_of_spec (h : IsGLCR S) {a z : S} (hzH : z ∈ greensHClass a)
    (hz1 : a + z + a = a) (hz2 : a + z = z + a) : z = glcrInv h a :=
  (existsUnique_addGroupInverse h.1 a).unique ⟨hzH, hz1, hz2⟩
    ⟨glcrInv_mem_greensHClass h a, add_glcrInv_add h a, add_glcrInv_comm h a⟩

/-- In a GLCR seminearring, $a + a^* \in E^+(S)$ is the additive identity of $\mathcal{H}^+_a$,
hence coincides with $b + b^*$ for every $b \in \mathcal{H}^+_a$. -/
lemma add_glcrInv_eq_of_greensAddH (h : IsGLCR S) {a b : S} (hab : GreensAddH a b) :
    a + glcrInv h a = b + glcrInv h b := by
  obtain ⟨ha_idem, ha_H, _, _⟩ :=
    add_self_inv_properties (add_glcrInv_add h a) (add_glcrInv_comm h a)
  obtain ⟨hb_idem, hb_H, _, _⟩ :=
    add_self_inv_properties (add_glcrInv_add h b) (add_glcrInv_comm h b)
  rw [mem_addIdempotents_iff] at ha_idem hb_idem
  have hb_H' : b + glcrInv h b ∈ greensHClass a :=
    mem_greensHClass_iff.mpr (hab.trans (mem_greensHClass_iff.mp hb_H))
  exact unique_addIdempotent_in_greensHClass ha_H ha_idem hb_H' hb_idem

/-- Any sub-near-ring $N \subseteq S$ is contained in $\mathcal{H}^+_a$ for every $a \in N$. -/
theorem subNearRing_subset_greensHClass {N : Set S} (hN : IsSubNearRing N) {a : S} (ha : a ∈ N) :
    N ⊆ greensHClass a := by
  obtain ⟨e, _, he_id, he_inv⟩ := hN.exists_zero
  intro x hx
  obtain ⟨a', _, haa', ha'a⟩ := he_inv a ha
  obtain ⟨x', _, hxx', hx'x⟩ := he_inv x hx
  rw [mem_greensHClass_iff, greensAddH_iff, greensAddL_iff, greensAddR_iff]
  refine ⟨⟨Or.inr ⟨x + a', ?_⟩, Or.inr ⟨a + x', ?_⟩⟩,
    ⟨Or.inr ⟨a' + x, ?_⟩, Or.inr ⟨x' + a, ?_⟩⟩⟩
  · calc (x + a') + a = x + (a' + a) := add_assoc x a' a
      _ = x + e := by rw [ha'a]
      _ = x := (he_id x hx).2
  · calc (a + x') + x = a + (x' + x) := add_assoc a x' x
      _ = a + e := by rw [hx'x]
      _ = a := (he_id a ha).2
  · calc a + (a' + x) = (a + a') + x := (add_assoc a a' x).symm
      _ = e + x := by rw [haa']
      _ = x := (he_id x hx).1
  · calc x + (x' + a) = (x + x') + a := (add_assoc x x' a).symm
      _ = e + a := by rw [hxx']
      _ = a := (he_id a ha).1

/-- Remark 2.7: in any pairwise-disjoint union decomposition of $S$ into
near-rings, every component near-ring $N$ equals $\mathcal{H}^+_a$ for every $a \in N$. -/
theorem subNearRing_eq_greensHClass_of_pairwiseDisjoint {ℱ : Set (Set S)}
    (hsub : ∀ N ∈ ℱ, IsSubNearRing N) (hdisj : ℱ.PairwiseDisjoint id)
    (hcov : ⋃₀ ℱ = Set.univ) {N : Set S} (hNℱ : N ∈ ℱ) {a : S} (ha : a ∈ N) :
    N = greensHClass a := by
  refine subset_antisymm (subNearRing_subset_greensHClass (hsub N hNℱ) ha) fun x hx ↦ ?_
  have hx_univ : x ∈ (Set.univ : Set S) := trivial
  rw [← hcov, Set.mem_sUnion] at hx_univ
  obtain ⟨M, hMℱ, hxM⟩ := hx_univ
  have hN_sub := subNearRing_subset_greensHClass (hsub N hNℱ) ha
  have hM_sub := subNearRing_subset_greensHClass (hsub M hMℱ) hxM
  obtain ⟨eN, heNN, heN_id, _⟩ := (hsub N hNℱ).exists_zero
  obtain ⟨eM, heMM, heM_id, _⟩ := (hsub M hMℱ).exists_zero
  have heN_H : eN ∈ greensHClass a := hN_sub heNN
  have heM_H : eM ∈ greensHClass a := mem_greensHClass_iff.mpr
    ((mem_greensHClass_iff.mp hx).trans (mem_greensHClass_iff.mp (hM_sub heMM)))
  have he_eq : eN = eM :=
    unique_addIdempotent_in_greensHClass heN_H (heN_id eN heNN).1 heM_H (heM_id eM heMM).1
  have hNM : N = M := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hNℱ hMℱ hne) heNN (he_eq ▸ heMM)
  exact hNM ▸ hxM

variable [RightDistribClass S]

/-- Theorem 2.19 of Mukherjee–Manna–Pal (2018): for a right-distributive seminearring $S$, the
following are equivalent:
1. $S$ is generalized left completely regular (`IsGLCR S`);
2. Every $\mathcal{H}^+$-class of $S$ is a sub-near-ring;
3. $S$ is a disjoint union of sub-near-rings. -/
theorem isGLCR_tfae :
    [IsGLCR S,
     ∀ a : S, IsSubNearRing (greensHClass a),
     ∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsSubNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
       ⋃₀ ℱ = Set.univ].TFAE := by
  tfae_have 1 → 2 := by
    intro hglcr a
    obtain ⟨e, heH, hidem, hadd_cl, hid, hinv⟩ := greensHClass_group_structure hglcr.1 a
    refine ⟨⟨a, mem_greensHClass_self a⟩,
      fun {b c} hb hc ↦ hadd_cl b hb c hc, ?_, ⟨e, heH, hid, hinv⟩⟩
    intro b c hb hc
    have heH' : GreensAddH a e := mem_greensHClass_iff.mp heH
    have hbH' : GreensAddH a b := mem_greensHClass_iff.mp hb
    have hbc : GreensAddH (b * c) (e * c) :=
      greensH_mul_right hglcr.1 (heH'.symm.trans hbH').symm c
    have hec_eq : e * c = e := by
      have he_eq : e = c + glcrInv hglcr c := by
        obtain ⟨hc_idem, hc_H, _, _⟩ :=
          add_self_inv_properties (add_glcrInv_add hglcr c) (add_glcrInv_comm hglcr c)
        rw [mem_addIdempotents_iff] at hc_idem
        have hc_H' : c + glcrInv hglcr c ∈ greensHClass a := mem_greensHClass_iff.mpr
          ((mem_greensHClass_iff.mp hc).trans (mem_greensHClass_iff.mp hc_H))
        exact unique_addIdempotent_in_greensHClass heH hidem hc_H' hc_idem
      rw [he_eq, add_glcrInv_mul_self]
    rw [hec_eq] at hbc
    exact mem_greensHClass_iff.mpr (heH'.trans hbc.symm)
  tfae_have 2 → 3 := by
    intro hall
    refine ⟨Set.range (greensHClass (S := S)), ?_, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact hall a
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
      exact (greensHClass_disjoint_or_eq a b).resolve_right hne
    · ext x
      simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
      exact ⟨x, mem_greensHClass_self x⟩
  tfae_have 3 → 1 := by
    rintro ⟨ℱ, hsub, _, hcov⟩
    have hex_nr : ∀ a : S, ∃ N ∈ ℱ, a ∈ N := by
      intro a
      have ha : a ∈ (Set.univ : Set S) := trivial
      rw [← hcov, Set.mem_sUnion] at ha
      exact ha
    refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
    · obtain ⟨N, hNℱ, haN⟩ := hex_nr a
      obtain ⟨e, _, he_id, he_inv⟩ := (hsub N hNℱ).exists_zero
      obtain ⟨x, _, hax, hxa⟩ := he_inv a haN
      refine ⟨x, ?_, hax.trans hxa.symm⟩
      rw [hax]
      exact (he_id a haN).1
    · obtain ⟨N, hNℱ, haN⟩ := hex_nr a
      obtain ⟨e, heN, he_id, he_inv⟩ := (hsub N hNℱ).exists_zero
      obtain ⟨x, _, hax, hxa⟩ := he_inv a haN
      refine ⟨x, ?_, hax.trans hxa.symm, ?_⟩
      · rw [hax]
        exact (he_id a haN).1
      · rw [hax]
        exact (hsub N hNℱ).zero_left_mul heN he_id haN
  tfae_finish

/-- Theorem 2.25 of Mukherjee–Manna–Pal (2018): for a right-distributive seminearring $S$, the
following are equivalent:
1. $S$ is both GLCR and GRCR;
2. Every $\mathcal{H}^+$-class of $S$ is a zero-symmetric sub-near-ring;
3. $S$ is a disjoint union of zero-symmetric sub-near-rings. -/
theorem isGLCR_and_isGRCR_tfae :
    [IsGLCR S ∧ IsGRCR S,
     ∀ a : S, IsZeroSymmetricNearRing (greensHClass a),
     ∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsZeroSymmetricNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
       ⋃₀ ℱ = Set.univ].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨hglcr, hgrcr⟩ a
    have hall_nr : ∀ x : S, IsSubNearRing (greensHClass x) :=
      ((@isGLCR_tfae S _ _ _).out 1 2).mp hglcr
    refine ⟨hall_nr a, fun e heH he_id b hbH ↦ ?_⟩
    obtain ⟨y, hy1, hy2, hy_mul⟩ := hgrcr.2 b
    obtain ⟨hy_idem, hy_H, _, _⟩ := add_self_inv_properties hy1 hy2
    rw [mem_addIdempotents_iff] at hy_idem
    have hy_H' : b + y ∈ greensHClass a := mem_greensHClass_iff.mpr
      ((mem_greensHClass_iff.mp hbH).trans (mem_greensHClass_iff.mp hy_H))
    have he_eq : e = b + y :=
      unique_addIdempotent_in_greensHClass heH (he_id e heH).1 hy_H' hy_idem
    rw [he_eq, hy_mul]
  tfae_have 2 → 3 := by
    intro hall
    refine ⟨Set.range (greensHClass (S := S)), ?_, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact hall a
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
      exact (greensHClass_disjoint_or_eq a b).resolve_right hne
    · ext x
      simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
      exact ⟨x, mem_greensHClass_self x⟩
  tfae_have 3 → 1 := by
    rintro ⟨ℱ, hzs, hdisj, hcov⟩
    have hdisj_sub :
        ∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsSubNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
          ⋃₀ ℱ = Set.univ := ⟨ℱ, fun N hN ↦ (hzs N hN).1, hdisj, hcov⟩
    have hglcr : IsGLCR S := ((@isGLCR_tfae S _ _ _).out 3 1).mp hdisj_sub
    refine ⟨hglcr, hglcr.1, fun a ↦ ?_⟩
    have ha : a ∈ (Set.univ : Set S) := trivial
    rw [← hcov, Set.mem_sUnion] at ha
    obtain ⟨N, hNℱ, haN⟩ := ha
    obtain ⟨e, heN, he_id, he_inv⟩ := (hzs N hNℱ).1.exists_zero
    obtain ⟨x, _, hax, hxa⟩ := he_inv a haN
    refine ⟨x, ?_, hax.trans hxa.symm, ?_⟩
    · rw [hax]
      exact (he_id a haN).1
    · rw [hax]
      exact (hzs N hNℱ).2 e heN he_id a haN
  tfae_finish

end CompleteRegularity

end Papers.arxiv_2507_06572
