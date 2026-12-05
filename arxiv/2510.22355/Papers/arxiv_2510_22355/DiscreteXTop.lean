module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Abuhlail, A. Alfaraj, "Lower Separation
   Axioms for X-top Lattices", arXiv:2510.22355 (v1, 2025-10-25),
   https://arxiv.org/abs/2510.22355. Original paper copyright (c) 2025 J. Abuhlail, A. Alfaraj,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensor is implied.
   See README.md. -/

public import Papers.arxiv_2510_22355.T1Separation

import Mathlib.Topology.NoetherianSpace

/-!
# Isolated Points, Irredundant Meets, and Discreteness of $X$-Top Lattices

This module formalizes the lattice discreteness, irredundant-meet, and spectral/Noetherian
finiteness theorems of Section 2 of J. Abuhlail and A. Alfaraj, *"Lower Separation Axioms for
X-top Lattices"*, `arXiv:2510.22355v1`, under standard Lean axioms:

1. **Isolated points and discreteness of `Order.XTop X`**:
   characterization of `TopologicalSpace.isolatedPoints (Order.XTop X)` via minimal completely
   strongly `X`-irreducible elements, the seven-way discreteness theorem for `Order.XTop X`, and
   the collapse `absMinElems X = minElems X = X = maxElems X = barelyMaxElems X`.
2. **Irredundant infima and discreteness of `maxElems X` / `minElems X`**:
   `IsIrredundantInf`, discreteness characterizations of `Order.maxElems X` (including `FMax` under
   `IsXCoatomic` and `IsFinitelyJoinableTop`) and `Order.minElems X` (including `IsXAtomic`), and
   the eight-way spectral/compact discreteness equivalence.
3. **Spectral Noetherian finiteness**:
   finiteness of `Order.minElems X` when `Order.XTop X` is both spectral and Noetherian.

## Main declarations

- `Papers.«arxiv-2510.22355».isIsolatedPoint_iff`,
  `Papers.«arxiv-2510.22355».isolatedPoints_eq`,
  `Papers.«arxiv-2510.22355».discreteTopology_tfae`,
  `Papers.«arxiv-2510.22355».absMinElems_eq_of_discreteTopology`.
- `Papers.«arxiv-2510.22355».IsIrredundantInf`, `Papers.«arxiv-2510.22355».isBMax_tfae`,
  `Papers.«arxiv-2510.22355».isBMax_tfae_of_isXCoatomic`, `Papers.«arxiv-2510.22355».isAMin_tfae`,
  `Papers.«arxiv-2510.22355».isAMin_tfae_of_isXAtomic`,
  `Papers.«arxiv-2510.22355».finite_separation_tfae`,
  `Papers.«arxiv-2510.22355».spectralSpace_and_discreteTopology_tfae`.
- `Papers.«arxiv-2510.22355».finite_minElems_of_spectralSpace_of_noetherianSpace`.

## Source correspondence

- `AA1Paper25October2025.tex` (`arXiv:2510.22355v1`, Section 2,
  lines 1002--1186, 1411--1453):
  - Proposition 2.14 (`\label{iso}`, lines 1002--1024): `isIsolatedPoint_iff`, `isolatedPoints_eq`.
  - Theorem 2.15 (`\label{discrete}`, lines 1030--1081): `discreteTopology_tfae`,
    `absMinElems_eq_of_discreteTopology`.
  - Finitely-joinable Punto and Corollary 2.16 (`\label{X-Max-discrete}`, lines 1083--1141):
    `IsIrredundantInf`,
    `instT1SpaceMaxElems`, `isBMax_tfae`, `isBMax_tfae_of_isXCoatomic`.
  - Corollary 2.17 (`\label{X-Min-discrete}`, lines 1143--1160): `instT1SpaceMinElems`,
    `isAMin_tfae`, `sInf_eq_sInf_minElems_of_isXAtomic`, `isAMin_tfae_of_isXAtomic`.
  - Remark 2.18 (`\label{Spec-discrete}`, lines 1162--1186): `finite_separation_tfae`,
    `spectralSpace_and_discreteTopology_tfae`.
  - Lemma 2.31(3) (`\label{X-Noeth}`, lines 1411--1453):
    `finite_minElems_of_spectralSpace_of_noetherianSpace` (alongside
    `Order.XTop.noetherianSpace_iff_wellFoundedGT_radicalElems` and
    `Order.XTop.finite_minElems_of_noetherianSpace`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_22355

open Order Order.XTop Set Topology TopologicalSpace

/-! ### 1. Isolated Points and Discreteness of `Order.XTop X` -/

section IsolatedAndDiscrete

variable {L : Type*} [CompleteLattice L]

/-- A point `x : Order.XTop X` is isolated if and only if `x.val ∈ Order.minElems X` and `x.val` is
completely strongly `X`-irreducible. -/
theorem isIsolatedPoint_iff {X : Set L} [IsXTop L X] {x : XTop X} :
    IsIsolatedPoint x ↔ x.val ∈ minElems X ∧ IsCompletelyStronglyIrredIn X x.val := by
  refine ⟨fun hx ↦ ⟨isKerneledPoint_iff_mem_minElems.mp hx.isKerneledPoint, fun A hAX hle ↦ ?_⟩,
    fun ⟨hmin, hcsi⟩ ↦ ?_⟩
  · by_cases hxA : x.val ∈ A
    · exact ⟨x.val, hxA, le_rfl⟩
    · obtain ⟨z, hz⟩ := isOpen_iff_exists_basicOpen.mp (TopologicalSpace.isIsolatedPoint_iff.mp hx)
      have hza : z ≤ sInf A := le_sInf fun a ha ↦ by
        by_contra hnot
        have hmem : (⟨a, hAX ha⟩ : XTop X) ∈ ({x} : Set (XTop X)) :=
          hz.symm ▸ mem_basicOpen_iff.mpr hnot
        exact hxA ((congrArg XTop.val (Set.mem_singleton_iff.mp hmem)) ▸ ha)
      have hxmem : x ∈ basicOpen X z := hz ▸ Set.mem_singleton x
      exact False.elim (mem_basicOpen_iff.mp hxmem (hza.trans hle))
  · rw [TopologicalSpace.isIsolatedPoint_iff]
    let z : L := sInf (X \ {x.val})
    have hnotle : ¬ z ≤ x.val := fun hzx ↦ by
      obtain ⟨a, ha, hax⟩ := hcsi (X \ {x.val}) Set.sdiff_subset hzx
      exact ha.2 (hmin.2 a ha.1 hax)
    have heq : ({x} : Set (XTop X)) = basicOpen X z := by
      ext y
      simp only [Set.mem_singleton_iff, mem_basicOpen_iff]
      refine ⟨fun hy ↦ hy ▸ hnotle, fun hy ↦ ?_⟩
      by_contra hyx
      exact hy (sInf_le ⟨y.mem, fun hval ↦ hyx (XTop.ext hval)⟩)
    rw [heq]
    exact isOpen_basicOpen z

/-- In an `X`-top lattice, `TopologicalSpace.isolatedPoints (Order.XTop X)` equals the set of
points whose underlying element belongs to `Order.minElems X` and is completely strongly
`X`-irreducible. -/
theorem isolatedPoints_eq (X : Set L) [IsXTop L X] :
    isolatedPoints (XTop X) =
      {x : XTop X | x.val ∈ minElems X ∧ IsCompletelyStronglyIrredIn X x.val} := by
  ext x; rw [mem_isolatedPoints_iff, Set.mem_ofPred_eq, isIsolatedPoint_iff]

/-- In an `X`-top lattice, `Order.HasCompleteMaxPropertyOn (Order.radicalElems X)` is equivalent to
`Order.IsBMax X`. -/
theorem hasCompleteMaxPropertyOn_radicalElems_iff_isBMax (X : Set L) [IsXTop L X] :
    HasCompleteMaxPropertyOn (radicalElems X) ↔ IsBMax X := by
  rw [hasCompleteMaxPropertyOn_def, isBMax_def, ← maxElems_eq_maxElems_radicalElems X]
  exact forall₂_congr fun q _ ↦
    ⟨fun h ↦ isBarelyMax_iff_mem_maxElems_and_csi.mpr ⟨‹_›, h⟩,
      fun h ↦ (isBarelyMax_iff_mem_maxElems_and_csi.mp h).2⟩

/-- **Seven-way characterization of discrete `Order.XTop X` spaces**: discreteness of
`Order.XTop X`, minimal `CSI` elements, `Order.IsPAMin X`, maximal elements with `Order.IsBMax X`,
`Order.IsPBMax X`, `T1Space (Order.XTop X) ∧ Order.IsBMax X`, and
`T1Space (Order.XTop X) ∧ Order.HasCompleteMaxPropertyOn (Order.radicalElems X)` are all
equivalent. -/
theorem discreteTopology_tfae (X : Set L) [IsXTop L X] :
    List.TFAE [DiscreteTopology (XTop X),
      ∀ x ∈ X, x ∈ minElems X ∧ IsCompletelyStronglyIrredIn X x,
      IsPAMin X,
      (∀ x ∈ X, x ∈ maxElems X) ∧ IsBMax X,
      IsPBMax X,
      T1Space (XTop X) ∧ IsBMax X,
      T1Space (XTop X) ∧ HasCompleteMaxPropertyOn (radicalElems X)] := by
  tfae_have 1 ↔ 2 := by
    rw [discreteTopology_iff_isOpen_singleton]
    exact ⟨fun h x hx ↦ isIsolatedPoint_iff.mp (h ⟨x, hx⟩),
      fun h x ↦ isIsolatedPoint_iff.mpr (h x.val x.mem)⟩
  tfae_have 2 ↔ 3 := by
    rw [isPAMin_def]
    refine ⟨fun h q hq ↦ ?_, fun h x hx ↦ ?_⟩
    · have hminEq : minElems X = X := Subset.antisymm (minElems_subset X) fun y hy ↦ (h y hy).1
      refine isAbsMin_iff_mem_minElems_and_csi.mpr ⟨(h q hq).1, ?_⟩
      rw [hminEq]; exact (h q hq).2
    · have hminEq : minElems X = X := Subset.antisymm (minElems_subset X) fun y hy ↦ (h y hy).1
      obtain ⟨hmin, hcsi⟩ := isAbsMin_iff_mem_minElems_and_csi.mp (h x hx)
      rw [hminEq] at hcsi
      exact ⟨hmin, hcsi⟩
  tfae_have 2 ↔ 4 := by
    refine ⟨fun h ↦ ?_, fun ⟨hmax, hbmax⟩ x hx ↦ ?_⟩
    · have hmax : ∀ x ∈ X, x ∈ maxElems X := fun x hx ↦
        ⟨hx, fun y hy hxy ↦ ((h y hy).1.2 x hx hxy).symm⟩
      have hmaxEq : maxElems X = X := Subset.antisymm (maxElems_subset X) hmax
      refine ⟨hmax, fun q hq ↦ isBarelyMax_iff_mem_maxElems_and_csi.mpr ⟨hq, ?_⟩⟩
      rw [hmaxEq]; exact (h q hq.1).2
    · have hmin : ∀ y ∈ X, y ∈ minElems X := fun y hy ↦
        ⟨hy, fun z hz hzy ↦ ((hmax z hz).2 y hy hzy).symm⟩
      have hmaxEq : maxElems X = X := Subset.antisymm (maxElems_subset X) hmax
      have hcsi := (isBarelyMax_iff_mem_maxElems_and_csi.mp (hbmax x (hmax x hx))).2
      rw [hmaxEq] at hcsi
      exact ⟨hmin x hx, hcsi⟩
  tfae_have 4 ↔ 5 := by
    rw [isPBMax_def, isBMax_def]
    exact ⟨fun ⟨hmax, hb⟩ q hq ↦ hb q (hmax q hq),
      fun h ↦ ⟨fun q hq ↦ (h q hq).1, fun q hq ↦ h q hq.1⟩⟩
  tfae_have 4 ↔ 6 := by
    refine and_congr_left' ?_
    rw [t1Space_iff_krullDim_nonpos, krullDim_nonpos_iff_eq_maxElems]
    exact ⟨fun h ↦ Subset.antisymm h (maxElems_subset X), fun h x hx ↦ h ▸ hx⟩
  tfae_have 6 ↔ 7 := and_congr_right' (hasCompleteMaxPropertyOn_radicalElems_iff_isBMax X).symm
  tfae_finish

/-- When `Order.XTop X` is discrete, the five extremal subsets `Order.absMinElems X`,
`Order.minElems X`, `X`, `Order.maxElems X`, and `Order.barelyMaxElems X` all coincide. -/
theorem absMinElems_eq_of_discreteTopology (X : Set L) [IsXTop L X] [DiscreteTopology (XTop X)] :
    absMinElems X = minElems X ∧ minElems X = X ∧
      X = maxElems X ∧ maxElems X = barelyMaxElems X := by
  have hd := discreteTopology_tfae X
  have hpamin : IsPAMin X := (hd.out 1 3).mp ‹_›
  have h4 := (hd.out 1 4).mp ‹_›
  have hmaxEq : X = maxElems X := Subset.antisymm h4.1 (maxElems_subset X)
  have hminEq : minElems X = X := Subset.antisymm (minElems_subset X) fun x hx ↦ (hpamin x hx).1
  exact ⟨(isPAMin_iff_eq_absMinElems.mp hpamin).symm.trans hminEq.symm, hminEq, hmaxEq,
    isBMax_iff_maxElems_eq_barelyMaxElems.mp h4.2⟩

end IsolatedAndDiscrete

/-! ### 2. Irredundant Infima and Discreteness of `maxElems X` and `minElems X` -/

section IrredundantInf

variable {L : Type*} [CompleteLattice L]

/-- The infimum `sInf S` of a subset `S : Set L` is an *irredundant meet* if removing any element
`s ∈ S` strictly changes the infimum: `sInf (S \ {s}) ≠ sInf S`. -/
def IsIrredundantInf (S : Set L) : Prop := ∀ s ∈ S, sInf (S \ {s}) ≠ sInf S

theorem isIrredundantInf_def (S : Set L) :
    IsIrredundantInf S = ∀ s ∈ S, sInf (S \ {s}) ≠ sInf S := by rfl

@[simp, grind =] theorem isIrredundantInf_iff {S : Set L} :
    IsIrredundantInf S ↔ ∀ s ∈ S, sInf (S \ {s}) ≠ sInf S := by rfl

/-- `IsIrredundantInf S` holds if and only if no `s ∈ S` lies above `sInf (S \ {s})`. -/
theorem isIrredundantInf_iff_forall_not_sInf_sdiff_le {S : Set L} :
    IsIrredundantInf S ↔ ∀ s ∈ S, ¬ sInf (S \ {s}) ≤ s := by
  rw [isIrredundantInf_iff]
  refine forall₂_congr fun s hs ↦ ?_
  have hins : insert s (S \ {s}) = S := Set.insert_sdiff_self_of_mem hs
  have hinf : sInf S = s ⊓ sInf (S \ {s}) := by nth_rw 1 [← hins]; exact sInf_insert
  rw [hinf, ne_eq, ← not_iff_not, not_not, not_not, eq_comm, inf_eq_right]

/-- A subset `X : Set L` is a `BMax`-set if and only if `Order.maxElems X` has irredundant meet. -/
theorem isBMax_iff_isIrredundantInf_maxElems {X : Set L} :
    IsBMax X ↔ IsIrredundantInf (maxElems X) := by
  rw [isBMax_def, isIrredundantInf_iff_forall_not_sInf_sdiff_le]
  exact forall₂_congr fun q hq ↦ ⟨fun h ↦ (mem_barelyMaxElems_iff.mp h).2,
    fun h ↦ mem_barelyMaxElems_iff.mpr ⟨hq, h⟩⟩

/-- A subset `X : Set L` is an `AMin`-set if and only if `Order.minElems X` has irredundant meet. -/
theorem isAMin_iff_isIrredundantInf_minElems {X : Set L} :
    IsAMin X ↔ IsIrredundantInf (minElems X) := by
  rw [isAMin_def, isIrredundantInf_iff_forall_not_sInf_sdiff_le]
  exact forall₂_congr fun q hq ↦ ⟨fun h ↦ (mem_absMinElems_iff.mp h).2,
    fun h ↦ mem_absMinElems_iff.mpr ⟨hq, h⟩⟩

end IrredundantInf

section MaxAndMinDiscrete

variable {L : Type*} [CompleteLattice L]

private lemma maxElems_maxElems (X : Set L) : maxElems (maxElems X) = maxElems X :=
  Subset.antisymm (maxElems_subset _) fun _ hm ↦
    mem_maxElems_iff.mpr ⟨hm, fun x hx hmx ↦ (mem_maxElems_iff.mp hm).2 x
      (mem_maxElems_iff.mp hx).1 hmx⟩

private lemma maxElems_minElems (X : Set L) : maxElems (minElems X) = minElems X :=
  Subset.antisymm (maxElems_subset _) fun m hm ↦
    mem_maxElems_iff.mpr ⟨hm, fun _ hx hmx ↦
      ((mem_minElems_iff.mp hx).2 m (mem_minElems_iff.mp hm).1 hmx).symm⟩

/-- For any `X`-top lattice, `Order.XTop (Order.maxElems X)` is a $T_1$-space. -/
scoped instance instT1SpaceMaxElems (X : Set L) [IsXTop L X] : T1Space (XTop (maxElems X)) :=
  (t1Space_iff_krullDim_nonpos (maxElems X)).mpr
    (krullDim_nonpos_iff_eq_maxElems.mpr (maxElems_maxElems X).symm)

/-- For any `X`-top lattice, `Order.XTop (Order.minElems X)` is a $T_1$-space. -/
scoped instance instT1SpaceMinElems (X : Set L) [IsXTop L X] : T1Space (XTop (minElems X)) :=
  (t1Space_iff_krullDim_nonpos (minElems X)).mpr
    (krullDim_nonpos_iff_eq_maxElems.mpr (maxElems_minElems X).symm)

/-- Three-way characterization of `Order.IsBMax X`: `Order.IsBMax X`, irredundancy of the meet of
`Order.maxElems X`, and discreteness of `Order.XTop (Order.maxElems X)` are equivalent. -/
theorem isBMax_tfae (X : Set L) [IsXTop L X] :
    List.TFAE [IsBMax X, IsIrredundantInf (maxElems X),
      DiscreteTopology (XTop (maxElems X))] := by
  have hd := (discreteTopology_tfae (maxElems X)).out 1 6 rfl rfl
  tfae_have 1 ↔ 2 := isBMax_iff_isIrredundantInf_maxElems
  tfae_have 3 ↔ 2 := by
    refine hd.trans ((and_iff_right (inferInstance : T1Space (XTop (maxElems X)))).trans ?_)
    rw [isBMax_iff_isIrredundantInf_maxElems, maxElems_maxElems]
  tfae_finish

/-- When `Set.univ \ {⊤}` is `X`-coatomic and `L` has a finitely joinable top element,
`Order.IsBMax X`, `IsIrredundantInf (Order.maxElems X)`,
`DiscreteTopology (Order.XTop (Order.maxElems X))`, and `(Order.maxElems X).Finite` are all
equivalent. -/
theorem isBMax_tfae_of_isXCoatomic {X : Set L} [IsXTop L X]
    (hcoat : IsXCoatomic X (Set.univ \ {⊤})) (hfinj : IsFinitelyJoinableTop L) :
    List.TFAE [IsBMax X, IsIrredundantInf (maxElems X),
      DiscreteTopology (XTop (maxElems X)), (maxElems X).Finite] := by
  have hb := isBMax_tfae X
  tfae_have 1 ↔ 2 := hb.out 1 2
  tfae_have 2 ↔ 3 := hb.out 2 3
  tfae_have 4 → 1 := IsXTop.isBMax_of_finite_maxElems
  tfae_have 3 → 4 := fun hdisc ↦ by
    have hopen : ∀ m : XTop (maxElems X), ∃ a : L, ({m} : Set (XTop (maxElems X))) =
        basicOpen (maxElems X) a := fun m ↦
      isOpen_iff_exists_basicOpen.mp (discreteTopology_iff_isOpen_singleton.mp hdisc m)
    choose a ha using hopen
    have htop : sSup (Set.range a) = ⊤ := by
      by_contra hne
      obtain ⟨m₀, hm₀, hle⟩ := hcoat (sSup (Set.range a)) ⟨Set.mem_univ _, hne⟩
      let m : XTop (maxElems X) := ⟨m₀, hm₀⟩
      have hm_in : m ∈ basicOpen (maxElems X) (a m) := ha m ▸ Set.mem_singleton m
      exact mem_basicOpen_iff.mp hm_in ((le_sSup (Set.mem_range_self m)).trans hle)
    obtain ⟨F, hFsub, hFsup⟩ := hfinj (Set.range a) htop
    choose g hg using fun b : F ↦ hFsub b.2
    have hsurj : ∀ m : XTop (maxElems X), ∃ b : F, g b = m := by
      intro m
      have hm_ne_top : m.val ≠ ⊤ :=
        fun ht ↦ IsXTop.top_notMem (X := X) (ht ▸ (mem_maxElems_iff.mp m.mem).1)
      have hnot_all : ¬ ∀ b ∈ F, b ≤ m.val := fun hall ↦ by
        have htop_le : (⊤ : L) ≤ m.val := by rw [← hFsup, Finset.sup_le_iff]; exact hall
        exact hm_ne_top (top_unique htop_le)
      push Not at hnot_all
      obtain ⟨b, hbF, hnb⟩ := hnot_all
      have hm_mem : m ∈ ({g ⟨b, hbF⟩} : Set (XTop (maxElems X))) := by
        rw [ha (g ⟨b, hbF⟩), mem_basicOpen_iff, hg ⟨b, hbF⟩]; exact hnb
      exact ⟨⟨b, hbF⟩, (Set.mem_singleton_iff.mp hm_mem).symm⟩
    have : Finite F := Finset.finite_toSet F
    have hfinXTop : Finite (XTop (maxElems X)) := Finite.of_surjective g hsurj
    exact Set.finite_coe_iff.mpr ((orderIsoSubtype (maxElems X)).toEquiv.finite_iff.mp hfinXTop)
  tfae_finish

/-- Three-way characterization of `Order.IsAMin X`: `Order.IsAMin X`, discreteness of
`Order.XTop (Order.minElems X)`, and irredundancy of the meet of `Order.minElems X` are
equivalent. -/
theorem isAMin_tfae (X : Set L) [IsXTop L X] :
    List.TFAE [IsAMin X, DiscreteTopology (XTop (minElems X)), IsIrredundantInf (minElems X)] := by
  have hd := (discreteTopology_tfae (minElems X)).out 1 6 rfl rfl
  tfae_have 1 ↔ 3 := isAMin_iff_isIrredundantInf_minElems
  tfae_have 2 ↔ 3 := by
    refine hd.trans ((and_iff_right (inferInstance : T1Space (XTop (minElems X)))).trans ?_)
    rw [isBMax_iff_isIrredundantInf_maxElems, maxElems_minElems]
  tfae_finish

/-- If `X` is atomic (`Order.IsXAtomic X X`), then `sInf X = sInf (Order.minElems X)`. -/
theorem sInf_eq_sInf_minElems_of_isXAtomic {X : Set L} (hatom : IsXAtomic X X) :
    sInf X = sInf (minElems X) := by
  refine le_antisymm (sInf_le_sInf (minElems_subset X)) (le_sInf fun x hx ↦ ?_)
  obtain ⟨m, hm, hmx⟩ := hatom x hx
  exact (sInf_le hm).trans hmx

/-- Under `Order.IsXAtomic X X`, `Order.IsAMin X`,
`DiscreteTopology (Order.XTop (Order.minElems X))`, `IsIrredundantInf (Order.minElems X)`, and
`sInf X = sInf (Order.minElems X) ∧ IsIrredundantInf (Order.minElems X)` are equivalent. -/
theorem isAMin_tfae_of_isXAtomic {X : Set L} [IsXTop L X] (hatom : IsXAtomic X X) :
    List.TFAE [IsAMin X, DiscreteTopology (XTop (minElems X)), IsIrredundantInf (minElems X),
      sInf X = sInf (minElems X) ∧ IsIrredundantInf (minElems X)] := by
  have ha := isAMin_tfae X
  tfae_have 1 ↔ 2 := ha.out 1 2
  tfae_have 2 ↔ 3 := ha.out 2 3
  tfae_have 3 ↔ 4 := (and_iff_right (sInf_eq_sInf_minElems_of_isXAtomic hatom)).symm
  tfae_finish

/-- On a finite `Order.XTop X` space, $T_1$, $R_0$, $R_1$, $T_2$, and `DiscreteTopology` are all
equivalent. -/
theorem finite_separation_tfae (X : Set L) [IsXTop L X] :
    List.TFAE [Finite (XTop X) ∧ DiscreteTopology (XTop X), Finite (XTop X) ∧ T1Space (XTop X),
      Finite (XTop X) ∧ R0Space (XTop X), Finite (XTop X) ∧ R1Space (XTop X),
      Finite (XTop X) ∧ T2Space (XTop X)] := by
  tfae_have 1 → 5 := fun ⟨hf, hd⟩ ↦ ⟨hf, @DiscreteTopology.toT2Space _ _ hd⟩
  tfae_have 5 ↔ 4 := and_congr_right' ((t2Space_tfae X).out 1 2)
  tfae_have 5 → 2 := fun ⟨hf, ht2⟩ ↦ ⟨hf, @T2Space.t1Space _ _ ht2⟩
  tfae_have 2 ↔ 3 := and_congr_right' ((t1Space_tfae X).out 1 2)
  tfae_have 2 → 1 := fun ⟨hf, ht1⟩ ↦ by
    have : Finite (XTop X) := hf
    have : T1Space (XTop X) := ht1
    refine ⟨hf, discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_⟩
    rw [← isClosed_compl_iff]
    exact ({x}ᶜ : Set (XTop X)).toFinite.isClosed
  tfae_finish

/-- **Eight-way characterization of spectral/compact discrete `Order.XTop X` spaces**: spectral +
discrete, compact + discrete, finite + discrete, finite + $T_1$, finite `maxElems` + $T_1$ /
zero-dimensional, and finite `minElems` + $T_1$ / zero-dimensional are all equivalent. -/
theorem spectralSpace_and_discreteTopology_tfae (X : Set L) [IsXTop L X] :
    List.TFAE [SpectralSpace (XTop X) ∧ DiscreteTopology (XTop X),
      CompactSpace (XTop X) ∧ DiscreteTopology (XTop X),
      Finite (XTop X) ∧ DiscreteTopology (XTop X),
      Finite (XTop X) ∧ T1Space (XTop X),
      (maxElems X).Finite ∧ T1Space (XTop X),
      (maxElems X).Finite ∧ Order.krullDim (XTop X) ≤ 0,
      (minElems X).Finite ∧ T1Space (XTop X),
      (minElems X).Finite ∧ Order.krullDim (XTop X) ≤ 0] := by
  have hfin_iff : Finite (XTop X) ↔ X.Finite :=
    (orderIsoSubtype X).toEquiv.finite_iff.trans Set.finite_coe_iff.symm
  tfae_have 1 → 2 := fun ⟨hsp, hd⟩ ↦ ⟨hsp.toCompactSpace, hd⟩
  tfae_have 2 → 3 := fun ⟨hc, hd⟩ ↦ ⟨@finite_of_compact_of_discrete _ _ hc hd, hd⟩
  tfae_have 3 → 1 := fun ⟨hf, hd⟩ ↦ by
    have : Finite (XTop X) := hf
    exact ⟨Finite.spectralSpace, hd⟩
  tfae_have 3 ↔ 4 := (finite_separation_tfae X).out 1 2
  tfae_have 4 ↔ 5 := by
    refine ⟨fun ⟨hf, ht1⟩ ↦ ⟨(hfin_iff.mp hf).subset (maxElems_subset X), ht1⟩,
      fun ⟨hmax, ht1⟩ ↦ ?_⟩
    have hEq : X = maxElems X :=
      krullDim_nonpos_iff_eq_maxElems.mp ((t1Space_iff_krullDim_nonpos X).mp ht1)
    exact ⟨hfin_iff.mpr (hEq.symm ▸ hmax), ht1⟩
  tfae_have 5 ↔ 6 := and_congr_right' (t1Space_iff_krullDim_nonpos X)
  tfae_have 4 ↔ 7 := by
    refine ⟨fun ⟨hf, ht1⟩ ↦ ⟨(hfin_iff.mp hf).subset (minElems_subset X), ht1⟩,
      fun ⟨hmin, ht1⟩ ↦ ?_⟩
    have hEq : minElems X = X :=
      krullDim_nonpos_iff_minElems_eq.mp ((t1Space_iff_krullDim_nonpos X).mp ht1)
    exact ⟨hfin_iff.mpr (hEq ▸ hmin), ht1⟩
  tfae_have 7 ↔ 8 := and_congr_right' (t1Space_iff_krullDim_nonpos X)
  tfae_finish

/-- If `Order.XTop X` is both spectral and Noetherian, then `Order.minElems X` is finite. -/
theorem finite_minElems_of_spectralSpace_of_noetherianSpace
    (X : Set L) [IsXTop L X] [SpectralSpace (XTop X)] [NoetherianSpace (XTop X)] :
    (minElems X).Finite :=
  finite_minElems_of_noetherianSpace X fun _ ha hsi ↦
    mem_of_isStronglyIrredIn_of_spectralSpace X ha hsi

end MaxAndMinDiscrete

end Papers.arxiv_2510_22355
