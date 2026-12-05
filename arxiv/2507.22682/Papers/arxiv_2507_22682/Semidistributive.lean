module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Adaricheva, A. Mata, S. Silberger, A.
   Zamojska-Dzienio, "Conjecture on Maximal Sublattices of Finite Semidistributive Lattices and
   Beyond", arXiv:2507.22682 (v3), https://arxiv.org/abs/2507.22682, DOI:
   https://doi.org/10.46298/dmtcs.16374. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22682.JoinSemidistributive

import Mathlib.Data.Fintype.Order

/-!
# Maximal Sublattices of Semidistributive Lattices

Formalization of Section 5 and the `Hypothesis2SDJoin → Hypothesis1` implication from
`arXiv:2507.22682v3`:
1. `atomandcoatom` (Theorem 5.1): if the complement of a maximal sublattice of a finite `SD`
   lattice has a greatest/least element or contains an atom/coatom, it is an interval.
2. `chain4` (Lemma 5.2): complement of `[x, y]` is a sublattice when `w ≤ x`, `y ≤ z` with `x`
   canonical joinand of `z` and `y` canonical meetand of `w`.
3. `sclinear` (Corollary 5.3): spiraling-out strict canonical chains force `complSet M = [x, y]`.
4. `OverTbridge` (Lemma 5.4) and its dual `underTbridge`: canonical-meet/join bridges across an
   element `t` comparable to `complSet S ∩ [x, u₂]`.
5. `onecomparable` (Theorem 5.5) and `onelgstorsmlst` (Corollary 5.6): if some `a ∈ complSet M`
   compares with every element of `complSet M` (in particular, if `complSet M` has a greatest or
   least element), then `complSet M` is an interval.
6. `hypothesis2SDJoin_implies_hypothesis1`: `Hypothesis2SDJoin → Hypothesis1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_22682

/-! ### 1. Extremal Elements, Atoms, and Coatoms (`atomandcoatom`) -/

section AtomAndCoatom

/-- Bounded-lattice form of Theorem `atomandcoatom`: if the complement of a maximal sublattice `M`
of a finite semidistributive lattice has a greatest or least element, or contains an atom or
coatom, then `complSet M` is an interval. -/
theorem isInterval_complSet_of_hasGreatest_or_hasLeast_or_atom_or_coatom {L : Type*} [Lattice L]
    [BoundedOrder L] [Finite L] [Lattice.IsSemidistributive L] {M : Sublattice L}
    (hM : IsMaximalSublattice M)
    (h : (∃ a, IsGreatest (complSet M) a) ∨ (∃ a, IsLeast (complSet M) a) ∨
      (∃ a, IsAtom a ∧ a ∈ complSet M) ∨ (∃ a, IsCoatom a ∧ a ∈ complSet M)) :
    IsInterval (complSet M) := by
  rcases h with ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha, haC⟩ | ⟨a, ha, haC⟩
  · exact isInterval_complSet_of_isGreatest hM ha
  · exact isInterval_complSet_of_isLeast hM ha
  · exact isInterval_complSet_of_isAtom hM ha haC
  · exact isInterval_complSet_of_isCoatom hM ha haC

/-- Theorem `atomandcoatom` without `[BoundedOrder L]`: in a finite semidistributive lattice, if
the complement of a maximal sublattice `M` has a greatest or least element, or contains an atom
(`∃ b, IsMin b ∧ b ⋖ a`) or coatom (`∃ t, IsMax t ∧ a ⋖ t`), then `complSet M` is an interval. -/
theorem atomandcoatom {L : Type*} [Lattice L] [Finite L] [Lattice.IsSemidistributive L]
    {M : Sublattice L} (hM : IsMaximalSublattice M)
    (h : (∃ a, IsGreatest (complSet M) a) ∨ (∃ a, IsLeast (complSet M) a) ∨
      (∃ b a : L, IsMin b ∧ b ⋖ a ∧ a ∈ complSet M) ∨
      (∃ a t : L, IsMax t ∧ a ⋖ t ∧ a ∈ complSet M)) :
    IsInterval (complSet M) := by
  obtain ⟨x₀, _⟩ := hM.complSet_nonempty
  let _ : Nonempty L := ⟨x₀⟩
  let _ : Fintype L := Fintype.ofFinite L
  let _ : BoundedOrder L := Fintype.toBoundedOrder L
  refine isInterval_complSet_of_hasGreatest_or_hasLeast_or_atom_or_coatom hM ?_
  rcases h with h1 | h2 | ⟨b, a, hb, hcov, haC⟩ | ⟨a, t, ht, hcov, haC⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · refine Or.inr (Or.inr (Or.inl ⟨a, ?_, haC⟩))
    have hbeq : b = ⊥ := le_antisymm (hb bot_le) bot_le
    refine ⟨hbeq ▸ hcov.lt.ne', fun c hca ↦ ?_⟩
    by_contra hne
    exact hcov.2 (hbeq ▸ bot_lt_iff_ne_bot.mpr hne) hca
  · refine Or.inr (Or.inr (Or.inr ⟨a, ?_, haC⟩))
    have hteq : t = ⊤ := le_antisymm le_top (ht le_top)
    refine ⟨hteq ▸ hcov.lt.ne, fun c hac ↦ ?_⟩
    by_contra hne
    exact hcov.2 hac (hteq ▸ lt_top_iff_ne_top.mpr hne)

end AtomAndCoatom

/-! ### 2. Interval-Complement Sublattices (`chain4` and `sclinear`) -/

section Chain4AndSCLinear

/-- Join-closure half of Lemma `chain4`: if `y ≤ z` and `x` is a canonical joinand of `z`, then
`(Set.Icc x y)ᶜ` is closed under join. -/
theorem supClosed_compl_Icc_of_canonicalJoin {L : Type*} [Lattice L] {x y z : L} (hyz : y ≤ z)
    (hx : ∃ J : Finset L, Lattice.IsCanonicalJoin z J ∧ x ∈ J) :
    SupClosed ((Set.Icc x y)ᶜ : Set L) := by
  classical
  obtain ⟨J, hJ, hxJ⟩ := hx
  obtain ⟨hJne, hJsup, hJanti, hJref⟩ := (Lattice.isCanonicalJoin_def z J).mp hJ
  intro m₁ hm₁ m₂ hm₂ hm₁₂
  have hm₁y : m₁ ≤ y := le_sup_left.trans hm₁₂.2
  have hm₂y : m₂ ≤ y := le_sup_right.trans hm₁₂.2
  have hnx₁ : ¬ x ≤ m₁ := fun hle ↦ hm₁ ⟨hle, hm₁y⟩
  have hnx₂ : ¬ x ≤ m₂ := fun hle ↦ hm₂ ⟨hle, hm₂y⟩
  by_cases hemp : (J.erase x).Nonempty
  · let b : L := (J.erase x).sup' hemp id
    have hxb : x ⊔ b = z := by
      rw [← hJsup]
      refine le_antisymm (sup_le (Finset.le_sup' id hxJ)
        (Finset.sup'_le hemp id fun j hj ↦ Finset.le_sup' id (Finset.erase_subset x J hj)))
        (Finset.sup'_le hJne id fun j hj ↦ ?_)
      by_cases hjx : j = x
      · exact hjx ▸ le_sup_left
      · exact (Finset.le_sup' id (Finset.mem_erase.mpr ⟨hjx, hj⟩)).trans le_sup_right
    have hbz : b ≤ z := hxb ▸ le_sup_right
    let B : Finset L := insert m₁ (insert m₂ (J.erase x))
    have hB : B.Nonempty := ⟨m₁, Finset.mem_insert_self _ _⟩
    have hBsup : B.sup' hB id = z := by
      have hsup_eq : B.sup' hB id = (m₁ ⊔ m₂) ⊔ b := by
        dsimp [B]
        rw [Finset.sup'_insert (Finset.insert_nonempty m₂ (J.erase x)),
          Finset.sup'_insert hemp, id_eq, id_eq, sup_assoc]
      rw [hsup_eq]
      exact le_antisymm (sup_le (hm₁₂.2.trans hyz) hbz)
        (hxb ▸ sup_le (hm₁₂.1.trans le_sup_left) le_sup_right)
    obtain ⟨u, huB, hxu⟩ := hJref B hB hBsup x hxJ
    simp only [B, Finset.mem_insert, Finset.mem_erase] at huB
    rcases huB with rfl | rfl | ⟨hne, huJ⟩
    · exact hnx₁ hxu
    · exact hnx₂ hxu
    · exact hJanti hxJ huJ hne.symm hxu
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hJsing : J = {x} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hJne, fun j hj ↦ by
      by_contra hjx
      exact Finset.notMem_empty j (hemp ▸ Finset.mem_erase.mpr ⟨hjx, hj⟩)⟩
    have hzx : z = x := le_antisymm
      (hJsup ▸ Finset.sup'_le hJne id fun j hj ↦ by
        rw [hJsing, Finset.mem_singleton] at hj; exact hj.le)
      (hJsup ▸ Finset.le_sup' id hxJ)
    let B : Finset L := {m₁, m₂}
    have hB : B.Nonempty := Finset.insert_nonempty m₁ {m₂}
    have hBsup : B.sup' hB id = z := by
      have hm_eq : m₁ ⊔ m₂ = z := le_antisymm (hm₁₂.2.trans hyz) (hzx.symm ▸ hm₁₂.1)
      simpa [B] using hm_eq
    obtain ⟨u, huB, hxu⟩ := hJref B hB hBsup x hxJ
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at huB
    rcases huB with rfl | rfl
    · exact hnx₁ hxu
    · exact hnx₂ hxu

/-- Meet-closure half of Lemma `chain4`: if `w ≤ x` and `y` is a canonical meetand of `w`, then
`(Set.Icc x y)ᶜ` is closed under meet. -/
theorem infClosed_compl_Icc_of_canonicalMeet {L : Type*} [Lattice L] {w x y : L} (hwx : w ≤ x)
    (hy : ∃ M : Finset L, Lattice.IsCanonicalMeet w M ∧ y ∈ M) :
    InfClosed ((Set.Icc x y)ᶜ : Set L) := by
  obtain ⟨M, hM, hyM⟩ := hy
  have hsup := supClosed_compl_Icc_of_canonicalJoin (L := Lᵒᵈ)
    (x := OrderDual.toDual y) (y := OrderDual.toDual x) (z := OrderDual.toDual w) hwx
    ⟨M.map OrderDual.toDual.toEmbedding,
      (isCanonicalMeet_iff_isCanonicalJoin_toDual w M).mp hM,
      Finset.mem_map_of_mem _ hyM⟩
  intro m₁ hm₁ m₂ hm₂ hm₁₂
  have hm₁' : OrderDual.toDual m₁ ∈ (Set.Icc (OrderDual.toDual y) (OrderDual.toDual x))ᶜ :=
    fun h ↦ hm₁ ⟨h.2, h.1⟩
  have hm₂' : OrderDual.toDual m₂ ∈ (Set.Icc (OrderDual.toDual y) (OrderDual.toDual x))ᶜ :=
    fun h ↦ hm₂ ⟨h.2, h.1⟩
  exact hsup hm₁' hm₂' ⟨hm₁₂.2, hm₁₂.1⟩

/-- Lemma `chain4`: if `w ≤ x`, `y ≤ z`, `x` is a canonical joinand of `z`, and `y` is a canonical
meetand of `w`, then `(Set.Icc x y)ᶜ` is a sublattice of `L`. (Strengthened by omitting redundant
finiteness, semidistributivity, and `x ≤ y` assumptions.) -/
theorem isSublattice_compl_Icc_of_canonical {L : Type*} [Lattice L] {w x y z : L} (hwx : w ≤ x)
    (hyz : y ≤ z) (hx : ∃ J : Finset L, Lattice.IsCanonicalJoin z J ∧ x ∈ J)
    (hy : ∃ M : Finset L, Lattice.IsCanonicalMeet w M ∧ y ∈ M) :
    IsSublattice ((Set.Icc x y)ᶜ : Set L) :=
  ⟨supClosed_compl_Icc_of_canonicalJoin hyz hx, infClosed_compl_Icc_of_canonicalMeet hwx hy⟩

/-- Corollary `sclinear` (strict canonical joinand form): if `w ≤ x ≤ y ≤ z`, `x` is a strict
canonical joinand of `z` with respect to `complSet M`, and `y` is a canonical meetand of `w`, then
`y = z` and `complSet M = Set.Icc x y`. -/
theorem eq_and_complSet_eq_Icc_of_scj {L : Type*} [Lattice L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) {w x y z : L} (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hx : IsStrictCanonicalJoinand M x z)
    (hy : ∃ M_set : Finset L, Lattice.IsCanonicalMeet w M_set ∧ y ∈ M_set) :
    y = z ∧ complSet M = Set.Icc x y := by
  obtain ⟨-, hxJ, hxIcc⟩ := (isStrictCanonicalJoinand_iff M x z).mp hx
  let S : Sublattice L := Sublattice.ofIsSublattice ((Set.Icc x y)ᶜ : Set L)
    (isSublattice_compl_Icc_of_canonical hwx hyz hxJ hy)
  have hMS : M ≤ S := fun m hm hmI ↦
    (mem_complSet_iff M m).mp (hxIcc ⟨hmI.1, hmI.2.trans hyz⟩) hm
  have hS_ne_top : S ≠ ⊤ := fun htop ↦
    (SetLike.ext_iff.mp htop x).mpr (Sublattice.mem_top x) ⟨le_rfl, hxy⟩
  have heq : M = S := (isMaximalSublattice_iff_forall_eq M).mp hM |>.2 S hS_ne_top hMS
  have hC : complSet M = Set.Icc x y := by
    rw [complSet_def, heq]
    exact compl_compl (Set.Icc x y)
  have hzC : z ∈ complSet M := hxIcc ⟨hxy.trans hyz, le_rfl⟩
  rw [hC] at hzC
  exact ⟨le_antisymm hyz hzC.2, hC⟩

/-- Interval conclusion of Corollary `sclinear` (strict canonical joinand form). -/
theorem isInterval_complSet_of_scj {L : Type*} [Lattice L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) {w x y z : L} (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hx : IsStrictCanonicalJoinand M x z)
    (hy : ∃ M_set : Finset L, Lattice.IsCanonicalMeet w M_set ∧ y ∈ M_set) :
    IsInterval (complSet M) :=
  (isInterval_iff (complSet M)).mpr
    ⟨x, y, hxy, (eq_and_complSet_eq_Icc_of_scj hM hwx hxy hyz hx hy).2⟩

/-- Corollary `sclinear` (dual strict canonical meetand form): if `w ≤ x ≤ y ≤ z`, `x` is a
canonical joinand of `z`, and `y` is a strict canonical meetand of `w` with respect to
`complSet M`, then `w = x` and `complSet M = Set.Icc x y`. -/
theorem eq_and_complSet_eq_Icc_of_scm {L : Type*} [Lattice L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) {w x y z : L} (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hx : ∃ J : Finset L, Lattice.IsCanonicalJoin z J ∧ x ∈ J)
    (hy : IsStrictCanonicalMeetand M y w) :
    w = x ∧ complSet M = Set.Icc x y := by
  obtain ⟨-, hyM, hyIcc⟩ := (isStrictCanonicalMeetand_iff M y w).mp hy
  let S : Sublattice L := Sublattice.ofIsSublattice ((Set.Icc x y)ᶜ : Set L)
    (isSublattice_compl_Icc_of_canonical hwx hyz hx hyM)
  have hMS : M ≤ S := fun m hm hmI ↦
    (mem_complSet_iff M m).mp (hyIcc ⟨hwx.trans hmI.1, hmI.2⟩) hm
  have hS_ne_top : S ≠ ⊤ := fun htop ↦
    (SetLike.ext_iff.mp htop x).mpr (Sublattice.mem_top x) ⟨le_rfl, hxy⟩
  have heq : M = S := (isMaximalSublattice_iff_forall_eq M).mp hM |>.2 S hS_ne_top hMS
  have hC : complSet M = Set.Icc x y := by
    rw [complSet_def, heq]
    exact compl_compl (Set.Icc x y)
  have hwC : w ∈ complSet M := hyIcc ⟨le_rfl, hwx.trans hxy⟩
  rw [hC] at hwC
  exact ⟨le_antisymm hwx hwC.1, hC⟩

/-- Interval conclusion of Corollary `sclinear` (dual strict canonical meetand form). -/
theorem isInterval_complSet_of_scm {L : Type*} [Lattice L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) {w x y z : L} (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hx : ∃ J : Finset L, Lattice.IsCanonicalJoin z J ∧ x ∈ J)
    (hy : IsStrictCanonicalMeetand M y w) :
    IsInterval (complSet M) :=
  (isInterval_iff (complSet M)).mpr
    ⟨x, y, hxy, (eq_and_complSet_eq_Icc_of_scm hM hwx hxy hyz hx hy).2⟩

end Chain4AndSCLinear

/-! ### 3. Over- and Under-Bridge Lemmas (`OverTbridge` and `underTbridge`) -/

section Bridges

/-- Lemma `OverTbridge`: if `t` compares with every element of `complSet S ∩ Set.Icc x u₂`,
`x < t ≤ u₁`, `t ≤ u₂`, `¬ u₂ ≤ u₁`, and `u₁` is a canonical meetand of `x`, then
`Set.Icc x u₂ ∩ (S : Set L)` is nonempty. (Strengthened by omitting redundant `complSet S`
membership, finiteness, and semidistributivity hypotheses.) -/
theorem exists_mem_Icc_inter_of_canonicalMeet {L : Type*} [Lattice L] (S : Sublattice L)
    {u₁ u₂ t x : L} (hcomp : ∀ c ∈ complSet S ∩ Set.Icc x u₂, t ≤ c ∨ c ≤ t)
    (hxt : x < t) (htu₁ : t ≤ u₁) (htu₂ : t ≤ u₂) (hnu : ¬ u₂ ≤ u₁)
    (hm : ∃ M_set : Finset L, Lattice.IsCanonicalMeet x M_set ∧ u₁ ∈ M_set) :
    (Set.Icc x u₂ ∩ (S : Set L)).Nonempty := by
  classical
  obtain ⟨M_set, hM, hu₁M⟩ := hm
  obtain ⟨hMne, hMinf, hManti, hMref⟩ := (Lattice.isCanonicalMeet_def x M_set).mp hM
  have hne : (M_set.erase u₁).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hMsing : M_set = {u₁} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨hMne, fun m hm ↦ by
        by_contra hmu₁
        exact Finset.notMem_empty m (hemp ▸ Finset.mem_erase.mpr ⟨hmu₁, hm⟩)⟩
    have hxu₁ : x = u₁ := le_antisymm (hMinf ▸ Finset.inf'_le id hu₁M)
      (hMinf ▸ Finset.le_inf' hMne id fun m hm ↦ by
        rw [hMsing, Finset.mem_singleton] at hm; exact hm.symm.le)
    exact (hxt.trans_le htu₁).ne hxu₁
  let b : L := (M_set.erase u₁).inf' hne id
  have hx_eq : u₁ ⊓ b = x := by
    rw [← hMinf]
    refine le_antisymm (Finset.le_inf' hMne id fun m hm ↦ ?_)
      (le_inf (Finset.inf'_le id hu₁M)
        (Finset.le_inf' hne id fun m hm ↦ Finset.inf'_le id (Finset.erase_subset u₁ M_set hm)))
    by_cases hmu₁ : m = u₁
    · exact hmu₁ ▸ inf_le_left
    · exact inf_le_right.trans (Finset.inf'_le id (Finset.mem_erase.mpr ⟨hmu₁, hm⟩))
  have hxb : x ≤ b := hx_eq ▸ inf_le_right
  let s : L := u₂ ⊓ b
  have hxs : x ≤ s := le_inf (hxt.le.trans htu₂) hxb
  have hsI : s ∈ Set.Icc x u₂ := ⟨hxs, inf_le_left⟩
  have hs_ne : s ≠ x := by
    intro hsx
    let B : Finset L := insert u₂ (M_set.erase u₁)
    have hB : B.Nonempty := ⟨u₂, Finset.mem_insert_self _ _⟩
    have hBinf : B.inf' hB id = x := by
      dsimp [B]
      rw [Finset.inf'_insert hne, id_eq]
      exact hsx
    obtain ⟨v, hvB, hvu₁⟩ := hMref B hB hBinf u₁ hu₁M
    simp only [B, Finset.mem_insert, Finset.mem_erase] at hvB
    rcases hvB with rfl | ⟨hne', hvM⟩
    · exact hnu hvu₁
    · exact hManti hvM hu₁M hne' hvu₁
  have hx_lt_s : x < s := lt_of_le_of_ne hxs hs_ne.symm
  refine ⟨s, hsI, ?_⟩
  by_contra hsS
  rcases hcomp s ⟨(mem_complSet_iff S s).mpr hsS, hsI⟩ with hts | hst
  · have htx_le : t ≤ x := hx_eq ▸ le_inf htu₁ (hts.trans inf_le_right)
    exact hxt.not_ge htx_le
  · have hsx_le : s ≤ x := hx_eq ▸ le_inf (hst.trans htu₁) inf_le_right
    exact hx_lt_s.not_ge hsx_le

/-- Particular consequence of Lemma `OverTbridge`: `x` cannot be a strict canonical joinand of
`u₂`, and `u₂` cannot be a strict canonical meetand of `x`. -/
theorem not_scj_and_not_scm_of_overTbridge {L : Type*} [Lattice L] {S : Sublattice L}
    {u₁ u₂ t x : L} (hcomp : ∀ c ∈ complSet S ∩ Set.Icc x u₂, t ≤ c ∨ c ≤ t)
    (hxt : x < t) (htu₁ : t ≤ u₁) (htu₂ : t ≤ u₂) (hnu : ¬ u₂ ≤ u₁)
    (hm : ∃ M_set : Finset L, Lattice.IsCanonicalMeet x M_set ∧ u₁ ∈ M_set) :
    ¬ IsStrictCanonicalJoinand S x u₂ ∧ ¬ IsStrictCanonicalMeetand S u₂ x := by
  obtain ⟨s, hsI, hsS⟩ := exists_mem_Icc_inter_of_canonicalMeet S hcomp hxt htu₁ htu₂ hnu hm
  exact ⟨fun hscj ↦ (mem_complSet_iff S s).mp
      (((isStrictCanonicalJoinand_iff S x u₂).mp hscj).2.2 hsI) hsS,
    fun hscm ↦ (mem_complSet_iff S s).mp
      (((isStrictCanonicalMeetand_iff S u₂ x).mp hscm).2.2 hsI) hsS⟩

/-- Dual of Lemma `OverTbridge` (`underTbridge`): if `t` compares with every element of
`complSet S ∩ Set.Icc u₂ x`, `u₁ ≤ t`, `u₂ ≤ t`, `t < x`, `¬ u₁ ≤ u₂`, and `u₁` is a canonical
joinand of `x`, then `Set.Icc u₂ x ∩ (S : Set L)` is nonempty. -/
theorem exists_mem_Icc_inter_of_canonicalJoin {L : Type*} [Lattice L] (S : Sublattice L)
    {u₁ u₂ t x : L} (hcomp : ∀ c ∈ complSet S ∩ Set.Icc u₂ x, t ≤ c ∨ c ≤ t)
    (htx : t < x) (hu₁t : u₁ ≤ t) (hu₂t : u₂ ≤ t) (hnu : ¬ u₁ ≤ u₂)
    (hj : ∃ J : Finset L, Lattice.IsCanonicalJoin x J ∧ u₁ ∈ J) :
    (Set.Icc u₂ x ∩ (S : Set L)).Nonempty := by
  classical
  obtain ⟨J, hJ, hu₁J⟩ := hj
  obtain ⟨hJne, hJsup, hJanti, hJref⟩ := (Lattice.isCanonicalJoin_def x J).mp hJ
  have hne : (J.erase u₁).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hJsing : J = {u₁} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨hJne, fun j hj' ↦ by
        by_contra hju₁
        exact Finset.notMem_empty j (hemp ▸ Finset.mem_erase.mpr ⟨hju₁, hj'⟩)⟩
    have hxu₁ : x = u₁ := le_antisymm
      (hJsup ▸ Finset.sup'_le hJne id fun j hj' ↦ by
        rw [hJsing, Finset.mem_singleton] at hj'; exact hj'.le)
      (hJsup ▸ Finset.le_sup' id hu₁J)
    exact (hu₁t.trans_lt htx).ne' hxu₁
  let b : L := (J.erase u₁).sup' hne id
  have hx_eq : u₁ ⊔ b = x := by
    rw [← hJsup]
    refine le_antisymm
      (sup_le (Finset.le_sup' id hu₁J)
        (Finset.sup'_le hne id fun j hj' ↦ Finset.le_sup' id (Finset.erase_subset u₁ J hj')))
      (Finset.sup'_le hJne id fun j hj' ↦ ?_)
    by_cases hju₁ : j = u₁
    · exact hju₁ ▸ le_sup_left
    · exact (Finset.le_sup' id (Finset.mem_erase.mpr ⟨hju₁, hj'⟩)).trans le_sup_right
  have hbx : b ≤ x := hx_eq ▸ le_sup_right
  let s : L := u₂ ⊔ b
  have hsx : s ≤ x := sup_le (hu₂t.trans htx.le) hbx
  have hsI : s ∈ Set.Icc u₂ x := ⟨le_sup_left, hsx⟩
  have hs_ne : s ≠ x := by
    intro hsx'
    let B : Finset L := insert u₂ (J.erase u₁)
    have hB : B.Nonempty := ⟨u₂, Finset.mem_insert_self _ _⟩
    have hBsup : B.sup' hB id = x := by
      dsimp [B]
      rw [Finset.sup'_insert hne, id_eq]
      exact hsx'
    obtain ⟨v, hvB, hu₁v⟩ := hJref B hB hBsup u₁ hu₁J
    simp only [B, Finset.mem_insert, Finset.mem_erase] at hvB
    rcases hvB with rfl | ⟨hne', hvJ⟩
    · exact hnu hu₁v
    · exact hJanti hu₁J hvJ hne'.symm hu₁v
  have hs_lt_x : s < x := lt_of_le_of_ne hsx hs_ne
  refine ⟨s, hsI, ?_⟩
  by_contra hsS
  rcases hcomp s ⟨(mem_complSet_iff S s).mpr hsS, hsI⟩ with hts | hst
  · have hxs_le : x ≤ s := hx_eq ▸ sup_le (hu₁t.trans hts) le_sup_right
    exact hs_lt_x.not_ge hxs_le
  · have hxt_le : x ≤ t := hx_eq ▸ sup_le hu₁t (le_sup_right.trans hst)
    exact htx.not_ge hxt_le

/-- Particular consequence of Lemma `underTbridge`: `u₂` cannot be a strict canonical joinand of
`x`, and `x` cannot be a strict canonical meetand of `u₂`. -/
theorem not_scj_and_not_scm_of_underTbridge {L : Type*} [Lattice L] {S : Sublattice L}
    {u₁ u₂ t x : L} (hcomp : ∀ c ∈ complSet S ∩ Set.Icc u₂ x, t ≤ c ∨ c ≤ t)
    (htx : t < x) (hu₁t : u₁ ≤ t) (hu₂t : u₂ ≤ t) (hnu : ¬ u₁ ≤ u₂)
    (hj : ∃ J : Finset L, Lattice.IsCanonicalJoin x J ∧ u₁ ∈ J) :
    ¬ IsStrictCanonicalJoinand S u₂ x ∧ ¬ IsStrictCanonicalMeetand S x u₂ := by
  obtain ⟨s, hsI, hsS⟩ := exists_mem_Icc_inter_of_canonicalJoin S hcomp htx hu₁t hu₂t hnu hj
  exact ⟨fun hscj ↦ (mem_complSet_iff S s).mp
      (((isStrictCanonicalJoinand_iff S u₂ x).mp hscj).2.2 hsI) hsS,
    fun hscm ↦ (mem_complSet_iff S s).mp
      (((isStrictCanonicalMeetand_iff S x u₂).mp hscm).2.2 hsI) hsS⟩

end Bridges

/-! ### 4. One Comparable Element (`onecomparable` and `onelgstorsmlst`) -/

section OneComparable

private theorem step_scj_to_scm {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice.IsMeetSemidistributive L] {M : Sublattice L} (hM : IsMaximalSublattice M)
    (hcard : 1 < (complSet M).ncard) (hnot_int : ¬ IsInterval (complSet M)) {a c b : L}
    (ha_comp : ∀ x ∈ complSet M, a ≤ x ∨ x ≤ a) (hc_lt_a : c < a) (ha_le_b : a ≤ b)
    (hcb : IsStrictCanonicalJoinand M c b) :
    ∃ b' : L, b < b' ∧ a < b' ∧ IsStrictCanonicalMeetand M b' c := by
  have hc_mem : c ∈ complSet M :=
    ((isStrictCanonicalJoinand_iff M c b).mp hcb).2.2 (Set.left_mem_Icc.mpr hcb.le)
  obtain ⟨b', hb'⟩ := onlyCincanonicalrep2_dual_of_isMaximalSublattice hM hcard hc_mem
  obtain ⟨-, hb'M, hb'Icc⟩ := (isStrictCanonicalMeetand_iff M b' c).mp hb'
  have hb'_mem : b' ∈ complSet M := hb'Icc (Set.right_mem_Icc.mpr hb'.le)
  have hnb : ¬ b' ≤ b := fun hle ↦
    hnot_int (isInterval_complSet_of_scj hM le_rfl hb'.le hle hcb hb'M)
  have hab' : a < b' := by
    rcases ha_comp b' hb'_mem with hle | hle
    · exact lt_of_le_of_ne hle fun heq ↦ hnb (heq.symm.le.trans ha_le_b)
    · exact False.elim (hnb (hle.trans ha_le_b))
  have hbb' : b ≤ b' := by
    by_contra hnu
    obtain ⟨s, hsI, hsM⟩ := exists_mem_Icc_inter_of_canonicalMeet M
      (fun y hy ↦ ha_comp y hy.1) hc_lt_a hab'.le ha_le_b hnu hb'M
    exact (mem_complSet_iff M s).mp
      (((isStrictCanonicalJoinand_iff M c b).mp hcb).2.2 hsI) hsM
  exact ⟨b', lt_of_le_of_ne hbb' fun heq ↦ hnb heq.symm.le, hab', hb'⟩

private theorem step_scm_to_scj {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice.IsJoinSemidistributive L] {M : Sublattice L} (hM : IsMaximalSublattice M)
    (hcard : 1 < (complSet M).ncard) (hnot_int : ¬ IsInterval (complSet M)) {a c b : L}
    (ha_comp : ∀ x ∈ complSet M, a ≤ x ∨ x ≤ a) (hc_le_a : c ≤ a) (ha_lt_b : a < b)
    (hbc : IsStrictCanonicalMeetand M b c) :
    ∃ c' : L, c' < c ∧ c' < a ∧ IsStrictCanonicalJoinand M c' b := by
  have hb_mem : b ∈ complSet M :=
    ((isStrictCanonicalMeetand_iff M b c).mp hbc).2.2 (Set.right_mem_Icc.mpr hbc.le)
  obtain ⟨c', hc'⟩ := onlyCincanonicalrep2_of_isMaximalSublattice hM hcard hb_mem
  obtain ⟨-, hc'J, hc'Icc⟩ := (isStrictCanonicalJoinand_iff M c' b).mp hc'
  have hc'_mem : c' ∈ complSet M := hc'Icc (Set.left_mem_Icc.mpr hc'.le)
  have hnc : ¬ c ≤ c' := fun hle ↦
    hnot_int (isInterval_complSet_of_scm hM hle hc'.le le_rfl hc'J hbc)
  have hc'a : c' < a := by
    rcases ha_comp c' hc'_mem with hle | hle
    · exact False.elim (hnc (hc_le_a.trans hle))
    · exact lt_of_le_of_ne hle fun heq ↦ hnc (hc_le_a.trans heq.symm.le)
  have hc'c : c' ≤ c := by
    by_contra hnu
    obtain ⟨s, hsI, hsM⟩ := exists_mem_Icc_inter_of_canonicalJoin M
      (fun y hy ↦ ha_comp y hy.1) ha_lt_b hc'a.le hc_le_a hnu hc'J
    exact (mem_complSet_iff M s).mp
      (((isStrictCanonicalMeetand_iff M b c).mp hbc).2.2 hsI) hsM
  exact ⟨c', lt_of_le_of_ne hc'c fun heq ↦ hnc heq.symm.le, hc'a, hc'⟩

/-- Theorem `onecomparable`: if `M` is a maximal sublattice of a finite semidistributive lattice
and some element `a ∈ complSet M` is comparable to every element of `complSet M`, then
`complSet M` is an interval. -/
theorem onecomparable {L : Type*} [Lattice L] [Finite L] [Lattice.IsSemidistributive L]
    {M : Sublattice L} (hM : IsMaximalSublattice M)
    (hcomp : ∃ a ∈ complSet M, ∀ x ∈ complSet M, a ≤ x ∨ x ≤ a) :
    IsInterval (complSet M) := by
  have hpos : 0 < (complSet M).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hM.complSet_nonempty
  rcases Nat.eq_or_lt_of_le hpos with hcard1 | hcard
  · obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hcard1.symm
    exact (isInterval_iff (complSet M)).mpr ⟨x, x, le_rfl, by simp [hx]⟩
  · by_contra hnot_int
    obtain ⟨a, haC, ha_comp⟩ := hcomp
    let _ : Nonempty L := ⟨a⟩
    let _ : Fintype L := Fintype.ofFinite L
    let _ : BoundedOrder L := Fintype.toBoundedOrder L
    obtain ⟨c₁, hc₁⟩ := onlyCincanonicalrep2_of_isMaximalSublattice hM hcard haC
    have hc₁_mem : c₁ ∈ complSet M :=
      ((isStrictCanonicalJoinand_iff M c₁ a).mp hc₁).2.2 (Set.left_mem_Icc.mpr hc₁.le)
    obtain ⟨b₁, hb₁⟩ := onlyCincanonicalrep2_dual_of_isMaximalSublattice hM hcard hc₁_mem
    obtain ⟨-, hb₁M, hb₁Icc⟩ := (isStrictCanonicalMeetand_iff M b₁ c₁).mp hb₁
    have hb₁_mem : b₁ ∈ complSet M := hb₁Icc (Set.right_mem_Icc.mpr hb₁.le)
    have hnb₁a : ¬ b₁ ≤ a := fun hle ↦
      hnot_int (isInterval_complSet_of_scj hM le_rfl hb₁.le hle hc₁ hb₁M)
    have hab₁ : a < b₁ := by
      rcases ha_comp b₁ hb₁_mem with hle | hle
      · exact lt_of_le_of_ne hle fun heq ↦ hnb₁a heq.symm.le
      · exact False.elim (hnb₁a hle)
    obtain ⟨c₂, -, hc₂a, hc₂b₁⟩ :=
      step_scm_to_scj hM hcard hnot_int ha_comp hc₁.le hab₁ hb₁
    let P := {p : L × L // p.1 < a ∧ a < p.2 ∧ IsStrictCanonicalJoinand M p.1 p.2}
    have step : ∀ p : P, ∃ q : P, q.1.1 < p.1.1 := by
      rintro ⟨⟨c, b⟩, hca, hab, hcb⟩
      obtain ⟨b', -, hab', hb'c⟩ :=
        step_scj_to_scm hM hcard hnot_int ha_comp hca hab.le hcb
      obtain ⟨c', hc'c, hc'a, hc'b'⟩ :=
        step_scm_to_scj hM hcard hnot_int ha_comp hca.le hab' hb'c
      exact ⟨⟨⟨c', b'⟩, hc'a, hab', hc'b'⟩, hc'c⟩
    let f : P → P := fun p ↦ (step p).choose
    have hf : ∀ p : P, (f p).1.1 < p.1.1 := fun p ↦ (step p).choose_spec
    let seq : ℕ → P := Nat.rec ⟨⟨c₂, b₁⟩, hc₂a, hab₁, hc₂b₁⟩ fun _ p ↦ f p
    have hanti : StrictAnti (fun n ↦ (seq n).1.1) :=
      strictAnti_nat_of_succ_lt fun n ↦ hf (seq n)
    obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n ↦ (seq n).1.1)
    exact hmn (hanti.injective heq)

/-- Corollary `onelgstorsmlst`: if `M` is a maximal sublattice of a finite semidistributive
lattice and `complSet M` has a greatest or least element, then `complSet M` is an interval. -/
theorem onelgstorsmlst {L : Type*} [Lattice L] [Finite L] [Lattice.IsSemidistributive L]
    {M : Sublattice L} (hM : IsMaximalSublattice M)
    (h : (∃ a, IsGreatest (complSet M) a) ∨ (∃ a, IsLeast (complSet M) a)) :
    IsInterval (complSet M) := by
  rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact onecomparable hM ⟨a, ha.1, fun _ hx ↦ Or.inr (ha.2 hx)⟩
  · exact onecomparable hM ⟨a, ha.1, fun _ hx ↦ Or.inl (ha.2 hx)⟩

end OneComparable

/-! ### 5. Implication Between Open Hypotheses (`Hypothesis2SDJoin → Hypothesis1`) -/

section HypothesisImplication

universe u

/-- Hypothesis 2 for finite `SD_∨` lattices implies Hypothesis 1 for finite `SD` lattices. -/
theorem hypothesis2SDJoin_implies_hypothesis1 : Hypothesis2SDJoin.{u} → Hypothesis1.{u} := by
  intro h2
  rw [hypothesis1_def]
  intro L _ _ _ M hM
  obtain ⟨a, B, ⟨b₀, hb₀B⟩, hle, hC⟩ :=
    (isUnionIntervalsWithCommonMin_iff (complSet M)).mp ((hypothesis2SDJoin_def).mp h2 M hM)
  have ha_least : IsLeast (complSet M) a := by
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [hC]
      exact Set.mem_iUnion₂.mpr ⟨b₀, hb₀B, le_rfl, hle b₀ hb₀B⟩
    · rw [hC] at hx
      obtain ⟨b, -, hab, -⟩ := Set.mem_iUnion₂.mp hx
      exact hab
  exact onelgstorsmlst hM (Or.inr ⟨a, ha_least⟩)

end HypothesisImplication

end Papers.arxiv_2507_22682
