module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Ballal, Tushar Halder, "On Posets of
   Classes of Automorphic Subgroups of Finite Groups", arXiv:2511.00433,
   https://arxiv.org/abs/2511.00433. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00433.Defs
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
public import PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup

/-!
# Subgroup Classification of $D_n$ (Theorem 1.1 & Remark 1)

This module formalizes the complete subgroup classification for finite dihedral groups
`DihedralGroup n` ($n \ge 1$) from Ballal and Halder (`arXiv:2511.00433`, Section 1, Theorem 1.1
and Remark 1): complete disjoint listing of all subgroups into Type (1) cyclic rotation subgroups
$\langle r^d \rangle$ ($d \mid n$) of index $2d$ and Type (2) dihedral reflection subgroups
$\langle r^d, r^i s \rangle$ ($d \mid n$, $0 \le i < d$) of index $d$.
-/

@[expose] public section

namespace Papers.arxiv_2511_00433

open PaperLib

/-! ### 1. Subgroup Classification of $D_n$ (Theorem 1.1 & Remark 1) -/

section SubgroupClassification

/-- Type (1) cyclic rotation subgroup $\langle r^d \rangle$ of `DihedralGroup n`. -/
def dihedralType1Subgroup (n d : ℕ) : Subgroup (DihedralGroup n) :=
  Subgroup.zpowers (DihedralGroup.r (d : ZMod n))

/-- Type (2) dihedral reflection subgroup $\langle r^d, r^i s \rangle$ (realized via
`DihedralGroup.r (d : ZMod n)` and `DihedralGroup.sr (i : ZMod n)`) of `DihedralGroup n`. -/
def dihedralType2Subgroup (n d i : ℕ) : Subgroup (DihedralGroup n) :=
  Subgroup.closure {DihedralGroup.r (d : ZMod n), DihedralGroup.sr (i : ZMod n)}

/-- Definitional unfolding of `dihedralType2Subgroup`. -/
theorem dihedralType2Subgroup_def (n d i : ℕ) :
    dihedralType2Subgroup n d i =
      Subgroup.closure {DihedralGroup.r (d : ZMod n), DihedralGroup.sr (i : ZMod n)} :=
  rfl

/-- Predicate identifying Type (1) cyclic subgroups of `DihedralGroup n` (Remark 1 (1)):
subgroups of the form $\langle r^d \rangle$ for some divisor $d \mid n$. -/
def IsDihedralType1 (n : ℕ) (H : Subgroup (DihedralGroup n)) : Prop :=
  ∃ d : ℕ, d ∣ n ∧ H = dihedralType1Subgroup n d

/-- Predicate identifying Type (2) dihedral subgroups of `DihedralGroup n` (Remark 1 (2)):
subgroups of the form $\langle r^d, r^i s \rangle$ for some $d \mid n$ and $0 \le i < d$. -/
def IsDihedralType2 (n : ℕ) (H : Subgroup (DihedralGroup n)) : Prop :=
  ∃ d i : ℕ, d ∣ n ∧ i < d ∧ H = dihedralType2Subgroup n d i

/-- Re-indexing a Type (1) subgroup $\langle r^d \rangle$ ($d \mid n$) in canonical order-indexed
form $\langle r^{n / (n / d)} \rangle$. -/
theorem dihedralType1Subgroup_eq_zpowers_r_div {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    dihedralType1Subgroup n d =
      Subgroup.zpowers (DihedralGroup.r ((n / (n / d) : ℕ) : ZMod n)) := by
  rw [dihedralType1Subgroup, Nat.div_div_self hd hn.ne']

/-- Re-indexing a Type (2) subgroup $\langle r^d, r^i s \rangle$ ($d \mid n$) as
`DihedralGroup.dihedralSubgroup n (n / d) (i : ZMod n)`. -/
theorem dihedralType2Subgroup_eq_dihedralSubgroup {n d i : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    dihedralType2Subgroup n d i = DihedralGroup.dihedralSubgroup n (n / d) (i : ZMod n) := by
  rw [dihedralType2Subgroup, DihedralGroup.dihedralSubgroup_def, Nat.div_div_self hd hn.ne']

/-- Every Type (1) subgroup $\langle r^d \rangle$ is cyclic. -/
theorem isCyclic_dihedralType1Subgroup (n d : ℕ) : IsCyclic (dihedralType1Subgroup n d) :=
  ⟨⟨⟨DihedralGroup.r (d : ZMod n), Subgroup.mem_zpowers _⟩, fun ⟨_, k, hk⟩ ↦
    ⟨k, Subtype.ext hk⟩⟩⟩

/-- For $0 < n$ and $d \mid n$, every Type (2) subgroup $\langle r^d, r^i s \rangle$ is
isomorphic to `DihedralGroup (n / d)`. -/
noncomputable def dihedralType2SubgroupMulEquiv {n d i : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    dihedralType2Subgroup n d i ≃* DihedralGroup (n / d) :=
  (MulEquiv.subgroupCongr (dihedralType2Subgroup_eq_dihedralSubgroup hn hd)).trans
    (DihedralGroup.dihedralSubgroupMulEquiv hn (Nat.div_dvd_of_dvd hd) (i : ZMod n))

/-- For $0 < n$ and $d \mid n$, the Type (1) subgroup $\langle r^d \rangle$ has cardinality
$n / d$. -/
theorem natCard_dihedralType1Subgroup {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    Nat.card (dihedralType1Subgroup n d) = n / d := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [dihedralType1Subgroup, Nat.card_zpowers, ← DihedralGroup.r_one_pow, orderOf_pow,
    DihedralGroup.orderOf_r_one, Nat.gcd_eq_right hd]

/-- For $0 < n$ and $d \mid n$, the cyclic subgroup $\langle r^{n / d} \rangle$ has cardinality
$d$. -/
theorem natCard_zpowers_r_div {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    Nat.card (Subgroup.zpowers (DihedralGroup.r ((n / d : ℕ) : ZMod n))) = d := by
  have h := natCard_dihedralType1Subgroup hn (Nat.div_dvd_of_dvd hd)
  rw [Nat.div_div_self hd hn.ne'] at h
  exact h

/-- For $0 < n$ and $d \mid n$, the Type (1) subgroup $\langle r^d \rangle$ has index $2d$ in
`DihedralGroup n`. -/
theorem index_dihedralType1Subgroup {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    (dihedralType1Subgroup n d).index = 2 * d := by
  have hmul := (dihedralType1Subgroup n d).card_mul_index
  rw [natCard_dihedralType1Subgroup hn hd, DihedralGroup.nat_card] at hmul
  have hpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
  have hdiv : (n / d) * d = n := Nat.div_mul_cancel hd
  nlinarith

/-- For $0 < n$ and $d \mid n$, `DihedralGroup.dihedralSubgroup n d j` has cardinality $2d$. -/
theorem natCard_dihedralSubgroup {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j : ZMod n) :
    Nat.card (DihedralGroup.dihedralSubgroup n d j) = 2 * d :=
  DihedralGroup.natCard_dihedralSubgroup hn hd j

/-- For $0 < n$ and $d \mid n$, the Type (2) subgroup $\langle r^d, r^i s \rangle$ has cardinality
$2(n / d)$. -/
theorem natCard_dihedralType2Subgroup {n d i : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    Nat.card (dihedralType2Subgroup n d i) = 2 * (n / d) := by
  rw [dihedralType2Subgroup_eq_dihedralSubgroup hn hd]
  exact natCard_dihedralSubgroup hn (Nat.div_dvd_of_dvd hd) (i : ZMod n)

/-- For $0 < n$ and $d \mid n$, the Type (2) subgroup $\langle r^d, r^i s \rangle$ has index $d$ in
`DihedralGroup n`. -/
theorem index_dihedralType2Subgroup {n d i : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    (dihedralType2Subgroup n d i).index = d := by
  have hmul := (dihedralType2Subgroup n d i).card_mul_index
  rw [natCard_dihedralType2Subgroup hn hd, DihedralGroup.nat_card] at hmul
  have hpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
  have hdiv : (n / d) * d = n := Nat.div_mul_cancel hd
  nlinarith

/-- A subgroup of `DihedralGroup n` ($0 < n$) is of Type (1) if and only if it is contained in
the rotation subgroup `TauCeti.dihedralRotations n`. -/
theorem isDihedralType1_iff_le_rotations {n : ℕ} (hn : 0 < n) (H : Subgroup (DihedralGroup n)) :
    IsDihedralType1 n H ↔ H ≤ TauCeti.dihedralRotations n := by
  constructor
  · rintro ⟨d, -, rfl⟩
    exact Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations _)
  · intro hH
    obtain ⟨hdvd, hHeq⟩ := DihedralGroup.subgroup_eq_zpowers_r_of_le_rotations hn hH
    refine ⟨n / Nat.card H, Nat.div_dvd_of_dvd hdvd, ?_⟩
    rw [dihedralType1Subgroup_eq_zpowers_r_div hn (Nat.div_dvd_of_dvd hdvd),
      Nat.div_div_self hdvd hn.ne']
    exact hHeq

private lemma dihedralType2Subgroup_not_le_rotations (n d i : ℕ) :
    ¬ dihedralType2Subgroup n d i ≤ TauCeti.dihedralRotations n := fun hle ↦
  TauCeti.sr_notMem_dihedralRotations (i : ZMod n) (hle (Subgroup.subset_closure (by simp)))

/-- Complete disjoint bijection classifying all subgroups of `DihedralGroup n` ($0 < n$) into
Type (1) cyclic rotation subgroups $\langle r^d \rangle$ ($d \mid n$) and Type (2) dihedral
reflection subgroups $\langle r^d, r^i s \rangle$ ($d \mid n$, $0 \le i < d$). -/
noncomputable def dihedralSubgroupClassificationEquiv {n : ℕ} (hn : 0 < n) :
    (Order.DivisorLattice n ⊕ (d : Order.DivisorLattice n) × Fin d.1) ≃
      Subgroup (DihedralGroup n) where
  toFun
    | .inl d => dihedralType1Subgroup n d.1
    | .inr ⟨d, i⟩ => dihedralType2Subgroup n d.1 i.val
  invFun H := by
    classical
    by_cases hH : H ≤ TauCeti.dihedralRotations n
    · refine .inl ⟨n / Nat.card H, Nat.mem_divisors.mpr ⟨?_, hn.ne'⟩⟩
      exact Nat.div_dvd_of_dvd (DihedralGroup.subgroup_eq_zpowers_r_of_le_rotations hn hH).1
    · let p := DihedralGroup.nonRotationSubgroupEquiv hn ⟨H, hH⟩
      have hp1_dvd : p.1.1 ∣ n := Nat.dvd_of_mem_divisors p.1.2
      let d : Order.DivisorLattice n :=
        ⟨n / p.1.1, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hp1_dvd, hn.ne'⟩⟩
      have hpos : 0 < n / p.1.1 :=
        Nat.div_pos (Nat.le_of_dvd hn hp1_dvd) (Nat.pos_of_dvd_of_pos hp1_dvd hn)
      have : NeZero (n / p.1.1) := ⟨hpos.ne'⟩
      exact .inr ⟨d, ⟨p.2.val, p.2.val_lt⟩⟩
  left_inv x := by
    classical
    rcases x with d | ⟨d, i⟩
    · dsimp only
      split_ifs with h1
      · congr 1; ext; dsimp only
        rw [natCard_dihedralType1Subgroup hn d.dvd_self, Nat.div_div_self d.dvd_self hn.ne']
      · exact absurd ((isDihedralType1_iff_le_rotations hn _).mp ⟨d.1, d.dvd_self, rfl⟩) h1
    · dsimp only
      split_ifs with h2
      · exact absurd h2 (dihedralType2Subgroup_not_le_rotations n d.1 i.val)
      · congr 1
        have hd_div : n / d.1 ∣ n := Nat.div_dvd_of_dvd d.dvd_self
        have hdiv_self : n / (n / d.1) = d.1 := Nat.div_div_self d.dvd_self hn.ne'
        have : NeZero d.1 := ⟨d.pos.ne'⟩
        let q := DihedralGroup.nonRotationSubgroupEquiv hn
          ⟨dihedralType2Subgroup n d.1 i.val, h2⟩
        have hq_eq : q = ⟨⟨n / d.1, Nat.mem_divisors.mpr ⟨hd_div, hn.ne'⟩⟩,
            ZMod.castHom (Nat.div_dvd_of_dvd hd_div) (ZMod (n / (n / d.1)))
              (i.val : ZMod n)⟩ := by
          have heq_sub : (⟨dihedralType2Subgroup n d.1 i.val, h2⟩ :
              {H : Subgroup (DihedralGroup n) // ¬ H ≤ TauCeti.dihedralRotations n}) =
            ⟨DihedralGroup.dihedralSubgroup n (n / d.1) (i.val : ZMod n),
              DihedralGroup.dihedralSubgroup_not_le_rotations n (n / d.1) (i.val : ZMod n)⟩ :=
            Subtype.ext (dihedralType2Subgroup_eq_dihedralSubgroup hn d.dvd_self)
          change DihedralGroup.nonRotationSubgroupEquiv hn _ = _
          rw [heq_sub]
          exact DihedralGroup.nonRotationSubgroupEquiv_dihedralSubgroup hn hd_div (i.val : ZMod n)
        have hd_eq : (⟨n / q.1.1, Nat.mem_divisors.mpr
            ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors q.1.2), hn.ne'⟩⟩ :
            Order.DivisorLattice n) = d := by
          ext; dsimp only; rw [hq_eq]; exact hdiv_self
        refine Sigma.ext hd_eq ?_
        have hval_eq : q.2.val = i.val := by
          have h1 : ∀ (r : (k : n.divisors) × ZMod (n / k.1)),
              r = ⟨⟨n / d.1, Nat.mem_divisors.mpr ⟨hd_div, hn.ne'⟩⟩,
                ZMod.castHom (Nat.div_dvd_of_dvd hd_div) (ZMod (n / (n / d.1)))
                  (i.val : ZMod n)⟩ → r.2.val = i.val := by
            rintro ⟨⟨k, _⟩, z⟩ heq
            cases heq
            rw [map_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hdiv_self.symm ▸ i.2)]
          exact h1 _ hq_eq
        exact (Fin.heq_ext_iff (congrArg (fun x : Order.DivisorLattice n ↦ x.1) hd_eq)).mpr hval_eq
  right_inv H := by
    classical
    dsimp only
    split_ifs with hH
    · dsimp only
      obtain ⟨hdvd, hHeq⟩ := DihedralGroup.subgroup_eq_zpowers_r_of_le_rotations hn hH
      rw [dihedralType1Subgroup_eq_zpowers_r_div hn (Nat.div_dvd_of_dvd hdvd),
        Nat.div_div_self hdvd hn.ne']
      exact hHeq.symm
    · dsimp only
      let p := DihedralGroup.nonRotationSubgroupEquiv hn ⟨H, hH⟩
      have hp1_dvd : p.1.1 ∣ n := Nat.dvd_of_mem_divisors p.1.2
      rw [dihedralType2Subgroup_eq_dihedralSubgroup hn (Nat.div_dvd_of_dvd hp1_dvd),
        Nat.div_div_self hp1_dvd hn.ne']
      exact congrArg Subtype.val
        ((DihedralGroup.nonRotationSubgroupEquiv hn).symm_apply_apply ⟨H, hH⟩)

/-- A subgroup of `DihedralGroup n` ($0 < n$) is of Type (2) if and only if it is not contained
in the rotation subgroup `TauCeti.dihedralRotations n`. -/
theorem isDihedralType2_iff_not_le_rotations {n : ℕ} (hn : 0 < n)
    (H : Subgroup (DihedralGroup n)) :
    IsDihedralType2 n H ↔ ¬ H ≤ TauCeti.dihedralRotations n := by
  constructor
  · rintro ⟨d, i, -, -, rfl⟩
    exact dihedralType2Subgroup_not_le_rotations n d i
  · intro hH
    obtain ⟨x, hx⟩ := (dihedralSubgroupClassificationEquiv hn).surjective H
    rcases x with d | ⟨d, i⟩
    · exfalso
      exact hH ((isDihedralType1_iff_le_rotations hn H).mp ⟨d.1, d.dvd_self, hx.symm⟩)
    · exact ⟨d.1, i.val, d.dvd_self, i.isLt, hx.symm⟩

/-- A subgroup of `DihedralGroup n` ($0 < n$) is of Type (1) if and only if it equals
$\langle r^d \rangle$ for a unique divisor $d \mid n$. -/
theorem isDihedralType1_iff_exists_unique {n : ℕ} (hn : 0 < n)
    (H : Subgroup (DihedralGroup n)) :
    IsDihedralType1 n H ↔ ∃! d : Order.DivisorLattice n, H = dihedralType1Subgroup n d.1 := by
  constructor
  · rintro ⟨d₀, hd₀, rfl⟩
    let d : Order.DivisorLattice n := ⟨d₀, Nat.mem_divisors.mpr ⟨hd₀, hn.ne'⟩⟩
    refine ⟨d, rfl, fun d' hd' ↦ ?_⟩
    exact Sum.inl.inj ((dihedralSubgroupClassificationEquiv hn).injective hd'.symm)
  · rintro ⟨d, rfl, -⟩
    exact ⟨d.1, d.dvd_self, rfl⟩

/-- A subgroup of `DihedralGroup n` ($0 < n$) is of Type (2) if and only if it equals
$\langle r^d, r^i s \rangle$ for a unique divisor $d \mid n$ and $0 \le i < d$. -/
theorem isDihedralType2_iff_exists_unique {n : ℕ} (hn : 0 < n)
    (H : Subgroup (DihedralGroup n)) :
    IsDihedralType2 n H ↔
      ∃! p : (d : Order.DivisorLattice n) × Fin d.1, H = dihedralType2Subgroup n p.1.1 p.2.val := by
  constructor
  · rintro ⟨d₀, i₀, hd₀, hi₀, rfl⟩
    let d : Order.DivisorLattice n := ⟨d₀, Nat.mem_divisors.mpr ⟨hd₀, hn.ne'⟩⟩
    refine ⟨⟨d, ⟨i₀, hi₀⟩⟩, rfl, fun q hq ↦ ?_⟩
    exact Sum.inr.inj ((dihedralSubgroupClassificationEquiv hn).injective hq.symm)
  · rintro ⟨p, rfl, -⟩
    exact ⟨p.1.1, p.2.val, p.1.dvd_self, p.2.isLt, rfl⟩

/-- Complete subgroup classification of `DihedralGroup n` ($0 < n$, Theorem 1.1): every subgroup
is cyclic or dihedral, occurs uniquely in the disjoint Type (1) / Type (2) listing, has index
$2d$ in Type (1), and is isomorphic to $D_{n/d}$ of index $d$ in Type (2). -/
theorem dihedral_subgroup_classification {n : ℕ} (hn : 0 < n) (H : Subgroup (DihedralGroup n)) :
    (IsCyclic H ∨ ∃ k : ℕ, 0 < k ∧ Nonempty (H ≃* DihedralGroup k)) ∧
      (∃! x : Order.DivisorLattice n ⊕ (d : Order.DivisorLattice n) × Fin d.1,
        H = dihedralSubgroupClassificationEquiv hn x) ∧
      (∀ d : Order.DivisorLattice n, H = dihedralType1Subgroup n d.1 →
        IsCyclic H ∧ H.index = 2 * d.1) ∧
      (∀ (d : Order.DivisorLattice n) (i : Fin d.1),
        H = dihedralType2Subgroup n d.1 i.val →
        Nonempty (H ≃* DihedralGroup (n / d.1)) ∧ H.index = d.1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := (dihedralSubgroupClassificationEquiv hn).surjective H
    rcases x with d | ⟨d, i⟩
    · exact Or.inl (isCyclic_dihedralType1Subgroup n d.1)
    · refine Or.inr ⟨n / d.1, ?_, ⟨dihedralType2SubgroupMulEquiv hn d.dvd_self⟩⟩
      exact Nat.div_pos (Nat.le_of_dvd hn d.dvd_self) d.pos
  · obtain ⟨x, hx⟩ := (dihedralSubgroupClassificationEquiv hn).surjective H
    exact ⟨x, hx.symm, fun y hy ↦
      (dihedralSubgroupClassificationEquiv hn).injective (hy.symm.trans hx.symm)⟩
  · rintro d rfl
    exact ⟨isCyclic_dihedralType1Subgroup n d.1, index_dihedralType1Subgroup hn d.dvd_self⟩
  · rintro d i rfl
    exact ⟨⟨dihedralType2SubgroupMulEquiv hn d.dvd_self⟩, index_dihedralType2Subgroup hn d.dvd_self⟩

/-- Type (2) dihedral subgroup in literal generator form $\langle r^d, r^i s \rangle$. -/
def dihedralType2GenSubgroup (n d i : ℕ) : Subgroup (DihedralGroup n) :=
  Subgroup.closure
    {DihedralGroup.r (d : ZMod n), DihedralGroup.r (i : ZMod n) * DihedralGroup.sr 0}

/-- Unfolding equation for `dihedralType2GenSubgroup`. -/
theorem dihedralType2GenSubgroup_def (n d i : ℕ) :
    dihedralType2GenSubgroup n d i = Subgroup.closure
      {DihedralGroup.r (d : ZMod n), DihedralGroup.r (i : ZMod n) * DihedralGroup.sr 0} := rfl

/-- At $i = 0$, `dihedralType2GenSubgroup n d 0` coincides with `dihedralType2Subgroup n d 0`. -/
@[simp] theorem dihedralType2GenSubgroup_zero (n d : ℕ) :
    dihedralType2GenSubgroup n d 0 = dihedralType2Subgroup n d 0 := by
  simp [dihedralType2GenSubgroup, dihedralType2Subgroup]

/-- For $i \le d$, $\langle r^d, r^i s \rangle$ equals `dihedralType2Subgroup n d (d - i)`. -/
theorem dihedralType2GenSubgroup_eq_sub {n d i : ℕ} (hi : i ≤ d) :
    dihedralType2GenSubgroup n d i = dihedralType2Subgroup n d (d - i) := by
  have h1 : DihedralGroup.sr ((d - i : ℕ) : ZMod n) =
      (DihedralGroup.r (i : ZMod n) * DihedralGroup.sr 0) * DihedralGroup.r (d : ZMod n) := by
    rw [DihedralGroup.r_mul_sr, zero_sub, DihedralGroup.sr_mul_r, Nat.cast_sub hi, neg_add_eq_sub]
  refine le_antisymm ?_ ?_
  · rw [dihedralType2GenSubgroup, Subgroup.closure_le]; rintro g (rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · rw [show DihedralGroup.r (i : ZMod n) * DihedralGroup.sr 0 =
        DihedralGroup.sr ((d - i : ℕ) : ZMod n) * (DihedralGroup.r (d : ZMod n))⁻¹ by
          rw [h1, mul_inv_cancel_right]]
      exact mul_mem (Subgroup.subset_closure (by simp))
        (inv_mem (Subgroup.subset_closure (by simp)))
  · rw [dihedralType2Subgroup, Subgroup.closure_le]; rintro g (rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · rw [h1]; exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))

/-- For $i < d$, `dihedralType2GenSubgroup n d i` equals `dihedralType2Subgroup n d 0` (if $i = 0$)
or `dihedralType2Subgroup n d (d - i)` (if $0 < i$). -/
theorem dihedralType2GenSubgroup_eq_zero_or {n d i : ℕ} (hi : i < d) :
    (i = 0 ∧ dihedralType2GenSubgroup n d i = dihedralType2Subgroup n d 0) ∨
      (0 < i ∧ d - i < d ∧
        dihedralType2GenSubgroup n d i = dihedralType2Subgroup n d (d - i)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · exact Or.inl ⟨rfl, dihedralType2GenSubgroup_zero n d⟩
  · exact Or.inr ⟨hi_pos, Nat.sub_lt (by omega) hi_pos,
      dihedralType2GenSubgroup_eq_sub (Nat.le_of_lt hi)⟩

/-- Re-indexing a literal-generator Type (2) subgroup $\langle r^d, r^i s \rangle$ ($d \mid n$)
as `DihedralGroup.dihedralSubgroup n (n / d) (-(i : ZMod n))`. -/
theorem dihedralType2GenSubgroup_eq_dihedralSubgroup {n d i : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    dihedralType2GenSubgroup n d i =
      DihedralGroup.dihedralSubgroup n (n / d) (-(i : ZMod n)) := by
  rw [dihedralType2GenSubgroup, DihedralGroup.dihedralSubgroup_def, Nat.div_div_self hd hn.ne',
    DihedralGroup.r_mul_sr, zero_sub]

/-- For $0 < n$ and $d \mid n$, `dihedralType2GenSubgroup n d i` is isomorphic to
`DihedralGroup (n / d)`. -/
noncomputable def dihedralType2GenSubgroupMulEquiv {n d i : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    dihedralType2GenSubgroup n d i ≃* DihedralGroup (n / d) :=
  (MulEquiv.subgroupCongr (dihedralType2GenSubgroup_eq_dihedralSubgroup hn hd)).trans
    (DihedralGroup.dihedralSubgroupMulEquiv hn (Nat.div_dvd_of_dvd hd) (-(i : ZMod n)))

/-- For $0 < n$ and $d \mid n$, `dihedralType2GenSubgroup n d i` has cardinality $2(n / d)$. -/
theorem natCard_dihedralType2GenSubgroup {n d i : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    Nat.card (dihedralType2GenSubgroup n d i) = 2 * (n / d) := by
  rw [dihedralType2GenSubgroup_eq_dihedralSubgroup hn hd]
  exact natCard_dihedralSubgroup hn (Nat.div_dvd_of_dvd hd) (-(i : ZMod n))

/-- For $0 < n$ and $d \mid n$, `dihedralType2GenSubgroup n d i` has index $d$ in
`DihedralGroup n`. -/
theorem index_dihedralType2GenSubgroup {n d i : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    (dihedralType2GenSubgroup n d i).index = d := by
  have hmul := (dihedralType2GenSubgroup n d i).card_mul_index
  rw [natCard_dihedralType2GenSubgroup hn hd, DihedralGroup.nat_card] at hmul
  have := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
  have := Nat.div_mul_cancel hd; nlinarith

private def flipIdx (d : ℕ) (i : Fin d) : Fin d :=
  if h : i.val = 0 then ⟨0, i.pos⟩ else ⟨d - i.val, Nat.sub_lt i.pos (Nat.pos_of_ne_zero h)⟩

private lemma flipIdx_involutive (d : ℕ) (i : Fin d) : flipIdx d (flipIdx d i) = i := by
  rcases i with ⟨i, hi⟩
  ext
  by_cases h : i = 0 <;> simp [flipIdx, h, Nat.sub_ne_zero_of_lt hi]
  omega

private lemma dihedralType2GenSubgroup_flipIdx (n d : ℕ) (i : Fin d) :
    dihedralType2GenSubgroup n d (flipIdx d i).val = dihedralType2Subgroup n d i.val := by
  dsimp only [flipIdx]; split_ifs with h0
  · rw [h0]; exact dihedralType2GenSubgroup_zero n d
  · exact (dihedralType2GenSubgroup_eq_sub (Nat.sub_le d i.val)).trans
      (by rw [Nat.sub_sub_self (Nat.le_of_lt i.isLt)])

/-- A subgroup of `DihedralGroup n` ($0 < n$) is of Type (2) iff it equals
`dihedralType2GenSubgroup n d i` for a unique divisor $d \mid n$ and $0 \le i < d$. -/
theorem isDihedralType2Gen_iff_exists_unique {n : ℕ} (hn : 0 < n)
    (H : Subgroup (DihedralGroup n)) :
    IsDihedralType2 n H ↔
      ∃! p : (d : Order.DivisorLattice n) × Fin d.1,
        H = dihedralType2GenSubgroup n p.1.1 p.2.val := by
  rw [isDihedralType2_iff_exists_unique hn H]
  constructor
  · rintro ⟨⟨d, j⟩, hH, huniq⟩
    refine ⟨⟨d, flipIdx d.1 j⟩, hH.trans (dihedralType2GenSubgroup_flipIdx n d.1 j).symm, ?_⟩
    rintro ⟨d', i'⟩ hH'
    have hgen : dihedralType2GenSubgroup n d'.1 i'.val =
        dihedralType2Subgroup n d'.1 (flipIdx d'.1 i').val := by
      simpa [flipIdx_involutive] using
        dihedralType2GenSubgroup_flipIdx n d'.1 (flipIdx d'.1 i')
    have hp := huniq ⟨d', flipIdx d'.1 i'⟩ (hH'.trans hgen)
    cases hp; exact Sigma.ext rfl (heq_of_eq (flipIdx_involutive d.1 i').symm)
  · rintro ⟨⟨d, i⟩, hH, huniq⟩
    have hgen : dihedralType2GenSubgroup n d.1 i.val =
        dihedralType2Subgroup n d.1 (flipIdx d.1 i).val := by
      simpa [flipIdx_involutive] using dihedralType2GenSubgroup_flipIdx n d.1 (flipIdx d.1 i)
    refine ⟨⟨d, flipIdx d.1 i⟩, hH.trans hgen, ?_⟩
    rintro ⟨d', j'⟩ hH'
    have hp := huniq ⟨d', flipIdx d'.1 j'⟩
      (hH'.trans (dihedralType2GenSubgroup_flipIdx n d'.1 j').symm)
    cases hp; exact Sigma.ext rfl (heq_of_eq (flipIdx_involutive d.1 j').symm)

/-- A subgroup of `DihedralGroup n` ($0 < n$) is of Type (2) if and only if it equals
`dihedralType2GenSubgroup n d i` for some divisor $d \mid n$ and $0 \le i < d$. -/
theorem isDihedralType2_iff_exists_gen {n : ℕ} (hn : 0 < n) (H : Subgroup (DihedralGroup n)) :
    IsDihedralType2 n H ↔ ∃ d i : ℕ, d ∣ n ∧ i < d ∧ H = dihedralType2GenSubgroup n d i := by
  constructor
  · intro h
    obtain ⟨⟨d, i⟩, hH, -⟩ := (isDihedralType2Gen_iff_exists_unique hn H).mp h
    exact ⟨d.1, i.val, d.dvd_self, i.isLt, hH⟩
  · rintro ⟨d, i, hd, hi, rfl⟩
    rcases dihedralType2GenSubgroup_eq_zero_or (n := n) hi with ⟨rfl, h0⟩ | ⟨_, hlt, hsub⟩
    · exact ⟨d, 0, hd, hi, h0⟩
    · exact ⟨d, d - i, hd, hlt, hsub⟩

/-- Generator-form subgroup classification of `DihedralGroup n` ($0 < n$): every subgroup occurs
uniquely as `dihedralType1Subgroup n d` ($d \mid n$) or `dihedralType2GenSubgroup n d i`
($d \mid n$, $0 \le i < d$). -/
theorem dihedralType2GenSubgroup_classification {n : ℕ} (hn : 0 < n)
    (H : Subgroup (DihedralGroup n)) :
    (∃! d : ℕ, d ∣ n ∧ H = dihedralType1Subgroup n d) ∨
      (∃! p : ℕ × ℕ, p.1 ∣ n ∧ p.2 < p.1 ∧ H = dihedralType2GenSubgroup n p.1 p.2) := by
  by_cases hH : H ≤ TauCeti.dihedralRotations n
  · obtain ⟨d, hEq, huniq⟩ := (isDihedralType1_iff_exists_unique hn H).mp
      ((isDihedralType1_iff_le_rotations hn H).mpr hH)
    exact Or.inl ⟨d.1, ⟨d.dvd_self, hEq⟩, fun d' ⟨hd', hEq'⟩ ↦
      congrArg (fun x : Order.DivisorLattice n ↦ x.1)
        (huniq ⟨d', Nat.mem_divisors.mpr ⟨hd', hn.ne'⟩⟩ hEq')⟩
  · obtain ⟨⟨d, i⟩, hEq, huniq⟩ := (isDihedralType2Gen_iff_exists_unique hn H).mp
      ((isDihedralType2_iff_not_le_rotations hn H).mpr hH)
    refine Or.inr ⟨(d.1, i.val), ⟨d.dvd_self, i.isLt, hEq⟩, fun ⟨d', i'⟩ ⟨hd', hi', hEq'⟩ ↦ ?_⟩
    have hp := huniq ⟨⟨d', Nat.mem_divisors.mpr ⟨hd', hn.ne'⟩⟩, ⟨i', hi'⟩⟩ hEq'
    cases hp; rfl

/-- Complete generator-form subgroup classification of `DihedralGroup n` ($0 < n$): every subgroup
is cyclic or dihedral, occurs uniquely in the disjoint Type (1) / literal Type (2) listing, has
index $2d$ in Type (1), and is isomorphic to $D_{n/d}$ of index $d$ in Type (2). -/
theorem dihedral_gen_subgroup_classification {n : ℕ} (hn : 0 < n)
    (H : Subgroup (DihedralGroup n)) :
    (IsCyclic H ∨ ∃ k : ℕ, 0 < k ∧ Nonempty (H ≃* DihedralGroup k)) ∧
      (∃! x : Order.DivisorLattice n ⊕ (d : Order.DivisorLattice n) × Fin d.1,
        H = Sum.elim (fun d ↦ dihedralType1Subgroup n d.1)
          (fun p ↦ dihedralType2GenSubgroup n p.1.1 p.2.val) x) ∧
      (∀ d : Order.DivisorLattice n, H = dihedralType1Subgroup n d.1 →
        IsCyclic H ∧ H.index = 2 * d.1) ∧
      (∀ (d : Order.DivisorLattice n) (i : Fin d.1),
        H = dihedralType2GenSubgroup n d.1 i.val →
        Nonempty (H ≃* DihedralGroup (n / d.1)) ∧ H.index = d.1) := by
  refine ⟨(dihedral_subgroup_classification hn H).1, ?_,
    (dihedral_subgroup_classification hn H).2.2.1, ?_⟩
  · by_cases hH : H ≤ TauCeti.dihedralRotations n
    · obtain ⟨d, hEq, huniq⟩ := (isDihedralType1_iff_exists_unique hn H).mp
        ((isDihedralType1_iff_le_rotations hn H).mpr hH)
      refine ⟨.inl d, hEq, ?_⟩; rintro (d' | ⟨d', i'⟩) hEq'
      · exact congrArg Sum.inl (huniq d' hEq')
      · dsimp only [Sum.elim] at hEq'
        rw [hEq', dihedralType2GenSubgroup_eq_dihedralSubgroup hn d'.dvd_self] at hH
        exact absurd hH (DihedralGroup.dihedralSubgroup_not_le_rotations n (n / d'.1) _)
    · obtain ⟨p, hEq, huniq⟩ := (isDihedralType2Gen_iff_exists_unique hn H).mp
        ((isDihedralType2_iff_not_le_rotations hn H).mpr hH)
      refine ⟨.inr p, hEq, ?_⟩; rintro (d' | p') hEq'
      · exact absurd ((isDihedralType1_iff_le_rotations hn H).mp ⟨d'.1, d'.dvd_self, hEq'⟩) hH
      · exact congrArg Sum.inr (huniq p' hEq')
  · rintro d i rfl
    exact ⟨⟨dihedralType2GenSubgroupMulEquiv hn d.dvd_self⟩,
      index_dihedralType2GenSubgroup hn d.dvd_self⟩

end SubgroupClassification

end Papers.arxiv_2511_00433

end
