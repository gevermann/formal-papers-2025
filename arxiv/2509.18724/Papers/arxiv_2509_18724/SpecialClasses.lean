module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoqing Wang, "Semigroup rings and algebraically independent sequences with respect to idempotents
in commutative semigroups", arXiv:2509.18724 (v1), https://arxiv.org/abs/2509.18724v1. Original
paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2509_18724/README.md. -/

public import Papers.arxiv_2509_18724.GeneralBounds
public import Papers.arxiv_2509_18724.CharP
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Clifford and Archimedean Semigroups and Shared Section 3 Structure Lemmas

Section 3 specializations for commutative Clifford and Archimedean semigroups of Guoqing Wang,
"Semigroup rings and algebraically independent sequences with respect to idempotents in commutative
semigroups" (`arXiv:2509.18724v1`), together with shared structural helpers for elementary and
direct-product cyclic semigroups.

## Main declarations

* `Papers.arxiv_2509_18724.maximalSubgroupCommGroup`,
  `Papers.arxiv_2509_18724.addCommGroupOfIsSubgroupSet`: commutative group structures on maximal
  subgroups and subgroup subsemigroups of commutative semigroups.
* `Papers.arxiv_2509_18724.greenJ_ofAdd_iff_greenH`,
  `Papers.arxiv_2509_18724.greenJLE_iff_eq_or_exists_add`,
  `Papers.arxiv_2509_18724.maximalSubgroup_exponent_dvd_and_lt_top`,
  `Papers.arxiv_2509_18724.isSplittingField_of_isAlgClosed_charZero`,
  `Papers.arxiv_2509_18724.exists_finsetSum_eq_second_of_chain`: shared commutative Green-order,
  finiteness, and chain-sum helpers.
* `Papers.arxiv_2509_18724.clifford_epsilon_and_schutzenbergerGroup`,
  `Papers.arxiv_2509_18724.clifford_algZeroSumConst_eq_iSup`: Clifford semigroup
  characterizations ($\varepsilon_a = 0$, $\Gamma(H_a) \cong H_a$, and $d(S, K) = \max_H d(H, K)$).
* `Papers.arxiv_2509_18724.uniqueIdempotentPoset`,
  `Papers.arxiv_2509_18724.uniqueIdempotentPoset_spec`,
  `Papers.arxiv_2509_18724.uniqueIdempotentPoset_val_eq_idemp`,
  `Papers.arxiv_2509_18724.archimedean_subgroup_subset_uniqueIdempotent`,
  `Papers.arxiv_2509_18724.archimedean_algZeroSumConst_eq_max`: Archimedean characterizations
  $d(S, K) = \max(\Psi(S), d(G_S, K))$ and Davenport equality cases.

## Source correspondence

`Semigroupring.tex` (`arXiv:2509.18724v1`):
 and .

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_18724

open AddCommSemigroup

private lemma univ_nonempty_of_pos {n : ℕ} (h : 0 < n) :
    (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩

section SubgroupHelpers
attribute [local instance] schutzenbergerGroupCommGroup

/-- Commutative group instance on `Semigroup.IdempotentPoset.MaximalSubgroup e` when `S` is
commutative. -/
@[instance_reducible] noncomputable def maximalSubgroupCommGroup {S : Type*} [AddCommSemigroup S]
    (e : Semigroup.IdempotentPoset (Multiplicative S)) :
    CommGroup (Semigroup.IdempotentPoset.MaximalSubgroup e) :=
  { (inferInstance : Group (Semigroup.IdempotentPoset.MaximalSubgroup e)) with
    mul_comm := fun a b ↦ Semigroup.IdempotentPoset.MaximalSubgroup.ext (mul_comm a.val b.val) }

/-- Commutative additive group instance on an `AddSubsemigroup S` whose multiplicative image is a
subgroup set (`Semigroup.IsSubgroupSet`). -/
@[instance_reducible] noncomputable def addCommGroupOfIsSubgroupSet {S : Type*}
    [AddCommSemigroup S] {H : AddSubsemigroup S}
    (hH : Semigroup.IsSubgroupSet (Multiplicative.ofAdd '' (H : Set S))) :
    AddCommGroup ↥H :=
  let _ : Zero ↥H := ⟨⟨Multiplicative.toAdd hH.choose,
    let ⟨_, hx, hxe⟩ := hH.choose_spec.1
    (congrArg Multiplicative.toAdd hxe) ▸ hx⟩⟩
  let _ : Neg ↥H := ⟨fun x ↦
    let hw := (hH.choose_spec.2.2.2.2 (Multiplicative.ofAdd x.1) ⟨x.1, x.2, rfl⟩).choose_spec
    ⟨Multiplicative.toAdd
        (hH.choose_spec.2.2.2.2 (Multiplicative.ofAdd x.1) ⟨x.1, x.2, rfl⟩).choose,
      let ⟨_, hy, hyw⟩ := hw.1
      (congrArg Multiplicative.toAdd hyw) ▸ hy⟩⟩
  { add := (· + ·)
    add_assoc := add_assoc
    add_comm := add_comm
    zero := 0
    zero_add := fun x ↦ Subtype.ext (congrArg Multiplicative.toAdd
      (hH.choose_spec.2.2.1 (Multiplicative.ofAdd x.1) ⟨x.1, x.2, rfl⟩).1)
    add_zero := fun x ↦ Subtype.ext (congrArg Multiplicative.toAdd
      (hH.choose_spec.2.2.1 (Multiplicative.ofAdd x.1) ⟨x.1, x.2, rfl⟩).2)
    nsmul := nsmulRec
    nsmul_zero := fun _ ↦ rfl
    nsmul_succ := fun _ _ ↦ rfl
    neg := (- ·)
    zsmul := zsmulRec
    zsmul_zero' := fun _ ↦ rfl
    zsmul_succ' := fun _ _ ↦ rfl
    zsmul_neg' := fun _ _ ↦ rfl
    neg_add_cancel := fun x ↦ Subtype.ext (congrArg Multiplicative.toAdd
      (hH.choose_spec.2.2.2.2 (Multiplicative.ofAdd x.1) ⟨x.1, x.2, rfl⟩).choose_spec.2.2) }

private lemma sSup_range_eq_of_le {α : Type*} (f : α → ℕ) {d : ℕ}
    (hle : ∀ x : α, f x ≤ d) (hge : d = 0 ∨ ∃ x : α, d ≤ f x) :
    sSup (Set.range f) = d := by
  rcases hge with rfl | ⟨x, hx⟩
  · have hsub : Set.range f ⊆ {0} := by
      rintro _ ⟨a, rfl⟩; simp only [Set.mem_singleton_iff]; have := hle a; omega
    rcases Set.eq_empty_or_nonempty (Set.range f) with he | hne
    · simp [he]
    · exact le_antisymm (csSup_le hne fun _ h ↦ (hsub h).le) (Nat.zero_le _)
  · have hbdd : BddAbove (Set.range f) := ⟨d, by rintro _ ⟨a, rfl⟩; exact hle a⟩
    exact le_antisymm (csSup_le ⟨f x, x, rfl⟩ (by rintro _ ⟨a, rfl⟩; exact hle a))
      (hx.trans (le_csSup hbdd ⟨x, rfl⟩))

private lemma addMonoid_exponent_congr {G H : Type*} [AddMonoid G] [AddMonoid H] (e : G ≃+ H) :
    AddMonoid.exponent G = AddMonoid.exponent H :=
  Nat.dvd_antisymm
    (AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x ↦ by
      rw [← e.symm_apply_apply x, ← map_nsmul, AddMonoid.exponent_nsmul_eq_zero, map_zero])
    (AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun y ↦ by
      rw [← e.apply_symm_apply y, ← map_nsmul, AddMonoid.exponent_nsmul_eq_zero, map_zero])

/-- In any commutative semigroup, Green's $\mathcal{J}$ and $\mathcal{H}$ relations coincide. -/
theorem greenJ_ofAdd_iff_greenH {S : Type*} [AddCommSemigroup S] {x y : S} :
    Semigroup.GreenJ (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔
      Semigroup.GreenH (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) := by
  have hJL : ∀ u v : S, Semigroup.GreenJLE (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) ↔
      Semigroup.GreenLLE (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) := fun u v ↦ by
    simp only [Semigroup.greenJLE_iff, Semigroup.greenLLE_iff]
    exact ⟨fun ⟨p, q, hpq⟩ ↦ ⟨p * q, by rw [mul_assoc, mul_comm q _, ← mul_assoc, hpq]⟩,
      fun ⟨p, hp⟩ ↦ ⟨p, 1, by rw [mul_one, hp]⟩⟩
  have hLR : ∀ u v : S, Semigroup.GreenLLE (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) ↔
      Semigroup.GreenRLE (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) := fun u v ↦ by
    simp only [Semigroup.greenLLE_iff, Semigroup.greenRLE_iff]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, by rw [mul_comm, hp]⟩, fun ⟨p, hp⟩ ↦ ⟨p, by rw [mul_comm, hp]⟩⟩
  rw [Semigroup.greenJ_iff, Semigroup.greenH_iff, Semigroup.greenL_iff, Semigroup.greenR_iff,
    hJL x y, hJL y x]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, ⟨(hLR x y).mp h1, (hLR y x).mp h2⟩⟩, fun ⟨hL, _⟩ ↦ hL⟩

/-- In any commutative semigroup, $a \le_{\mathcal{J}} b$ holds iff $a = b$ or $\exists c,\,
b + c = a$. -/
theorem greenJLE_iff_eq_or_exists_add {S : Type*} [AddCommSemigroup S] {a b : S} :
    Semigroup.GreenJLE (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      a = b ∨ ∃ c : S, b + c = a := by
  simp only [Semigroup.greenJLE_iff]; constructor
  · rintro ⟨u, v, huv⟩
    cases u with
    | one =>
      rw [one_mul] at huv; cases v with
      | one =>
        rw [mul_one] at huv
        exact Or.inl (Multiplicative.ofAdd.injective (WithOne.coe_inj.mp huv)).symm
      | coe s =>
        rw [← WithOne.coe_mul] at huv
        exact Or.inr ⟨Multiplicative.toAdd s, Multiplicative.ofAdd.injective (WithOne.coe_inj.mp
          huv)⟩
    | coe r =>
      cases v with
      | one =>
        rw [mul_one, ← WithOne.coe_mul] at huv
        exact Or.inr ⟨Multiplicative.toAdd r, by
          rw [add_comm]; exact Multiplicative.ofAdd.injective (WithOne.coe_inj.mp huv)⟩
      | coe s =>
        rw [← WithOne.coe_mul, ← WithOne.coe_mul] at huv
        exact Or.inr ⟨Multiplicative.toAdd r + Multiplicative.toAdd s, by
          have := Multiplicative.ofAdd.injective (WithOne.coe_inj.mp huv)
          change (Multiplicative.toAdd r + b) + Multiplicative.toAdd s = a at this
          rw [← this]; ac_rfl⟩
  · rintro (rfl | ⟨c, rfl⟩)
    · exact Semigroup.GreenJLE.refl _
    · exact Semigroup.greenJLE_mul_right (Multiplicative.ofAdd b) (Multiplicative.ofAdd c)

/-- Every maximal subgroup $H_e$ of a finite commutative semigroup has exponent dividing $\exp(S)$
and finite algebraic zero-sum constant over any field $K$ satisfying the splitting-field or
prime-power exponent condition. -/
theorem maximalSubgroup_exponent_dvd_and_lt_top {S K : Type*}
    [AddCommSemigroup S] [Fintype S] (hP : Semigroup.IsPeriodic (Multiplicative S)) [Field K]
    (hcond : IsSplittingField S hP K ∨
      ∃ p : ℕ, p.Prime ∧ CharP K p ∧ ∃ t : ℕ, (AddSemigroup.exponent S hP : ℕ) = p ^ t)
    (e : Semigroup.IdempotentPoset (Multiplicative S)) :
    let _ := maximalSubgroupCommGroup e
    AddMonoid.exponent (Additive (Semigroup.IdempotentPoset.MaximalSubgroup e)) ∣
        (AddSemigroup.exponent S hP : ℕ) ∧
      AddCommGroup.enatAlgZeroSumConst
          (Additive (Semigroup.IdempotentPoset.MaximalSubgroup e)) K < ⊤ := by
  let _ := maximalSubgroupCommGroup e
  let a : S := Multiplicative.toAdd e.val
  have he_idem : IsIdempotentElem (Multiplicative.ofAdd a) := e.isIdempotent
  have hSt : (stabIn S (Multiplicative.toAdd ''
      Semigroup.greenHClass (Multiplicative.ofAdd a))).Nonempty := by
    refine ⟨a, ?_⟩; rw [mem_stabIn_iff]; rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy, congrArg Multiplicative.toAdd (he_idem.mul_eq_right_of_greenRLE hy.greenR.1).symm⟩
  have heq_equiv : Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a)) ≃+
      Additive (Semigroup.IdempotentPoset.MaximalSubgroup e) :=
    MulEquiv.toAdditive (Semigroup.schutzenbergerGroupEquivMaximalSubgroup e)
  have heq_exp := addMonoid_exponent_congr heq_equiv
  have hdvd : AddMonoid.exponent (Additive (Semigroup.IdempotentPoset.MaximalSubgroup e)) ∣
      (AddSemigroup.exponent S hP : ℕ) := by
    rw [← heq_exp]; exact exponent_schutzenbergerGroup_dvd_exponent hP hSt
  refine ⟨hdvd, ?_⟩
  have hfinG : Finite (Semigroup.IdempotentPoset.MaximalSubgroup e) :=
    Finite.of_injective (fun x : Semigroup.IdempotentPoset.MaximalSubgroup e ↦ x.val)
      fun _ _ h ↦ Semigroup.IdempotentPoset.MaximalSubgroup.ext h
  have hfinA : Finite (Additive (Semigroup.IdempotentPoset.MaximalSubgroup e)) :=
    @Finite.of_equiv _ _ hfinG Additive.ofMul
  rcases hcond with hSplit | ⟨p, hp, _, t, ht⟩
  · have hsch := (hSplit.schutzenbergerGroup hSt).2
    have : HasEnoughRootsOfUnity K
        (AddMonoid.exponent (Additive (Semigroup.IdempotentPoset.MaximalSubgroup e))) :=
      heq_exp ▸ hsch
    exact AddCommGroup.enatAlgZeroSumConst_lt_top_of_hasEnoughRootsOfUnity _ K
  · exact (IsAddPGroup.of_exponent_dvd_pow (ht ▸ hdvd)).enatAlgZeroSumConst_lt_top_of_charP hp K

/-- Every algebraically closed field of characteristic zero is a splitting field of every finite
commutative semigroup. -/
theorem isSplittingField_of_isAlgClosed_charZero {S K : Type*} [AddCommSemigroup S]
    [Fintype S] (hP : Semigroup.IsPeriodic (Multiplicative S)) [Field K] [IsAlgClosed K]
    [CharZero K] : IsSplittingField S hP K := by
  rw [isSplittingField_iff_hasEnoughRootsOfUnity]
  have hne : NeZero ((AddSemigroup.exponent S hP : ℕ) : K) :=
    ⟨Nat.cast_ne_zero.mpr (AddSemigroup.exponent S hP).pos.ne'⟩
  exact IsSepClosed.hasEnoughRootsOfUnity K (AddSemigroup.exponent S hP : ℕ)

/-- For any nonempty strict principal-ideal chain $f(0) \prec_{\mathcal{H}} f(1) \prec_{\mathcal{H}}
\dots \prec_{\mathcal{H}} f(\ell)$ ($\ell > 0$), $f(1)$ decomposes as a finitary sum of $\ell$
elements of $S$. -/
theorem exists_finsetSum_eq_second_of_chain {S : Type*} [AddCommSemigroup S] {ℓ : ℕ}
    (hℓ : 0 < ℓ) {f : Fin (ℓ + 1) → S}
    (hf : ∀ i : Fin ℓ, Semigroup.GreenJLE (Multiplicative.ofAdd (f i.castSucc))
        (Multiplicative.ofAdd (f i.succ)) ∧
      ¬ Semigroup.GreenH (Multiplicative.ofAdd (f i.castSucc))
        (Multiplicative.ofAdd (f i.succ))) :
    ∃ g : Fin ℓ → S,
      finsetSum Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ⟩⟩) g = f 1 := by
  classical
  have hex_step : ∀ i : Fin (ℓ - 1), ∃ d : S,
      f ⟨ℓ - i.1, by omega⟩ + d = f ⟨ℓ - (i.1 + 1), by omega⟩ := fun i ↦ by
    obtain ⟨hJ, hnH⟩ := hf ⟨ℓ - 1 - i.1, by omega⟩
    rcases greenJLE_iff_eq_or_exists_add.mp hJ with heq | ⟨d, hd⟩
    · exact False.elim (hnH (heq ▸ Semigroup.GreenH.refl _))
    · have hi1 : (⟨ℓ - 1 - i.1 + 1, by omega⟩ : Fin (ℓ + 1)) = ⟨ℓ - i.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hi2 : (⟨ℓ - 1 - i.1, by omega⟩ : Fin (ℓ + 1)) = ⟨ℓ - (i.1 + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hd' : f ⟨ℓ - 1 - i.1 + 1, by omega⟩ + d = f ⟨ℓ - 1 - i.1, by omega⟩ := by
        simpa only [Fin.castSucc_mk, Fin.succ_mk] using hd
      rw [hi1, hi2] at hd'; exact ⟨d, hd'⟩
  let g : Fin ℓ → S := fun i ↦
    if hi : i.1 = 0 then f ⟨ℓ, by omega⟩ else (hex_step ⟨i.1 - 1, by omega⟩).choose
  refine ⟨g, ?_⟩
  have hsum_pref : ∀ k : ℕ, (hk : k < ℓ) →
      finsetSum (Finset.univ.filter (fun i : Fin ℓ ↦ i.1 ≤ k))
          ⟨⟨0, hℓ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le k⟩⟩ g =
        f ⟨ℓ - k, by omega⟩ := fun k hk ↦ by
    induction k with
    | zero =>
      have hI : Finset.univ.filter (fun i : Fin ℓ ↦ i.1 ≤ 0) = {⟨0, hℓ⟩} := by
        ext i; simp [Fin.ext_iff]
      refine (finsetSum_congr _ (Finset.singleton_nonempty _) hI fun _ _ ↦ rfl).trans ?_
      rw [finsetSum_singleton]; simp [g]
    | succ k ih =>
      let idx : Fin ℓ := ⟨k + 1, hk⟩
      let prev := Finset.univ.filter (fun i : Fin ℓ ↦ i.1 ≤ k)
      have hprev : prev.Nonempty :=
        ⟨⟨0, hℓ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le k⟩⟩
      have hidx_not : idx ∉ prev := by
        simp only [prev, Finset.mem_filter, Finset.mem_univ, true_and, idx]; omega
      have hEq : Finset.univ.filter (fun i : Fin ℓ ↦ i.1 ≤ k + 1) = insert idx prev := by
        ext i; simp only [prev, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.ext_iff, idx]; omega
      refine (finsetSum_congr _ (Finset.insert_nonempty idx prev) hEq fun _ _ ↦ rfl).trans ?_
      rw [finsetSum_insert hprev hidx_not, ih (by omega), add_comm]
      have hg_idx : g idx = (hex_step ⟨k, by omega⟩).choose := by
        by_cases h0 : idx.1 = 0
        · exfalso; dsimp only [idx] at h0; omega
        · simp only [g, h0, ↓reduceDIte]
      rw [hg_idx]; exact (hex_step ⟨k, by omega⟩).choose_spec
  have hEq : Finset.univ.filter (fun i : Fin ℓ ↦ i.1 ≤ ℓ - 1) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  refine (finsetSum_congr (univ_nonempty_of_pos hℓ)
    ⟨⟨0, hℓ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le (ℓ - 1)⟩⟩
    hEq.symm fun _ _ ↦ rfl).trans ?_
  rw [hsum_pref (ℓ - 1) (by omega)]
  exact congrArg f (Fin.ext (by
    change ℓ - (ℓ - 1) = 1 % (ℓ + 1); rw [Nat.mod_eq_of_lt (by omega)]; omega))

private lemma sdiff_nonempty_of_ne_univ' {m : ℕ} {I : Finset (Fin m)} (h : I ≠ Finset.univ) :
    (Finset.univ \ I).Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun hJe ↦
    h (Finset.eq_univ_of_forall fun i ↦
      (Finset.sdiff_eq_empty_iff_subset.mp hJe) (Finset.mem_univ i))

private lemma finsetSum_univ_sdiff' {S : Type*} [AddCommSemigroup S] {m : ℕ} (hm : 0 < m)
    {I : Finset (Fin m)} (hI : I.Nonempty) (hJ : (Finset.univ \ I).Nonempty) (f : Fin m → S) :
    finsetSum Finset.univ (univ_nonempty_of_pos hm) f =
      finsetSum I hI f + finsetSum (Finset.univ \ I) hJ f := by
  have hunion : I ∪ (Finset.univ \ I) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ I)
  exact (finsetSum_congr (univ_nonempty_of_pos hm) _ hunion.symm fun _ _ ↦ rfl).trans
    (finsetSum_union_of_disjoint hI hJ disjoint_sdiff_self_right f)

private lemma finsetSum_const_idemp {ι S : Type*} [AddCommSemigroup S] (I : Finset ι)
    (hI : I.Nonempty) {e : S} (he : IsIdempotentElem (Multiplicative.ofAdd e)) :
    finsetSum I hI (fun _ ↦ e) = e := by
  rw [finsetSum_const]; exact AddSemigroup.posNsmul_eq_of_isIdempotentElem he _

private lemma finsetSum_ite_eq_add_of_sdiff {S : Type*} [AddCommSemigroup S] {m : ℕ} (hm : 0 < m)
    {I : Finset (Fin m)} (hI : I.Nonempty) (hJ : (Finset.univ \ I).Nonempty)
    {e : S} (he : IsIdempotentElem (Multiplicative.ofAdd e)) (g : Fin m → S) :
    finsetSum Finset.univ (univ_nonempty_of_pos hm) (fun i ↦ if i ∈ I then e else g i) =
      e + finsetSum (Finset.univ \ I) hJ g := by
  classical
  let f := fun i : Fin m ↦ if i ∈ I then e else g i
  rw [finsetSum_univ_sdiff' hm hI hJ f]
  congr 1
  · exact (finsetSum_congr hI hI rfl fun i hi ↦ by simp [f, hi]).trans
      (finsetSum_const_idemp I hI he)
  · exact finsetSum_congr hJ hJ rfl fun i hi ↦ by simp [f, (Finset.mem_sdiff.mp hi).2]

end SubgroupHelpers

section CliffordSemigroups
attribute [local instance] schutzenbergerGroupCommGroup

/-- In a commutative periodic regular (Clifford) semigroup $S$, for every $a \in S$,
$\varepsilon_a = 0$, $H_a$ is a maximal subgroup containing $a$, and $\Gamma(H_a) \cong H_a$. -/
theorem clifford_epsilon_and_schutzenbergerGroup {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (hReg : Semigroup.IsRegular (Multiplicative S))
    (a : S) :
    epsilon hP a = 0 ∧
      Semigroup.IsSubgroupSet (Semigroup.greenHClass (Multiplicative.ofAdd a)) ∧
      ∃ e : Semigroup.IdempotentPoset (Multiplicative S),
        let _ := maximalSubgroupCommGroup e
        Multiplicative.ofAdd a ∈ Semigroup.greenHClass e.val ∧
          Semigroup.greenHClass (Multiplicative.ofAdd a) = Semigroup.greenHClass e.val ∧
          Nonempty (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a) ≃*
            Semigroup.IdempotentPoset.MaximalSubgroup e) ∧
          Nonempty (Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a)) ≃+
            Additive (Semigroup.IdempotentPoset.MaximalSubgroup e)) := by
  have hmem : Semigroup.MemSubgroup (Multiplicative.ofAdd a) :=
    (isRegular_iff_forall_memSubgroup S).mp hReg a
  have hsubH : Semigroup.IsSubgroupSet (Semigroup.greenHClass (Multiplicative.ofAdd a)) :=
    Semigroup.memSubgroup_iff_isSubgroupSet_greenHClass.mp hmem
  have heps : epsilon hP a = 0 := (epsilon_eq_zero_iff_isSubgroupSet_greenHClass hP).mpr hsubH
  obtain ⟨e₀, he₀, he₀_idem⟩ := Semigroup.memSubgroup_iff_exists_idempotent_greenH.mp hmem
  let e : Semigroup.IdempotentPoset (Multiplicative S) := ⟨e₀, he₀_idem⟩
  let _ := maximalSubgroupCommGroup e
  let equivM := schutzenbergerGroupEquivMaximalSubgroupOfMem (S := S) (a := a) (e := e) he₀
  refine ⟨heps, hsubH, e, he₀, Semigroup.greenHClass_eq_of_greenH he₀, ⟨equivM⟩,
    ⟨MulEquiv.toAdditive equivM⟩⟩

/-- For a finite commutative Clifford semigroup $S$ and field $K$ satisfying either the
splitting-field or $p$-power characteristic condition,
$d(S, K) = \max_{a \in S} d(\Gamma(H_a), K) = \max_H d(H, K)$ in both $\mathbb{N}\infty$ and
$\mathbb{N}$. -/
theorem clifford_algZeroSumConst_eq_iSup {S K : Type*} [AddCommSemigroup S] [Fintype S]
    {hP : Semigroup.IsPeriodic (Multiplicative S)} [Field K]
    (hReg : Semigroup.IsRegular (Multiplicative S))
    (hcond : IsSplittingField S hP K ∨
      ∃ p : ℕ, p.Prime ∧ CharP K p ∧ ∃ t : ℕ, (AddSemigroup.exponent S hP : ℕ) = p ^ t) :
    enatAlgZeroSumConst S K hP < ⊤ ∧
      enatAlgZeroSumConst S K hP = (⨆ a : S, schutzenbergerInv S K hP a) ∧
      enatAlgZeroSumConst S K hP =
        (⨆ e : Semigroup.IdempotentPoset (Multiplicative S),
          @AddCommGroup.enatAlgZeroSumConst
            (Additive (Semigroup.IdempotentPoset.MaximalSubgroup e)) K
            (@Additive.addCommGroup _ (maximalSubgroupCommGroup e)) _) ∧
      enatAlgZeroSumConst S K hP =
        (⨆ H : {H : AddSubsemigroup S //
            Semigroup.IsSubgroupSet (Multiplicative.ofAdd '' (H : Set S))},
          @AddCommGroup.enatAlgZeroSumConst ↥H.1 K (addCommGroupOfIsSubgroupSet H.2) _) ∧
      algZeroSumConst S K hP = Finset.univ.sup (fun a : S ↦ finSchutzenbergerInv S K hP a) ∧
      algZeroSumConst S K hP = sSup (Set.range (fun H : {H : AddSubsemigroup S //
          Semigroup.IsSubgroupSet (Multiplicative.ofAdd '' (H : Set S))} ↦
        @AddCommGroup.algZeroSumConst ↥H.1 K (addCommGroupOfIsSubgroupSet H.2) _)) := by
  obtain ⟨hfin, ⟨hlow_e, hup_e, _⟩, ⟨hlow_n, hup_n, _⟩⟩ :=
    finite_enatAlgZeroSumConst_lt_top_and_bounds hcond
  have heps0 : ∀ a : S, epsilon hP a = 0 :=
    fun a ↦ (clifford_epsilon_and_schutzenbergerGroup hP hReg a).1
  have h1_e : enatAlgZeroSumConst S K hP = ⨆ a : S, schutzenbergerInv S K hP a :=
    le_antisymm (hup_e.trans (iSup_le fun a ↦ le_iSup_of_le a (by simp [heps0 a]))) hlow_e
  have h1_n : algZeroSumConst S K hP =
      Finset.univ.sup (fun a : S ↦ finSchutzenbergerInv S K hP a) :=
    le_antisymm (hup_n.trans (Finset.sup_le fun a _ ↦
      le_trans (by simp [heps0 a]) (Finset.le_sup (Finset.mem_univ a)))) hlow_n
  have hmax_sub_eq : ∀ e : Semigroup.IdempotentPoset (Multiplicative S),
      @AddCommGroup.enatAlgZeroSumConst
          (Additive (Semigroup.IdempotentPoset.MaximalSubgroup e)) K
          (@Additive.addCommGroup _ (maximalSubgroupCommGroup e)) _ =
        schutzenbergerInv S K hP (Multiplicative.toAdd e.val) := fun e ↦ by
    let a := Multiplicative.toAdd e.val
    let _ := maximalSubgroupCommGroup e
    have hsub : Semigroup.IsSubgroupSet (Semigroup.greenHClass (Multiplicative.ofAdd a)) :=
      (clifford_epsilon_and_schutzenbergerGroup hP hReg a).2.1
    rw [schutzenbergerInv_eq_of_isSubgroupSet_greenHClass S K hP hsub]
    exact AddCommGroup.enatAlgZeroSumConst_congr K
      (MulEquiv.toAdditive (Semigroup.schutzenbergerGroupEquivMaximalSubgroup e)).symm
  have h2_e : enatAlgZeroSumConst S K hP =
      ⨆ e : Semigroup.IdempotentPoset (Multiplicative S),
        @AddCommGroup.enatAlgZeroSumConst
          (Additive (Semigroup.IdempotentPoset.MaximalSubgroup e)) K
          (@Additive.addCommGroup _ (maximalSubgroupCommGroup e)) _ := by
    rw [h1_e]; refine le_antisymm (iSup_le fun a ↦ ?_) (iSup_le fun e ↦ ?_)
    · obtain ⟨e, _, _, _, ⟨equivA⟩⟩ :=
        (clifford_epsilon_and_schutzenbergerGroup hP hReg a).2.2
      let _ := maximalSubgroupCommGroup e
      have hsub : Semigroup.IsSubgroupSet (Semigroup.greenHClass (Multiplicative.ofAdd a)) :=
        (clifford_epsilon_and_schutzenbergerGroup hP hReg a).2.1
      rw [schutzenbergerInv_eq_of_isSubgroupSet_greenHClass S K hP hsub,
        AddCommGroup.enatAlgZeroSumConst_congr K equivA]
      exact le_iSup (fun e : Semigroup.IdempotentPoset (Multiplicative S) ↦
        @AddCommGroup.enatAlgZeroSumConst
          (Additive (Semigroup.IdempotentPoset.MaximalSubgroup e)) K
          (@Additive.addCommGroup _ (maximalSubgroupCommGroup e)) _) e
    · rw [hmax_sub_eq e]; exact le_iSup (schutzenbergerInv S K hP) (Multiplicative.toAdd e.val)
  have hsub_le : ∀ H : {H : AddSubsemigroup S //
      Semigroup.IsSubgroupSet (Multiplicative.ofAdd '' (H : Set S))},
      @AddCommGroup.enatAlgZeroSumConst ↥H.1 K (addCommGroupOfIsSubgroupSet H.2) _ ≤
        enatAlgZeroSumConst S K hP := fun H ↦ by
    let instG := addCommGroupOfIsSubgroupSet H.2
    have h1 : @AddCommGroup.enatAlgZeroSumConst ↥H.1 K instG _ =
        @enatAlgZeroSumConst ↥H.1 K instG.toAddCommMonoid.toAddCommSemigroup
          (isPeriodic_addSubsemigroup hP H.1) _ :=
      (@enatAlgZeroSumConst_eq_addCommGroup K _ (↥H.1) instG
        (isPeriodic_addSubsemigroup hP H.1)).symm
    have h2 : @enatAlgZeroSumConst ↥H.1 K instG.toAddCommMonoid.toAddCommSemigroup
          (isPeriodic_addSubsemigroup hP H.1) _ =
        enatAlgZeroSumConst ↥H.1 K (isPeriodic_addSubsemigroup hP H.1) :=
      @enatAlgZeroSumConst_congr ↥H.1 ↥H.1 K instG.toAddCommMonoid.toAddCommSemigroup _ _
        (isPeriodic_addSubsemigroup hP H.1) (isPeriodic_addSubsemigroup hP H.1)
        { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
          map_add' := fun _ _ ↦ rfl }
    rw [h1, h2]
    exact enatAlgZeroSumConst_addSubsemigroup_le S hP H.1 K
  have he_to_H : ∀ e : Semigroup.IdempotentPoset (Multiplicative S),
      ∃ H : {H : AddSubsemigroup S //
        Semigroup.IsSubgroupSet (Multiplicative.ofAdd '' (H : Set S))},
        @AddCommGroup.enatAlgZeroSumConst
            (Additive (Semigroup.IdempotentPoset.MaximalSubgroup e)) K
            (@Additive.addCommGroup _ (maximalSubgroupCommGroup e)) _ =
          @AddCommGroup.enatAlgZeroSumConst ↥H.1 K (addCommGroupOfIsSubgroupSet H.2) _ := fun e ↦ by
    let _ := maximalSubgroupCommGroup e
    have hG : Semigroup.IsSubgroupSet (Semigroup.greenHClass e.val) :=
      Semigroup.isSubgroupSet_greenHClass_of_isIdempotentElem e.isIdempotent
    obtain ⟨_, _, _, _, hG_mul, _⟩ := id hG
    let He : AddSubsemigroup S :=
      { carrier := Multiplicative.toAdd '' Semigroup.greenHClass e.val
        add_mem' := by
          rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x * y, hG_mul x hx y hy, rfl⟩ }
    have hHe_img : Multiplicative.ofAdd '' (He : Set S) = Semigroup.greenHClass e.val := by
      ext z; simp only [He, Set.mem_image, SetLike.mem_coe]
      exact ⟨fun ⟨w, ⟨y, hy, hyw⟩, hzw⟩ ↦ by subst hzw hyw; exact hy,
        fun hz ↦ ⟨Multiplicative.toAdd z, ⟨z, hz, rfl⟩, rfl⟩⟩
    have hHe_sub : Semigroup.IsSubgroupSet (Multiplicative.ofAdd '' (He : Set S)) :=
      hHe_img ▸ hG
    let _ := addCommGroupOfIsSubgroupSet hHe_sub
    let eqv : Additive (Semigroup.IdempotentPoset.MaximalSubgroup e) ≃+ ↥He :=
      { toFun := fun x ↦ ⟨Multiplicative.toAdd x.toMul.val, ⟨x.toMul.val, x.toMul.mem, rfl⟩⟩
        invFun := fun y ↦ Additive.ofMul ⟨Multiplicative.ofAdd y.1, hHe_img ▸ ⟨y.1, y.2, rfl⟩⟩
        left_inv := fun _ ↦ Additive.toMul.injective (Semigroup.IdempotentPoset.MaximalSubgroup.ext
          rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_add' := fun _ _ ↦ Subtype.ext rfl }
    exact ⟨⟨He, hHe_sub⟩, @AddCommGroup.enatAlgZeroSumConst_congr _ ↥He K
      (@Additive.addCommGroup _ (maximalSubgroupCommGroup e))
      (addCommGroupOfIsSubgroupSet hHe_sub) _ eqv⟩
  have h3_e : enatAlgZeroSumConst S K hP =
      ⨆ H : {H : AddSubsemigroup S //
          Semigroup.IsSubgroupSet (Multiplicative.ofAdd '' (H : Set S))},
        @AddCommGroup.enatAlgZeroSumConst ↥H.1 K (addCommGroupOfIsSubgroupSet H.2) _ := by
    refine le_antisymm ?_ (iSup_le hsub_le)
    rw [h2_e]; refine iSup_le fun e ↦ ?_
    obtain ⟨H, hH_eq⟩ := he_to_H e; rw [hH_eq]
    exact le_iSup (fun H : {H : AddSubsemigroup S //
        Semigroup.IsSubgroupSet (Multiplicative.ofAdd '' (H : Set S))} ↦
      @AddCommGroup.enatAlgZeroSumConst ↥H.1 K (addCommGroupOfIsSubgroupSet H.2) _) H
  have h3_n : algZeroSumConst S K hP = sSup (Set.range (fun H : {H : AddSubsemigroup S //
      Semigroup.IsSubgroupSet (Multiplicative.ofAdd '' (H : Set S))} ↦
      @AddCommGroup.algZeroSumConst ↥H.1 K (addCommGroupOfIsSubgroupSet H.2) _)) := by
    refine (sSup_range_eq_of_le _ (fun H ↦ ?_) ?_).symm
    · rw [AddCommGroup.algZeroSumConst_def, algZeroSumConst_def]
      exact ENat.toNat_le_of_le_natCast ((hsub_le H).trans_eq (ENat.natCast_toNat hfin.ne).symm)
    · by_cases hEmpty : IsEmpty S
      · left; exact algZeroSumConst_eq_zero_of_isEmpty hP
      · right; rw [not_isEmpty_iff] at hEmpty
        obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (finSchutzenbergerInv S K hP)
        obtain ⟨e, _, _, _, ⟨equivA⟩⟩ :=
          (clifford_epsilon_and_schutzenbergerGroup hP hReg a).2.2
        let _ := maximalSubgroupCommGroup e
        obtain ⟨H, hH_eq⟩ := he_to_H e
        have hsub : Semigroup.IsSubgroupSet (Semigroup.greenHClass (Multiplicative.ofAdd a)) :=
          (clifford_epsilon_and_schutzenbergerGroup hP hReg a).2.1
        refine ⟨H, le_of_eq ?_⟩
        rw [h1_n, ha, finSchutzenbergerInv_def, schutzenbergerInv_eq_of_isSubgroupSet_greenHClass
          S K hP hsub, AddCommGroup.enatAlgZeroSumConst_congr K equivA, hH_eq,
          AddCommGroup.algZeroSumConst_def]
  exact ⟨hfin, h1_e, h2_e, h3_e, h1_n, h3_n⟩

end CliffordSemigroups

section ArchimedeanSemigroups
attribute [local instance] schutzenbergerGroupCommGroup

/-- The unique idempotent poset element of a finite nonempty commutative Archimedean semigroup. -/
noncomputable def uniqueIdempotentPoset {S : Type*} [AddCommSemigroup S] [Finite S] [Nonempty S]
    (hA : IsArchimedean S) : Semigroup.IdempotentPoset (Multiplicative S) :=
  let huniq := (isArchimedean_iff_existsUnique_isIdempotentElem S).mp hA
  ⟨Multiplicative.ofAdd huniq.choose, huniq.choose_spec.1⟩

/-- Every idempotent in a finite nonempty commutative Archimedean semigroup equals
`uniqueIdempotentPoset hA`. -/
theorem uniqueIdempotentPoset_spec {S : Type*} [AddCommSemigroup S] [Finite S] [Nonempty S]
    (hA : IsArchimedean S) (e : Semigroup.IdempotentPoset (Multiplicative S)) :
    e = uniqueIdempotentPoset hA := by
  have huniq := (isArchimedean_iff_existsUnique_isIdempotentElem S).mp hA
  exact Semigroup.IdempotentPoset.ext (congrArg Multiplicative.ofAdd
    (huniq.unique (e.isIdempotent : IsIdempotentElem (Multiplicative.ofAdd (Multiplicative.toAdd
      e.val))) huniq.choose_spec.1))

/-- The underlying idempotent `AddSemigroup.idemp hP a` equals `(uniqueIdempotentPoset hA).val`
in a finite nonempty commutative Archimedean semigroup. -/
theorem uniqueIdempotentPoset_val_eq_idemp {S : Type*} [AddCommSemigroup S] [Finite S] [Nonempty S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (hA : IsArchimedean S) (a : S) :
    (uniqueIdempotentPoset hA).val = Multiplicative.ofAdd (AddSemigroup.idemp hP a) :=
  congrArg Semigroup.IdempotentPoset.val (uniqueIdempotentPoset_spec hA
    ⟨Multiplicative.ofAdd (AddSemigroup.idemp hP a), AddSemigroup.isIdempotentElem_idemp hP a⟩).symm

/-- Every subgroup subsemigroup of a finite nonempty Archimedean commutative semigroup is contained
in the $\mathcal{H}$-class of its unique idempotent. -/
theorem archimedean_subgroup_subset_uniqueIdempotent {S : Type*} [AddCommSemigroup S] [Finite S]
    [Nonempty S] (hA : IsArchimedean S) (H : AddSubsemigroup S)
    (hH : Semigroup.IsSubgroupSet (Multiplicative.ofAdd '' (H : Set S))) :
    Multiplicative.ofAdd '' (H : Set S) ⊆ Semigroup.greenHClass (uniqueIdempotentPoset hA).val := by
  obtain ⟨e, he_sub, _⟩ := existsUnique_idempotent_subset_greenHClass_of_isSubgroupSet hH
  rwa [uniqueIdempotentPoset_spec hA e] at he_sub

private lemma greenJLE_uniqueIdempotent_of_isArchimedean {S : Type*} [AddCommSemigroup S]
    [Finite S] [Nonempty S] (hA : IsArchimedean S) (a : S) :
    Semigroup.GreenJLE (uniqueIdempotentPoset hA).val (Multiplicative.ofAdd a) := by
  let e := Multiplicative.toAdd (uniqueIdempotentPoset hA).val
  have he_idem : IsIdempotentElem (Multiplicative.ofAdd e) :=
    (uniqueIdempotentPoset hA).isIdempotent
  obtain ⟨n, t, hnt⟩ := hA e a
  rw [AddSemigroup.posNsmul_eq_of_isIdempotentElem he_idem n] at hnt
  exact Semigroup.GreenJLE.trans (by rw [← ofAdd_add, ← hnt]; exact Semigroup.GreenJLE.refl _)
    (Semigroup.greenJLE_mul_left (Multiplicative.ofAdd t) (Multiplicative.ofAdd a))

private lemma epsilon_eq_zero_iff_mem_uniqueIdempotent {S : Type*} [AddCommSemigroup S] [Finite S]
    [Nonempty S] (hP : Semigroup.IsPeriodic (Multiplicative S)) (hA : IsArchimedean S) (a : S) :
    epsilon hP a = 0 ↔
      Multiplicative.ofAdd a ∈ Semigroup.greenHClass (uniqueIdempotentPoset hA).val := by
  rw [epsilon_eq_zero_iff_isSubgroupSet_greenHClass hP]
  refine ⟨fun hH ↦ ?_, fun ha ↦ (Semigroup.greenHClass_eq_of_greenH ha) ▸
    Semigroup.isSubgroupSet_greenHClass_of_isIdempotentElem (uniqueIdempotentPoset hA).isIdempotent⟩
  obtain ⟨e, he_mem, he_idem⟩ := ((Semigroup.isSubgroupSet_greenHClass_tfae _).out 4 1).mp hH
  have he_eq : e = (uniqueIdempotentPoset hA).val := congrArg Semigroup.IdempotentPoset.val
    (uniqueIdempotentPoset_spec hA ⟨e, he_idem⟩)
  exact (he_eq ▸ he_mem).symm

private lemma mem_greenHClass_uniqueIdempotent_iff {S : Type*} [AddCommSemigroup S] [Finite S]
    [Nonempty S] (hA : IsArchimedean S) (y : S) :
    Multiplicative.ofAdd y ∈ Semigroup.greenHClass (uniqueIdempotentPoset hA).val ↔
      ∃ x : S, Multiplicative.toAdd (uniqueIdempotentPoset hA).val + x = y := by
  let e := Multiplicative.toAdd (uniqueIdempotentPoset hA).val
  refine ⟨fun hy ↦ ⟨y, ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  · exact congrArg Multiplicative.toAdd
      ((uniqueIdempotentPoset hA).isIdempotent.mul_eq_right_of_greenRLE hy.greenR.1)
  · have h1 : Semigroup.GreenJLE (Multiplicative.ofAdd y) (Multiplicative.ofAdd e) := by
      rw [← hx]
      exact Semigroup.greenJLE_mul_right (Multiplicative.ofAdd e) (Multiplicative.ofAdd x)
    have h2 : Semigroup.GreenJLE (Multiplicative.ofAdd e) (Multiplicative.ofAdd y) :=
      greenJLE_uniqueIdempotent_of_isArchimedean hA y
    exact greenJ_ofAdd_iff_greenH.mp ⟨h1, h2⟩

private lemma archimedean_stabIn_eq_empty_of_not_mem {S : Type*} [AddCommSemigroup S] [Finite S]
    [Nonempty S] (hP : Semigroup.IsPeriodic (Multiplicative S)) (hA : IsArchimedean S) {b : S}
    (hb : Multiplicative.ofAdd b ∉ Semigroup.greenHClass (uniqueIdempotentPoset hA).val) :
    stabIn S (Multiplicative.toAdd '' Semigroup.greenHClass (Multiplicative.ofAdd b)) = ∅ := by
  ext d; simp only [Set.mem_empty_iff_false, iff_false, mem_stabIn_iff]
  intro hstab
  have hid_stab : AddSemigroup.idemp hP d ∈
      stabIn S (Multiplicative.toAdd '' Semigroup.greenHClass (Multiplicative.ofAdd b)) := by
    let W := stabInAddSubsemigroup S
      (Multiplicative.toAdd '' Semigroup.greenHClass (Multiplicative.ofAdd b))
    have : d ∈ W := hstab
    rw [← coe_idemp_addSubsemigroup hP W ⟨d, this⟩]
    exact (AddSemigroup.idemp (isPeriodic_addSubsemigroup hP W) ⟨d, this⟩).2
  have he_add_b := hid_stab b ⟨Multiplicative.ofAdd b, Semigroup.mem_greenHClass_self _, rfl⟩
  have he_id : AddSemigroup.idemp hP d =
      Multiplicative.toAdd (uniqueIdempotentPoset hA).val :=
    Multiplicative.ofAdd.injective (uniqueIdempotentPoset_val_eq_idemp hP hA d).symm
  rw [he_id] at he_add_b
  obtain ⟨y, hy, hy_eq⟩ := he_add_b
  have hmem :=
    (mem_greenHClass_uniqueIdempotent_iff hA (Multiplicative.toAdd y)).mpr ⟨b, hy_eq.symm⟩
  exact hb (hy.symm.trans hmem)

private lemma archimedean_iSup_epsilon_eq_max {S K : Type*} [AddCommSemigroup S] [Finite S]
    [Nonempty S] (hP : Semigroup.IsPeriodic (Multiplicative S)) [Field K]
    (hA : IsArchimedean S) :
    let ePos := uniqueIdempotentPoset hA
    let _ := maximalSubgroupCommGroup ePos
    (⨆ a : S, (epsilon hP a : ℕ∞) * (idealChainDepth S a + 1) + schutzenbergerInv S K hP a) =
      max (maxIdealChainDepth S)
        (AddCommGroup.enatAlgZeroSumConst
          (Additive (Semigroup.IdempotentPoset.MaximalSubgroup ePos)) K) := by
  let _ : Fintype S := Fintype.ofFinite S
  let ePos := uniqueIdempotentPoset hA
  let _ := maximalSubgroupCommGroup ePos
  let G_S := Additive (Semigroup.IdempotentPoset.MaximalSubgroup ePos)
  have hmem_eq : ∀ a : S, Multiplicative.ofAdd a ∈ Semigroup.greenHClass ePos.val →
      (epsilon hP a : ℕ∞) * (idealChainDepth S a + 1) + schutzenbergerInv S K hP a =
        AddCommGroup.enatAlgZeroSumConst G_S K := fun a ha ↦ by
    have heps : epsilon hP a = 0 := (epsilon_eq_zero_iff_mem_uniqueIdempotent hP hA a).mpr ha
    have hsub : Semigroup.IsSubgroupSet (Semigroup.greenHClass (Multiplicative.ofAdd a)) :=
      (epsilon_eq_zero_iff_isSubgroupSet_greenHClass hP).mp heps
    rw [heps, Nat.cast_zero, zero_mul, zero_add,
      schutzenbergerInv_eq_of_isSubgroupSet_greenHClass S K hP hsub]
    exact AddCommGroup.enatAlgZeroSumConst_congr K
      (MulEquiv.toAdditive (schutzenbergerGroupEquivMaximalSubgroupOfMem ha))
  have hnot_eq : ∀ a : S, Multiplicative.ofAdd a ∉ Semigroup.greenHClass ePos.val →
      (epsilon hP a : ℕ∞) * (idealChainDepth S a + 1) + schutzenbergerInv S K hP a =
        idealChainDepth S a + 1 := fun a ha ↦ by
    have heps : epsilon hP a = 1 := by
      have h0 : epsilon hP a ≠ 0 := mt (epsilon_eq_zero_iff_mem_uniqueIdempotent hP hA a).mp ha
      have := epsilon_le_one hP a; omega
    have hst : ¬ (stabIn S (Multiplicative.toAdd ''
        Semigroup.greenHClass (Multiplicative.ofAdd a))).Nonempty := by
      rw [archimedean_stabIn_eq_empty_of_not_mem hP hA ha]; exact Set.not_nonempty_empty
    rw [heps, Nat.cast_one, one_mul, schutzenbergerInv_of_not_stabIn_nonempty S K hP hst, add_zero]
  have hchain_le : ∀ a : S, Multiplicative.ofAdd a ∉ Semigroup.greenHClass ePos.val →
      idealChainDepth S a + 1 ≤ maxIdealChainDepth S := fun a ha ↦
    (idealChainDepth_add_one_le_of_greenJLE_not_greenH
      (greenJLE_uniqueIdempotent_of_isArchimedean hA a) fun hH ↦ ha hH.symm).trans
      (idealChainDepth_le_maxIdealChainDepth _)
  refine le_antisymm (iSup_le fun a ↦ ?_) (max_le ?_ ?_)
  · by_cases ha : Multiplicative.ofAdd a ∈ Semigroup.greenHClass ePos.val
    · rw [hmem_eq a ha]; exact le_max_right _ _
    · rw [hnot_eq a ha]; exact (hchain_le a ha).trans (le_max_left _ _)
  · rw [maxIdealChainDepth_def]; refine iSup_le fun a ↦ ?_
    rw [idealChainDepth_def]; refine iSup₂_le fun ℓ ⟨f, hf0, hf⟩ ↦ ?_
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
    · exact zero_le
    · have hf1_not : Multiplicative.ofAdd (f 1) ∉ Semigroup.greenHClass ePos.val := fun hmem ↦ by
        have h01 := hf ⟨0, hℓ_pos⟩
        have hf0' : f (⟨0, hℓ_pos⟩ : Fin ℓ).castSucc = f 0 := rfl
        have hf1' : f (⟨0, hℓ_pos⟩ : Fin ℓ).succ = f 1 :=
          congrArg f (Fin.ext (by simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ hℓ_pos)]))
        rw [hf0', hf1'] at h01
        obtain ⟨hJ01, hnH01⟩ := h01
        have hf0_le : Semigroup.GreenJLE (Multiplicative.ofAdd (f 1))
            (Multiplicative.ofAdd (f 0)) :=
          (greenJ_ofAdd_iff_greenH.mpr hmem).1.trans
            (greenJLE_uniqueIdempotent_of_isArchimedean hA (f 0))
        exact hnH01 (greenJ_ofAdd_iff_greenH.mp ⟨hJ01, hf0_le⟩)
      have hℓ_sub : ((ℓ - 1 : ℕ) : ℕ∞) ≤ idealChainDepth S (f 1) := by
        refine le_idealChainDepth_of_chain (fun j : Fin ((ℓ - 1) + 1) ↦
            f ⟨j.1 + 1, by omega⟩) (congrArg f (Fin.ext (by
              change (0 : Fin ((ℓ - 1) + 1)).1 + 1 = (1 : Fin (ℓ + 1)).1
              simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add]
              rw [Nat.mod_eq_of_lt (by omega)]))) fun i ↦ ?_
        have hi := hf ⟨i.1 + 1, by omega⟩
        simpa [Fin.castSucc, Fin.succ] using hi
      have hℓ_le : (ℓ : ℕ∞) ≤ idealChainDepth S (f 1) + 1 := by
        calc (ℓ : ℕ∞) = ((ℓ - 1 + 1 : ℕ) : ℕ∞) := by congr 1; omega
          _ = ((ℓ - 1 : ℕ) : ℕ∞) + 1 := by norm_cast
          _ ≤ idealChainDepth S (f 1) + 1 := add_le_add hℓ_sub le_rfl
      exact hℓ_le.trans (le_iSup_of_le (f 1) (by rw [hnot_eq (f 1) hf1_not]))
  · exact (hmem_eq (Multiplicative.toAdd ePos.val) (Semigroup.mem_greenHClass_self _)).symm.le.trans
      (le_iSup (fun a : S ↦ (epsilon hP a : ℕ∞) * (idealChainDepth S a + 1) +
        schutzenbergerInv S K hP a) (Multiplicative.toAdd ePos.val))

private lemma maxIdealChainDepth_le_enatAlgZeroSumConst_of_isArchimedean {S R : Type*}
    [AddCommSemigroup S] [Finite S] [Nonempty S] (hP : Semigroup.IsPeriodic (Multiplicative S))
    [CommRing R] [Nontrivial R] (hA : IsArchimedean S) :
    maxIdealChainDepth S ≤ enatAlgZeroSumConst S R hP := by
  classical
  let ePos := uniqueIdempotentPoset hA
  let e := Multiplicative.toAdd ePos.val
  have he_idem : IsIdempotentElem (Multiplicative.ofAdd e) := ePos.isIdempotent
  rw [maxIdealChainDepth_def]; refine iSup_le fun a ↦ ?_
  rw [idealChainDepth_def]; refine iSup₂_le fun ℓ ⟨f, _, hf⟩ ↦ ?_
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · exact zero_le
  · obtain ⟨g, hsum_tot⟩ := exists_finsetSum_eq_second_of_chain hℓ_pos hf
    have hf1_not : Multiplicative.ofAdd (f 1) ∉ Semigroup.greenHClass ePos.val := fun hmem ↦ by
      have h01 := hf ⟨0, hℓ_pos⟩
      have hf0' : f (⟨0, hℓ_pos⟩ : Fin ℓ).castSucc = f 0 := rfl
      have hf1' : f (⟨0, hℓ_pos⟩ : Fin ℓ).succ = f 1 :=
        congrArg f (Fin.ext (by simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ hℓ_pos)]))
      rw [hf0', hf1'] at h01
      obtain ⟨hJ01, hnH01⟩ := h01
      have hf0_le : Semigroup.GreenJLE (Multiplicative.ofAdd (f 1)) (Multiplicative.ofAdd (f 0)) :=
        (greenJ_ofAdd_iff_greenH.mpr hmem).1.trans
          (greenJLE_uniqueIdempotent_of_isArchimedean hA (f 0))
      exact hnH01 (greenJ_ofAdd_iff_greenH.mp ⟨hJ01, hf0_le⟩)
    refine le_enatAlgZeroSumConst_of_isAlgZeroSumFree (g := g) (hn := hℓ_pos) fun a hprod ↦ ?_
    have hid_g : ∀ i : Fin ℓ, AddSemigroup.idemp hP (g i) = e := fun i ↦
      Multiplicative.ofAdd.injective (uniqueIdempotentPoset_val_eq_idemp hP hA (g i)).symm
    have hrew : finsetProd Finset.univ (univ_nonempty_of_pos hℓ_pos)
          (fun i ↦ AddMonoidAlgebra.single (g i) (1 : R) -
            AddMonoidAlgebra.single (AddSemigroup.idemp hP (g i)) (a i).1) =
        finsetProd Finset.univ (univ_nonempty_of_pos hℓ_pos)
          (fun i ↦ AddMonoidAlgebra.single (g i) (1 : R) - AddMonoidAlgebra.single e (a i).1) :=
      finsetProd_congr _ _ rfl fun i _ ↦ by rw [hid_g i]
    rw [hrew, finsetProd_single_sub_single hℓ_pos g (fun _ ↦ e) (fun i ↦ (a i).1)] at hprod
    have hcoeff := congrArg (fun p : AddMonoidAlgebra R S ↦ p.coeff (f 1)) hprod
    simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    have hneq_I : ∀ I : Finset (Fin ℓ), I ≠ ∅ →
        finsetSum Finset.univ (univ_nonempty_of_pos hℓ_pos) (fun i ↦ if i ∈ I then e else g i) ≠
          f 1 := fun I hIne heq ↦ hf1_not <| by
      rw [← heq]
      by_cases hIu : I = Finset.univ
      · subst hIu
        have hsum_e : finsetSum Finset.univ (univ_nonempty_of_pos hℓ_pos)
            (fun i : Fin ℓ ↦ if i ∈ (Finset.univ : Finset (Fin ℓ)) then e else g i) = e :=
          (finsetSum_congr (univ_nonempty_of_pos hℓ_pos) (univ_nonempty_of_pos hℓ_pos) rfl
            fun _ _ ↦ by simp).trans
            (finsetSum_const_idemp Finset.univ (univ_nonempty_of_pos hℓ_pos) he_idem)
        rw [hsum_e]; exact Semigroup.mem_greenHClass_self _
      · have hI := Finset.nonempty_iff_ne_empty.mpr hIne
        have hJ := sdiff_nonempty_of_ne_univ' hIu
        rw [finsetSum_ite_eq_add_of_sdiff hℓ_pos hI hJ he_idem g]
        exact (mem_greenHClass_uniqueIdempotent_iff hA _).mpr ⟨_, rfl⟩
    rw [Finset.sum_eq_single ∅] at hcoeff
    · have h0 : finsetSum Finset.univ (univ_nonempty_of_pos hℓ_pos)
          (fun i ↦ if i ∈ (∅ : Finset (Fin ℓ)) then e else g i) = f 1 :=
        (finsetSum_congr _ _ rfl fun _ _ ↦ by simp).trans hsum_tot
      rw [h0, Finsupp.single_eq_same, Finset.card_empty, pow_zero, Finset.prod_empty, mul_one]
        at hcoeff
      exact one_ne_zero hcoeff
    · exact fun I _ hIne ↦ Finsupp.single_eq_of_ne' (hneq_I I hIne)
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- For a finite nonempty commutative Archimedean semigroup $S$ with unique idempotent $e$ and
largest subgroup $G_S = H_e$, over a field $K$ satisfying the splitting-field or prime-power
characteristic condition:
(i) $d(S, K) = \max_{a \in S} (\varepsilon_a(\psi(a) + 1) + d(\Gamma(H_a), K)) =
    \max(\Psi(S), d(G_S, K))$ in both $\mathbb{N}\infty$ and $\mathbb{N}$;
(ii) $d(S, K) \ge \max(\Psi(S), D(G_S) - 1)$, with equality when $G_S$ is cyclic or
    $\mathrm{Char}(K) = p$ with $\exp(S) = p^t$. -/
theorem archimedean_algZeroSumConst_eq_max {S K : Type*} [AddCommSemigroup S] [Fintype S]
    [Nonempty S] {hP : Semigroup.IsPeriodic (Multiplicative S)} [Field K]
    (hA : IsArchimedean S)
    (hcond : IsSplittingField S hP K ∨
      ∃ p : ℕ, p.Prime ∧ CharP K p ∧ ∃ t : ℕ, (AddSemigroup.exponent S hP : ℕ) = p ^ t) :
    let ePos := uniqueIdempotentPoset hA
    let _ := maximalSubgroupCommGroup ePos
    let G_S := Additive (Semigroup.IdempotentPoset.MaximalSubgroup ePos)
    enatAlgZeroSumConst S K hP < ⊤ ∧
      enatAlgZeroSumConst S K hP =
        (⨆ a : S, (epsilon hP a : ℕ∞) * (idealChainDepth S a + 1) + schutzenbergerInv S K hP a) ∧
      enatAlgZeroSumConst S K hP =
        max (maxIdealChainDepth S) (AddCommGroup.enatAlgZeroSumConst G_S K) ∧
      algZeroSumConst S K hP =
        Finset.univ.sup (fun a : S ↦
          epsilon hP a * (finIdealChainDepth S a + 1) + finSchutzenbergerInv S K hP a) ∧
      algZeroSumConst S K hP = max (finMaxIdealChainDepth S) (AddCommGroup.algZeroSumConst G_S K) ∧
      max (finMaxIdealChainDepth S) (AddCommGroup.davenportConstant G_S - 1) ≤
        algZeroSumConst S K hP ∧
      ((IsAddCyclic G_S ∨
          ∃ p : ℕ, p.Prime ∧ CharP K p ∧ ∃ t : ℕ, (AddSemigroup.exponent S hP : ℕ) = p ^ t) →
        algZeroSumConst S K hP =
          max (finMaxIdealChainDepth S) (AddCommGroup.davenportConstant G_S - 1)) := by
  let ePos := uniqueIdempotentPoset hA
  let _ := maximalSubgroupCommGroup ePos
  let G_S := Additive (Semigroup.IdempotentPoset.MaximalSubgroup ePos)
  have hfinG : Finite (Semigroup.IdempotentPoset.MaximalSubgroup ePos) :=
    Finite.of_injective (fun x : Semigroup.IdempotentPoset.MaximalSubgroup ePos ↦ x.val)
      fun _ _ h ↦ Semigroup.IdempotentPoset.MaximalSubgroup.ext h
  have hfinA : Finite G_S := @Finite.of_equiv _ _ hfinG Additive.ofMul
  obtain ⟨hfin, ⟨_, hup_e, hchain_e⟩, ⟨_, hup_n, hchain_n⟩⟩ :=
    finite_enatAlgZeroSumConst_lt_top_and_bounds hcond
  have hiSup_eq := archimedean_iSup_epsilon_eq_max hP (K := K) hA
  let equivE : Additive (Semigroup.SchutzenbergerGroup
      (Multiplicative.ofAdd (Multiplicative.toAdd ePos.val))) ≃+ G_S :=
    MulEquiv.toAdditive (schutzenbergerGroupEquivMaximalSubgroupOfMem
      (S := S) (a := Multiplicative.toAdd ePos.val) (e := ePos)
      (by simpa using Semigroup.mem_greenHClass_self ePos.val))
  have hG_le : AddCommGroup.enatAlgZeroSumConst G_S K ≤ enatAlgZeroSumConst S K hP := by
    have hsub : Semigroup.IsSubgroupSet
        (Semigroup.greenHClass (Multiplicative.ofAdd (Multiplicative.toAdd ePos.val))) :=
      Semigroup.isSubgroupSet_greenHClass_of_isIdempotentElem ePos.isIdempotent
    have hsch := schutzenbergerInv_le_enatAlgZeroSumConst hP K (Multiplicative.toAdd ePos.val)
    rw [schutzenbergerInv_eq_of_isSubgroupSet_greenHClass S K hP hsub,
      AddCommGroup.enatAlgZeroSumConst_congr K equivE] at hsch
    exact hsch
  have hmax_le : max (maxIdealChainDepth S) (AddCommGroup.enatAlgZeroSumConst G_S K) ≤
      enatAlgZeroSumConst S K hP :=
    max_le (maxIdealChainDepth_le_enatAlgZeroSumConst_of_isArchimedean hP (R := K) hA) hG_le
  have h_e1 : enatAlgZeroSumConst S K hP =
      ⨆ a : S, (epsilon hP a : ℕ∞) * (idealChainDepth S a + 1) + schutzenbergerInv S K hP a :=
    le_antisymm (hup_e.trans hchain_e) (hiSup_eq.symm ▸ hmax_le)
  have h_e2 : enatAlgZeroSumConst S K hP =
      max (maxIdealChainDepth S) (AddCommGroup.enatAlgZeroSumConst G_S K) :=
    h_e1.trans hiSup_eq
  obtain ⟨hG_dvd, hG_fin⟩ := maximalSubgroup_exponent_dvd_and_lt_top hP hcond ePos
  have h_n2 : algZeroSumConst S K hP =
      max (finMaxIdealChainDepth S) (AddCommGroup.algZeroSumConst G_S K) := by
    rw [algZeroSumConst_def, h_e2, finMaxIdealChainDepth_def, AddCommGroup.algZeroSumConst_def]
    obtain ⟨m₁, hm₁⟩ := ENat.ne_top_iff_exists.mp (maxIdealChainDepth_lt_top_of_finite (S := S)).ne
    obtain ⟨m₂, hm₂⟩ := ENat.ne_top_iff_exists.mp hG_fin.ne
    rw [← hm₁, ← hm₂]
    rcases le_total m₁ m₂ with hle | hle
    · rw [max_eq_right (Nat.cast_le.mpr hle)]; simp only [ENat.toNat_natCast, max_eq_right hle]
    · rw [max_eq_left (Nat.cast_le.mpr hle)]; simp only [ENat.toNat_natCast, max_eq_left hle]
  have h_n1 : algZeroSumConst S K hP =
      Finset.univ.sup (fun a : S ↦
        epsilon hP a * (finIdealChainDepth S a + 1) + finSchutzenbergerInv S K hP a) := by
    refine le_antisymm (hup_n.trans hchain_n) (Finset.sup_le fun a _ ↦ ?_)
    have hle_e : ((epsilon hP a : ℕ∞) * (idealChainDepth S a + 1) + schutzenbergerInv S K hP a) ≤
        enatAlgZeroSumConst S K hP := by
      rw [h_e1]; exact le_iSup (fun x ↦ (epsilon hP x : ℕ∞) * (idealChainDepth S x + 1) +
        schutzenbergerInv S K hP x) a
    have hsch_fin : schutzenbergerInv S K hP a ≠ ⊤ :=
      (lt_of_le_of_lt (le_add_self.trans hle_e) hfin).ne
    have hpsi_fin := (idealChainDepth_lt_top_of_finite a).ne
    have hLHS : (((epsilon hP a * (finIdealChainDepth S a + 1) +
        finSchutzenbergerInv S K hP a : ℕ) : ℕ∞)) =
        (epsilon hP a : ℕ∞) * (idealChainDepth S a + 1) + schutzenbergerInv S K hP a := by
      rw [finIdealChainDepth_def, finSchutzenbergerInv_def]; push_cast
      rw [ENat.natCast_toNat hpsi_fin, ENat.natCast_toNat hsch_fin]
    rw [algZeroSumConst_def]
    exact ENat.toNat_le_of_le_natCast (hLHS ▸ hle_e.trans_eq (ENat.natCast_toNat hfin.ne).symm)
  have hD_le : AddCommGroup.davenportConstant G_S - 1 ≤ AddCommGroup.algZeroSumConst G_S K := by
    have := AddCommGroup.davenportConstant_le_algZeroSumConst_add_one (G := G_S) (R := K) hG_fin.ne
    omega
  have h_low : max (finMaxIdealChainDepth S) (AddCommGroup.davenportConstant G_S - 1) ≤
      algZeroSumConst S K hP := by
    rw [h_n2]; exact max_le_max_left _ hD_le
  refine ⟨hfin, h_e1, h_e2, h_n1, h_n2, h_low, fun heq_cond ↦ ?_⟩
  rw [h_n2]; congr 1
  rcases heq_cond with hcyc | ⟨p, hp, _, t, ht⟩
  · rcases hcond with hSplit | ⟨p', hp', _, t', ht'⟩
    · have he_idem := ePos.isIdempotent
      have hSt : (stabIn S (Multiplicative.toAdd ''
          Semigroup.greenHClass (Multiplicative.ofAdd (Multiplicative.toAdd ePos.val)))
          ).Nonempty := by
        refine ⟨Multiplicative.toAdd ePos.val, ?_⟩; rw [mem_stabIn_iff]
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨y, hy, congrArg Multiplicative.toAdd
          (he_idem.mul_eq_right_of_greenRLE hy.greenR.1).symm⟩
      have hsch := (hSplit.schutzenbergerGroup hSt).2
      have : HasEnoughRootsOfUnity K (AddMonoid.exponent G_S) :=
        (addMonoid_exponent_congr equivE) ▸ hsch
      rw [IsAddCyclic.algZeroSumConst_eq_card_sub_one G_S K, IsAddCyclic.davenportConstant_eq_card]
    · have hpG := IsAddPGroup.of_exponent_dvd_pow (ht' ▸ hG_dvd)
      rw [IsAddPGroup.algZeroSumConst_eq_invariantFactorDavenportBound_sub_one hp' hpG K,
        IsAddPGroup.davenportConstant_eq_invariantFactorDavenportBound hp' hpG]
  · have hpG := IsAddPGroup.of_exponent_dvd_pow (ht ▸ hG_dvd)
    rw [IsAddPGroup.algZeroSumConst_eq_invariantFactorDavenportBound_sub_one hp hpG K,
      IsAddPGroup.davenportConstant_eq_invariantFactorDavenportBound hp hpG]

end ArchimedeanSemigroups

end Papers.arxiv_2509_18724

end
