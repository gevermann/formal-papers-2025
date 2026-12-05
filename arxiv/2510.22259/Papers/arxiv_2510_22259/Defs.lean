module

public import PaperLib.InformationTheory.Coding.BCHCode.Basic
public import PaperLib.InformationTheory.Coding.BCHCode.Bounds
public import PaperLib.InformationTheory.Coding.BinaryMacWilliams
public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.SpherePacking
public import PaperLib.NumberTheory.Cyclotomic.Coset
public import TauCeti.InformationTheory.Coding.Binary.ParityExtension
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, Conghui Xie, Cunsheng Ding,
   "Infinitely many families of distance-optimal binary linear codes with respect to the sphere
   packing bound", arXiv:2510.22259 (v1), https://arxiv.org/abs/2510.22259v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22259/README.md.
-/

/-!
# Shared Definitions, BCH Bridges, Parity Extensions, and Distance Bounds

This module collects core coding-theoretic definitions and Section 1–3 theorems for
`arXiv:2510.22259v1`: distance-optimality (`IsDistanceOptimal`), the sphere-packing optimality
criterion, coset-representative factorization and dimension formulas for canonical `Coding.bchCode`,
binary parity-extension distance and dual weight-distribution identities, Theorem 3.1
(`thm_bch_bound`), and Theorem 3.2 (`thm_lld`).
-/

public section

open Finset Polynomial TauCeti

namespace Papers.arxiv_2510_22259

/-! ### 1. Distance-optimal codes and sphere-packing optimality criteria -/

section DistanceOptimality

/-- An `[n, k, d]` linear code `C` over `F` is **distance-optimal** if there is no `[n, k]` linear
code `D` over `F` with minimum Hamming distance at least `d + 1`. -/
def IsDistanceOptimal {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    (C : LinearCode F ι) : Prop :=
  ¬ ∃ D : LinearCode F ι,
    Module.finrank F D = Module.finrank F C ∧
    (C : Set (ι → F)).hammingMinDist + 1 ≤ (D : Set (ι → F)).hammingMinDist

/-- Definitional expansion of `IsDistanceOptimal`. -/
theorem isDistanceOptimal_def {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    (C : LinearCode F ι) :
    IsDistanceOptimal C = (¬ ∃ D : LinearCode F ι,
      Module.finrank F D = Module.finrank F C ∧
      (C : Set (ι → F)).hammingMinDist + 1 ≤ (D : Set (ι → F)).hammingMinDist) := by rfl

/-- Equivalence form of `IsDistanceOptimal`. -/
@[simp]
theorem isDistanceOptimal_iff {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    (C : LinearCode F ι) :
    IsDistanceOptimal C ↔ ∀ D : LinearCode F ι,
      Module.finrank F D = Module.finrank F C →
      (D : Set (ι → F)).hammingMinDist ≤ (C : Set (ι → F)).hammingMinDist := by
  rw [isDistanceOptimal_def]
  push Not
  exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ Nat.lt_succ_iff

/-- Distance-optimality is invariant under coordinate reindexing. -/
theorem isDistanceOptimal_reindex_iff {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ]
    [DecidableEq F] (C : LinearCode F ι) (e : κ ≃ ι) :
    IsDistanceOptimal (reindex C e) ↔ IsDistanceOptimal C := by
  rw [isDistanceOptimal_iff, isDistanceOptimal_iff]
  simp only [finrank_reindex, hammingMinDist_reindex]
  refine ⟨fun h D hdim ↦ ?_, fun h D hdim ↦ ?_⟩
  · simpa [finrank_reindex, hammingMinDist_reindex] using h (reindex D e) (by simpa using hdim)
  · simpa [finrank_reindex, hammingMinDist_reindex] using
      h (reindex D e.symm) (by simpa using hdim)

/-- Distance-optimality on `ι` is equivalent to distance-optimality over standard `Fin n` words. -/
theorem isDistanceOptimal_iff_fin {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    (C : LinearCode F ι) :
    IsDistanceOptimal C ↔
      ∀ D : LinearCode F (Fin (Fintype.card ι)),
        Module.finrank F D = Module.finrank F C →
        (D : Set (Fin (Fintype.card ι) → F)).hammingMinDist ≤
          (C : Set (ι → F)).hammingMinDist := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [← isDistanceOptimal_reindex_iff C e.symm, isDistanceOptimal_iff]
  simp [finrank_reindex, hammingMinDist_reindex]

private theorem finrank_le_card {F ι : Type*} [Field F] [Fintype ι] (C : LinearCode F ι) :
    Module.finrank F C ≤ Fintype.card ι := by
  have hle : Module.finrank F C ≤ Module.finrank F (ι → F) := Submodule.finrank_le C
  rwa [Module.finrank_fintype_fun_eq_card] at hle

/-- **Sphere-packing distance upper bound**: if `q ^ (n - k) < V_q(n, t)`, then every `[n, k]`
linear code over `F` (`q = |F|`) has minimum distance at most `2 * t`. -/
theorem hammingMinDist_le_two_mul_of_lt_hammingBallVolume {F ι : Type*} [Field F] [Fintype F]
    [Fintype ι] [DecidableEq F] (C : LinearCode F ι) (t : ℕ)
    (hsp : Fintype.card F ^ (Fintype.card ι - Module.finrank F C) <
      hammingBallVolume (Fintype.card F) (Fintype.card ι) t) :
    (C : Set (ι → F)).hammingMinDist ≤ 2 * t := by
  by_cases hk : Module.finrank F C = 0
  · have hbot : C = ⊥ := Submodule.finrank_eq_zero.mp hk
    rw [hbot, Submodule.bot_coe, Set.hammingMinDist_singleton]
    exact Nat.zero_le _
  · by_contra hgt
    push Not at hgt
    have hsp_mul : Fintype.card F ^ Fintype.card ι <
        Nat.card C * hammingBallVolume (Fintype.card F) (Fintype.card ι) t := by
      rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
      have hpos : 0 < Fintype.card F ^ Module.finrank F C := pow_pos Fintype.card_pos _
      calc
        Fintype.card F ^ Fintype.card ι
            = Fintype.card F ^ (Module.finrank F C + (Fintype.card ι - Module.finrank F C)) := by
              rw [Nat.add_sub_of_le (finrank_le_card C)]
        _ = Fintype.card F ^ Module.finrank F C *
              Fintype.card F ^ (Fintype.card ι - Module.finrank F C) := pow_add _ _ _
        _ < Fintype.card F ^ Module.finrank F C *
              hammingBallVolume (Fintype.card F) (Fintype.card ι) t :=
            Nat.mul_lt_mul_of_pos_left hsp hpos
    have hbound := sphere_packing_bound (C := (C : Set (ι → F))) (t := t) (Or.inr hgt)
    exact not_lt_of_ge hbound hsp_mul

/-- **Sphere-packing optimality criterion**: if `2 * t ≤ d(C)` and `q ^ (n - k) < V_q(n, t)`, then
`C` has `d(C) = 2 * t` and is distance-optimal with respect to the sphere packing bound. -/
theorem isDistanceOptimal_of_sphere_packing_bound {F ι : Type*} [Field F] [Fintype F]
    [Fintype ι] [DecidableEq F] (C : LinearCode F ι) (t : ℕ)
    (hd : 2 * t ≤ (C : Set (ι → F)).hammingMinDist)
    (hsp : Fintype.card F ^ (Fintype.card ι - Module.finrank F C) <
      hammingBallVolume (Fintype.card F) (Fintype.card ι) t) :
    (C : Set (ι → F)).hammingMinDist = 2 * t ∧ IsDistanceOptimal C := by
  refine ⟨le_antisymm (hammingMinDist_le_two_mul_of_lt_hammingBallVolume C t hsp) hd, ?_⟩
  rw [isDistanceOptimal_iff]
  intro D hdim
  have hspD : Fintype.card F ^ (Fintype.card ι - Module.finrank F D) <
      hammingBallVolume (Fintype.card F) (Fintype.card ι) t := hdim.symm ▸ hsp
  exact (hammingMinDist_le_two_mul_of_lt_hammingBallVolume D t hspD).trans hd

/-- Weight distribution vanishes strictly below the minimum Hamming distance. -/
theorem weightDistribution_eq_zero_of_lt_hammingMinDist {F ι : Type*} [Field F] [Finite F]
    [Fintype ι] [DecidableEq F] {C : LinearCode F ι} {w : ℕ} (hw : 0 < w)
    (hlt : w < (C : Set (ι → F)).hammingMinDist) :
    (C : Set (ι → F)).weightDistribution w = 0 := by
  by_contra hne
  obtain ⟨x, hx, hxwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hne
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hxwt; omega
  have hge := Set.hammingMinDist_le_hammingNorm C.zero_mem hx hx0
  omega

/-- Binary specialization of `hammingBallVolume 2 n r` for `r = 2`. -/
theorem hammingBallVolume_two_two (n : ℕ) :
    hammingBallVolume 2 n 2 = 1 + n + n * (n - 1) / 2 := by
  rw [hammingBallVolume_succ, hammingBallVolume_succ, hammingBallVolume_zero_right]
  simp [hammingSphereVolume_def, Nat.choose_two_right, Nat.add_assoc]

private theorem two_mul_choose_two_z (m : ℕ) : 2 * (m.choose 2 : ℤ) = m * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; linarith

private theorem six_mul_choose_three_z (m : ℕ) :
    6 * (m.choose 3 : ℤ) = m * ((m : ℤ) - 1) * ((m : ℤ) - 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ]; push_cast; have := two_mul_choose_two_z m; linarith

/-- Divisibility `6 ∣ n * (n - 1) * (n - 2)` for every natural number `n`. -/
theorem six_dvd_mul_pred_mul_pred (n : ℕ) : 6 ∣ n * (n - 1) * (n - 2) := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> decide
  · refine ⟨n.choose 3, ?_⟩
    zify [show 1 ≤ n by omega, hn]
    exact (six_mul_choose_three_z n).symm

/-- Binary specialization of `hammingBallVolume 2 n r` for `r = 3`. -/
theorem hammingBallVolume_two_three (n : ℕ) :
    hammingBallVolume 2 n 3 =
      1 + n + n * (n - 1) / 2 + n * (n - 1) * (n - 2) / 6 := by
  rw [hammingBallVolume_succ, hammingBallVolume_two_two]
  simp only [hammingSphereVolume_def, show (2 - 1 : ℕ) ^ 3 = 1 by decide, mul_one]
  congr 1
  have h6 : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
    rcases lt_or_ge n 2 with hn | hn
    · interval_cases n <;> decide
    · zify [show 1 ≤ n by omega, hn]
      exact six_mul_choose_three_z n
  rw [← h6, Nat.mul_div_cancel_left _ (by decide)]

/-- Cleared-denominator identity for `6 * hammingBallVolume 2 n 3`. -/
theorem six_mul_hammingBallVolume_two_three (n : ℕ) :
    6 * hammingBallVolume 2 n 3 = 6 + 6 * n + 3 * n * (n - 1) + n * (n - 1) * (n - 2) := by
  rw [hammingBallVolume_two_three]
  have hd2 : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk]; exact ⟨k * (k + k - 1), by ring⟩
    · rw [hk]; exact ⟨(2 * k + 1) * k, by simp; ring⟩
  obtain ⟨a, ha⟩ := hd2
  obtain ⟨b, hb⟩ := six_dvd_mul_pred_mul_pred n
  rw [hb, mul_assoc 3 n (n - 1), ha, Nat.mul_div_cancel_left _ (by decide),
    Nat.mul_div_cancel_left _ (by decide)]
  ring

end DistanceOptimality

/-! ### 2. BCH defining-set bridges and coset-leader disjointness -/

section BCHCodes

/-- Reduction of `β ^ z` modulo `n` for an `n`-th root of unity `β`. -/
theorem zpow_eq_pow_zmod_val {K : Type*} [Field K] {n : ℕ} [NeZero n] {β : K}
    (hβ : IsPrimitiveRoot β n) (z : ℤ) :
    β ^ z = β ^ (z : ZMod n).val := by
  have hβ0 : β ≠ 0 := hβ.ne_zero (NeZero.ne n)
  have hmod : (n : ℤ) ∣ z - ((z : ZMod n).val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val,
      sub_self]
  obtain ⟨k, hk⟩ := hmod
  have hz : z = (n : ℤ) * k + ((z : ZMod n).val : ℤ) := by omega
  conv_lhs => rw [hz]
  rw [zpow_add₀ hβ0, zpow_mul, zpow_natCast, hβ.pow_eq_one, one_zpow, one_mul, zpow_natCast]

/-- Express `Coding.bchDefiningSet` as a union over a set `T` of coset representatives covering
the consecutive roots `b, …, b + δ - 2`. -/
theorem bchDefiningSet_eq_biUnion_of_coset_reps {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] {n : ℕ} [NeZero n] {β : K}
    (hβ : IsPrimitiveRoot β n) {δ : ℕ} {b : ℤ} {T : Finset (ZMod n)}
    (hsub1 : ∀ j < δ - 1,
      ∃ γ ∈ T, ((b + (j : ℤ) : ℤ) : ZMod n) ∈ ZMod.cyclotomicCoset n (Fintype.card F) γ)
    (hsub2 : ∀ γ ∈ T,
      ∃ j < δ - 1, γ ∈ ZMod.cyclotomicCoset n (Fintype.card F) ((b + (j : ℤ) : ℤ) : ZMod n)) :
    Coding.bchDefiningSet (Fintype.card F) n δ b =
      T.biUnion (ZMod.cyclotomicCoset n (Fintype.card F)) := by
  have hcop : (Fintype.card F).Coprime n := by
    simpa [Nat.card_eq_fintype_card] using Coding.coprime_natCard_of_isPrimitiveRoot (F := F) hβ
  ext x
  rw [Coding.mem_bchDefiningSet, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hxj⟩
    obtain ⟨γ, hγT, hmem⟩ := hsub1 j hj
    rw [ZMod.cyclotomicCoset_eq_of_mem hcop hmem] at hxj
    exact ⟨γ, hγT, hxj⟩
  · rintro ⟨γ, hγT, hxγ⟩
    obtain ⟨j, hj, hmem⟩ := hsub2 γ hγT
    rw [ZMod.cyclotomicCoset_eq_of_mem hcop hmem] at hxγ
    exact ⟨j, hj, hxγ⟩

/-- Explicit product factorization of `Coding.bchGenPoly` over a set `T` of distinct coset
representatives covering the consecutive roots `b, …, b + δ - 2`. -/
theorem bchGenPoly_eq_prod_of_coset_reps {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] {n : ℕ} [NeZero n] {β : K}
    (hβ : IsPrimitiveRoot β n) {δ : ℕ} {b : ℤ} {T : Finset (ZMod n)}
    (hsub1 : ∀ j < δ - 1,
      ∃ γ ∈ T, ((b + (j : ℤ) : ℤ) : ZMod n) ∈ ZMod.cyclotomicCoset n (Fintype.card F) γ)
    (hsub2 : ∀ γ ∈ T,
      ∃ j < δ - 1, γ ∈ ZMod.cyclotomicCoset n (Fintype.card F) ((b + (j : ℤ) : ℤ) : ZMod n))
    (hdisj : (T : Set (ZMod n)).PairwiseDisjoint (ZMod.cyclotomicCoset n (Fintype.card F))) :
    Coding.bchGenPoly F n β δ b = ∏ γ ∈ T, minpoly F (β ^ γ.val) := by
  have hdef := bchDefiningSet_eq_biUnion_of_coset_reps (F := F) hβ hsub1 hsub2
  have hmap_eq : (Coding.bchGenPoly F n β δ b).map (algebraMap F K) =
      (∏ γ ∈ T, minpoly F (β ^ γ.val)).map (algebraMap F K) := by
    rw [Coding.map_bchGenPoly_eq_prod F hβ δ b, hdef, Finset.prod_biUnion hdisj,
      Polynomial.map_prod]
    refine Finset.prod_congr rfl fun γ _ ↦ ?_
    exact (ZMod.map_minpoly_pow_val_eq_prod_of_isPrimitiveRoot F hβ γ).symm
  exact Polynomial.map_injective (algebraMap F K) (algebraMap F K).injective hmap_eq

/-- Exact dimension of `Coding.bchCode F n β δ b` from a disjoint set `T` of coset
representatives. -/
theorem finrank_bchCode_of_coset_reps {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] {n : ℕ} [NeZero n] {β : K}
    (hβ : IsPrimitiveRoot β n) {δ : ℕ} {b : ℤ} {T : Finset (ZMod n)}
    (hsub1 : ∀ j < δ - 1,
      ∃ γ ∈ T, ((b + (j : ℤ) : ℤ) : ZMod n) ∈ ZMod.cyclotomicCoset n (Fintype.card F) γ)
    (hsub2 : ∀ γ ∈ T,
      ∃ j < δ - 1, γ ∈ ZMod.cyclotomicCoset n (Fintype.card F) ((b + (j : ℤ) : ℤ) : ZMod n))
    (hdisj : (T : Set (ZMod n)).PairwiseDisjoint (ZMod.cyclotomicCoset n (Fintype.card F))) :
    Module.finrank F (Coding.bchCode F n β δ b) =
      n - ∑ γ ∈ T, #(ZMod.cyclotomicCoset n (Fintype.card F) γ) := by
  rw [Coding.finrank_bchCode F hβ δ b,
    bchDefiningSet_eq_biUnion_of_coset_reps (F := F) hβ hsub1 hsub2,
    Finset.card_biUnion hdisj]

/-- Distinct natural coset leaders `a, b < n` generate disjoint `q`-cyclotomic cosets. -/
theorem disjoint_cyclotomicCoset_of_isCosetLeader {n q a b : ℕ} [NeZero n]
    (hq : q.Coprime n) (ha : a < n ∧ ZMod.IsCosetLeader n q (a : ZMod n))
    (hb : b < n ∧ ZMod.IsCosetLeader n q (b : ZMod n)) (hne : a ≠ b) :
    Disjoint (ZMod.cyclotomicCoset n q (a : ZMod n)) (ZMod.cyclotomicCoset n q (b : ZMod n)) := by
  rcases ZMod.cyclotomicCoset_eq_or_disjoint hq (a : ZMod n) (b : ZMod n) with heq | hdisj
  · exfalso
    have ha_mem : (a : ZMod n) ∈ ZMod.cyclotomicCoset n q (b : ZMod n) :=
      heq ▸ ZMod.self_mem_cyclotomicCoset n q (a : ZMod n)
    have hb_mem : (b : ZMod n) ∈ ZMod.cyclotomicCoset n q (a : ZMod n) :=
      heq.symm ▸ ZMod.self_mem_cyclotomicCoset n q (b : ZMod n)
    have hba : (b : ZMod n).val ≤ (a : ZMod n).val := hb.2 _ ha_mem
    have hab : (a : ZMod n).val ≤ (b : ZMod n).val := ha.2 _ hb_mem
    rw [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at hba hab
    exact hne (le_antisymm hab hba)
  · exact hdisj

/-- Any `q`-cyclotomic coset of cardinality `> 1` is disjoint from the zero coset `{0}`. -/
theorem disjoint_cyclotomicCoset_zero_of_card_gt_one {n q : ℕ} [NeZero n]
    (hq : q.Coprime n) {γ : ZMod n} (hgt : 1 < #(ZMod.cyclotomicCoset n q γ)) :
    Disjoint (ZMod.cyclotomicCoset n q (0 : ZMod n)) (ZMod.cyclotomicCoset n q γ) := by
  rcases ZMod.cyclotomicCoset_eq_or_disjoint hq (0 : ZMod n) γ with heq | hdisj
  · exfalso
    rw [ZMod.cyclotomicCoset_zero] at heq
    have hcard := congrArg Finset.card heq
    rw [Finset.card_singleton] at hcard
    omega
  · exact hdisj

end BCHCodes

/-! ### 3. Binary parity extension: minimum distance and even-dual weight distribution -/

section BinaryParityExtension

/-- Every element of `ZMod 2` is `0` or `1`. -/
theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := ZMod.val_lt a
  have h : a.val = 0 ∨ a.val = 1 := by omega
  rcases h with h | h
  · left; exact ZMod.val_injective 2 (by rw [h]; decide)
  · right; exact ZMod.val_injective 2 (by rw [h]; decide)

/-- Nonzero elements of `ZMod 2` equal `1`. -/
theorem zmod2_ne_zero_iff {a : ZMod 2} : a ≠ 0 ↔ a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

private theorem zmod2_one_add_add_one (a : ZMod 2) : 1 + a + 1 = a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

private theorem zmod2_one_add_parens (a : ZMod 2) : 1 + (a + 1) = a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

private theorem zmod2_compl_wt (a : ZMod 2) :
    (if 1 + a ≠ 0 then 1 else 0) + (if a ≠ 0 then 1 else 0) = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

/-- Hamming weight of `parityExtend x` for binary words. -/
theorem hammingNorm_parityExtend {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    hammingNorm (parityExtend x) =
      if Even (hammingNorm x) then hammingNorm x else hammingNorm x + 1 := by
  have hsum : parityExtend x none = (hammingNorm x : ZMod 2) := by
    rw [parityExtend_none, ← dotProduct_one_eq_hammingNorm x]
    change -(∑ i : ι, x i) = ∑ i : ι, x i * (1 : ZMod 2)
    simp [CharTwo.neg_eq]
  have hne : (parityExtend x none ≠ 0) ↔ ¬ Even (hammingNorm x) := by
    rw [hsum, ne_eq, ZMod.natCast_eq_zero_iff_even]
  have hnorm : hammingNorm (parityExtend x) =
      (if parityExtend x none ≠ 0 then 1 else 0) + hammingNorm x := by
    rw [hammingNorm, hammingNorm, Finset.card_filter, Finset.card_filter, Fintype.sum_option]
    simp only [parityExtend_some]
  rw [hnorm]
  by_cases he : Even (hammingNorm x)
  · have h0 : parityExtend x none = 0 := not_not.mp (hne.not.mpr (not_not.mpr he))
    rw [ite_eq_left_iff.mpr fun h ↦ absurd he h,
      ite_eq_right_iff.mpr fun h ↦ absurd h0 h, zero_add]
  · have h1 : parityExtend x none ≠ 0 := hne.mpr he
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h he,
      ite_eq_left_iff.mpr fun h ↦ absurd h1 h, Nat.add_comm]

/-- `parityExtension C ≠ ⊥` iff `C ≠ ⊥`. -/
theorem parityExtension_ne_bot_iff {F ι : Type*} [Ring F] [Fintype ι] (C : LinearCode F ι) :
    parityExtension C ≠ ⊥ ↔ C ≠ ⊥ := by
  refine not_congr ⟨fun h ↦ eq_bot_iff.mpr fun x hx ↦ ?_, fun h ↦ h ▸ parityExtension_bot⟩
  have hmem : parityExtend x ∈ parityExtension C := by
    rw [parityExtension_def]
    exact Submodule.mem_map_of_mem hx
  rw [h, Submodule.mem_bot] at hmem
  exact parityExtend_injective (hmem.trans (map_zero _).symm)

/-- A nonzero `LinearCode` has nonzero underlying additive subgroup. -/
theorem toAddSubgroup_ne_bot {F ι : Type*} [Ring F] {C : LinearCode F ι}
    (hC : C ≠ ⊥) : C.toAddSubgroup ≠ ⊥ :=
  fun hb ↦ hC (Submodule.toAddSubgroup_injective hb)

/-- Parity extension does not decrease minimum distance. -/
theorem hammingMinDist_le_hammingMinDist_parityExtension {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod 2) ι) :
    (C : Set (ι → ZMod 2)).hammingMinDist ≤
      (parityExtension C : Set (Option ι → ZMod 2)).hammingMinDist := by
  by_cases hC : C = ⊥
  · simp [hC]
  have hEC : parityExtension C ≠ ⊥ := (parityExtension_ne_bot_iff C).mpr hC
  refine (Set.le_hammingMinDist_iff_hammingNorm (toAddSubgroup_ne_bot hEC)).mpr fun y hy hy0 ↦ ?_
  change y ∈ parityExtension C at hy
  rw [parityExtension_def, Submodule.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hx0 : x ≠ 0 := fun h ↦ hy0 (by rw [h, map_zero])
  have hx_ge : (C : Set (ι → ZMod 2)).hammingMinDist ≤ hammingNorm x :=
    Set.hammingMinDist_le_hammingNorm C.zero_mem hx hx0
  rw [hammingNorm_parityExtend]
  split_ifs <;> omega

/-- If `C ≠ ⊥` and `2 * t - 1 ≤ d(C)` with `1 ≤ t`, then `2 * t ≤ d(parityExtension C)`. -/
theorem two_mul_le_hammingMinDist_parityExtension {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} (hC : C ≠ ⊥) {t : ℕ} (ht : 1 ≤ t)
    (hd : 2 * t - 1 ≤ (C : Set (ι → ZMod 2)).hammingMinDist) :
    2 * t ≤ (parityExtension C : Set (Option ι → ZMod 2)).hammingMinDist := by
  have hEC : parityExtension C ≠ ⊥ := (parityExtension_ne_bot_iff C).mpr hC
  refine (Set.le_hammingMinDist_iff_hammingNorm (toAddSubgroup_ne_bot hEC)).mpr fun y hy hy0 ↦ ?_
  change y ∈ parityExtension C at hy
  rw [parityExtension_def, Submodule.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hx0 : x ≠ 0 := fun h ↦ hy0 (by rw [h, map_zero])
  have hx_ge : 2 * t - 1 ≤ hammingNorm x :=
    hd.trans (Set.hammingMinDist_le_hammingNorm C.zero_mem hx hx0)
  rw [hammingNorm_parityExtend]
  split_ifs with he
  · rcases eq_or_lt_of_le hx_ge with heq | hlt
    · exfalso
      obtain ⟨k, hk⟩ := he
      omega
    · omega
  · omega

/-- If `d(C)` is odd, then `d(parityExtension C) = d(C) + 1`. -/
theorem hammingMinDist_parityExtension_eq_add_one_of_odd {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} (hodd : Odd (C : Set (ι → ZMod 2)).hammingMinDist) :
    (parityExtension C : Set (Option ι → ZMod 2)).hammingMinDist =
      (C : Set (ι → ZMod 2)).hammingMinDist + 1 := by
  have hpos : 0 < (C : Set (ι → ZMod 2)).hammingMinDist := hodd.pos
  have hC : C ≠ ⊥ := fun h ↦ by simp [h] at hpos
  obtain ⟨x, hx, hx0, hwt⟩ := Set.exists_hammingNorm_eq_hammingMinDist (toAddSubgroup_ne_bot hC)
  change x ∈ C at hx
  have hx_not_even : ¬ Even (hammingNorm x) := Nat.not_even_iff_odd.mpr (hwt ▸ hodd)
  have hEC : parityExtension C ≠ ⊥ := (parityExtension_ne_bot_iff C).mpr hC
  refine le_antisymm ?_ ?_
  · have hy : parityExtend x ∈ parityExtension C := by
      rw [parityExtension_def]
      exact Submodule.mem_map_of_mem hx
    have hy0 : parityExtend x ≠ 0 :=
      fun h ↦ hx0 (parityExtend_injective (h.trans (map_zero _).symm))
    calc
      (parityExtension C : Set (Option ι → ZMod 2)).hammingMinDist
          ≤ hammingNorm (parityExtend x) :=
        Set.hammingMinDist_le_hammingNorm (parityExtension C).zero_mem hy hy0
      _ = (C : Set (ι → ZMod 2)).hammingMinDist + 1 := by
        rw [hammingNorm_parityExtend, ite_eq_right_iff.mpr fun h ↦ absurd h hx_not_even]
        exact congrArg (· + 1) hwt
  · refine (Set.le_hammingMinDist_iff_hammingNorm (toAddSubgroup_ne_bot hEC)).mpr fun y hy hy0 ↦ ?_
    change y ∈ parityExtension C at hy
    rw [parityExtension_def, Submodule.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hz0 : z ≠ 0 := fun h ↦ hy0 (by rw [h, map_zero])
    have hz_ge := Set.hammingMinDist_le_hammingNorm C.zero_mem hz hz0
    rw [hammingNorm_parityExtend]
    split_ifs with he
    · rcases eq_or_lt_of_le hz_ge with heq | hlt
      · exact absurd (heq ▸ he) (Nat.not_even_iff_odd.mpr hodd)
      · omega
    · omega

/-- If `C^⊥` is even, the Euclidean dual of `parityExtension C` has weight distribution
`B_w(overline{C}) = B_w(C) + B_{n+1-w}(C)` for `w ≤ n + 1`. -/
theorem weightDistribution_euclideanDual_parityExtension_of_isEven {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} (heven : BinaryCode.IsEven (Submodule.euclideanDual C))
    (w : ℕ) :
    (Submodule.euclideanDual (parityExtension C) : Set (Option ι → ZMod 2)).weightDistribution w =
      if w ≤ Fintype.card ι + 1 then
        (Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution w +
        (Submodule.euclideanDual C : Set (ι → ZMod 2)).weightDistribution (Fintype.card ι + 1 - w)
      else 0 := by
  classical
  set D := Submodule.euclideanDual C
  set Dbar := Submodule.euclideanDual (parityExtension C)
  have hDbar_iff : ∀ y : Option ι → ZMod 2, y ∈ Dbar ↔
      (∃ u ∈ D, y = parityExtend u) ∨ (∃ u ∈ D, y = 1 + parityExtend u) := by
    intro y
    have hmem : y ∈ Dbar ↔ (y ∘ some) + y none • (1 : ι → ZMod 2) ∈ D := by
      simp only [Dbar, D, Submodule.mem_euclideanDual, parityExtension_def, Submodule.mem_map]
      constructor
      · intro hy x hx
        have hdot := hy (parityExtend x) ⟨x, hx, rfl⟩
        rw [dotProduct, Fintype.sum_option, parityExtend_none] at hdot
        simp only [parityExtend_some, CharTwo.neg_eq] at hdot
        calc
          x ⬝ᵥ (y ∘ some + y none • 1)
              = ∑ i : ι, x i * y (some i) + y none * ∑ i : ι, x i := by
                simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
                  mul_one, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          _ = ∑ i : ι, x i * y (some i) + (∑ i : ι, x i) * y none := by rw [mul_comm]
          _ = 0 := by rwa [add_comm]
      · rintro hy _ ⟨x, hx, rfl⟩
        have hdot := hy x hx
        rw [dotProduct, Fintype.sum_option, parityExtend_none]
        simp only [parityExtend_some, CharTwo.neg_eq]
        calc
          (∑ i : ι, x i) * y none + ∑ i : ι, x i * y (some i)
              = ∑ i : ι, x i * y (some i) + y none * ∑ i : ι, x i := by ring
          _ = x ⬝ᵥ (y ∘ some + y none • 1) := by
                simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
                  mul_one, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          _ = 0 := hdot
    rw [hmem]
    constructor
    · intro hy
      rcases zmod2_eq_zero_or_one (y none) with h0 | h1
      · refine Or.inl ⟨y ∘ some, by simpa [h0] using hy, ?_⟩
        ext j
        cases j with
        | none =>
          have hzero := BinaryCode.isEven_iff_le_singleParityCheckCode.mp heven (by
            simpa [h0] using hy)
          rw [mem_singleParityCheckCode] at hzero
          rw [h0, parityExtend_none, CharTwo.neg_eq]
          exact hzero.symm
        | some i => rw [parityExtend_some]; rfl
      · refine Or.inr ⟨y ∘ some + 1, by simpa [h1] using hy, ?_⟩
        ext j
        cases j with
        | none =>
          have hzero := BinaryCode.isEven_iff_le_singleParityCheckCode.mp heven (by
            simpa [h1] using hy)
          rw [mem_singleParityCheckCode] at hzero
          rw [h1, Pi.add_apply, Pi.one_apply, parityExtend_none, CharTwo.neg_eq, hzero, add_zero]
        | some i =>
          rw [Pi.add_apply, Pi.one_apply, parityExtend_some, Pi.add_apply, Pi.one_apply]
          exact (zmod2_one_add_parens (y (some i))).symm
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · have hzero := BinaryCode.isEven_iff_le_singleParityCheckCode.mp heven hu
        rw [mem_singleParityCheckCode] at hzero
        have hcomp : parityExtend u ∘ some + parityExtend u none • (1 : ι → ZMod 2) = u := by
          ext i
          simp [parityExtend_none, CharTwo.neg_eq, hzero, parityExtend_some]
        rwa [hcomp]
      · have hzero := BinaryCode.isEven_iff_le_singleParityCheckCode.mp heven hu
        rw [mem_singleParityCheckCode] at hzero
        have hcomp : (1 + parityExtend u) ∘ some + (1 + parityExtend u) none • 1 = u := by
          ext i
          simp only [Function.comp_apply, Pi.add_apply, Pi.one_apply, parityExtend_none,
            CharTwo.neg_eq, hzero, add_zero, one_smul, parityExtend_some]
          exact zmod2_one_add_add_one (u i)
        rwa [hcomp]
  have hn_none : ∀ u ∈ D, parityExtend u none = 0 := fun u hu ↦ by
    have hzero := BinaryCode.isEven_iff_le_singleParityCheckCode.mp heven hu
    rw [mem_singleParityCheckCode] at hzero
    simp [parityExtend_none, CharTwo.neg_eq, hzero]
  have hwt_even : ∀ u ∈ D, hammingNorm (parityExtend u) = hammingNorm u := fun u hu ↦ by
    rw [hammingNorm_parityExtend,
      ite_eq_left_iff.mpr fun h ↦ absurd (BinaryCode.isEven_iff.mp heven u hu) h]
  have hwt_one : ∀ u ∈ D,
      hammingNorm (1 + parityExtend u) = Fintype.card ι + 1 - hammingNorm u := fun u hu ↦ by
    have hcompl : ∀ z : Option ι → ZMod 2,
        hammingNorm (1 + z) + hammingNorm z = Fintype.card (Option ι) := fun z ↦ by
      simp only [hammingNorm, Finset.card_filter]
      rw [← Finset.sum_add_distrib]
      calc
        ∑ j : Option ι, ((if (1 + z) j ≠ 0 then 1 else 0) + (if z j ≠ 0 then 1 else 0))
            = ∑ _j : Option ι, 1 := Finset.sum_congr rfl fun j _ ↦ by
              rw [Pi.add_apply, Pi.one_apply]
              exact zmod2_compl_wt (z j)
        _ = Fintype.card (Option ι) := by simp
    have h := hcompl (parityExtend u)
    rw [Fintype.card_option, hwt_even u hu] at h
    omega
  by_cases hw : w ≤ Fintype.card ι + 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h]
    have hDbar_fin : (Dbar : Set (Option ι → ZMod 2)).Finite := Set.toFinite _
    have hD_fin : (D : Set (ι → ZMod 2)).Finite := Set.toFinite _
    rw [Set.weightDistribution_eq_card_filter hDbar_fin,
      Set.weightDistribution_eq_card_filter hD_fin,
      Set.weightDistribution_eq_card_filter hD_fin]
    let S0 := (hD_fin.toFinset.filter fun u ↦ hammingNorm u = w).image parityExtend
    let S1 := (hD_fin.toFinset.filter fun u ↦ hammingNorm u = Fintype.card ι + 1 - w).image
      (fun u ↦ 1 + parityExtend u)
    have hunion : hDbar_fin.toFinset.filter (fun y ↦ hammingNorm y = w) = S0 ∪ S1 := by
      ext y
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe, Finset.mem_union,
        Finset.mem_image, S0, S1]
      constructor
      · rintro ⟨hy, hyw⟩
        rcases (hDbar_iff y).mp hy with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · exact Or.inl ⟨u, ⟨hu, (hwt_even u hu).symm.trans hyw⟩, rfl⟩
        · refine Or.inr ⟨u, ⟨hu, ?_⟩, rfl⟩
          have hwt1 := hwt_one u hu
          have hle : hammingNorm u ≤ Fintype.card ι := hammingNorm_le_card_fintype
          omega
      · rintro (⟨u, ⟨hu, huw⟩, rfl⟩ | ⟨u, ⟨hu, huw⟩, rfl⟩)
        · exact ⟨(hDbar_iff _).mpr (Or.inl ⟨u, hu, rfl⟩), (hwt_even u hu).trans huw⟩
        · refine ⟨(hDbar_iff _).mpr (Or.inr ⟨u, hu, rfl⟩), ?_⟩
          have hwt1 := hwt_one u hu
          have hle : hammingNorm u ≤ Fintype.card ι := hammingNorm_le_card_fintype
          omega
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro y hy0 hy1
      simp only [S0, S1, Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset,
        SetLike.mem_coe] at hy0 hy1
      obtain ⟨u, ⟨hu, _⟩, rfl⟩ := hy0
      obtain ⟨v, ⟨hv, _⟩, heq⟩ := hy1
      have h0 := hn_none u hu
      have h1 : (1 + parityExtend v) none = 1 := by simp [hn_none v hv]
      have heq0 := congrFun heq none
      rw [heq0, h0] at h1
      exact one_ne_zero h1.symm
    have hinj1 :
        Function.Injective (fun u : ι → ZMod 2 ↦ (1 : Option ι → ZMod 2) + parityExtend u) :=
      fun u v huv ↦ parityExtend_injective (add_left_cancel huv)
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ parityExtend_injective,
      Finset.card_image_of_injective _ hinj1]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw]
    exact Set.weightDistribution_eq_zero_of_card_lt
      (by simpa [Fintype.card_option] using Nat.lt_of_not_ge hw)

end BinaryParityExtension

/-! ### 4. Section 3 Theorems: BCH Bound and Li–Li–Ding -/

section Section3Results

/-- **BCH bound**: if the defining set of a nonzero cyclic code `cyclicCodeOfGenPoly n g` contains
`δ - 1` consecutive integers modulo `n`, then `δ ≤ d(C)`. -/
theorem thm_bch_bound {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq F]
    {n : ℕ} [NeZero n] {g : F[X]} (hne : cyclicCodeOfGenPoly n g ≠ ⊥)
    {β : K} (hβ : IsPrimitiveRoot β n) {δ : ℕ}
    (hcons : ∃ a : ℤ, ∀ j : ℕ, j < δ - 1 →
      ((a + (j : ℤ) : ℤ) : ZMod n) ∈ Coding.definingSet β (cyclicCodeOfGenPoly n g)) :
    δ ≤ (cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist := by
  obtain ⟨a, ha⟩ := hcons
  exact Coding.bch_bound_cyclicCodeOfGenPoly hβ hne a ha

/-- **Li–Li–Ding exact-distance criterion**: if `δ ∣ n` and `(δ : ℤ) ∣ b - 1` with `1 ≤ δ`, then
`Coding.bchCode F n β δ b` has minimum Hamming distance exactly `δ`. -/
theorem thm_lld {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K] [DecidableEq F]
    {n : ℕ} [NeZero n] {β : K} (hβ : IsPrimitiveRoot β n) {δ : ℕ} (hδ : 1 ≤ δ)
    {b : ℤ} (hdvd_n : δ ∣ n) (hdvd_b : (δ : ℤ) ∣ b - 1) :
    (Coding.bchCode F n β δ b : Set (Fin n → F)).hammingMinDist = δ := by
  let m : ℕ := n / δ
  have hm_eq : δ * m = n := Nat.mul_div_cancel' hdvd_n
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm_zero, mul_zero] at hm_eq
    exact NeZero.ne n hm_eq.symm
  let f : F[X] := ∑ k ∈ Finset.range δ, Polynomial.X ^ (k * m)
  have hf_coeff : ∀ i : ℕ, f.coeff i = if ∃ k < δ, k * m = i then 1 else 0 := by
    intro i
    simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    split_ifs with hex
    · obtain ⟨k, hkδ, hki⟩ := hex
      rw [Finset.sum_eq_single k]
      · simp [hki]
      · intro k' _ hk'
        have hk'_ne : i ≠ k' * m := fun h ↦
          hk' (Nat.eq_of_mul_eq_mul_right hm_pos (hki.trans h)).symm
        simp [hk'_ne]
      · intro hk_mem; exact absurd (Finset.mem_range.mpr hkδ) hk_mem
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : i ≠ k * m := fun h ↦ hex ⟨k, Finset.mem_range.mp hk, h.symm⟩
      simp [hne]
  have hf_deg : f.degree < (n : WithBot ℕ) := by
    refine (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun i hi ↦ ?_
    rw [hf_coeff, ite_eq_right_iff.mpr]
    rintro ⟨k, hk, rfl⟩
    have : k * m < δ * m := Nat.mul_lt_mul_of_pos_right hk hm_pos
    omega
  have hf_mul : (Polynomial.X ^ m - 1 : F[X]) * f = Polynomial.X ^ n - 1 := by
    have hsum := geom_sum_mul (Polynomial.X ^ m : F[X]) δ
    simp only [f]
    calc
      (Polynomial.X ^ m - 1) * ∑ k ∈ Finset.range δ, Polynomial.X ^ (k * m)
          = (∑ k ∈ Finset.range δ, (Polynomial.X ^ m) ^ k) * (Polynomial.X ^ m - 1) := by
            rw [mul_comm]
            congr 1
            exact Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul, mul_comm k m]
      _ = (Polynomial.X ^ m) ^ δ - 1 := hsum
      _ = Polynomial.X ^ n - 1 := by rw [← pow_mul, mul_comm m δ, hm_eq]
  have hgdvd : Coding.bchGenPoly F n β δ b ∣ f := by
    rw [Coding.bchGenPoly_eq_lcm F hβ δ b]
    refine Finset.lcm_dvd fun j hj ↦ minpoly.dvd F _ ?_
    have hj_lt : j < δ - 1 := Finset.mem_range.mp hj
    let z : K := β ^ ((b + (j : ℤ) : ℤ) : ZMod n).val
    have hz_eq : z = β ^ (b + (j : ℤ)) := (zpow_eq_pow_zmod_val hβ (b + (j : ℤ))).symm
    have hmul_zero : (z ^ m - 1) * Polynomial.aeval z f = 0 := by
      have hev := congrArg (Polynomial.aeval z) hf_mul
      rw [map_mul, map_sub, map_pow, aeval_X, map_one, map_sub, map_pow, aeval_X, map_one] at hev
      have hzn : z ^ n = 1 := by
        rw [hz_eq, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hβ.pow_eq_one,
          one_zpow]
      rw [hzn, sub_self] at hev
      exact hev
    have hzm_ne : z ^ m - 1 ≠ 0 := by
      intro h0
      have hzm1 : z ^ m = 1 := sub_eq_zero.mp h0
      rw [hz_eq, ← zpow_natCast, ← zpow_mul, hβ.zpow_eq_one_iff_dvd] at hzm1
      have hndiv : ((δ : ℤ) * (m : ℤ)) ∣ (b + (j : ℤ)) * (m : ℤ) := by
        exact_mod_cast (by simpa [hm_eq] using hzm1)
      have hdd : (δ : ℤ) ∣ b + (j : ℤ) :=
        Int.dvd_of_mul_dvd_mul_right (by positivity) hndiv
      have hd_j1 : (δ : ℤ) ∣ (j : ℤ) + 1 := by
        have heq : (j : ℤ) + 1 = (b + (j : ℤ)) - (b - 1) := by ring
        rw [heq]
        exact dvd_sub hdd hdvd_b
      have hd_nat : δ ∣ j + 1 := by exact_mod_cast hd_j1
      have hle := Nat.le_of_dvd (Nat.succ_pos j) hd_nat
      omega
    exact (mul_eq_zero.mp hmul_zero).resolve_left hzm_ne
  let c : Fin n → F := polyToCodeword n f
  have hc_mem : c ∈ Coding.bchCode F n β δ b := by
    rw [Coding.bchCode_def]
    exact polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hf_deg hgdvd
  have hc_ne : c ≠ 0 := by
    intro h0
    have hval0 : c ⟨0, NeZero.pos n⟩ = 0 := congrFun h0 ⟨0, NeZero.pos n⟩
    have hf0 : f.coeff 0 = 1 := by
      rw [hf_coeff, ite_eq_left_iff.mpr fun h ↦ absurd ⟨0, hδ, zero_mul m⟩ h]
    change f.coeff 0 = 0 at hval0
    rw [hf0] at hval0
    exact one_ne_zero hval0
  have hc_wt : hammingNorm c = δ := by
    rw [hammingNorm]
    have hfilt' : Finset.univ.filter (fun i : Fin n ↦ c i ≠ 0) =
        (Finset.range δ).attach.image
          (fun k ↦ (⟨k.1 * m, lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
            (Finset.mem_range.mp k.2) hm_pos) hm_eq.le⟩ : Fin n)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, c, polyToCodeword_apply, hf_coeff]
      constructor
      · intro hne
        split_ifs at hne with hex
        · obtain ⟨k, hk, hki⟩ := hex
          exact ⟨k, hk, Fin.ext hki⟩
        · exact absurd rfl hne
      · rintro ⟨k, hk, rfl⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, hk, rfl⟩ h]
        exact one_ne_zero
    rw [hfilt', Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Subtype.ext (Nat.eq_of_mul_eq_mul_right hm_pos (congrArg Fin.val hab))
  have hne_bot : Coding.bchCode F n β δ b ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hc_mem
    exact hc_ne hc_mem
  have hge : δ ≤ (Coding.bchCode F n β δ b : Set (Fin n → F)).hammingMinDist :=
    Coding.bch_le_hammingMinDist_bchCode F hβ hne_bot
  have hle : (Coding.bchCode F n β δ b : Set (Fin n → F)).hammingMinDist ≤ δ := by
    simpa [hc_wt] using
      Set.hammingMinDist_le_hammingNorm (Coding.bchCode F n β δ b).zero_mem hc_mem hc_ne
  exact le_antisymm hle hge

end Section3Results

end Papers.arxiv_2510_22259
