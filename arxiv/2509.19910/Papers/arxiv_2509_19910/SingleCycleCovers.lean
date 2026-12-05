module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal O. Vontobel, "Understanding the
   ratio of the partition sum to its Bethe approximation via double covers", arXiv:2509.19910
   (v1), https://arxiv.org/abs/2509.19910. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2509_19910.SingleCycle

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Single-Cycle $M$-Covers and Combinatorial Bethe Partition Sum

Formalizes Appendix A (`app:proof:prop:partition:function:calculation:example:1`) and the
combinatorial Bethe partition sum limit in Proposition 1, Part 3
(`prop:partition:function:calculation:example:1`) of Pascal O. Vontobel,
*Understanding the Ratio of the Partition Sum to its Bethe Approximation via Double Covers*
(`arXiv:2509.19910v1`).

## Main declarations

- `singleCycle_combBethePartitionSum`: exact asymptotics
  $Z_{\mathrm{B}}(\mathcal{N}) = \limsup_{M \to \infty} Z_{\mathrm{B}, M}(\mathcal{N}) = \lambda_1$
  for the single-cycle binary normal factor graph with strictly positive $2 \times 2$ transfer
  matrix $\mathbf{T}_{f_1}$.

## Source correspondence

- Proposition 1, Part 3 (`prop:partition:function:calculation:example:1`) and Appendix A
  (`app:proof:prop:partition:function:calculation:example:1`): `singleCycle_combBethePartitionSum`,
  `singleCycle_combBethePartitionSum_eq_spa`.
- Section IV ratio formula evaluated at the combinatorial Bethe partition sum:
  `singleCycle_betheRatio_comb`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_19910

open scoped BigOperators

section SingleCycleCovers

private theorem bool_matrix_cayley_hamilton (T : Matrix Bool Bool ℝ) :
    T ^ 2 = Matrix.trace T • T - Matrix.det T • (1 : Matrix Bool Bool ℝ) := by
  ext i j
  cases i <;> cases j <;>
    simp only [sq, Matrix.mul_apply, Fintype.sum_bool, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply, det_bool_matrix, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false] <;>
    ring

private theorem trace_pow_bool_matrix {T : Matrix Bool Bool ℝ} (hT : IsEntrywisePos T) :
    ∀ c : ℕ, Matrix.trace (T ^ c) = perronEigenvalue T ^ c + secondEigenvalue T ^ c
  | 0 => by simp [Matrix.trace]; norm_num
  | 1 => by
    rw [pow_one, pow_one, pow_one, perronEigenvalue_add_secondEigenvalue]
  | c + 2 => by
    have hch : T ^ (c + 2) =
        Matrix.trace T • T ^ (c + 1) - Matrix.det T • T ^ c := by
      calc T ^ (c + 2) = T ^ c * T ^ 2 := by rw [pow_add]
        _ = T ^ c * (Matrix.trace T • T - Matrix.det T • (1 : Matrix Bool Bool ℝ)) := by
            rw [bool_matrix_cayley_hamilton]
        _ = Matrix.trace T • (T ^ c * T) - Matrix.det T • (T ^ c * 1) := by
            rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul]
        _ = Matrix.trace T • T ^ (c + 1) - Matrix.det T • T ^ c := by
            rw [← pow_succ, Matrix.mul_one]
    rw [hch, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      trace_pow_bool_matrix hT (c + 1), trace_pow_bool_matrix hT c,
      ← perronEigenvalue_add_secondEigenvalue T, ← perronEigenvalue_mul_secondEigenvalue hT]
    ring

private theorem path_sum_pow (T : Matrix Bool Bool ℝ) :
    ∀ (k : ℕ) (b0 bk : Bool),
      (∑ u : Fin (k + 1) → Bool,
        if u 0 = b0 ∧ u (Fin.last k) = bk then
          ∏ i : Fin k, T (u i.castSucc) (u i.succ)
        else 0) = (T ^ k) b0 bk
  | 0, b0, bk => by
    let e : (Fin 1 → Bool) ≃ Bool :=
      { toFun := fun u ↦ u 0
        invFun := fun b _ ↦ b
        left_inv := fun u ↦ funext fun i ↦ by cases Subsingleton.elim i 0; rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.sum_equiv e _ (fun b ↦ if b = b0 ∧ b = bk then 1 else 0) (fun _ ↦ by simp [e])]
    simp only [Fintype.sum_bool, pow_zero, Matrix.one_apply]
    cases b0 <;> cases bk <;> simp
  | k + 1, b0, bk => by
    let e : (Fin (k + 2) → Bool) ≃ (Fin (k + 1) → Bool) × Bool :=
      { toFun := fun u ↦ (fun i ↦ u i.castSucc, u (Fin.last (k + 1)))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun u ↦ Fin.snoc_init_self u
        right_inv := fun p ↦ by ext <;> simp }
    rw [Fintype.sum_equiv e _
      (fun p ↦ if p.1 0 = b0 ∧ p.2 = bk then
        (∏ i : Fin k, T (p.1 i.castSucc) (p.1 i.succ)) * T (p.1 (Fin.last k)) p.2
      else 0) (fun u ↦ by dsimp only [e, Equiv.coe_fn_mk]; rw [Fin.prod_univ_castSucc]; rfl),
      Fintype.sum_prod_type]
    have hinner : ∀ u0 : Fin (k + 1) → Bool,
        (∑ bl : Bool, if u0 0 = b0 ∧ bl = bk then
          (∏ i : Fin k, T (u0 i.castSucc) (u0 i.succ)) * T (u0 (Fin.last k)) bl else 0) =
        if u0 0 = b0 then
          (∏ i : Fin k, T (u0 i.castSucc) (u0 i.succ)) * T (u0 (Fin.last k)) bk
        else 0 := fun u0 ↦ by simp only [Fintype.sum_bool]; cases bk <;> simp
    simp_rw [hinner]
    have hsplit : (∑ u0 : Fin (k + 1) → Bool,
        if u0 0 = b0 then
          (∏ i : Fin k, T (u0 i.castSucc) (u0 i.succ)) * T (u0 (Fin.last k)) bk
        else 0) =
        ∑ m : Bool, (∑ u0 : Fin (k + 1) → Bool,
          if u0 0 = b0 ∧ u0 (Fin.last k) = m then
            ∏ i : Fin k, T (u0 i.castSucc) (u0 i.succ)
          else 0) * T m bk := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u0 _ ↦ ?_
      simp only [Fintype.sum_bool]; cases u0 (Fin.last k) <;> simp
    rw [hsplit]; simp_rw [path_sum_pow T k b0]
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_bool, add_comm]

private theorem cycle_sum_fin_eq_trace (T : Matrix Bool Bool ℝ) {c : ℕ} (hc : 1 ≤ c) :
    (∑ u : Fin c → Bool, ∏ i : Fin c, T (u i) (u ((finRotate c).symm i))) =
      Matrix.trace (T ^ c) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hc)
  let eRev : (Fin (k + 1) → Bool) ≃ (Fin (k + 1) → Bool) :=
    { toFun := fun u i ↦ u i.rev, invFun := fun v i ↦ v i.rev,
      left_inv := fun _ ↦ funext fun _ ↦ by simp,
      right_inv := fun _ ↦ funext fun _ ↦ by simp }
  let eFinRev : Fin k ≃ Fin k :=
    { toFun := Fin.rev, invFun := Fin.rev,
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp }
  have hrot_succ : ∀ j : Fin k, (finRotate (k + 1)).symm j.succ = j.castSucc :=
    fun j ↦ (Equiv.symm_apply_eq (finRotate (k + 1))).mpr (finRotate_of_lt j.isLt).symm
  have hrot_zero : (finRotate (k + 1)).symm 0 = Fin.last k :=
    (Equiv.symm_apply_eq (finRotate (k + 1))).mpr finRotate_last.symm
  rw [Fintype.sum_equiv eRev _
    (fun v ↦ (∏ j : Fin k, T (v j.castSucc) (v j.succ)) * T (v (Fin.last k)) (v 0)) (fun u ↦ by
      dsimp only [eRev, Equiv.coe_fn_mk]
      rw [Fin.prod_univ_succ, mul_comm,
        ← Fintype.prod_equiv eFinRev _
          (fun j : Fin k ↦ T (u j.succ) (u ((finRotate (k + 1)).symm j.succ))) (fun _ ↦ rfl)]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [hrot_succ, Fin.rev_succ, Fin.rev_castSucc]; rfl
      · rw [hrot_zero, Fin.rev_zero, Fin.rev_last])]
  have hcomm : ∀ v : Fin (k + 1) → Bool,
      (∏ j : Fin k, T (v j.castSucc) (v j.succ)) * T (v (Fin.last k)) (v 0) =
      ∑ b0 : Bool, ∑ bk : Bool,
        (if v 0 = b0 ∧ v (Fin.last k) = bk then
          ∏ j : Fin k, T (v j.castSucc) (v j.succ)
        else 0) * T bk b0 := fun v ↦ by
    simp only [Fintype.sum_bool]; cases v 0 <;> cases v (Fin.last k) <;> simp
  simp_rw [hcomm]; rw [Finset.sum_comm]
  have hswap2 : ∀ b0 : Bool,
      (∑ v : Fin (k + 1) → Bool, ∑ bk : Bool,
        (if v 0 = b0 ∧ v (Fin.last k) = bk then
          ∏ j : Fin k, T (v j.castSucc) (v j.succ)
        else 0) * T bk b0) =
      ∑ bk : Bool, (∑ v : Fin (k + 1) → Bool,
        if v 0 = b0 ∧ v (Fin.last k) = bk then
          ∏ j : Fin k, T (v j.castSucc) (v j.succ)
        else 0) * T bk b0 := fun b0 ↦ by rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
  simp_rw [hswap2, path_sum_pow]
  simp only [Matrix.trace, Matrix.diag_apply, pow_succ, Matrix.mul_apply, Fintype.sum_bool]

private abbrev OrbitSetoid {α : Type*} (σ : Equiv.Perm α) : Setoid α :=
  MulAction.orbitRel (Subgroup.zpowers σ) α

private abbrev OrbitQuot {α : Type*} (σ : Equiv.Perm α) : Type _ :=
  Quotient (OrbitSetoid σ)

private abbrev OrbitFiber {α : Type*} (σ : Equiv.Perm α) (o : OrbitQuot σ) : Type _ :=
  { x : α // Quotient.mk (OrbitSetoid σ) x = o }

private def orbitEnum {α : Type*} (σ : Equiv.Perm α)
    (o : OrbitQuot σ) (x0 : OrbitFiber σ o) (k : ℕ) : OrbitFiber σ o :=
  ⟨(σ ^ k) x0.1, (Quotient.sound (s := OrbitSetoid σ) ⟨⟨σ ^ k, ⟨k, rfl⟩⟩, rfl⟩).trans x0.2⟩

private theorem orbitEnum_surjective {α : Type*} [Finite α] (σ : Equiv.Perm α)
    (o : OrbitQuot σ) (x0 : OrbitFiber σ o) (y : OrbitFiber σ o) :
    ∃ k : ℕ, orbitEnum σ o x0 k = y := by
  rcases Quotient.exact (y.2.trans x0.2.symm) with ⟨⟨g, z, rfl⟩, hgx⟩
  change (σ ^ z) x0.1 = y.1 at hgx
  have hr : 0 < orderOf σ := orderOf_pos σ
  have hmod_nonneg : 0 ≤ z % (orderOf σ : ℤ) :=
    Int.emod_nonneg z (Nat.cast_ne_zero.mpr hr.ne')
  refine ⟨(z % (orderOf σ : ℤ)).toNat, Subtype.ext ?_⟩
  dsimp only [orbitEnum]
  rw [← hgx, ← zpow_natCast, Int.toNat_of_nonneg hmod_nonneg]
  conv_rhs => rw [← Int.mul_ediv_add_emod z (orderOf σ : ℤ)]
  rw [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]

private noncomputable def orbitEquivFin {α : Type*} [Finite α] (σ : Equiv.Perm α)
    (o : OrbitQuot σ) [Fintype (OrbitFiber σ o)] (x0 : OrbitFiber σ o) :
    Fin (Fintype.card (OrbitFiber σ o)) ≃ OrbitFiber σ o := by
  let c := Fintype.card (OrbitFiber σ o)
  refine Equiv.ofBijective (fun k : Fin c ↦ orbitEnum σ o x0 k.val) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j hij ↦ ?_, Fintype.card_fin c⟩
  by_contra hne
  suffices hstep : ∀ {a b : Fin c}, a.val < b.val →
      orbitEnum σ o x0 a.val = orbitEnum σ o x0 b.val → False by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hstep hlt hij
    · exact hstep hgt hij.symm
  intro a b hab heq
  let d := b.val - a.val
  have hd0 : 0 < d := Nat.sub_pos_of_lt hab
  have hdc : d < c := lt_of_le_of_lt (Nat.sub_le _ _) b.isLt
  have hfix : (σ ^ d) x0.1 = x0.1 := by
    apply (σ ^ a.val).injective
    change ((σ ^ a.val) * (σ ^ d)) x0.1 = (σ ^ a.val) x0.1
    rw [← pow_add, Nat.add_sub_of_le hab.le]
    exact (congrArg Subtype.val heq).symm
  have hmul : ∀ q : ℕ, (σ ^ (d * q)) x0.1 = x0.1 := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add]
      change (σ ^ (d * q)) ((σ ^ d) x0.1) = x0.1
      rw [hfix, ih]
  have hmod : ∀ n : ℕ, (σ ^ n) x0.1 = (σ ^ (n % d)) x0.1 := fun n ↦ by
    conv_lhs => rw [← Nat.mod_add_div n d]
    rw [pow_add]
    change (σ ^ (n % d)) ((σ ^ (d * (n / d))) x0.1) = (σ ^ (n % d)) x0.1
    rw [hmul]
  have hsurj : Function.Surjective (fun r : Fin d ↦ orbitEnum σ o x0 r.val) := fun y ↦ by
    obtain ⟨k, hk⟩ := orbitEnum_surjective σ o x0 y
    refine ⟨⟨k % d, Nat.mod_lt k hd0⟩, Subtype.ext ?_⟩
    rw [← hk]; exact (hmod k).symm
  have hcard_le := Fintype.card_le_of_surjective _ hsurj
  rw [Fintype.card_fin] at hcard_le
  exact not_lt_of_ge hcard_le hdc

private theorem orbitEquivFin_pow_card {α : Type*} [Finite α] (σ : Equiv.Perm α)
    (o : OrbitQuot σ) [Fintype (OrbitFiber σ o)] (x0 : OrbitFiber σ o) :
    (σ ^ Fintype.card (OrbitFiber σ o)) x0.1 = x0.1 := by
  let c := Fintype.card (OrbitFiber σ o)
  have hc0 : 0 < c := Fintype.card_pos_iff.mpr ⟨x0⟩
  let e := orbitEquivFin σ o x0
  let j : Fin c := e.symm (orbitEnum σ o x0 c)
  have hj : (σ ^ j.val) x0.1 = (σ ^ c) x0.1 := congrArg Subtype.val (e.apply_symm_apply _)
  by_cases hj0 : j.val = 0
  · rw [← hj, hj0, pow_zero]; rfl
  · exfalso
    have hdiff_lt : c - j.val < c := Nat.sub_lt hc0 (Nat.pos_of_ne_zero hj0)
    have heq : e ⟨c - j.val, hdiff_lt⟩ = e ⟨0, hc0⟩ := by
      apply Subtype.ext
      dsimp only [e, orbitEquivFin, Equiv.ofBijective_apply, orbitEnum]
      apply (σ ^ j.val).injective
      change ((σ ^ j.val) * (σ ^ (c - j.val))) x0.1 = (σ ^ j.val) x0.1
      rw [← pow_add, Nat.add_sub_of_le j.isLt.le, hj]
    have : c - j.val = 0 := congrArg Fin.val (e.injective heq)
    omega

private theorem orbitEquivFin_symm {α : Type*} [Finite α] (σ : Equiv.Perm α)
    (o : OrbitQuot σ) [Fintype (OrbitFiber σ o)] (x0 : OrbitFiber σ o)
    (k : Fin (Fintype.card (OrbitFiber σ o))) :
    σ.symm (orbitEquivFin σ o x0 k).1 =
      (orbitEquivFin σ o x0 ((finRotate (Fintype.card (OrbitFiber σ o))).symm k)).1 := by
  have hc : 1 ≤ Fintype.card (OrbitFiber σ o) := Fintype.card_pos_iff.mpr ⟨x0⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hc)
  rw [Nat.succ_eq_add_one] at hm
  have hstep : ∀ (n : ℕ) (hn : n = m + 1) (k : Fin n),
      σ.symm ((σ ^ k.val) x0.1) = (σ ^ ((finRotate n).symm k).val) x0.1 := by
    intro n hn k; subst hn; rw [Equiv.symm_apply_eq]
    by_cases hk0 : k.val = 0
    · have hk_eq : k = 0 := Fin.ext hk0; subst hk_eq
      have h0 : (finRotate (m + 1)).symm 0 = Fin.last m :=
        (Equiv.symm_apply_eq (finRotate (m + 1))).mpr finRotate_last.symm
      rw [h0, Fin.val_zero, Fin.val_last, pow_zero]
      change x0.1 = (σ * (σ ^ m)) x0.1; rw [← pow_succ', ← hm]
      exact (orbitEquivFin_pow_card σ o x0).symm
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hr_lt : r < m := by omega
      have hk_eq : k = (⟨r, hr_lt⟩ : Fin m).succ := Fin.ext hr; subst hk_eq
      have hsucc : (finRotate (m + 1)).symm (⟨r, hr_lt⟩ : Fin m).succ =
          (⟨r, hr_lt⟩ : Fin m).castSucc :=
        (Equiv.symm_apply_eq (finRotate (m + 1))).mpr (finRotate_of_lt hr_lt).symm
      rw [hsucc, Fin.val_succ, Fin.val_castSucc]
      change (σ ^ (r + 1)) x0.1 = (σ * (σ ^ r)) x0.1; rw [pow_succ']
  exact hstep _ hm k

private theorem singleCycle_cover_partitionSum {T : Matrix Bool Bool ℝ} (hT : IsEntrywisePos T)
    (M : ℕ) (σ : Equiv.Perm (Fin M))
    [DecidableRel (OrbitSetoid σ).r] [DecidableEq (OrbitQuot σ)] :
    ((singleCycleNFG T).graphCover M (fun _ ↦ σ)).partitionSum =
      ∏ o : OrbitQuot σ,
        (perronEigenvalue T ^ Fintype.card (OrbitFiber σ o) +
          secondEigenvalue T ^ Fintype.card (OrbitFiber σ o)) := by
  let eCfg : NormalFactorGraph.Config (Empty × Fin M) (Unit × Fin M) Bool ≃ (Fin M → Bool) :=
    { toFun := fun a m ↦ a (Sum.inr ((), m))
      invFun := fun b e ↦ match e with
        | Sum.inl (h, _) => Empty.elim h
        | Sum.inr ((), m) => b m
      left_inv := fun a ↦ funext fun e ↦ by
        rcases e with ⟨h, _⟩ | ⟨⟨⟩, _⟩
        · exact Empty.elim h
        · rfl
      right_inv := fun _ ↦ rfl }
  have h1 : ((singleCycleNFG T).graphCover M (fun _ ↦ σ)).partitionSum =
      ∑ b : Fin M → Bool, ∏ m : Fin M, T (b m) (b (σ.symm m)) := by
    simp only [NormalFactorGraph.partitionSum, NormalFactorGraph.globalFun]
    refine Fintype.sum_equiv eCfg _ _ fun a ↦ ?_
    simp only [Fintype.prod_prod_type, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.prod_singleton]
    rfl
  let eFib := Equiv.sigmaFiberEquiv (Quotient.mk (OrbitSetoid σ))
  let eSplit : (Fin M → Bool) ≃ ∀ o : OrbitQuot σ, (OrbitFiber σ o → Bool) :=
    (Equiv.piCongrLeft' (fun _ ↦ Bool) eFib).symm.trans (Equiv.piCurry (fun _ _ ↦ Bool))
  have h2 : (∑ b : Fin M → Bool, ∏ m : Fin M, T (b m) (b (σ.symm m))) =
      ∏ o : OrbitQuot σ, ∑ a : OrbitFiber σ o → Bool,
        ∏ x : OrbitFiber σ o, T (a x) (a ⟨σ.symm x.1,
          (Quotient.sound (s :=
            OrbitSetoid σ) ⟨⟨σ.symm, ⟨-1, zpow_neg_one σ⟩⟩, rfl⟩).trans x.2⟩) := by
    rw [Fintype.sum_equiv eSplit _ (fun g ↦ ∏ o : OrbitQuot σ, ∏ x : OrbitFiber σ o,
      T (g o x) (g o ⟨σ.symm x.1,
        (Quotient.sound (s := OrbitSetoid σ) ⟨⟨σ.symm, ⟨-1, zpow_neg_one σ⟩⟩, rfl⟩).trans x.2⟩))]
    · exact (Fintype.prod_sum (fun (o : OrbitQuot σ) (a : OrbitFiber σ o → Bool) ↦
        ∏ x : OrbitFiber σ o, T (a x) (a ⟨σ.symm x.1,
          (Quotient.sound (s := OrbitSetoid σ) ⟨⟨σ.symm, ⟨-1, zpow_neg_one σ⟩⟩, rfl⟩).trans
            x.2⟩))).symm
    · intro b
      rw [← Fintype.prod_equiv eFib _ (fun m ↦ T (b m) (b (σ.symm m))) (fun _ ↦ rfl),
        Fintype.prod_sigma]
      simp [eSplit, eFib]; rfl
  rw [h1, h2]
  refine Finset.prod_congr rfl fun o _ ↦ ?_
  obtain ⟨m0, hm0⟩ := Quotient.exists_rep o
  let x0 : OrbitFiber σ o := ⟨m0, hm0⟩
  let eOrb := orbitEquivFin σ o x0
  have hc : 1 ≤ Fintype.card (OrbitFiber σ o) := Fintype.card_pos_iff.mpr ⟨x0⟩
  rw [Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ Bool) eOrb).symm _
    (fun u ↦ ∏ i : Fin (Fintype.card (OrbitFiber σ o)),
      T (u i) (u ((finRotate (Fintype.card (OrbitFiber σ o))).symm i)))]
  · rw [cycle_sum_fin_eq_trace T hc, trace_pow_bool_matrix hT]
  · intro a
    rw [← Fintype.prod_equiv eOrb _
      (fun x ↦ T (a x) (a ⟨σ.symm x.1,
        (Quotient.sound (s := OrbitSetoid σ) ⟨⟨σ.symm, ⟨-1, zpow_neg_one σ⟩⟩, rfl⟩).trans
          x.2⟩)) (fun _ ↦ rfl)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Equiv.piCongrLeft'_symm_apply, finRotate_symm_apply, eq_rec_constant]
    refine congrArg (fun y ↦ T (a (eOrb i)) (a y)) (Subtype.ext ?_)
    dsimp only; rw [orbitEquivFin_symm σ o x0 i]; simp [finRotate_symm_apply, eOrb]

private noncomputable def cycleWeight {n : ℕ} (r : ℝ) (σ : Equiv.Perm (Fin n))
    [DecidableRel (OrbitSetoid σ).r] [DecidableEq (OrbitQuot σ)] : ℝ :=
  ∏ o : OrbitQuot σ, (1 + r ^ Fintype.card (OrbitFiber σ o))

private noncomputable def cycleSum (n : ℕ) (r : ℝ)
    [∀ σ : Equiv.Perm (Fin n), DecidableRel (OrbitSetoid σ).r]
    [∀ σ : Equiv.Perm (Fin n), DecidableEq (OrbitQuot σ)] : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), cycleWeight r σ

private theorem perm_zpow_of_step_inv {α β : Type*} (σ : Equiv.Perm α) {f : α → β}
    (hf : ∀ x, f (σ x) = f x) (z : ℤ) (x : α) :
    f ((σ ^ z) x) = f x := by
  have hnat : ∀ k : ℕ, f ((σ ^ k) x) = f x := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ']; change f (σ ((σ ^ k) x)) = f x; rw [hf, ih]
  cases z with
  | ofNat k => exact hnat k
  | negSucc k =>
    have hinv_neg : ∀ (m : ℕ) (y : α), f ((σ ^ (-(m : ℤ))) y) = f y := fun m ↦ by
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro y
        have hsub : -(↑(m + 1) : ℤ) = -(m : ℤ) + (-1 : ℤ) := by push_cast; ring
        rw [hsub, zpow_add, zpow_neg_one]
        change f ((σ ^ (-(m : ℤ))) (σ.symm y)) = f y
        rw [ih, ← σ.apply_symm_apply y, hf, σ.apply_symm_apply]
    rw [Int.negSucc_eq]; exact hinv_neg (k + 1) x

private theorem cycleWeight_decomposeFin_zero {n : ℕ} (r : ℝ) (e : Equiv.Perm (Fin n))
    [DecidableRel (OrbitSetoid e).r] [DecidableEq (OrbitQuot e)]
    [DecidableRel (OrbitSetoid (Equiv.Perm.decomposeFin.symm (0, e))).r]
    [DecidableEq (OrbitQuot (Equiv.Perm.decomposeFin.symm (0, e)))] :
    cycleWeight r (Equiv.Perm.decomposeFin.symm (0, e)) = (1 + r) * cycleWeight r e := by
  let σ := Equiv.Perm.decomposeFin.symm (0, e)
  have hσ0 : σ 0 = 0 := Equiv.Perm.decomposeFin_symm_apply_zero 0 e
  have hσs : ∀ x : Fin n, σ x.succ = (e x).succ := fun x ↦ by
    rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
  have hσz_zero : ∀ z : ℤ, (σ ^ z) 0 = 0 := by
    have hnat : ∀ k : ℕ, (σ ^ k) 0 = 0 := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ']; change σ ((σ ^ k) 0) = 0; rw [ih, hσ0]
    intro z; cases z with
    | ofNat k => exact hnat k
    | negSucc k =>
      have hinv : ∀ m : ℕ, (σ ^ (-(m : ℤ))) 0 = 0 := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih =>
          have hsub : -(↑(m + 1) : ℤ) = -(m : ℤ) + (-1 : ℤ) := by push_cast; ring
          rw [hsub, zpow_add, zpow_neg_one]
          change (σ ^ (-(m : ℤ))) (σ.symm 0) = 0
          rw [(Equiv.symm_apply_eq σ).mpr hσ0.symm, ih]
      rw [Int.negSucc_eq]; exact hinv (k + 1)
  have hσz_succ : ∀ (z : ℤ) (x : Fin n), (σ ^ z) x.succ = ((e ^ z) x).succ := by
    have hnat : ∀ (k : ℕ) (x : Fin n), (σ ^ k) x.succ = ((e ^ k) x).succ := fun k ↦ by
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro x; rw [pow_succ', pow_succ']
        change σ ((σ ^ k) x.succ) = (e ((e ^ k) x)).succ; rw [ih, hσs]
    intro z x; cases z with
    | ofNat k => exact hnat k x
    | negSucc k =>
      rw [zpow_negSucc, zpow_negSucc, Equiv.Perm.inv_def, Equiv.Perm.inv_def]
      apply (σ ^ (k + 1)).injective
      rw [Equiv.apply_symm_apply, hnat (k + 1), Equiv.apply_symm_apply]
  let eQuot : OrbitQuot σ ≃ Option (OrbitQuot e) :=
    { toFun := Quotient.lift (Fin.cases none (fun x ↦ some (Quotient.mk (OrbitSetoid e) x))) (by
        intro a b hab
        rcases hab with ⟨⟨g, z, rfl⟩, hza⟩
        change (σ ^ z) b = a at hza
        subst hza
        induction b using Fin.cases with
        | zero => rw [hσz_zero]
        | succ x =>
          rw [hσz_succ]
          simp only [Fin.cases_succ, Option.some.injEq]
          exact Quotient.sound (s := OrbitSetoid e) ⟨⟨e ^ z, ⟨z, rfl⟩⟩, rfl⟩)
      invFun := Option.rec (Quotient.mk (OrbitSetoid σ) 0)
        (Quotient.lift (fun x ↦ Quotient.mk (OrbitSetoid σ) x.succ) (by
          intro x y hxy
          rcases hxy with ⟨⟨g, z, rfl⟩, rfl⟩
          apply Quotient.sound (s := OrbitSetoid σ)
          refine ⟨⟨σ ^ z, ⟨z, rfl⟩⟩, hσz_succ z y⟩))
      left_inv := fun q ↦ Quotient.inductionOn q fun a ↦ Fin.cases rfl (fun _ ↦ rfl) a
      right_inv := fun o ↦ match o with
        | none => rfl
        | some o' => Quotient.inductionOn o' fun _ ↦ rfl }
  unfold cycleWeight
  rw [Fintype.prod_equiv eQuot _ (fun o ↦ match o with
    | none => 1 + r
    | some o' => 1 + r ^ Fintype.card (OrbitFiber e o'))]
  · rw [Fintype.prod_option]
  · intro o
    rcases h : eQuot o with _ | o'
    · have ho : o = Quotient.mk (OrbitSetoid σ) 0 := by rw [← eQuot.symm_apply_apply o, h]; rfl
      have hcard : Fintype.card (OrbitFiber σ o) = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨0, ho.symm⟩, fun y ↦ Subtype.ext ?_⟩
        rcases Quotient.exact (y.2.trans ho) with ⟨⟨g, z, rfl⟩, hzy⟩
        change (σ ^ z) 0 = y.1 at hzy
        rw [← hzy, hσz_zero]
      dsimp only
      exact (congrArg (fun k ↦ 1 + r ^ k) hcard).trans (by rw [pow_one])
    · have ho : o = eQuot.symm (some o') := by rw [← eQuot.symm_apply_apply o, h]
      let eFib : OrbitFiber σ o ≃ OrbitFiber e o' :=
        { toFun := fun y ↦ match y with
            | ⟨⟨0, _⟩, hy⟩ =>
              absurd ((congrArg eQuot hy).trans h) (by simp [eQuot])
            | ⟨⟨m + 1, hm⟩, hy⟩ => ⟨⟨m, Nat.lt_of_succ_lt_succ hm⟩, by
                have hq : eQuot (Quotient.mk (OrbitSetoid σ)
                    (⟨m, Nat.lt_of_succ_lt_succ hm⟩ : Fin n).succ) = some o' :=
                  (congrArg eQuot hy).trans h
                simpa [eQuot] using hq⟩
          invFun := fun x ↦ ⟨x.1.succ, by
            apply eQuot.injective
            rw [h]
            simpa [eQuot] using congrArg some x.2⟩
          left_inv := fun y ↦ match y with
            | ⟨⟨0, _⟩, hy⟩ =>
              absurd ((congrArg eQuot hy).trans h) (by simp [eQuot])
            | ⟨⟨m + 1, hm⟩, hy⟩ => rfl
          right_inv := fun x ↦ by cases x; rfl }
      dsimp only
      exact congrArg (fun k ↦ 1 + r ^ k) (Fintype.card_congr eFib)

private noncomputable def insertOrbitEquiv {n : ℕ} (y0 : Fin n) (e : Equiv.Perm (Fin n)) :
    OrbitQuot (Equiv.Perm.decomposeFin.symm (y0.succ, e)) ≃ OrbitQuot e := by
  let σ := Equiv.Perm.decomposeFin.symm (y0.succ, e)
  have hσ0 : σ 0 = y0.succ := Equiv.Perm.decomposeFin_symm_apply_zero y0.succ e
  have hσs : ∀ x : Fin n, σ x.succ = Equiv.swap 0 y0.succ (e x).succ :=
    fun x ↦ Equiv.Perm.decomposeFin_symm_apply_succ e y0.succ x
  let φ0 : Fin (n + 1) → OrbitQuot e :=
    Fin.cases (Quotient.mk (OrbitSetoid e) y0) (Quotient.mk (OrbitSetoid e))
  have hφ_step : ∀ a : Fin (n + 1), φ0 (σ a) = φ0 a := by
    refine Fin.cases (by rw [hσ0]; rfl) (fun x ↦ ?_)
    rw [hσs]
    by_cases hxy : e x = y0
    · rw [hxy, Equiv.swap_apply_right]; dsimp only [φ0]
      rw [Fin.cases_zero, Fin.cases_succ, ← hxy]
      exact Quotient.sound (s := OrbitSetoid e) ⟨⟨e, ⟨1, pow_one e⟩⟩, rfl⟩
    · have hne : (e x).succ ≠ y0.succ := fun h ↦ hxy (Fin.succ_injective _ h)
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne]; dsimp only [φ0]
      rw [Fin.cases_succ, Fin.cases_succ]
      exact Quotient.sound (s := OrbitSetoid e) ⟨⟨e, ⟨1, pow_one e⟩⟩, rfl⟩
  have hsucc_step : ∀ x : Fin n,
      Quotient.mk (OrbitSetoid σ) (e x).succ = Quotient.mk (OrbitSetoid σ) x.succ := by
    intro x; by_cases hxy : e x = y0
    · have h1 : σ x.succ = 0 := by rw [hσs, hxy, Equiv.swap_apply_right]
      have h2 : σ (σ x.succ) = y0.succ := by rw [h1, hσ0]
      rw [hxy]
      have q1 : Quotient.mk (OrbitSetoid σ) (σ x.succ) = Quotient.mk (OrbitSetoid σ) x.succ :=
        Quotient.sound (s := OrbitSetoid σ) ⟨⟨σ, ⟨1, pow_one σ⟩⟩, rfl⟩
      have q2 : Quotient.mk (OrbitSetoid σ) (σ (σ x.succ)) =
          Quotient.mk (OrbitSetoid σ) (σ x.succ) :=
        Quotient.sound (s := OrbitSetoid σ) ⟨⟨σ, ⟨1, pow_one σ⟩⟩, rfl⟩
      rw [← h2, q2, q1]
    · have hne : (e x).succ ≠ y0.succ := fun h ↦ hxy (Fin.succ_injective _ h)
      have h1 : σ x.succ = (e x).succ := by
        rw [hσs, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne]
      rw [← h1]; exact Quotient.sound (s := OrbitSetoid σ) ⟨⟨σ, ⟨1, pow_one σ⟩⟩, rfl⟩
  refine
    { toFun := Quotient.lift φ0 fun a b hab ↦ by
        rcases hab with ⟨⟨g, z, rfl⟩, rfl⟩; exact perm_zpow_of_step_inv σ hφ_step z b
      invFun := Quotient.lift (fun x : Fin n ↦ Quotient.mk (OrbitSetoid σ) x.succ) fun x y hxy ↦ by
        rcases hxy with ⟨⟨g, z, rfl⟩, rfl⟩
        exact perm_zpow_of_step_inv e
          (f := fun u ↦ Quotient.mk (OrbitSetoid σ) u.succ) hsucc_step z y
      left_inv := fun q ↦ Quotient.inductionOn q fun a ↦ Fin.cases ?_ (fun _ ↦ rfl) a
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
  have q0 : Quotient.mk (OrbitSetoid σ) (σ 0) = Quotient.mk (OrbitSetoid σ) 0 :=
    Quotient.sound (s := OrbitSetoid σ) ⟨⟨σ, ⟨1, pow_one σ⟩⟩, rfl⟩
  rw [← q0, hσ0]; rfl

private theorem cycleWeight_decomposeFin_succ_le {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (y0 : Fin n) (e : Equiv.Perm (Fin n))
    [DecidableRel (OrbitSetoid e).r] [DecidableEq (OrbitQuot e)]
    [DecidableRel (OrbitSetoid (Equiv.Perm.decomposeFin.symm (y0.succ, e))).r]
    [DecidableEq (OrbitQuot (Equiv.Perm.decomposeFin.symm (y0.succ, e)))] :
    cycleWeight r (Equiv.Perm.decomposeFin.symm (y0.succ, e)) ≤ cycleWeight r e := by
  let σ := Equiv.Perm.decomposeFin.symm (y0.succ, e)
  let eQuot := insertOrbitEquiv y0 e
  unfold cycleWeight
  rw [Fintype.prod_equiv eQuot
    (fun o ↦ 1 + r ^ Fintype.card (OrbitFiber σ o))
    (fun o ↦ 1 + r ^ Fintype.card (OrbitFiber σ (eQuot.symm o)))
    (fun o ↦ by simp only [eQuot.symm_apply_apply])]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun o _ ↦ ?_
  let eFib : OrbitFiber σ (eQuot.symm o) ≃
      { b : Fin (n + 1) // Fin.cases (Quotient.mk (OrbitSetoid e) y0)
        (Quotient.mk (OrbitSetoid e)) b = o } :=
    Equiv.subtypeEquivRight fun b ↦
      ⟨fun hb ↦ by
        have := congrArg eQuot hb
        rw [eQuot.apply_symm_apply] at this
        exact this,
       fun hb ↦ eQuot.injective (by rw [eQuot.apply_symm_apply]; exact hb)⟩
  have hcard_le :
      Fintype.card (OrbitFiber e o) ≤ Fintype.card (OrbitFiber σ (eQuot.symm o)) := by
    rw [Fintype.card_congr eFib]
    exact Fintype.card_le_of_injective (fun x : OrbitFiber e o ↦ ⟨x.1.succ, x.2⟩)
      fun _ _ h ↦ Subtype.ext (Fin.succ_injective _ (congrArg Subtype.val h))
  linarith [pow_le_pow_of_le_one hr0 hr1 hcard_le]

private theorem cycleSum_succ_le {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    [∀ σ : Equiv.Perm (Fin n), DecidableRel (OrbitSetoid σ).r]
    [∀ σ : Equiv.Perm (Fin n), DecidableEq (OrbitQuot σ)]
    [∀ σ : Equiv.Perm (Fin (n + 1)), DecidableRel (OrbitSetoid σ).r]
    [∀ σ : Equiv.Perm (Fin (n + 1)), DecidableEq (OrbitQuot σ)] :
    cycleSum (n + 1) r ≤ ((n + 2 : ℕ) : ℝ) * cycleSum n r := by
  unfold cycleSum
  rw [← Fintype.sum_equiv Equiv.Perm.decomposeFin.symm
    (fun p : Fin (n + 1) × Equiv.Perm (Fin n) ↦ cycleWeight r (Equiv.Perm.decomposeFin.symm p))
    (fun σ ↦ cycleWeight r σ) (fun _ ↦ rfl),
    Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [Fin.sum_univ_succ, cycleWeight_decomposeFin_zero]
  have hsum_le : (∑ y0 : Fin n, cycleWeight r (Equiv.Perm.decomposeFin.symm (y0.succ, e))) ≤
      (n : ℝ) * cycleWeight r e := by
    calc (∑ y0 : Fin n, cycleWeight r (Equiv.Perm.decomposeFin.symm (y0.succ, e))) ≤
          ∑ _y0 : Fin n, cycleWeight r e :=
        Finset.sum_le_sum fun y0 _ ↦ cycleWeight_decomposeFin_succ_le hr0 hr1 y0 e
      _ = (n : ℝ) * cycleWeight r e := by simp
  have hw_nonneg : 0 ≤ cycleWeight r e := by
    unfold cycleWeight; exact Finset.prod_nonneg fun _ _ ↦ by positivity
  push_cast; nlinarith

private theorem cycleSum_le_factorial_succ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ)
    [∀ m : ℕ, ∀ σ : Equiv.Perm (Fin m), DecidableRel (OrbitSetoid σ).r]
    [∀ m : ℕ, ∀ σ : Equiv.Perm (Fin m), DecidableEq (OrbitQuot σ)] :
    cycleSum n r ≤ ((n + 1).factorial : ℝ) := by
  induction n with
  | zero => unfold cycleSum cycleWeight; simp
  | succ n ih =>
    calc cycleSum (n + 1) r ≤ ((n + 2 : ℕ) : ℝ) * cycleSum n r := cycleSum_succ_le hr0 hr1
      _ ≤ ((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) :=
        mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)
      _ = ((n + 2).factorial : ℝ) := by norm_cast

private theorem exists_many_fullCycles (M : ℕ)
    [∀ m : ℕ, ∀ σ : Equiv.Perm (Fin (m + 1)), DecidableRel (OrbitSetoid σ).r] :
    (M.factorial : ℝ) ≤
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin (M + 1)) ↦
        Fintype.card (OrbitQuot σ) = 1).card : ℝ) := by
  norm_cast
  induction M with
  | zero =>
    have h1 : (1 : Equiv.Perm (Fin 1)) ∈
        Finset.univ.filter (fun σ : Equiv.Perm (Fin 1) ↦ Fintype.card (OrbitQuot σ) = 1) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Fintype.card_eq_one_iff.mpr
        ⟨Quotient.mk (OrbitSetoid (1 : Equiv.Perm (Fin 1))) 0,
          fun q ↦ Quotient.inductionOn q fun i ↦ ?_⟩⟩
      cases Subsingleton.elim i 0; rfl
    exact Finset.one_le_card.mpr ⟨1, h1⟩
  | succ M ih =>
    let S_prev := Finset.univ.filter fun e : Equiv.Perm (Fin (M + 1)) ↦
      Fintype.card (OrbitQuot e) = 1
    let S_next := Finset.univ.filter fun σ : Equiv.Perm (Fin (M + 2)) ↦
      Fintype.card (OrbitQuot σ) = 1
    let g : Fin (M + 1) × Equiv.Perm (Fin (M + 1)) → Equiv.Perm (Fin (M + 2)) :=
      fun p ↦ Equiv.Perm.decomposeFin.symm (p.1.succ, p.2)
    have hsub : (Finset.univ ×ˢ S_prev).image g ⊆ S_next := by
      intro σ hσ
      rcases Finset.mem_image.mp hσ with ⟨⟨y0, e⟩, hp, rfl⟩
      have he : Fintype.card (OrbitQuot e) = 1 :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rw [Fintype.card_congr (insertOrbitEquiv y0 e), he]
    have hinj : Set.InjOn g (Finset.univ ×ˢ S_prev) := by
      intro p1 _ p2 _ hp
      have h12 := Equiv.Perm.decomposeFin.symm.injective hp
      exact Prod.ext (Fin.succ_injective _ (Prod.mk.inj h12).1) (Prod.mk.inj h12).2
    have hcard : ((Finset.univ ×ˢ S_prev).image g).card ≤ S_next.card := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (by simpa only [Finset.coe_product] using hinj),
      Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard
    rw [Nat.factorial_succ]; exact le_trans (Nat.mul_le_mul_left (M + 1) ih) hcard

private theorem rpow_one_div_mul_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) (hk : k ≠ 0) :
    (a * b ^ k) ^ ((1 : ℝ) / (k : ℝ)) = a ^ ((1 : ℝ) / (k : ℝ)) * b := by
  rw [Real.mul_rpow ha (pow_nonneg hb k), ← Real.rpow_natCast b k, ← Real.rpow_mul hb,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hk), Real.rpow_one]

/-- Proposition 1, Part 3 (`prop:partition:function:calculation:example:1`, L650-651) for the
combinatorial Bethe partition sum (Equation (2)):
$$Z_{\mathrm{B}}(\mathcal{N}) = \limsup_{M \to \infty} Z_{\mathrm{B}, M}(\mathcal{N}) =
  \lambda_1.$$ -/
theorem singleCycle_combBethePartitionSum {T : Matrix Bool Bool ℝ} (hT : IsEntrywisePos T) :
    (singleCycleNFG T).combBethePartitionSum = perronEigenvalue T := by
  classical
  let lam1 := perronEigenvalue T
  let lam2 := secondEigenvalue T
  let xi := |lam2| / lam1
  have hlam1 : 0 < lam1 := perronEigenvalue_pos hT
  have habs : |lam2| < lam1 := perronEigenvalue_gt_abs_secondEigenvalue hT
  have hxi0 : 0 ≤ xi := div_nonneg (abs_nonneg _) hlam1.le
  have hxi1 : xi < 1 := (div_lt_one hlam1).mpr habs
  let ePerm : ∀ M : ℕ, Equiv.Perm (Fin M) ≃ NormalFactorGraph.CoverPermutation Unit M :=
    fun M ↦ (Equiv.funUnique Unit (Equiv.Perm (Fin M))).symm
  have hcard_perm : ∀ M : ℕ,
      (Fintype.card (NormalFactorGraph.CoverPermutation Unit (M + 1)) : ℝ) =
        ((M + 1).factorial : ℝ) := fun M ↦ by
    rw [Fintype.card_congr (ePerm (M + 1)).symm, Fintype.card_perm, Fintype.card_fin]
  have hcov_nonneg : ∀ (M : ℕ) (σ : Equiv.Perm (Fin (M + 1))),
      0 ≤ ((singleCycleNFG T).graphCover (M + 1) (fun _ ↦ σ)).partitionSum :=
    fun _ _ ↦ NormalFactorGraph.partitionSum_nonneg _ fun _ y ↦ (hT _ _).le
  have hupper : ∀ M : ℕ,
      (singleCycleNFG T).degreeMBethePartitionSum (M + 1) ≤
        ((M + 2 : ℝ)) ^ ((1 : ℝ) / ((M + 1 : ℕ) : ℝ)) * lam1 := by
    intro M
    have hsum_le : (∑ π : NormalFactorGraph.CoverPermutation Unit (M + 1),
        ((singleCycleNFG T).graphCover (M + 1) π).partitionSum) ≤
        lam1 ^ (M + 1) * cycleSum (M + 1) xi := by
      rw [← Fintype.sum_equiv (ePerm (M + 1))
        (fun σ ↦ ((singleCycleNFG T).graphCover (M + 1) (fun _ ↦ σ)).partitionSum)
        (fun π ↦ ((singleCycleNFG T).graphCover (M + 1) π).partitionSum) (fun _ ↦ rfl)]
      unfold cycleSum; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      rw [singleCycle_cover_partitionSum hT]
      have horb_sum : (∑ o : OrbitQuot σ, Fintype.card (OrbitFiber σ o)) = M + 1 := by
        have := Fintype.card_sigma (α := OrbitFiber σ)
        rw [Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (OrbitSetoid σ))),
          Fintype.card_fin] at this
        exact this.symm
      have hlam_pow : lam1 ^ (M + 1) =
          ∏ o : OrbitQuot σ, lam1 ^ Fintype.card (OrbitFiber σ o) := by
        rw [Finset.prod_pow_eq_pow_sum]
        exact congrArg (lam1 ^ ·) horb_sum.symm
      rw [hlam_pow]
      dsimp only [cycleWeight]; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun o _ ↦ ?_) (fun o _ ↦ ?_)
      · let c := Fintype.card (OrbitFiber σ o)
        have h1 : |lam2| ^ c ≤ lam1 ^ c := pow_le_pow_left₀ (abs_nonneg _) habs.le c
        have h2 : -(|lam2| ^ c) ≤ lam2 ^ c := by rw [← abs_pow]; exact neg_abs_le _
        change 0 ≤ lam1 ^ c + lam2 ^ c
        linarith
      · let c := Fintype.card (OrbitFiber σ o)
        have hxi_pow : lam1 ^ c * (1 + xi ^ c) = lam1 ^ c + |lam2| ^ c := by
          dsimp only [xi]
          rw [div_pow, mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero c hlam1.ne')]
        have hle : lam2 ^ c ≤ |lam2| ^ c := by rw [← abs_pow]; exact le_abs_self _
        calc perronEigenvalue T ^ Fintype.card (OrbitFiber σ o) +
              secondEigenvalue T ^ Fintype.card (OrbitFiber σ o) ≤
            lam1 ^ c + |lam2| ^ c := by
              change lam1 ^ c + lam2 ^ c ≤ lam1 ^ c + |lam2| ^ c
              linarith
          _ = lam1 ^ c * (1 + xi ^ c) := hxi_pow.symm
    have hfac_pos : (0 : ℝ) < ((M + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hdiv_le : (∑ π : NormalFactorGraph.CoverPermutation Unit (M + 1),
        ((singleCycleNFG T).graphCover (M + 1) π).partitionSum) /
        ((M + 1).factorial : ℝ) ≤ (M + 2 : ℝ) * lam1 ^ (M + 1) := by
      rw [div_le_iff₀ hfac_pos]
      have hfac_eq : ((M + 2).factorial : ℝ) = (M + 2 : ℝ) * ((M + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (M + 1)
      calc (∑ π : NormalFactorGraph.CoverPermutation Unit (M + 1),
            ((singleCycleNFG T).graphCover (M + 1) π).partitionSum) ≤
          lam1 ^ (M + 1) * cycleSum (M + 1) xi := hsum_le
        _ ≤ lam1 ^ (M + 1) * ((M + 2).factorial : ℝ) :=
          mul_le_mul_of_nonneg_left
            (cycleSum_le_factorial_succ hxi0 hxi1.le (M + 1)) (by positivity)
        _ = (M + 2 : ℝ) * lam1 ^ (M + 1) * ((M + 1).factorial : ℝ) := by rw [hfac_eq]; ring
    unfold NormalFactorGraph.degreeMBethePartitionSum
    rw [hcard_perm, ← rpow_one_div_mul_pow (by positivity) hlam1.le (M + 1) (Nat.succ_ne_zero M)]
    exact Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      NormalFactorGraph.partitionSum_nonneg _ fun _ y ↦ (hT _ _).le) hfac_pos.le)
      hdiv_le (by positivity)
  have hlower : ∀ M : ℕ,
      ((1 - xi ^ (M + 1)) / ((M + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((M + 1 : ℕ) : ℝ)) * lam1 ≤
        (singleCycleNFG T).degreeMBethePartitionSum (M + 1) := by
    intro M
    let S := Finset.univ.filter fun σ : Equiv.Perm (Fin (M + 1)) ↦
      Fintype.card (OrbitQuot σ) = 1
    have hsingle_val : ∀ σ ∈ S,
        ((singleCycleNFG T).graphCover (M + 1) (fun _ ↦ σ)).partitionSum =
          lam1 ^ (M + 1) + lam2 ^ (M + 1) := by
      intro σ hσ
      rw [singleCycle_cover_partitionSum hT]
      obtain ⟨o0, ho0⟩ := Fintype.card_eq_one_iff.mp (Finset.mem_filter.mp hσ).2
      have huniv : (Finset.univ : Finset (OrbitQuot σ)) = {o0} := by
        ext o; simp [ho0 o]
      rw [huniv, Finset.prod_singleton]
      have hcard_fib : Fintype.card (OrbitFiber σ o0) = M + 1 := by
        have := Fintype.card_sigma (α := OrbitFiber σ)
        rw [Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (OrbitSetoid σ))),
          Fintype.card_fin, huniv, Finset.sum_singleton] at this
        exact this.symm
      rw [hcard_fib]
    have hval_ge : lam1 ^ (M + 1) * (1 - xi ^ (M + 1)) ≤ lam1 ^ (M + 1) + lam2 ^ (M + 1) := by
      have hxi_pow : lam1 ^ (M + 1) * (1 - xi ^ (M + 1)) = lam1 ^ (M + 1) - |lam2| ^ (M + 1) := by
        dsimp only [xi]
        rw [div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero (M + 1) hlam1.ne')]
      have hle : -(|lam2| ^ (M + 1)) ≤ lam2 ^ (M + 1) := by rw [← abs_pow]; exact neg_abs_le _
      linarith
    have hval_pos : 0 ≤ lam1 ^ (M + 1) * (1 - xi ^ (M + 1)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ hxi0 hxi1.le))
    have hfac_pos : (0 : ℝ) < ((M + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hm_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have hdiv_ge : ((1 - xi ^ (M + 1)) / ((M + 1 : ℕ) : ℝ)) * lam1 ^ (M + 1) ≤
        (∑ π : NormalFactorGraph.CoverPermutation Unit (M + 1),
          ((singleCycleNFG T).graphCover (M + 1) π).partitionSum) /
          ((M + 1).factorial : ℝ) := by
      rw [le_div_iff₀ hfac_pos, ← Fintype.sum_equiv (ePerm (M + 1))
        (fun σ ↦ ((singleCycleNFG T).graphCover (M + 1) (fun _ ↦ σ)).partitionSum)
        (fun π ↦ ((singleCycleNFG T).graphCover (M + 1) π).partitionSum) (fun _ ↦ rfl)]
      have hfac_eq : ((M + 1).factorial : ℝ) = ((M + 1 : ℕ) : ℝ) * (M.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ M
      calc ((1 - xi ^ (M + 1)) / ((M + 1 : ℕ) : ℝ)) * lam1 ^ (M + 1) *
            ((M + 1).factorial : ℝ) =
          (M.factorial : ℝ) * (lam1 ^ (M + 1) * (1 - xi ^ (M + 1))) := by
            rw [hfac_eq]
            field_simp [hm_pos.ne']
        _ ≤ (S.card : ℝ) * (lam1 ^ (M + 1) * (1 - xi ^ (M + 1))) :=
          mul_le_mul_of_nonneg_right (exists_many_fullCycles M) hval_pos
        _ ≤ (S.card : ℝ) * (lam1 ^ (M + 1) + lam2 ^ (M + 1)) :=
          mul_le_mul_of_nonneg_left hval_ge (Nat.cast_nonneg _)
        _ = ∑ σ ∈ S, ((singleCycleNFG T).graphCover (M + 1) (fun _ ↦ σ)).partitionSum := by
          rw [Finset.sum_congr rfl hsingle_val, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ σ : Equiv.Perm (Fin (M + 1)),
              ((singleCycleNFG T).graphCover (M + 1) (fun _ ↦ σ)).partitionSum :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun σ _ _ ↦ hcov_nonneg M σ
    unfold NormalFactorGraph.degreeMBethePartitionSum
    rw [hcard_perm, ← rpow_one_div_mul_pow
      (div_nonneg (sub_nonneg.mpr (pow_le_one₀ hxi0 hxi1.le)) hm_pos.le)
      hlam1.le (M + 1) (Nat.succ_ne_zero M)]
    exact Real.rpow_le_rpow (mul_nonneg (div_nonneg (sub_nonneg.mpr (pow_le_one₀ hxi0 hxi1.le))
      hm_pos.le) (by positivity)) hdiv_ge (by positivity)
  have hcast_top : Filter.Tendsto (fun M : ℕ ↦ ((M + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  have hupper_lim : Filter.Tendsto
      (fun M : ℕ ↦ ((M + 2 : ℝ)) ^ ((1 : ℝ) / ((M + 1 : ℕ) : ℝ)) * lam1)
      Filter.atTop (nhds lam1) := by
    have h1 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
    have h2 : Filter.Tendsto
        (fun M : ℕ ↦ (((M + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / ((M + 1 : ℕ) : ℝ))) ^ 2)
        Filter.atTop (nhds 1) := by
      simpa using (tendsto_rpow_div.comp hcast_top).pow 2
    have hsq : Filter.Tendsto (fun M : ℕ ↦ ((M + 2 : ℝ)) ^ ((1 : ℝ) / ((M + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
      · exact Filter.Eventually.of_forall fun M ↦
          Real.one_le_rpow (by linarith [show (0 : ℝ) ≤ M from Nat.cast_nonneg M]) (by positivity)
      · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
        have hm_pos : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hbase_le : (M + 2 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by
          have hnat : M + 2 ≤ (M + 1) ^ 2 := by nlinarith
          have hreal : ((M + 2 : ℕ) : ℝ) ≤ (((M + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
          simpa [Nat.cast_add] using hreal
        calc ((M + 2 : ℝ)) ^ ((1 : ℝ) / ((M + 1 : ℕ) : ℝ)) ≤
              (((M + 1 : ℕ) : ℝ) ^ 2) ^ ((1 : ℝ) / ((M + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
          _ = (((M + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / ((M + 1 : ℕ) : ℝ))) ^ 2 := by
            rw [← Real.rpow_natCast (((M + 1 : ℕ) : ℝ)) 2, ← Real.rpow_mul hm_pos,
              mul_comm ((2 : ℕ) : ℝ), Real.rpow_mul hm_pos, Real.rpow_natCast]
    simpa using hsq.mul_const lam1
  have hlower_lim : Filter.Tendsto
      (fun M : ℕ ↦ ((1 - xi ^ (M + 1)) / ((M + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((M + 1 : ℕ) : ℝ)) *
        lam1) Filter.atTop (nhds lam1) := by
    have hpow0 : Filter.Tendsto (fun M : ℕ ↦ xi ^ (M + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hxi0 hxi1).comp (Filter.tendsto_add_atTop_nat 1)
    have hev_half : ∀ᶠ M : ℕ in Filter.atTop, (1 / 2 : ℝ) ≤ 1 - xi ^ (M + 1) := by
      filter_upwards [hpow0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with M hM
      linarith
    have h1 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
    have hneg2 : Filter.Tendsto
        (fun M : ℕ ↦ (((M + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / ((M + 1 : ℕ) : ℝ))) ^ 2)
        Filter.atTop (nhds 1) := by
      simpa using (tendsto_rpow_neg_div.comp hcast_top).pow 2
    have hsq : Filter.Tendsto
        (fun M : ℕ ↦ ((1 - xi ^ (M + 1)) / ((M + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((M + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg2 h1 ?_ ?_
      · filter_upwards [hev_half, Filter.eventually_ge_atTop 1] with M hM hM1
        have hm_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        have h2m : (2 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
          have : 2 ≤ M + 1 := by omega
          exact_mod_cast this
        have hbase_le :
            (((M + 1 : ℕ) : ℝ)⁻¹) ^ 2 ≤ (1 - xi ^ (M + 1)) / ((M + 1 : ℕ) : ℝ) := by
          rw [sq, ← div_eq_inv_mul, inv_eq_one_div]
          have hinv : (1 : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) h2m
          exact div_le_div_of_nonneg_right (hinv.trans hM) hm_pos.le
        have ha : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr hm_pos.le
        have hrewrite :
            (((M + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / ((M + 1 : ℕ) : ℝ))) ^ 2 =
              ((((M + 1 : ℕ) : ℝ)⁻¹) ^ 2) ^ ((1 : ℝ) / ((M + 1 : ℕ) : ℝ)) := by
          have hstep : ((M + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / ((M + 1 : ℕ) : ℝ)) =
              (((M + 1 : ℕ) : ℝ)⁻¹) ^ ((1 : ℝ) / ((M + 1 : ℕ) : ℝ)) := by
            rw [Real.inv_rpow hm_pos.le, ← Real.rpow_neg hm_pos.le, neg_div]
          rw [hstep, ← Real.rpow_natCast ((((M + 1 : ℕ) : ℝ)⁻¹) ^ _) 2, ← Real.rpow_mul ha,
            mul_comm _ ((2 : ℕ) : ℝ), Real.rpow_mul ha, Real.rpow_natCast]
        rw [hrewrite]; exact Real.rpow_le_rpow (sq_nonneg _) hbase_le (by positivity)
      · refine Filter.Eventually.of_forall fun M ↦ ?_
        have hbase_le : (1 - xi ^ (M + 1)) / ((M + 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have hpos_xi : 0 ≤ xi ^ (M + 1) := pow_nonneg hxi0 (M + 1)
          have h1m : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_succ (Nat.zero_le M)
          linarith
        exact Real.rpow_le_one (div_nonneg (sub_nonneg.mpr (pow_le_one₀ hxi0 hxi1.le))
          (by positivity)) hbase_le (by positivity)
    simpa using hsq.mul_const lam1
  exact (tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim
    (Filter.Eventually.of_forall hlower) (Filter.Eventually.of_forall hupper)).limsup_eq

/-- Exact agreement between the combinatorial Bethe partition sum
$Z_{\mathrm{B}}(\mathcal{N}) = \limsup_{M \to \infty} Z_{\mathrm{B}, M}(\mathcal{N})$ and the
stationary SPA Bethe partition sum on `singleCycleNFG T` (Proposition 1, Part 3). -/
theorem singleCycle_combBethePartitionSum_eq_spa {T : Matrix Bool Bool ℝ}
    (hT : IsEntrywisePos T) :
    (singleCycleNFG T).combBethePartitionSum =
      (singleCycleNFG T).spaBethePartitionSum (singleCyclePerronMessage T) := by
  rw [singleCycle_combBethePartitionSum hT, singleCycle_spaBethePartitionSum hT]

/-- Section IV ratio formula evaluated at the combinatorial Bethe partition sum
$Z_{\mathrm{B}}(\mathcal{N}) = \limsup_{M \to \infty} Z_{\mathrm{B}, M}(\mathcal{N})$. -/
theorem singleCycle_betheRatio_comb {T : Matrix Bool Bool ℝ} (hT : IsEntrywisePos T) :
    let lam1 := perronEigenvalue T
    let lam2 := secondEigenvalue T
    let xi := lam2 / lam1
    (singleCycleNFG T).betheRatio (singleCycleNFG T).combBethePartitionSum =
      (lam1 ^ 2 + lam1 * lam2) / (lam1 ^ 2 + lam1 * lam2 + lam2 ^ 2) ∧
    (singleCycleNFG T).betheRatio (singleCycleNFG T).combBethePartitionSum =
      1 - xi ^ 2 / (1 + xi + xi ^ 2) := by
  rw [singleCycle_combBethePartitionSum_eq_spa hT]
  exact singleCycle_betheRatio hT

end SingleCycleCovers

end Papers.arxiv_2509_19910
