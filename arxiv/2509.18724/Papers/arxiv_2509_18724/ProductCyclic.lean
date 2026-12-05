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

public import Papers.arxiv_2509_18724.SpecialClasses

/-!
# Direct Products of Finite Cyclic Semigroups

Section 3 characterization of direct products $\prod_{i=1}^r C_{k_i; n_i}$ of finite cyclic
semigroups in Guoqing Wang, "Semigroup rings and algebraically independent sequences with respect to
idempotents in commutative semigroups" (`arXiv:2509.18724v1`).

## Main declarations

* `Papers.arxiv_2509_18724.pi_additive_finMonogenic_algZeroSumConst`: for $r \ge 1$ and
  $S = \prod_{i=1}^r C_{k_i; n_i}$ with $k_0 \le \dots \le k_{r-1}$,
  $d(S, K) = \max(k_{r-1} - 1, d(\bigoplus_i \mathbb{Z}/n_i\mathbb{Z}, K)) \ge
  \max(k_{r-1} - 1, D(\bigoplus_i \mathbb{Z}/n_i\mathbb{Z}) - 1)$, with equality when $r = 1$ or
  $\mathrm{Char}(K) = p$ with $\prod_i n_i = p^t$.

## Source correspondence

`Semigroupring.tex` (`arXiv:2509.18724v1`):
.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_18724

open AddCommSemigroup

private lemma univ_nonempty_of_pos {n : ℕ} (h : 0 < n) :
    (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩

section ProductCyclicSemigroups

private lemma finMonogenicClamp_of_lt {m r : ℕ+} {n : ℕ} (h : n < (m : ℕ) - 1) :
    Semigroup.finMonogenicClamp m r n = n := by
  rw [Semigroup.finMonogenicClamp_def]; split_ifs; rfl

private lemma finMonogenicClamp_of_ge {m r : ℕ+} {n : ℕ} (h : ¬ n < (m : ℕ) - 1) :
    Semigroup.finMonogenicClamp m r n = ((m : ℕ) - 1) + (n - ((m : ℕ) - 1)) % (r : ℕ) := by
  rw [Semigroup.finMonogenicClamp_def]; split_ifs; rfl

private def pnatSum {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℕ+) : ℕ+ :=
  ⟨∑ i ∈ s, (f i : ℕ), Finset.sum_pos (fun i _ ↦ (f i).pos) hs⟩

private lemma pnatSum_coe {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℕ+) :
    (pnatSum s hs f : ℕ) = ∑ i ∈ s, (f i : ℕ) := rfl

private lemma finMonogenic_ppow_gen_toPNat {m r : ℕ+} (a : Semigroup.FinMonogenic m r) :
    Semigroup.ppow (Semigroup.FinMonogenic.gen (m := m) (r := r)) a.toPNat = a := by
  have heq : Semigroup.FinMonogenic.liftEquiv m r (Semigroup.FinMonogenic m r)
      ⟨Semigroup.FinMonogenic.gen, (Semigroup.hasIndexPeriod_gen m r).1⟩ =
      MulHom.id (Semigroup.FinMonogenic m r) :=
    (Semigroup.FinMonogenic.liftEquiv m r (Semigroup.FinMonogenic m r)).symm.injective
      (Subtype.ext rfl)
  simpa using DFunLike.congr_fun heq a

private lemma finMonogenic_val_ppow_gen (m r n : ℕ+) :
    (Semigroup.ppow (Semigroup.FinMonogenic.gen (m := m) (r := r)) n).val.1 =
      Semigroup.finMonogenicClamp m r ((n : ℕ) - 1) := by
  induction n using PNat.recOn with
  | one =>
    rw [Semigroup.ppow_one, Semigroup.FinMonogenic.val_gen, PNat.one_coe, Nat.sub_self,
      Semigroup.finMonogenicClamp_def]
    split_ifs
    · rfl
    · rw [Nat.zero_sub, Nat.zero_mod, add_zero]; omega
  | succ k ih =>
    rw [Semigroup.ppow_succ, Semigroup.FinMonogenic.val_mul, Semigroup.FinMonogenic.val_gen, ih,
      Nat.add_zero]
    have hk_pos := k.pos; have hm := m.pos; have hr := r.pos
    rw [PNat.add_coe, PNat.one_coe]
    by_cases h1 : (k : ℕ) - 1 < (m : ℕ) - 1
    · rw [finMonogenicClamp_of_lt h1]
      by_cases h2 : (k : ℕ) - 1 + 1 < (m : ℕ) - 1
      · rw [finMonogenicClamp_of_lt h2, finMonogenicClamp_of_lt (by omega)]; omega
      · rw [finMonogenicClamp_of_ge h2]
        have hkm : (k : ℕ) - 1 + 1 = (m : ℕ) - 1 := by omega
        have hk2 : (k : ℕ) + 1 - 1 = (m : ℕ) - 1 := by omega
        rw [hkm, hk2, finMonogenicClamp_of_ge (lt_irrefl _), Nat.sub_self, Nat.zero_mod]
    · rw [finMonogenicClamp_of_ge h1]
      have h2 : ¬ (k : ℕ) + 1 - 1 < (m : ℕ) - 1 := by omega
      have h3 : ¬ ((m : ℕ) - 1 + ((k : ℕ) - 1 - ((m : ℕ) - 1)) % (r : ℕ) + 1 < (m : ℕ) - 1) := by
        omega
      rw [finMonogenicClamp_of_ge h2, finMonogenicClamp_of_ge h3]
      congr 1
      have hs1 : (m : ℕ) - 1 + ((k : ℕ) - 1 - ((m : ℕ) - 1)) % (r : ℕ) + 1 - ((m : ℕ) - 1) =
          ((k : ℕ) - 1 - ((m : ℕ) - 1)) % (r : ℕ) + 1 := by omega
      have hs2 : (k : ℕ) + 1 - 1 - ((m : ℕ) - 1) = ((k : ℕ) - 1 - ((m : ℕ) - 1)) + 1 := by omega
      rw [hs1, hs2, Nat.mod_add_mod]

private lemma additive_finMonogenic_idemp_eq {m r : ℕ+}
    (hP : Semigroup.IsPeriodic (Multiplicative (Additive (Semigroup.FinMonogenic m r))))
    (x : Additive (Semigroup.FinMonogenic m r)) :
    AddSemigroup.idemp hP x =
      AddSemigroup.idemp hP (Additive.ofMul (Semigroup.FinMonogenic.gen (m := m) (r := r))) := by
  let g := Additive.ofMul (Semigroup.FinMonogenic.gen (m := m) (r := r))
  have hx : x = AddSemigroup.posNsmul x.toMul.toPNat g :=
    Additive.toMul.injective (finMonogenic_ppow_gen_toPNat x.toMul).symm
  conv_lhs => rw [hx, AddSemigroup.idemp_nsmul]

private lemma additive_finMonogenic_finsetSum_eq_ppow {m r : ℕ+} {t : ℕ} (ht : 0 < t)
    (h : Fin t → Additive (Semigroup.FinMonogenic m r)) :
    finsetSum Finset.univ (univ_nonempty_of_pos ht) h =
      Additive.ofMul (Semigroup.ppow (Semigroup.FinMonogenic.gen (m := m) (r := r))
        (pnatSum Finset.univ (univ_nonempty_of_pos ht) fun j ↦ (h j).toMul.toPNat)) := by
  have h1 : ∀ a : Additive (Semigroup.FinMonogenic m r),
      a = AddSemigroup.posNsmul a.toMul.toPNat
        (Additive.ofMul (Semigroup.FinMonogenic.gen (m := m) (r := r))) := fun a ↦
    Additive.toMul.injective (finMonogenic_ppow_gen_toPNat a.toMul).symm
  have hsum : ∀ (I : Finset (Fin t)) (hI : I.Nonempty),
      finsetSum I hI h = AddSemigroup.posNsmul
        (pnatSum I hI fun j ↦ (h j).toMul.toPNat)
        (Additive.ofMul (Semigroup.FinMonogenic.gen (m := m) (r := r))) := fun I hI ↦ by
    induction hI using Finset.Nonempty.cons_induction with
    | singleton a =>
      rw [finsetSum_singleton]
      have hpa : pnatSum {a} (Finset.singleton_nonempty a) (fun j ↦ (h j).toMul.toPNat) =
          (h a).toMul.toPNat :=
        PNat.eq (by simp [pnatSum])
      rw [hpa]; exact h1 (h a)
    | cons a s ha hs ih =>
      have hcons : finsetSum (Finset.cons a s ha) (Finset.cons_nonempty ha) h =
          h a + finsetSum s hs h := by
        apply Multiplicative.ofAdd.injective; apply WithOne.coe_inj.mp
        rw [coe_finsetSum, Finset.prod_cons, ← coe_finsetSum s hs h, ← WithOne.coe_mul]; rfl
      have hadd : pnatSum (Finset.cons a s ha) (Finset.cons_nonempty ha)
            (fun j ↦ (h j).toMul.toPNat) =
          (h a).toMul.toPNat + pnatSum s hs (fun j ↦ (h j).toMul.toPNat) :=
        PNat.eq (by rw [PNat.add_coe, pnatSum_coe, pnatSum_coe, Finset.sum_cons])
      rw [hcons, ih, hadd, AddSemigroup.posNsmul_add, ← h1 (h a)]
  exact hsum Finset.univ (univ_nonempty_of_pos ht)

private lemma additive_finMonogenic_idemp_val_ge {m r : ℕ+}
    (hP : Semigroup.IsPeriodic (Multiplicative (Additive (Semigroup.FinMonogenic m r))))
    (x : Additive (Semigroup.FinMonogenic m r)) :
    (m : ℕ) - 1 ≤ (AddSemigroup.idemp hP x).toMul.val.1 ∧
      (r : ℕ) ∣ ((AddSemigroup.idemp hP x).toMul.val.1 + 1) := by
  rw [additive_finMonogenic_idemp_eq hP x]
  let g := Additive.ofMul (Semigroup.FinMonogenic.gen (m := m) (r := r))
  obtain ⟨ℓ, ⟨hℓ1, hℓ2, hℓd, hℓ_idem⟩, _⟩ :=
    AddSemigroup.existsUnique_isIdempotentElem_additive_finMonogenic m r
  have hid_eq : AddSemigroup.idemp hP g = AddSemigroup.posNsmul ℓ g :=
    (AddSemigroup.idemp_unique hP rfl hℓ_idem).symm
  have hval : (AddSemigroup.idemp hP g).toMul.val.1 = (ℓ : ℕ) - 1 := by
    rw [hid_eq]
    change (Semigroup.ppow Semigroup.FinMonogenic.gen ℓ).val.1 = (ℓ : ℕ) - 1
    let u : Semigroup.FinMonogenic m r := ⟨⟨(ℓ : ℕ) - 1, by have := ℓ.pos; omega⟩⟩
    have hu : u.toPNat = ℓ := PNat.eq (by
      rw [Semigroup.FinMonogenic.coe_toPNat]; change ((ℓ : ℕ) - 1) + 1 = ℓ; have := ℓ.pos; omega)
    rw [← hu, finMonogenic_ppow_gen_toPNat u, Semigroup.FinMonogenic.coe_toPNat]; omega
  rw [hval, Nat.sub_add_cancel ℓ.pos]; exact ⟨by omega, hℓd⟩

private lemma pi_additive_finMonogenic_idemp_unique {r : ℕ} (k n : Fin r → ℕ+) :
    ∃! e : ∀ i : Fin r, Additive (Semigroup.FinMonogenic (k i) (n i)),
      IsIdempotentElem (Multiplicative.ofAdd e) := by
  let hPi : ∀ i : Fin r,
      Semigroup.IsPeriodic (Multiplicative (Additive (Semigroup.FinMonogenic (k i) (n i)))) :=
    fun _ ↦ Semigroup.IsPeriodic.of_finite _
  let e : ∀ i : Fin r, Additive (Semigroup.FinMonogenic (k i) (n i)) :=
    fun i ↦ AddSemigroup.idemp (hPi i)
      (Additive.ofMul (Semigroup.FinMonogenic.gen (m := k i) (r := n i)))
  refine ⟨e, funext fun i ↦ AddSemigroup.idemp_add_self (hPi i) _, fun f hf ↦ funext fun i ↦ ?_⟩
  have hfi : IsIdempotentElem (Multiplicative.ofAdd (f i)) := congrFun hf i
  rw [← (AddSemigroup.idemp_eq_self_iff (hPi i) (f i)).mpr hfi, additive_finMonogenic_idemp_eq]

private lemma isArchimedean_pi_additive_finMonogenic {r : ℕ} (k n : Fin r → ℕ+) :
    IsArchimedean (∀ i : Fin r, Additive (Semigroup.FinMonogenic (k i) (n i))) := by
  let S := ∀ i : Fin r, Additive (Semigroup.FinMonogenic (k i) (n i))
  let _ : Fintype S :=
    Fintype.ofEquiv _ (Equiv.piCongrRight fun _ ↦ Additive.toMul).symm
  have : Nonempty S := ⟨fun i ↦ Additive.ofMul Semigroup.FinMonogenic.gen⟩
  exact (isArchimedean_iff_existsUnique_isIdempotentElem S).mpr
    (pi_additive_finMonogenic_idemp_unique k n)

private lemma pi_additive_finMonogenic_mem_greenHClass_iff {r : ℕ} (k n : Fin r → ℕ+)
    (hA : IsArchimedean (∀ i : Fin r, Additive (Semigroup.FinMonogenic (k i) (n i))))
    [Nonempty (∀ i : Fin r, Additive (Semigroup.FinMonogenic (k i) (n i)))]
    (y : ∀ i : Fin r, Additive (Semigroup.FinMonogenic (k i) (n i))) :
    Multiplicative.ofAdd y ∈ Semigroup.greenHClass (uniqueIdempotentPoset hA).val ↔
      ∀ i : Fin r, (k i : ℕ) - 1 ≤ (y i).toMul.val.1 := by
  let e := Multiplicative.toAdd (uniqueIdempotentPoset hA).val
  have he_idem : IsIdempotentElem (Multiplicative.ofAdd e) :=
    (uniqueIdempotentPoset hA).isIdempotent
  let hPi : ∀ i : Fin r,
      Semigroup.IsPeriodic (Multiplicative (Additive (Semigroup.FinMonogenic (k i) (n i)))) :=
    fun _ ↦ Semigroup.IsPeriodic.of_finite _
  have he_coord : ∀ i : Fin r,
      e i = AddSemigroup.idemp (hPi i)
        (Additive.ofMul (Semigroup.FinMonogenic.gen (m := k i) (r := n i))) := fun i ↦ by
    have hfi : IsIdempotentElem (Multiplicative.ofAdd (e i)) := congrFun he_idem.eq i
    rw [← (AddSemigroup.idemp_eq_self_iff (hPi i) (e i)).mpr hfi, additive_finMonogenic_idemp_eq]
  have h_iff : Multiplicative.ofAdd y ∈ Semigroup.greenHClass (uniqueIdempotentPoset hA).val ↔
      ∃ x : ∀ i : Fin r, Additive (Semigroup.FinMonogenic (k i) (n i)), e + x = y := by
    refine ⟨fun hy ↦ ⟨y, congrArg Multiplicative.toAdd
      ((uniqueIdempotentPoset hA).isIdempotent.mul_eq_right_of_greenRLE hy.greenR.1)⟩,
      fun ⟨x, hx⟩ ↦ greenJ_ofAdd_iff_greenH.mp ⟨by
        rw [← hx]; exact Semigroup.greenJLE_mul_right (Multiplicative.ofAdd e)
          (Multiplicative.ofAdd x), by
        obtain ⟨m, t, hmt⟩ := hA e y
        have hidm : AddSemigroup.posNsmul m e = e :=
          AddSemigroup.posNsmul_eq_of_isIdempotentElem (e := e) he_idem m
        rw [hidm] at hmt
        exact Semigroup.GreenJLE.trans
          (by rw [← ofAdd_add, ← hmt]; exact Semigroup.GreenJLE.refl _)
          (Semigroup.greenJLE_mul_left (Multiplicative.ofAdd t) (Multiplicative.ofAdd y))⟩⟩
  rw [h_iff]
  refine ⟨fun ⟨x, hx⟩ i ↦ ?_, fun hge ↦ ⟨y, funext fun i ↦ ?_⟩⟩
  · have hxi : e i + x i = y i := congrFun hx i
    have he_ge := (additive_finMonogenic_idemp_val_ge (hPi i)
      (Additive.ofMul Semigroup.FinMonogenic.gen)).1
    rw [← he_coord i] at he_ge
    have hy_val : (y i).toMul.val.1 = Semigroup.finMonogenicClamp (k i) (n i)
        ((e i).toMul.val.1 + (x i).toMul.val.1 + 1) := by
      rw [← hxi]; rfl
    rw [hy_val, Semigroup.finMonogenicClamp_def]; split_ifs with hlt <;> omega
  · have hgen_lift : ∀ a : Semigroup.FinMonogenic (k i) (n i),
        Semigroup.ppow (Semigroup.FinMonogenic.gen (m := k i) (r := n i)) a.toPNat = a :=
      fun a ↦ finMonogenic_ppow_gen_toPNat a
    obtain ⟨ℓ, ⟨hℓ1, _, hℓd, hℓ_idem⟩, _⟩ :=
      AddSemigroup.existsUnique_isIdempotentElem_additive_finMonogenic (k i) (n i)
    have hei : e i = AddSemigroup.posNsmul ℓ
        (Additive.ofMul (Semigroup.FinMonogenic.gen (m := k i) (r := n i))) := by
      rw [he_coord i]; exact (AddSemigroup.idemp_unique (hPi i) rfl hℓ_idem).symm
    apply Additive.toMul.injective
    rw [Pi.add_apply, toMul_add]
    have hmul : (e i).toMul * (y i).toMul =
        Semigroup.ppow (Semigroup.FinMonogenic.gen (m := k i) (r := n i))
          (ℓ + (y i).toMul.toPNat) := by
      have hei' : (e i).toMul =
          Semigroup.ppow (Semigroup.FinMonogenic.gen (m := k i) (r := n i)) ℓ := by
        rw [hei]; rfl
      rw [hei', Semigroup.ppow_add, hgen_lift]
    rw [hmul]; refine (Semigroup.ppow_eq_of_ge_of_modEq (Semigroup.hasIndexPeriod_gen _ _).1
      (by rw [PNat.add_coe]; omega)
      (by rw [Semigroup.FinMonogenic.coe_toPNat]; have := hge i; omega)
      ?_).trans (hgen_lift _)
    obtain ⟨q, hq⟩ := hℓd
    rw [PNat.add_coe, hq, Nat.ModEq, Nat.add_comm ((n i : ℕ) * q), Nat.add_mul_mod_self_left]

private noncomputable def piAdditiveFinMonogenicMaxSubgroupEquiv {r : ℕ} (k n : Fin r → ℕ+)
    (hA : IsArchimedean (∀ i : Fin r, Additive (Semigroup.FinMonogenic (k i) (n i))))
    [Nonempty (∀ i : Fin r, Additive (Semigroup.FinMonogenic (k i) (n i)))] :
    let _ := maximalSubgroupCommGroup (uniqueIdempotentPoset hA)
    Additive (Semigroup.IdempotentPoset.MaximalSubgroup (uniqueIdempotentPoset hA)) ≃+
      (∀ i : Fin r, ZMod (n i)) := by
  let ePos := uniqueIdempotentPoset hA
  let _ := maximalSubgroupCommGroup ePos
  have : ∀ i : Fin r, NeZero (n i : ℕ) := fun i ↦ ⟨(n i).pos.ne'⟩
  have hinj : Function.Injective
      (fun x : Additive (Semigroup.IdempotentPoset.MaximalSubgroup ePos) ↦
        fun i : Fin r ↦ (((Multiplicative.toAdd x.toMul.val i).toMul.val.1 + 1 : ℕ) :
          ZMod (n i))) := by
    intro x y hxy
    have hx_ge := (pi_additive_finMonogenic_mem_greenHClass_iff k n hA _).mp x.toMul.mem
    have hy_ge := (pi_additive_finMonogenic_mem_greenHClass_iff k n hA _).mp y.toMul.mem
    apply Additive.toMul.injective; apply Semigroup.IdempotentPoset.MaximalSubgroup.ext
    apply Multiplicative.toAdd.injective; funext i; apply Additive.toMul.injective
    apply Semigroup.FinMonogenic.ext; apply Fin.ext
    have hi := congrFun hxy i
    rw [ZMod.natCast_eq_natCast_iff] at hi
    have hx1 := (Multiplicative.toAdd x.toMul.val i).toMul.val.2
    have hy1 := (Multiplicative.toAdd y.toMul.val i).toMul.val.2
    have hxi : (k i : ℕ) - 1 ≤ (Multiplicative.toAdd x.toMul.val i).toMul.val.1 := hx_ge i
    have hyi : (k i : ℕ) - 1 ≤ (Multiplicative.toAdd y.toMul.val i).toMul.val.1 := hy_ge i
    have hki := (k i).pos; have hni := (n i).pos
    rcases le_total ((Multiplicative.toAdd x.toMul.val i).toMul.val.1 + 1)
        ((Multiplicative.toAdd y.toMul.val i).toMul.val.1 + 1) with hle | hle
    · obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).mp hi
      rcases Nat.eq_zero_or_pos q with rfl | hq_pos
      · omega
      · have hq1 : 1 ≤ q := hq_pos
        have := Nat.mul_le_mul_left (n i : ℕ) hq1; omega
    · obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).mp hi.symm
      rcases Nat.eq_zero_or_pos q with rfl | hq_pos
      · omega
      · have hq1 : 1 ≤ q := hq_pos
        have := Nat.mul_le_mul_left (n i : ℕ) hq1; omega
  have hsurj : Function.Surjective
      (fun x : Additive (Semigroup.IdempotentPoset.MaximalSubgroup ePos) ↦
        fun i : Fin r ↦ (((Multiplicative.toAdd x.toMul.val i).toMul.val.1 + 1 : ℕ) :
          ZMod (n i))) := fun z ↦ by
    let u : Fin r → ℕ := fun i ↦
      ((k i : ℕ) - 1) + ((z i).val + (n i : ℕ) - (k i : ℕ) % (n i : ℕ)) % (n i : ℕ)
    have hu_lt : ∀ i : Fin r, u i < (k i : ℕ) + (n i : ℕ) - 1 := fun i ↦ by
      have := Nat.mod_lt ((z i).val + (n i : ℕ) - (k i : ℕ) % (n i : ℕ)) (n i).pos
      have := (k i).pos; dsimp only [u]; omega
    let w : ∀ i : Fin r, Additive (Semigroup.FinMonogenic (k i) (n i)) :=
      fun i ↦ Additive.ofMul ⟨⟨u i, hu_lt i⟩⟩
    have hw_mem : Multiplicative.ofAdd w ∈ Semigroup.greenHClass ePos.val :=
      (pi_additive_finMonogenic_mem_greenHClass_iff k n hA w).mpr fun i ↦ by
        change (k i : ℕ) - 1 ≤ u i; dsimp only [u]; omega
    refine ⟨Additive.ofMul ⟨Multiplicative.ofAdd w, hw_mem⟩, funext fun i ↦ ?_⟩
    change ((u i + 1 : ℕ) : ZMod (n i)) = z i
    have hki := (k i).pos; have hni := (n i).pos
    have hmod_lt := Nat.mod_lt (k i : ℕ) hni
    have hu1 : u i + 1 = (k i : ℕ) +
        ((z i).val + (n i : ℕ) - (k i : ℕ) % (n i : ℕ)) % (n i : ℕ) := by
      dsimp only [u]; omega
    rw [hu1, Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add,
      ZMod.natCast_self, add_zero, ZMod.natCast_mod, add_sub_cancel, ZMod.natCast_zmod_val]
  let φ : Additive (Semigroup.IdempotentPoset.MaximalSubgroup ePos) →+ (∀ i : Fin r, ZMod (n i)) :=
    AddMonoidHom.mk'
      (fun x i ↦ (((Multiplicative.toAdd x.toMul.val i).toMul.val.1 + 1 : ℕ) : ZMod (n i)))
      fun x y ↦ funext fun i ↦ by
    have hx_ge : (k i : ℕ) - 1 ≤ (Multiplicative.toAdd x.toMul.val i).toMul.val.1 :=
      (pi_additive_finMonogenic_mem_greenHClass_iff k n hA _).mp x.toMul.mem i
    have hsum_val : (Multiplicative.toAdd (x + y).toMul.val i).toMul.val.1 =
        Semigroup.finMonogenicClamp (k i) (n i)
          ((Multiplicative.toAdd x.toMul.val i).toMul.val.1 +
            (Multiplicative.toAdd y.toMul.val i).toMul.val.1 + 1) := rfl
    have hclamp : Semigroup.finMonogenicClamp (k i) (n i)
        ((Multiplicative.toAdd x.toMul.val i).toMul.val.1 +
          (Multiplicative.toAdd y.toMul.val i).toMul.val.1 + 1) =
        ((k i : ℕ) - 1) + (((Multiplicative.toAdd x.toMul.val i).toMul.val.1 +
          (Multiplicative.toAdd y.toMul.val i).toMul.val.1 + 1) - ((k i : ℕ) - 1)) % (n i : ℕ) :=
      finMonogenicClamp_of_ge (by omega)
    have hki := (k i).pos
    have hu : (Multiplicative.toAdd (x + y).toMul.val i).toMul.val.1 + 1 =
        (k i : ℕ) + (((Multiplicative.toAdd x.toMul.val i).toMul.val.1 +
          (Multiplicative.toAdd y.toMul.val i).toMul.val.1 + 1) - ((k i : ℕ) - 1)) % (n i : ℕ) := by
      rw [hsum_val, hclamp]; omega
    rw [hu, Nat.cast_add, ZMod.natCast_mod, ← Nat.cast_add,
      show (k i : ℕ) + ((Multiplicative.toAdd x.toMul.val i).toMul.val.1 +
          (Multiplicative.toAdd y.toMul.val i).toMul.val.1 + 1 - ((k i : ℕ) - 1)) =
        ((Multiplicative.toAdd x.toMul.val i).toMul.val.1 + 1) +
          ((Multiplicative.toAdd y.toMul.val i).toMul.val.1 + 1) by omega,
      Nat.cast_add]; rfl
  exact AddEquiv.ofBijective φ ⟨hinj, hsurj⟩

private lemma finMaxIdealChainDepth_pi_additive_finMonogenic {r : ℕ} (hr : 0 < r)
    (k n : Fin r → ℕ+) (hk : Monotone k) :
    finMaxIdealChainDepth (∀ i : Fin r, Additive (Semigroup.FinMonogenic (k i) (n i))) =
      (k ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ : ℕ) - 1 := by
  let S := ∀ i : Fin r, Additive (Semigroup.FinMonogenic (k i) (n i))
  let _ : Fintype S :=
    Fintype.ofEquiv _ (Equiv.piCongrRight fun _ ↦ Additive.toMul).symm
  let _ : Nonempty S := ⟨fun i ↦ Additive.ofMul Semigroup.FinMonogenic.gen⟩
  have hA := isArchimedean_pi_additive_finMonogenic k n
  let imax : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩
  let ℓ₀ := (k imax : ℕ) - 1
  have h_le : maxIdealChainDepth S ≤ (ℓ₀ : ℕ∞) := by
    rw [maxIdealChainDepth_def]; refine iSup_le fun a ↦ ?_
    rw [idealChainDepth_def]; refine iSup₂_le fun ℓ ⟨f, _, hf⟩ ↦ ?_
    rw [ENat.natCast_le_natCast]
    by_contra hgt; have hℓ_ge : (k imax : ℕ) ≤ ℓ := by omega
    have hℓ_pos : 0 < ℓ := lt_of_lt_of_le (k imax).pos hℓ_ge
    obtain ⟨g, hf1_eq⟩ := exists_finsetSum_eq_second_of_chain hℓ_pos hf
    have hf1_mem : Multiplicative.ofAdd (f 1) ∈
        Semigroup.greenHClass (uniqueIdempotentPoset hA).val := by
      rw [pi_additive_finMonogenic_mem_greenHClass_iff k n hA]; intro i
      have hcoord : f 1 i =
          finsetSum Finset.univ (univ_nonempty_of_pos hℓ_pos) (fun j ↦ g j i) := by
        rw [← hf1_eq]
        exact AddCommSemigroup.map_finsetSum
          (⟨fun x : S ↦ x i, fun _ _ ↦ rfl⟩ :
            S →ₙ+ Additive (Semigroup.FinMonogenic (k i) (n i))) _ _ g
      rw [hcoord, additive_finMonogenic_finsetSum_eq_ppow hℓ_pos]
      change (Semigroup.ppow (Semigroup.FinMonogenic.gen (m := k i) (r := n i))
        (pnatSum Finset.univ (univ_nonempty_of_pos hℓ_pos) fun j ↦ (g j i).toMul.toPNat)).val.1 ≥
        (k i : ℕ) - 1
      rw [finMonogenic_val_ppow_gen]
      have hsum_ge : (k i : ℕ) ≤
          (pnatSum Finset.univ (univ_nonempty_of_pos hℓ_pos) fun j ↦ (g j i).toMul.toPNat : ℕ) := by
        have h1 : ℓ ≤ ∑ j : Fin ℓ, ((g j i).toMul.toPNat : ℕ) := by
          calc ℓ = ∑ _j : Fin ℓ, 1 := by simp
            _ ≤ ∑ j : Fin ℓ, ((g j i).toMul.toPNat : ℕ) :=
              Finset.sum_le_sum fun j _ ↦ (g j i).toMul.toPNat.pos
        have hki : k i ≤ k imax := hk (Fin.le_def.mpr (by change i.1 ≤ r - 1; omega))
        have : (k i : ℕ) ≤ (k imax : ℕ) := hki
        rw [pnatSum_coe]; omega
      rw [finMonogenicClamp_of_ge (by have := (k i).pos; omega)]
      omega
    obtain ⟨hJ01, hnH01⟩ := hf ⟨0, hℓ_pos⟩
    have hf0_le : Semigroup.GreenJLE (Multiplicative.ofAdd (f 1)) (Multiplicative.ofAdd (f 0)) := by
      have hJ : Semigroup.GreenJLE (Multiplicative.ofAdd (f 1))
          (uniqueIdempotentPoset hA).val := (greenJ_ofAdd_iff_greenH.mpr hf1_mem).1
      refine hJ.trans ?_
      obtain ⟨m, t, hmt⟩ := hA (Multiplicative.toAdd (uniqueIdempotentPoset hA).val) (f 0)
      have hidm : AddSemigroup.posNsmul m (Multiplicative.toAdd (uniqueIdempotentPoset hA).val) =
          Multiplicative.toAdd (uniqueIdempotentPoset hA).val :=
        AddSemigroup.posNsmul_eq_of_isIdempotentElem
          (e := Multiplicative.toAdd (uniqueIdempotentPoset hA).val)
          (uniqueIdempotentPoset hA).isIdempotent m
      rw [hidm] at hmt
      exact Semigroup.GreenJLE.trans
        (by rw [← ofAdd_add, ← hmt]; exact Semigroup.GreenJLE.refl _)
        (Semigroup.greenJLE_mul_left (Multiplicative.ofAdd t) (Multiplicative.ofAdd (f 0)))
    have hf0' : f (⟨0, hℓ_pos⟩ : Fin ℓ).castSucc = f 0 := rfl
    have hf1' : f (⟨0, hℓ_pos⟩ : Fin ℓ).succ = f 1 :=
      congrArg f (Fin.ext (by simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ hℓ_pos)]))
    have hJ01' : Semigroup.GreenJLE (Multiplicative.ofAdd (f 0)) (Multiplicative.ofAdd (f 1)) := by
      rwa [← hf0', ← hf1']
    have hH01 : Semigroup.GreenH (Multiplicative.ofAdd (f 0)) (Multiplicative.ofAdd (f 1)) :=
      greenJ_ofAdd_iff_greenH.mp ⟨hJ01', hf0_le⟩
    rw [← hf0', ← hf1'] at hH01
    exact hnH01 hH01
  have h_ge : (ℓ₀ : ℕ∞) ≤ maxIdealChainDepth S := by
    by_cases h0 : ℓ₀ = 0
    · rw [h0]; exact zero_le
    · have h0_pos : 0 < ℓ₀ := Nat.pos_of_ne_zero h0
      let e := Multiplicative.toAdd (uniqueIdempotentPoset hA).val
      have he_idem : IsIdempotentElem (Multiplicative.ofAdd e) :=
        (uniqueIdempotentPoset hA).isIdempotent
      let f : Fin (ℓ₀ + 1) → S := fun j i ↦
        if hi : i = imax then Additive.ofMul ⟨⟨ℓ₀ - j.1, by
          subst hi; have := (n imax).pos; dsimp only [ℓ₀]; omega⟩⟩ else e i
      have hf_step : ∀ j : Fin ℓ₀,
          Semigroup.GreenJLE (Multiplicative.ofAdd (f j.castSucc))
              (Multiplicative.ofAdd (f j.succ)) ∧
            ¬ Semigroup.GreenH (Multiplicative.ofAdd (f j.castSucc))
              (Multiplicative.ofAdd (f j.succ)) := fun j ↦ by
        let c : S := fun i ↦
          if i = imax then Additive.ofMul Semigroup.FinMonogenic.gen else e i
        have hfc : f j.succ + c = f j.castSucc := funext fun i ↦ by
          rw [Pi.add_apply]
          by_cases hi : i = imax
          · subst hi; apply Additive.toMul.injective
            apply Semigroup.FinMonogenic.ext; apply Fin.ext
            dsimp only [f, c]; simp only [Fin.val_castSucc, Fin.val_succ, ↓reduceDIte, ↓reduceIte]
            change Semigroup.finMonogenicClamp (k imax) (n imax) ((ℓ₀ - (j.1 + 1)) + 0 + 1) =
              ℓ₀ - j.1
            have hnm := (n imax).pos
            rw [Semigroup.finMonogenicClamp_def]
            split_ifs with hlt'
            · omega
            · dsimp only [ℓ₀] at hlt' ⊢
              rw [show (k imax : ℕ) - 1 - (j.1 + 1) + 0 + 1 - ((k imax : ℕ) - 1) = 0 by omega,
                Nat.zero_mod, add_zero]
              omega
          · simp only [f, c, hi, ↓reduceDIte, ↓reduceIte]
            exact congrFun (congrArg Multiplicative.toAdd he_idem.eq) i
        refine ⟨by
          have hle := Semigroup.greenJLE_mul_right (Multiplicative.ofAdd (f j.succ))
            (Multiplicative.ofAdd c)
          rwa [← ofAdd_add, hfc] at hle, fun hH ↦ ?_⟩
        rcases greenJLE_iff_eq_or_exists_add.mp (greenJ_ofAdd_iff_greenH.mpr hH).2 with
          hEq | ⟨d, hd⟩
        · have hv := congrArg (fun x : S ↦ (x imax).toMul.val.1) hEq
          dsimp only [f] at hv
          simp only [↓reduceDIte, Fin.val_castSucc, Fin.val_succ] at hv
          change ℓ₀ - (j.1 + 1) = ℓ₀ - j.1 at hv
          dsimp only [ℓ₀] at hv; omega
        · have hv := congrArg (fun x : S ↦ (x imax).toMul.val.1) hd
          rw [Pi.add_apply, toMul_add] at hv
          dsimp only [f] at hv
          simp only [↓reduceDIte, Fin.val_castSucc, Fin.val_succ] at hv
          change Semigroup.finMonogenicClamp (k imax) (n imax)
              ((ℓ₀ - j.1) + (d imax).toMul.val.1 + 1) = ℓ₀ - (j.1 + 1) at hv
          rw [Semigroup.finMonogenicClamp_def] at hv
          have hnm := (n imax).pos; have hki := (k imax).pos
          split_ifs at hv with hlt <;> dsimp only [ℓ₀] at hv ⊢ <;> omega
      exact (le_idealChainDepth_of_chain f rfl hf_step).trans
        (idealChainDepth_le_maxIdealChainDepth _)
  rw [finMaxIdealChainDepth_def, le_antisymm h_le h_ge]; rfl

private lemma monogenicPeriod_dvd_of_posNsmul_eq {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) {x : S} {M P : ℕ+}
    (hEq : AddSemigroup.posNsmul M x = AddSemigroup.posNsmul (M + P) x) :
    (AddSemigroup.monogenicPeriod hP x : ℕ) ∣ (P : ℕ) := by
  have hhip := AddSemigroup.hasIndexPeriod_monogenicIndex_period hP x
  let k := AddSemigroup.monogenicIndex hP x
  let r := AddSemigroup.monogenicPeriod hP x
  have hkM : (k : ℕ) ≤ (M : ℕ) := hhip.2.1 M P (congrArg Multiplicative.ofAdd hEq)
  by_contra hdvd
  let d := (P : ℕ) % (r : ℕ); let q := (P : ℕ) / (r : ℕ)
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
  have hd_lt : d < (r : ℕ) := Nat.mod_lt _ r.pos
  have hP_eq : (P : ℕ) = q * (r : ℕ) + d := by
    have := Nat.div_add_mod (P : ℕ) (r : ℕ); rw [Nat.mul_comm] at this; exact this.symm
  let B : ℕ+ := ⟨(M : ℕ) + 1, Nat.succ_pos _⟩
  have hBM : (M : ℕ) < (B : ℕ) * (r : ℕ) := by
    have := Nat.le_mul_of_pos_right ((M : ℕ) + 1) r.pos; change (M : ℕ) < ((M : ℕ) + 1) * (r : ℕ)
    omega
  let c : ℕ+ := ⟨(k : ℕ) + (B : ℕ) * (r : ℕ) - (M : ℕ), by have := k.pos; omega⟩
  let dP : ℕ+ := ⟨d, hd_pos⟩
  have hMc : M + c = k + B * r := PNat.eq (by
    change (M : ℕ) + ((k : ℕ) + (B : ℕ) * (r : ℕ) - (M : ℕ)) = (k : ℕ) + (B : ℕ) * (r : ℕ)
    omega)
  have h1 : Semigroup.ppow (Multiplicative.ofAdd x) k =
      Semigroup.ppow (Multiplicative.ofAdd x) (M + c) := by
    rw [hMc]; exact (Semigroup.ppow_add_mul_eq_of_le hhip.1 le_rfl B).symm
  have hEq' : Semigroup.ppow (Multiplicative.ofAdd x) M =
      Semigroup.ppow (Multiplicative.ofAdd x) (M + P) := congrArg Multiplicative.ofAdd hEq
  have h2 : Semigroup.ppow (Multiplicative.ofAdd x) (M + c) =
      Semigroup.ppow (Multiplicative.ofAdd x) (M + P + c) := by
    rw [Semigroup.ppow_add, hEq', ← Semigroup.ppow_add]
  have hMc_coe : (M : ℕ) + (c : ℕ) = (k : ℕ) + (B : ℕ) * (r : ℕ) := by
    simpa [PNat.add_coe, PNat.mul_coe] using congrArg PNat.val hMc
  have harc_mod : ((M + P + c : ℕ+) : ℕ) ≡ ((k + dP : ℕ+) : ℕ) [MOD (r : ℕ)] := by
    have hsum : (M : ℕ) + (P : ℕ) + (c : ℕ) = (k : ℕ) + d + ((B : ℕ) + q) * (r : ℕ) := by
      rw [Nat.add_mul, hP_eq]; omega
    rw [PNat.add_coe, PNat.add_coe, PNat.add_coe, hsum, show (dP : ℕ) = d from rfl,
      Nat.ModEq, Nat.add_mul_mod_self_right]
  have hge1 : AddSemigroup.monogenicIndex hP x ≤ M + P + c :=
    (PNat.coe_le_coe _ _).mp (by
      change (k : ℕ) ≤ ((M + P + c : ℕ+) : ℕ); rw [PNat.add_coe, PNat.add_coe]; omega)
  have hge2 : AddSemigroup.monogenicIndex hP x ≤ k + dP :=
    (PNat.coe_le_coe _ _).mp (by
      change (k : ℕ) ≤ ((k + dP : ℕ+) : ℕ); rw [PNat.add_coe]; omega)
  have h3 := Semigroup.ppow_eq_of_ge_of_modEq hhip.1 hge1 hge2 harc_mod
  have hrd : (r : ℕ) ≤ d := hhip.2.2 dP (h1.trans (h2.trans h3)); omega

private lemma exponent_pi_additive_finMonogenic_dvd {r : ℕ} (hr : 0 < r)
    (k n : Fin r → ℕ+) (hk : Monotone k) :
    let S := ∀ i : Fin r, Additive (Semigroup.FinMonogenic (k i) (n i))
    let _ : Fintype S := Fintype.ofEquiv _ (Equiv.piCongrRight fun _ ↦ Additive.toMul).symm
    let hP : Semigroup.IsPeriodic (Multiplicative S) := Semigroup.IsPeriodic.of_finite _
    (AddSemigroup.exponent S hP : ℕ) ∣ ∏ i : Fin r, (n i : ℕ) := by
  dsimp only
  let S := ∀ i : Fin r, Additive (Semigroup.FinMonogenic (k i) (n i))
  let _ : Fintype S := Fintype.ofEquiv _ (Equiv.piCongrRight fun _ ↦ Additive.toMul).symm
  let hP : Semigroup.IsPeriodic (Multiplicative S) := Semigroup.IsPeriodic.of_finite _
  rw [AddSemigroup.coe_exponent]
  refine Finset.lcm_dvd fun x _ ↦ ?_
  let imax : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩
  let M : ℕ+ := k imax
  let P_prod : ℕ+ := ⟨∏ i : Fin r, (n i : ℕ), Finset.prod_pos fun i _ ↦ (n i).pos⟩
  have hEq : AddSemigroup.posNsmul M x = AddSemigroup.posNsmul (M + P_prod) x := funext fun i ↦ by
    have hmap : ∀ q : ℕ+, AddSemigroup.posNsmul q x i = AddSemigroup.posNsmul q (x i) := fun q ↦
      AddSemigroup.map_posNsmul ({ toFun := fun y : S ↦ y i, map_add' := fun _ _ ↦ rfl } :
        S →ₙ+ Additive (Semigroup.FinMonogenic (k i) (n i))) q x
    rw [hmap M, hmap (M + P_prod)]
    have h1 : x i = AddSemigroup.posNsmul (x i).toMul.toPNat
        (Additive.ofMul (Semigroup.FinMonogenic.gen (m := k i) (r := n i))) :=
      Additive.toMul.injective (finMonogenic_ppow_gen_toPNat (x i).toMul).symm
    conv_lhs => rw [h1, ← AddSemigroup.posNsmul_mul]
    conv_rhs => rw [h1, ← AddSemigroup.posNsmul_mul]
    apply Additive.toMul.injective
    have hki : (k i : ℕ) ≤ ((x i).toMul.toPNat * M : ℕ+) := by
      rw [PNat.mul_coe]
      have hkm : (k i : ℕ) ≤ (M : ℕ) := hk (Fin.le_def.mpr (by change i.1 ≤ r - 1; omega))
      exact hkm.trans (Nat.le_mul_of_pos_left _ (x i).toMul.toPNat.pos)
    refine Semigroup.ppow_eq_of_ge_of_modEq (Semigroup.hasIndexPeriod_gen (k i) (n i)).1 hki
      (by rw [PNat.mul_coe, PNat.add_coe]; nlinarith [P_prod.pos, (x i).toMul.toPNat.pos]) ?_
    obtain ⟨q, hq⟩ : (n i : ℕ) ∣ (P_prod : ℕ) := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rw [PNat.mul_coe, PNat.mul_coe, PNat.add_coe, mul_add, hq, mul_comm (n i : ℕ) q, ← mul_assoc]
    exact (Nat.add_mul_mod_self_right _ _ _).symm
  exact monogenicPeriod_dvd_of_posNsmul_eq hP hEq

/-- **Direct product of finite cyclic semigroups**: for $r \ge 1$ and
$S = \prod_{i=1}^r C_{k_i; n_i}$ with $k_0 \le \dots \le k_{r-1}$ over a field $K$ that is either
algebraically closed of characteristic $0$ or of prime characteristic $p$ with
$\prod_{i=0}^{r-1} n_i = p^t$,
$d(S, K) = \max(k_{r-1} - 1, d(\bigoplus_i \mathbb{Z}_{n_i}, K)) \ge
\max(k_{r-1} - 1, D(\bigoplus_i \mathbb{Z}_{n_i}) - 1)$, with equality when $r = 1$ or
$\mathrm{Char}(K) = p$. -/
theorem pi_additive_finMonogenic_algZeroSumConst {r : ℕ} (hr : 0 < r) (k n : Fin r → ℕ+)
    (hk : Monotone k) (K : Type*) [Field K]
    (hcond : (IsAlgClosed K ∧ CharZero K) ∨
      ∃ p : ℕ, p.Prime ∧ CharP K p ∧ ∃ t : ℕ, (∏ i : Fin r, (n i : ℕ)) = p ^ t) :
    let S := ∀ i : Fin r, Additive (Semigroup.FinMonogenic (k i) (n i))
    let _ : Fintype S := Fintype.ofEquiv _ (Equiv.piCongrRight fun _ ↦ Additive.toMul).symm
    let hP : Semigroup.IsPeriodic (Multiplicative S) := Semigroup.IsPeriodic.of_finite _
    let imax : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩
    enatAlgZeroSumConst S K hP < ⊤ ∧
      algZeroSumConst S K hP =
        max ((k imax : ℕ) - 1) (AddCommGroup.algZeroSumConst (∀ i : Fin r, ZMod (n i)) K) ∧
      max ((k imax : ℕ) - 1) (AddCommGroup.davenportConstant (∀ i : Fin r, ZMod (n i)) - 1) ≤
        algZeroSumConst S K hP ∧
      ((r = 1 ∨ ∃ p : ℕ, p.Prime ∧ CharP K p) →
        algZeroSumConst S K hP =
          max ((k imax : ℕ) - 1)
            (AddCommGroup.davenportConstant (∀ i : Fin r, ZMod (n i)) - 1)) := by
  let S := ∀ i : Fin r, Additive (Semigroup.FinMonogenic (k i) (n i))
  let _ : Fintype S := Fintype.ofEquiv _ (Equiv.piCongrRight fun _ ↦ Additive.toMul).symm
  let _ : Nonempty S := ⟨fun i ↦ Additive.ofMul Semigroup.FinMonogenic.gen⟩
  let hP : Semigroup.IsPeriodic (Multiplicative S) := Semigroup.IsPeriodic.of_finite _
  let imax : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩
  have hA := isArchimedean_pi_additive_finMonogenic k n
  have hcond' : IsSplittingField S hP K ∨
      ∃ p : ℕ, p.Prime ∧ CharP K p ∧ ∃ t : ℕ, (AddSemigroup.exponent S hP : ℕ) = p ^ t := by
    rcases hcond with ⟨_, _⟩ | ⟨p, hp, hchar, t, ht⟩
    · exact Or.inl (isSplittingField_of_isAlgClosed_charZero hP)
    · have hdvd := exponent_pi_additive_finMonogenic_dvd hr k n hk
      obtain ⟨t', _, ht'⟩ := (Nat.dvd_prime_pow hp).mp (ht ▸ hdvd)
      exact Or.inr ⟨p, hp, hchar, t', ht'⟩
  have hArchi := archimedean_algZeroSumConst_eq_max hA hcond'
  let ePos := uniqueIdempotentPoset hA
  let _ := maximalSubgroupCommGroup ePos
  let G_S := Additive (Semigroup.IdempotentPoset.MaximalSubgroup ePos)
  let eqv := piAdditiveFinMonogenicMaxSubgroupEquiv k n hA
  have hpsi : finMaxIdealChainDepth S = (k imax : ℕ) - 1 :=
    finMaxIdealChainDepth_pi_additive_finMonogenic hr k n hk
  have hG_alg : AddCommGroup.algZeroSumConst G_S K =
      AddCommGroup.algZeroSumConst (∀ i : Fin r, ZMod (n i)) K :=
    AddCommGroup.algZeroSumConst_congr K eqv
  have hG_dav : AddCommGroup.davenportConstant G_S =
      AddCommGroup.davenportConstant (∀ i : Fin r, ZMod (n i)) := by
    have : Finite G_S :=
      @Finite.of_equiv _ _ (Finite.of_injective
        (fun x : Semigroup.IdempotentPoset.MaximalSubgroup ePos ↦ x.val)
        fun _ _ h ↦ Semigroup.IdempotentPoset.MaximalSubgroup.ext h) Additive.ofMul
    exact AddCommGroup.davenportConstant_congr eqv
  refine ⟨hArchi.1, ?_, ?_, fun hcase ↦ ?_⟩
  · rw [hArchi.2.2.2.2.1, hpsi, hG_alg]
  · rw [← hpsi, ← hG_dav]; exact hArchi.2.2.2.2.2.1
  · rw [← hpsi, ← hG_dav]; apply hArchi.2.2.2.2.2.2
    rcases hcase with rfl | ⟨p, hp, hchar⟩
    · left
      have heqv1 : (∀ i : Fin 1, ZMod (n i)) ≃+ ZMod (n 0) :=
        { toFun := fun f ↦ f 0, invFun := fun x i ↦ (Fin.eq_zero i).symm ▸ x,
          left_inv := fun f ↦ funext fun i ↦ by cases Fin.eq_zero i; rfl,
          right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
      exact (eqv.trans heqv1).isAddCyclic.mpr inferInstance
    · right
      rcases hcond with ⟨_, _⟩ | ⟨p', hp', hchar', t, ht⟩
      · exact absurd ((CharP.cast_eq_zero_iff K p p).mpr dvd_rfl)
          (Nat.cast_ne_zero.mpr hp.ne_zero)
      · obtain rfl := CharP.eq K hchar hchar'
        have hdvd := exponent_pi_additive_finMonogenic_dvd hr k n hk
        obtain ⟨t', _, ht'⟩ := (Nat.dvd_prime_pow hp).mp (ht ▸ hdvd)
        exact ⟨p, hp, hchar, t', ht'⟩

end ProductCyclicSemigroups

end Papers.arxiv_2509_18724

end
