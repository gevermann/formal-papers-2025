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

import Mathlib.Data.Nat.GCD.Prime
import Mathlib.Data.Nat.Nth
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Finiteness Counterexamples, Semilattice Examples, and the Quotient Finiteness Conjecture

Section 3 infinite separation constructions and open conjecture of Guoqing Wang, "Semigroup rings
and algebraically independent sequences with respect to idempotents in commutative semigroups"
(`arXiv:2509.18724v1`).

## Main declarations

* `Papers.arxiv_2509_18724.DisjointZModSemigroup`,
  `Papers.arxiv_2509_18724.isPeriodic_disjointZModSemigroup`,
  `Papers.arxiv_2509_18724.epsilon_disjointZModSemigroup_eq_zero`,
  `Papers.arxiv_2509_18724.davenportConstant_greenHQuot_disjointZModSemigroup_le`,
  `Papers.arxiv_2509_18724.schutzenbergerInv_disjointZModSemigroup_lt_top`,
  `Papers.arxiv_2509_18724.enatAlgZeroSumConst_disjointZModSemigroup_eq_top`: infinite periodic
  semigroup satisfying $D(S/\mathcal{H}) \le 3$, $\varepsilon_a = 0$, and
  $d(\Gamma(H_a), \mathbb{C}) < \infty$ pointwise while $d(S, \mathbb{C}) = \infty$.
* `Papers.arxiv_2509_18724.LcmNatGtOne`, `Papers.arxiv_2509_18724.isPeriodic_lcmNatGtOne`,
  `Papers.arxiv_2509_18724.enatAlgZeroSumConst_lcmNatGtOne_eq_zero`,
  `Papers.arxiv_2509_18724.davenportConstant_greenHQuot_lcmNatGtOne_eq_top`: semilattice
  $(\mathbb{N}_{>1}, \mathrm{lcm})$ with $d(S, R) = 0$ and $D(S/\mathcal{H}) = \infty$.
* `Papers.arxiv_2509_18724.ConjectureOne`,
  `Papers.arxiv_2509_18724.conjectureOne_iff_not_isSubgroupSet`,
  `Papers.arxiv_2509_18724.enatAlgZeroSumConst_lt_top_iff_of_conjectureOne`: open conjecture on
  bounded non-group relative Davenport constants and its conditional finiteness equivalence.

## Source correspondence

`Semigroupring.tex` (`arXiv:2509.18724v1`):
, , and the remark following
 (plus the infinite counterexample `DisjointZModSemigroup` for
 and ).

## Formalization Notes

* , , and
  the remark after : `DisjointZModSemigroup` demonstrates that pointwise
  finiteness $\forall a \in S,\, d(\Gamma(H_a), \mathbb{C}) < \infty$ does not imply
  $d(S, \mathbb{C}) < \infty$ when $S$ is infinite, even with $D(S/\mathcal{H}) \le 3$ and
  $\varepsilon_a = 0$ everywhere. The remark after  also prints "group" in
  place of "semigroup".
-/

@[expose] public section

namespace Papers.arxiv_2509_18724

open AddCommSemigroup

private lemma univ_nonempty_of_pos {n : ℕ} (h : 0 < n) :
    (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩

private lemma greenJ_ofAdd_iff_greenH' {S : Type*} [AddCommSemigroup S] {x y : S} :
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

section InfiniteCounterexample
attribute [local instance] schutzenbergerGroupCommGroup

/-- Infinite commutative periodic semigroup obtained as the disjoint union of `ZMod n`
(`n : ℕ+`) adjoined with an absorbing `zero` element, where addition within the same component
`ZMod n` is componentwise and addition across distinct components yields `zero`. -/
inductive DisjointZModSemigroup : Type
  /-- Absorbing zero element. -/
  | zero
  /-- Element `x` in the `n`-th cyclic component `ZMod n`. -/
  | ofZMod (n : ℕ+) (x : ZMod n)
  deriving DecidableEq

/-- Addition on `DisjointZModSemigroup`. -/
def disjointZModAdd : DisjointZModSemigroup → DisjointZModSemigroup → DisjointZModSemigroup
  | .zero, _ => .zero
  | _, .zero => .zero
  | .ofZMod n x, .ofZMod m y => if h : n = m then .ofZMod n (x + h ▸ y) else .zero

@[simp] private lemma disjointZModAdd_zero_left (a : DisjointZModSemigroup) :
    disjointZModAdd .zero a = .zero := rfl
@[simp] private lemma disjointZModAdd_zero_right (a : DisjointZModSemigroup) :
    disjointZModAdd a .zero = .zero := by cases a <;> rfl
@[simp] private lemma disjointZModAdd_ofZMod (n m : ℕ+) (x : ZMod n) (y : ZMod m) :
    disjointZModAdd (.ofZMod n x) (.ofZMod m y) =
      if h : n = m then .ofZMod n (x + h ▸ y) else .zero := rfl

/-- Commutative additive semigroup structure on `DisjointZModSemigroup`. -/
instance : AddCommSemigroup DisjointZModSemigroup where
  add := disjointZModAdd
  add_comm a b := by
    change disjointZModAdd a b = disjointZModAdd b a
    rcases a with _ | ⟨n, x⟩ <;> rcases b with _ | ⟨m, y⟩ <;> simp
    by_cases h : n = m
    · subst h; simp [add_comm]
    · simp [h, Ne.symm h]
  add_assoc a b c := by
    change disjointZModAdd (disjointZModAdd a b) c = disjointZModAdd a (disjointZModAdd b c)
    rcases a with _ | ⟨n, x⟩ <;> rcases b with _ | ⟨m, y⟩ <;> rcases c with _ | ⟨k, z⟩ <;> simp
    by_cases hnm : n = m <;> by_cases hmk : m = k
    · subst hnm; subst hmk; simp [add_assoc]
    · subst hnm; simp [hmk]
    · subst hmk; simp [hnm]
    · simp [hnm, hmk]

private lemma zero_add_disjoint (a : DisjointZModSemigroup) :
    DisjointZModSemigroup.zero + a = .zero := rfl
private lemma add_zero_disjoint (a : DisjointZModSemigroup) :
    a + DisjointZModSemigroup.zero = .zero := by cases a <;> rfl
private lemma ofZMod_add_ofZMod (n : ℕ+) (x y : ZMod n) : DisjointZModSemigroup.ofZMod n x +
    DisjointZModSemigroup.ofZMod n y = DisjointZModSemigroup.ofZMod n (x + y) := by
  change disjointZModAdd (.ofZMod n x) (.ofZMod n y) = _; simp
private lemma add_ofZMod_eq_zero_of_ne {n m : ℕ+} (h : n ≠ m) (x : ZMod n) (y : ZMod m) :
    DisjointZModSemigroup.ofZMod n x + DisjointZModSemigroup.ofZMod m y = .zero := by
  change disjointZModAdd (.ofZMod n x) (.ofZMod m y) = _; simp [h]

private def ofZModAddHom (n : ℕ+) : ZMod n →ₙ+ DisjointZModSemigroup where
  toFun := .ofZMod n; map_add' x y := (ofZMod_add_ofZMod n x y).symm

private lemma posNsmul_ofZMod_add_self (n : ℕ+) (x : ZMod n) :
    AddSemigroup.posNsmul (1 + n) (DisjointZModSemigroup.ofZMod n x) =
      DisjointZModSemigroup.ofZMod n x := by
  change AddSemigroup.posNsmul (1 + n) (ofZModAddHom n x) = ofZModAddHom n x
  rw [← AddSemigroup.map_posNsmul (ofZModAddHom n), AddSemigroup.posNsmul_eq_nsmul]; congr 1
  rw [PNat.add_coe, PNat.one_coe, add_nsmul, one_nsmul, nsmul_eq_mul, ZMod.natCast_self,
    zero_mul, add_zero]

/-- `DisjointZModSemigroup` is periodic. -/
theorem isPeriodic_disjointZModSemigroup :
    Semigroup.IsPeriodic (Multiplicative DisjointZModSemigroup) := by
  have hiff : Semigroup.IsPeriodic (Multiplicative DisjointZModSemigroup) ↔
      ∀ x : Multiplicative DisjointZModSemigroup,
        ∃ m r : ℕ+, Semigroup.ppow x m = Semigroup.ppow x (m + r) :=
    Semigroup.isPeriodic_tfae.out 1 2
  refine hiff.mpr fun x ↦ ?_; rcases hx : Multiplicative.toAdd x with _ | ⟨n, y⟩
  · refine ⟨1, 1, (Multiplicative.toAdd.injective hx) ▸ Multiplicative.toAdd.injective ?_⟩
    change AddSemigroup.posNsmul 1 DisjointZModSemigroup.zero =
      AddSemigroup.posNsmul (1 + 1) DisjointZModSemigroup.zero
    rw [AddSemigroup.posNsmul_one, AddSemigroup.posNsmul_succ, AddSemigroup.posNsmul_one,
      zero_add_disjoint]
  · refine ⟨1, n, (Multiplicative.toAdd.injective hx) ▸ Multiplicative.toAdd.injective ?_⟩
    change AddSemigroup.posNsmul 1 (DisjointZModSemigroup.ofZMod n y) =
      AddSemigroup.posNsmul (1 + n) (DisjointZModSemigroup.ofZMod n y)
    rw [AddSemigroup.posNsmul_one, posNsmul_ofZMod_add_self]

/-- Every element of `DisjointZModSemigroup` generates a subgroup (`ε_a = 0`). -/
theorem epsilon_disjointZModSemigroup_eq_zero (a : DisjointZModSemigroup) :
    epsilon isPeriodic_disjointZModSemigroup a = 0 := by
  rw [epsilon_eq_zero_iff_monogenicIndex]
  have hhip := AddSemigroup.hasIndexPeriod_monogenicIndex_period isPeriodic_disjointZModSemigroup a
  have hpos := (AddSemigroup.monogenicIndex isPeriodic_disjointZModSemigroup a).pos
  rcases a with _ | ⟨n, y⟩
  · have h1 : Semigroup.ppow (Multiplicative.ofAdd DisjointZModSemigroup.zero) 1 =
        Semigroup.ppow (Multiplicative.ofAdd DisjointZModSemigroup.zero) (1 + 1) :=
      Multiplicative.toAdd.injective (by
        change DisjointZModSemigroup.zero = DisjointZModSemigroup.zero + DisjointZModSemigroup.zero
        exact (zero_add_disjoint _).symm)
    exact le_antisymm (hhip.2.1 1 1 h1) ((PNat.coe_le_coe _ _).mp hpos)
  · have h1 : Semigroup.ppow (Multiplicative.ofAdd (DisjointZModSemigroup.ofZMod n y)) 1 =
        Semigroup.ppow (Multiplicative.ofAdd (DisjointZModSemigroup.ofZMod n y)) (1 + n) :=
      Multiplicative.toAdd.injective (by
        change DisjointZModSemigroup.ofZMod n y =
          AddSemigroup.posNsmul (1 + n) (DisjointZModSemigroup.ofZMod n y)
        exact (posNsmul_ofZMod_add_self n y).symm)
    exact le_antisymm (hhip.2.1 1 n h1) ((PNat.coe_le_coe _ _).mp hpos)

private lemma mul_withOne_zero_left {a : DisjointZModSemigroup}
    (u : WithOne (Multiplicative DisjointZModSemigroup))
    (h : u * ↑(Multiplicative.ofAdd DisjointZModSemigroup.zero) = ↑(Multiplicative.ofAdd a)) :
    a = DisjointZModSemigroup.zero := by
  cases u with
  | one => rw [one_mul] at h; exact (Multiplicative.ofAdd.injective (WithOne.coe_inj.mp h)).symm
  | coe u' =>
    rw [← WithOne.coe_mul] at h
    have h0 : Multiplicative.toAdd u' + DisjointZModSemigroup.zero = a :=
      Multiplicative.ofAdd.injective (WithOne.coe_inj.mp h)
    rw [add_zero_disjoint] at h0; exact h0.symm

private lemma greenH_ofZMod_iff {n m : ℕ+} (x : ZMod n) (y : ZMod m) :
    Semigroup.GreenH (Multiplicative.ofAdd (DisjointZModSemigroup.ofZMod n x))
      (Multiplicative.ofAdd (DisjointZModSemigroup.ofZMod m y)) ↔ n = m := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨u, hu⟩ := h.1.1; cases u with
    | one =>
      rw [one_mul] at hu
      injection (Multiplicative.ofAdd.injective (WithOne.coe_inj.mp hu)) with hmn _
      exact hmn.symm
    | coe u' =>
      rw [← WithOne.coe_mul] at hu
      have h0 : Multiplicative.toAdd u' + DisjointZModSemigroup.ofZMod m y =
          DisjointZModSemigroup.ofZMod n x := Multiplicative.ofAdd.injective (WithOne.coe_inj.mp hu)
      generalize h_u' : Multiplicative.toAdd u' = w at h0; rcases w with _ | ⟨k, z⟩
      · rw [zero_add_disjoint] at h0; exact absurd h0 (by simp)
      · by_cases hkm : k = m
        · subst hkm; rw [ofZMod_add_ofZMod] at h0; injection h0 with hkn _; exact hkn.symm
        · rw [add_ofZMod_eq_zero_of_ne hkm] at h0; exact absurd h0 (by simp)
  · subst h
    refine greenJ_ofAdd_iff_greenH'.mp
      ⟨⟨1, WithOne.coe (Multiplicative.ofAdd (.ofZMod n (x - y))), by
        rw [one_mul, ← WithOne.coe_mul]; congr 1
        change Multiplicative.ofAdd (DisjointZModSemigroup.ofZMod n y +
          DisjointZModSemigroup.ofZMod n (x - y)) = _; rw [ofZMod_add_ofZMod, add_sub_cancel]⟩,
       ⟨1, WithOne.coe (Multiplicative.ofAdd (.ofZMod n (y - x))), by
        rw [one_mul, ← WithOne.coe_mul]; congr 1
        change Multiplicative.ofAdd (DisjointZModSemigroup.ofZMod n x +
          DisjointZModSemigroup.ofZMod n (y - x)) = _; rw [ofZMod_add_ofZMod, add_sub_cancel]⟩⟩

/-- The $\mathcal{H}$-quotient of `DisjointZModSemigroup` has Davenport constant at most $3$. -/
theorem davenportConstant_greenHQuot_disjointZModSemigroup_le :
    davenportConstant (greenHAddCon DisjointZModSemigroup).Quotient ≤ 3 := by
  have h3 : (0 : ℕ) < 3 := by decide
  rw [← Nat.cast_ofNat (n := 3), davenportConstant_le_iff]; intro T
  choose a ha using fun i : Fin 3 ↦ greenHAddConMk_surjective DisjointZModSemigroup (T i)
  have htot : finsetSum Finset.univ (univ_nonempty_of_pos h3) T =
      greenHAddConMk DisjointZModSemigroup (a 0 + a 1 + a 2) := by
    have hT : finsetSum Finset.univ (univ_nonempty_of_pos h3) T = finsetSum Finset.univ
        (univ_nonempty_of_pos h3) (fun i ↦ greenHAddConMk DisjointZModSemigroup (a i)) :=
      finsetSum_congr _ _ rfl fun i _ ↦ (ha i).symm
    rw [hT, ← AddCommSemigroup.map_finsetSum]; congr 1
    apply Multiplicative.ofAdd.injective; apply WithOne.coe_inj.mp
    rw [coe_finsetSum, Fin.prod_univ_three, ofAdd_add, ofAdd_add, WithOne.coe_mul, WithOne.coe_mul]
  refine ⟨h3, Or.inl ?_⟩
  by_cases ha0 : a 0 = .zero
  · exact ⟨{0}, Finset.singleton_nonempty 0, by decide, by
      rw [finsetSum_singleton, ← ha 0, htot, ha0, zero_add_disjoint, zero_add_disjoint]⟩
  · by_cases ha1 : a 1 = .zero
    · exact ⟨{1}, Finset.singleton_nonempty 1, by decide, by
        rw [finsetSum_singleton, ← ha 1, htot, ha1, add_zero_disjoint, zero_add_disjoint]⟩
    · by_cases ha2 : a 2 = .zero
      · exact ⟨{2}, Finset.singleton_nonempty 2, by decide, by
          rw [finsetSum_singleton, ← ha 2, htot, ha2, add_zero_disjoint]⟩
      · rcases h0 : a 0 with _ | ⟨n₀, x₀⟩; · exact absurd h0 ha0
        rcases h1 : a 1 with _ | ⟨n₁, x₁⟩; · exact absurd h1 ha1
        rcases h2 : a 2 with _ | ⟨n₂, x₂⟩; · exact absurd h2 ha2
        by_cases h01 : n₀ = n₁
        · by_cases h12 : n₁ = n₂
          · subst h01; subst h12; exact ⟨{0}, Finset.singleton_nonempty 0, by decide, by
              rw [finsetSum_singleton, ← ha 0, htot, h0, h1, h2, ofZMod_add_ofZMod,
                ofZMod_add_ofZMod, greenHAddConMk_eq_iff, greenH_ofZMod_iff]⟩
          · exact ⟨{1, 2}, ⟨1, by decide⟩, by decide, by
              rw [finsetSum_insert (Finset.singleton_nonempty 2) (by decide), finsetSum_singleton,
                ← ha 1, ← ha 2, h1, h2, ← map_add, add_ofZMod_eq_zero_of_ne h12, htot, h0, h1, h2,
                add_assoc, add_ofZMod_eq_zero_of_ne h12, add_zero_disjoint]⟩
        · exact ⟨{0, 1}, ⟨0, by decide⟩, by decide, by
            rw [finsetSum_insert (Finset.singleton_nonempty 1) (by decide), finsetSum_singleton,
              ← ha 0, ← ha 1, h0, h1, ← map_add, add_ofZMod_eq_zero_of_ne h01, htot, h0, h1,
              add_ofZMod_eq_zero_of_ne h01, zero_add_disjoint]⟩

/-- Every element $a$ of `DisjointZModSemigroup` satisfies $d(\Gamma(H_a), \mathbb{C}) < \infty$. -/
theorem schutzenbergerInv_disjointZModSemigroup_lt_top (a : DisjointZModSemigroup) :
    schutzenbergerInv DisjointZModSemigroup ℂ isPeriodic_disjointZModSemigroup a < ⊤ := by
  by_cases hSt : (stabIn DisjointZModSemigroup (Multiplicative.toAdd ''
      Semigroup.greenHClass (Multiplicative.ofAdd a))).Nonempty
  · rw [schutzenbergerInv_of_stabIn_nonempty DisjointZModSemigroup ℂ
      isPeriodic_disjointZModSemigroup hSt]
    have hfinH : Finite (Semigroup.greenHClass (Multiplicative.ofAdd a)) := by
      rcases a with _ | ⟨n, x⟩
      · have : Subsingleton (Semigroup.greenHClass
            (Multiplicative.ofAdd DisjointZModSemigroup.zero)) :=
          ⟨fun ⟨_, hy₁⟩ ⟨_, hy₂⟩ ↦ Subtype.ext (by
            obtain ⟨u₁, hu₁⟩ := hy₁.1.1; obtain ⟨u₂, hu₂⟩ := hy₂.1.1
            exact Multiplicative.toAdd.injective
              ((mul_withOne_zero_left u₁ hu₁).trans (mul_withOne_zero_left u₂ hu₂).symm))⟩
        infer_instance
      · have hmem : ∀ y : Semigroup.greenHClass
            (Multiplicative.ofAdd (DisjointZModSemigroup.ofZMod n x)),
            ∃ z : ZMod n, y.1 = Multiplicative.ofAdd (.ofZMod n z) := fun ⟨y, hy⟩ ↦ by
          rcases hy' : Multiplicative.toAdd y with _ | ⟨m, z⟩
          · obtain ⟨u, hu⟩ := hy.1.2
            have hy0 : y = Multiplicative.ofAdd .zero := Multiplicative.toAdd.injective hy'
            rw [hy0] at hu; exact absurd (mul_withOne_zero_left u hu) (by simp)
          · have hy' : y = Multiplicative.ofAdd (.ofZMod m z) := Multiplicative.toAdd.injective hy'
            have hnm : m = n := (greenH_ofZMod_iff z x).mp (hy' ▸ hy)
            subst hnm; exact ⟨z, hy'⟩
        let φ : Semigroup.greenHClass
            (Multiplicative.ofAdd (DisjointZModSemigroup.ofZMod n x)) → ZMod n :=
          fun y ↦ (hmem y).choose
        have : NeZero (n : ℕ) := ⟨n.pos.ne'⟩
        exact Finite.of_injective φ fun y₁ y₂ h ↦ Subtype.ext (by
          have h1 := (hmem y₁).choose_spec; have h2 := (hmem y₂).choose_spec
          dsimp only [φ] at h; rw [h1, h2, h])
    have hfinG : Finite (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a)) :=
      Finite.of_injective _ (Semigroup.schutzenbergerGroup_apply_injective
        ⟨Multiplicative.ofAdd a, Semigroup.mem_greenHClass_self _⟩)
    have hfinΓ : Finite (Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a))) :=
      @Finite.of_equiv _ _ hfinG Additive.ofMul
    have hpos : 0 < AddMonoid.exponent
        (Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a))) :=
      Nat.pos_of_dvd_of_pos (AddGroup.exponent_dvd_nat_card) Nat.card_pos
    have : NeZero (AddMonoid.exponent
        (Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a)))) := ⟨hpos.ne'⟩
    have : HasEnoughRootsOfUnity ℂ (AddMonoid.exponent
        (Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a)))) :=
      HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity _).ge
    exact AddCommGroup.enatAlgZeroSumConst_lt_top_of_hasEnoughRootsOfUnity _ ℂ
  · rw [schutzenbergerInv_of_not_stabIn_nonempty DisjointZModSemigroup ℂ
      isPeriodic_disjointZModSemigroup hSt]; exact WithTop.coe_lt_top 0

/-- $d(\mathrm{DisjointZModSemigroup}, \mathbb{C}) = \infty$. -/
theorem enatAlgZeroSumConst_disjointZModSemigroup_eq_top :
    enatAlgZeroSumConst DisjointZModSemigroup ℂ isPeriodic_disjointZModSemigroup = ⊤ := by
  rw [ENat.eq_top_iff_forall_ge]; intro m
  let n : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩; have : NeZero (n : ℕ) := ⟨n.pos.ne'⟩
  have hinj : Function.Injective (ofZModAddHom n) := fun x y h ↦ by injection h
  have hle : enatAlgZeroSumConst (ZMod (m + 1)) ℂ (Semigroup.IsPeriodic.of_finite _) ≤
      enatAlgZeroSumConst DisjointZModSemigroup ℂ isPeriodic_disjointZModSemigroup :=
    enatAlgZeroSumConst_le_of_injective ℂ (ofZModAddHom n) hinj
  rw [enatAlgZeroSumConst_eq_addCommGroup] at hle
  have hC1 : (AddCommGroup.davenportConstant (ZMod (m + 1)) : ℕ∞) ≤
      AddCommGroup.enatAlgZeroSumConst (ZMod (m + 1)) ℂ + 1 :=
    AddCommGroup.davenportConstant_le_enatAlgZeroSumConst_add_one (ZMod (m + 1)) ℂ
  rw [AddCommGroup.davenportConstant_zmod (m + 1), Nat.cast_add, Nat.cast_one] at hC1
  have hm_le : (m : ℕ∞) ≤ AddCommGroup.enatAlgZeroSumConst (ZMod (m + 1)) ℂ := by
    rcases eq_or_ne (AddCommGroup.enatAlgZeroSumConst (ZMod (m + 1)) ℂ) ⊤ with htop | hne
    · rw [htop]; exact le_top
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hk] at hC1; have hm1 : m + 1 ≤ k + 1 := by exact_mod_cast hC1
      rw [← hk]; exact Nat.cast_le.mpr (by omega)
  exact hm_le.trans hle

end InfiniteCounterexample

section LcmExample

/-- Semilattice $(\mathbb{N}_{>1}, \mathrm{lcm})$ of integers strictly greater than $1$ under
least common multiple. -/
@[ext] structure LcmNatGtOne where
  /-- Underlying integer strictly greater than `1`. -/
  val : ℕ
  /-- Witness that `1 < val`. -/
  one_lt : 1 < val

/-- Commutative additive semigroup structure on `LcmNatGtOne` given by `Nat.lcm`. -/
instance : AddCommSemigroup LcmNatGtOne where
  add a b := ⟨Nat.lcm a.val b.val, by
    have ha1 := a.one_lt; have hb1 := b.one_lt
    have hlcm0 : Nat.lcm a.val b.val ≠ 0 := Nat.lcm_ne_zero (by omega) (by omega)
    have hdvd : a.val ≤ Nat.lcm a.val b.val :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hlcm0) (Nat.dvd_lcm_left a.val b.val)
    omega⟩
  add_comm a b := LcmNatGtOne.ext (Nat.lcm_comm a.val b.val)
  add_assoc a b c := LcmNatGtOne.ext (Nat.lcm_assoc a.val b.val c.val)

private lemma lcmNatGtOne_add_self (a : LcmNatGtOne) : a + a = a :=
  LcmNatGtOne.ext (by change Nat.lcm a.val a.val = a.val; exact Nat.lcm_self a.val)

/-- `LcmNatGtOne` is periodic (every element is idempotent). -/
theorem isPeriodic_lcmNatGtOne : Semigroup.IsPeriodic (Multiplicative LcmNatGtOne) := by
  have hiff : Semigroup.IsPeriodic (Multiplicative LcmNatGtOne) ↔
      ∀ x : Multiplicative LcmNatGtOne,
        ∃ m r : ℕ+, Semigroup.ppow x m = Semigroup.ppow x (m + r) :=
    Semigroup.isPeriodic_tfae.out 1 2
  refine hiff.mpr fun x ↦ ⟨1, 1, Multiplicative.toAdd.injective ?_⟩
  change Multiplicative.toAdd x = Multiplicative.toAdd x + Multiplicative.toAdd x
  exact (lcmNatGtOne_add_self _).symm

/-- For every nontrivial commutative unitary ring $R$, $d(\mathrm{LcmNatGtOne}, R) = 0$. -/
theorem enatAlgZeroSumConst_lcmNatGtOne_eq_zero (R : Type*) [CommRing R] [Nontrivial R] :
    enatAlgZeroSumConst LcmNatGtOne R isPeriodic_lcmNatGtOne = 0 :=
  enatAlgZeroSumConst_eq_zero_of_forall_isIdempotentElem R isPeriodic_lcmNatGtOne
    fun x ↦ lcmNatGtOne_add_self x

private lemma greenHAddConMk_lcmNatGtOne_injective :
    Function.Injective (greenHAddConMk LcmNatGtOne) := by
  intro x y h; have hH := greenHAddConMk_eq_iff.mp h
  have hdvd : ∀ {u v : LcmNatGtOne},
      Semigroup.GreenJLE (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) → v.val ∣ u.val := by
    rintro u v ⟨p, q, hpq⟩
    have hl : ∀ (w : WithOne (Multiplicative LcmNatGtOne)) (a : LcmNatGtOne),
        ∃ z : LcmNatGtOne, w * ↑(Multiplicative.ofAdd a) = ↑(Multiplicative.ofAdd z) ∧
          a.val ∣ z.val := fun w a ↦ by
      cases w with
      | one => exact ⟨a, one_mul _, dvd_rfl⟩
      | coe w' =>
        refine ⟨Multiplicative.toAdd w' + a, (WithOne.coe_mul _ _).symm, ?_⟩
        change a.val ∣ Nat.lcm (Multiplicative.toAdd w').val a.val; exact Nat.dvd_lcm_right _ _
    have hr : ∀ (a : LcmNatGtOne) (w : WithOne (Multiplicative LcmNatGtOne)),
        ∃ z : LcmNatGtOne, ↑(Multiplicative.ofAdd a) * w = ↑(Multiplicative.ofAdd z) ∧
          a.val ∣ z.val := fun a w ↦ by
      cases w with
      | one => exact ⟨a, mul_one _, dvd_rfl⟩
      | coe w' =>
        refine ⟨a + Multiplicative.toAdd w', (WithOne.coe_mul _ _).symm, ?_⟩
        change a.val ∣ Nat.lcm a.val (Multiplicative.toAdd w').val; exact Nat.dvd_lcm_left _ _
    obtain ⟨z₁, hz₁, hdv₁⟩ := hl p v; rw [hz₁] at hpq
    obtain ⟨z₂, hz₂, hdv₂⟩ := hr z₁ q; rw [hz₂] at hpq
    exact hdv₁.trans ((Multiplicative.ofAdd.injective (WithOne.coe_inj.mp hpq)) ▸ hdv₂)
  exact LcmNatGtOne.ext (Nat.dvd_antisymm
    (hdvd (greenJ_ofAdd_iff_greenH'.mpr hH).2) (hdvd (greenJ_ofAdd_iff_greenH'.mpr hH).1))

private lemma finsetSum_cons' {ι S : Type*} [AddCommSemigroup S] {a : ι} {s : Finset ι}
    (ha : a ∉ s) (hs : s.Nonempty) (f : ι → S) :
    finsetSum (Finset.cons a s ha) (Finset.cons_nonempty ha) f = f a + finsetSum s hs f :=
  Multiplicative.ofAdd.injective (WithOne.coe_inj.mp (by
    rw [coe_finsetSum, Finset.prod_cons, ← coe_finsetSum s hs f, ← WithOne.coe_mul]; rfl))

private lemma prime_dvd_finsetSum_lcm_iff {ι : Type*} (I : Finset ι) (hI : I.Nonempty)
    (f : ι → LcmNatGtOne) {q : ℕ} (hq : q.Prime) :
    q ∣ (finsetSum I hI f).val ↔ ∃ i ∈ I, q ∣ (f i).val := by
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [finsetSum_cons' ha hs]; change q ∣ Nat.lcm (f a).val (finsetSum s hs f).val ↔ _
    rw [hq.dvd_lcm, ih]; simp only [Finset.mem_cons, exists_eq_or_imp]

/-- The $\mathcal{H}$-quotient of `LcmNatGtOne` has infinite Davenport constant. -/
theorem davenportConstant_greenHQuot_lcmNatGtOne_eq_top :
    davenportConstant (greenHAddCon LcmNatGtOne).Quotient = ⊤ := by
  rw [ENat.eq_top_iff_forall_ge]; intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact zero_le
  · let p : Fin n → ℕ := fun i ↦ Nat.nth Nat.Prime i.1
    have hp_prime : ∀ i : Fin n, (p i).Prime :=
      fun i ↦ Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.1
    let a : Fin n → LcmNatGtOne := fun i ↦ ⟨p i, (hp_prime i).one_lt⟩
    let T : Fin n → (greenHAddCon LcmNatGtOne).Quotient :=
      fun i ↦ greenHAddConMk LcmNatGtOne (a i)
    have hT_irred : ¬ IsAddReducible T := by
      rintro ⟨_, ⟨I, hI, hIne, hIsum⟩ | ⟨z, hz, _⟩⟩
      · have hsum_a : finsetSum I hI a = finsetSum Finset.univ (univ_nonempty_of_pos hn) a :=
          greenHAddConMk_lcmNatGtOne_injective (by
            rw [AddCommSemigroup.map_finsetSum, AddCommSemigroup.map_finsetSum]; exact hIsum)
        obtain ⟨j, hjI⟩ : ∃ j : Fin n, j ∉ I := by
          by_contra! hall; exact hIne (Finset.eq_univ_of_forall hall)
        have hdiv : p j ∣ (finsetSum Finset.univ (univ_nonempty_of_pos hn) a).val :=
          (prime_dvd_finsetSum_lcm_iff Finset.univ (univ_nonempty_of_pos hn) a (hp_prime j)).mpr
            ⟨j, Finset.mem_univ j, dvd_rfl⟩
        rw [← hsum_a, prime_dvd_finsetSum_lcm_iff I hI a (hp_prime j)] at hdiv
        obtain ⟨i, hiI, hij⟩ := hdiv
        have heq_p : p j = p i := (Nat.prime_dvd_prime_iff_eq (hp_prime j) (hp_prime i)).mp hij
        exact hjI ((Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective heq_p)) ▸
          hiI)
      · obtain ⟨z₀, hz₀⟩ := greenHAddConMk_surjective LcmNatGtOne z
        obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (z₀.val + 1)
        let x : LcmNatGtOne := ⟨q, hq_prime.one_lt⟩
        have hzx : z₀ + x = x := greenHAddConMk_lcmNatGtOne_injective (by
          rw [map_add, hz₀]; exact (hz (greenHAddConMk LcmNatGtOne x)).1)
        have hdvd_q : z₀.val ∣ q := by
          have hval := congrArg LcmNatGtOne.val hzx; change Nat.lcm z₀.val q = q at hval
          exact hval ▸ Nat.dvd_lcm_left z₀.val q
        rcases (Nat.dvd_prime hq_prime).mp hdvd_q with h1 | hq
        · have := z₀.one_lt; omega
        · omega
    exact (lt_davenportConstant_iff.mpr (Or.inr ⟨T, hT_irred⟩)).le

end LcmExample

section ConjectureOne

/-- Open conjecture asserting that for every periodic commutative semigroup $S$ (`Type u`) and
commutative unitary ring $R$ (`Type v`), if $d(S, R) < \infty$, then
$\sup \{D_{\bar{a}}(S/\mathcal{H}) \mid a \in S,\, \varepsilon_a = 1\} < \infty$. -/
def ConjectureOne.{u, v} : Prop :=
  ∀ (S : Type u) (R : Type v) [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) [CommRing R],
    enatAlgZeroSumConst S R hP < ⊤ →
      sSup ((fun a : S ↦ relDavenportConstant (greenHAddCon S).Quotient
        (greenHAddConMk S a)) '' {a : S | epsilon hP a = 1}) < ⊤

lemma conjectureOne_def.{u, v} :
    ConjectureOne.{u, v} =
      ∀ (S : Type u) (R : Type v) [AddCommSemigroup S]
        (hP : Semigroup.IsPeriodic (Multiplicative S)) [CommRing R],
        enatAlgZeroSumConst S R hP < ⊤ →
          sSup ((fun a : S ↦ relDavenportConstant (greenHAddCon S).Quotient
            (greenHAddConMk S a)) '' {a : S | epsilon hP a = 1}) < ⊤ := rfl

/-- Characterization of `ConjectureOne` in terms of `¬ Semigroup.IsSubgroupSet (Subsemigroup.closure
{ofAdd a})` ($\langle a \rangle$ is not a group). -/
@[simp] theorem conjectureOne_iff_not_isSubgroupSet.{u, v} :
    ConjectureOne.{u, v} ↔
      ∀ (S : Type u) (R : Type v) [AddCommSemigroup S]
        (hP : Semigroup.IsPeriodic (Multiplicative S)) [CommRing R],
        enatAlgZeroSumConst S R hP < ⊤ →
          sSup ((fun a : S ↦ relDavenportConstant (greenHAddCon S).Quotient
            (greenHAddConMk S a)) '' {a : S | ¬ Semigroup.IsSubgroupSet
              (Subsemigroup.closure ({Multiplicative.ofAdd a} : Set (Multiplicative S)) :
                Set (Multiplicative S))}) < ⊤ := by
  refine forall₅_congr fun S R _ hP _ ↦ imp_congr_right fun _ ↦ ?_
  have hset : {a : S | epsilon hP a = 1} = {a : S | ¬ Semigroup.IsSubgroupSet
      (Subsemigroup.closure ({Multiplicative.ofAdd a} : Set (Multiplicative S)) :
        Set (Multiplicative S))} := by
    ext a; simp only [Set.mem_ofPred_eq]; exact epsilon_eq_one_iff hP
  rw [hset]

/-- Conditional finiteness characterization assuming `ConjectureOne.{u, v}`: $d(S, R) < \infty$
iff both $\sup \{D_{\bar{a}}(S/\mathcal{H}) \mid \varepsilon_a = 1\} < \infty$ and
$\sup_{a \in S} d(\Gamma(H_a), R) < \infty$. -/
theorem enatAlgZeroSumConst_lt_top_iff_of_conjectureOne.{u, v}
    (hConj : ConjectureOne.{u, v}) (S : Type u) (R : Type v) [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) [CommRing R] :
    enatAlgZeroSumConst S R hP < ⊤ ↔
      (sSup ((fun a : S ↦ relDavenportConstant (greenHAddCon S).Quotient
        (greenHAddConMk S a)) '' {a : S | epsilon hP a = 1}) < ⊤ ∧
       (⨆ a : S, schutzenbergerInv S R hP a) < ⊤) :=
  ⟨fun hfin ↦ ⟨hConj S R hP hfin,
     lt_of_le_of_lt (iSup_schutzenbergerInv_le_enatAlgZeroSumConst hP R) hfin⟩,
   fun ⟨hD, hS⟩ ↦ (enatAlgZeroSumConst_lt_top_iff_of_bddAbove_relDavenport R hD).mpr hS⟩

end ConjectureOne

end Papers.arxiv_2509_18724

end
