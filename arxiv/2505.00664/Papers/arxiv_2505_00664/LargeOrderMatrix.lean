module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvaro Otero Sanchez, "A Key-Exchange
   Protocol Based on the Action of Circulant Matrices over Congruence-Simple Semirings",
   arXiv:2505.00664v4, https://arxiv.org/abs/2505.00664. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00664.CirculantAction
public import Papers.arxiv_2505_00664.OrderAndLandau
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Congruence.Defs

/-!
# Large-Order Matrices Over Semirings

This module proves Theorem 17 (`\label{thm:landau}`, `Circulant_key_exchange_revised.tex`,
lines 269–271) of `arXiv:2505.00664v4`: for every `m : ℕ` (including `m = 0`) and every
nontrivial semiring `R` (finite or infinite), there exists a single `m × m` matrix `M` over `R`
with both `landauFunction m ≤ elemOrder M` and `|C_R[M]| ≥ g(m)` (expressed finiteness-freely
via a `Finset` in `centerPolySubsemiring R M` of cardinality at least `g(m)`, and via `Nat.card`
when `R` is finite). It also exposes `exists_finset_card_eq_elemOrder_centerPoly` and
`elemOrder_le_card_centerPoly`, plus `exists_matrix_order_gt_landau`,
`exists_matrix_card_centerPoly_gt_landau`, `exists_matrix_order_and_card_centerPoly_gt_landau`,
and `matrix_order_eq_landau_zero` as sharper strict-inequality / `m = 0` boundary results for
finite nontrivial semirings.

## Main declarations

- `Papers.«arxiv-2505.00664».exists_finset_card_eq_elemOrder_centerPoly`: every matrix `M` spans
  a finite subset of `centerPolySubsemiring R M` of cardinality `elemOrder M`.
- `Papers.«arxiv-2505.00664».elemOrder_le_card_centerPoly`: over a finite semiring `R`,
  `elemOrder M ≤ Nat.card (centerPolySubsemiring R M)`.
- `Papers.«arxiv-2505.00664».exists_matrix_order_ge_landau`: order lower bound of Theorem 17 for
  all `m : ℕ` and `[Nontrivial R]` (`landauFunction m ≤ elemOrder M`).
- `Papers.«arxiv-2505.00664».exists_matrix_finset_centerPoly_ge_landau`: finiteness-free
  cardinality bound (`landauFunction m ≤ S.card` for some
  `S : Finset (centerPolySubsemiring R M)`), valid for all `m : ℕ` and arbitrary `[Nontrivial R]`.
- `Papers.«arxiv-2505.00664».exists_matrix_order_and_finset_centerPoly_ge_landau`: coupled
  finiteness-free Theorem 17 (`∃ M, landauFunction m ≤ elemOrder M ∧ ∃ S, ...`).
- `Papers.«arxiv-2505.00664».exists_matrix_card_centerPoly_ge_landau`: finite-semiring cardinality
  bound (`landauFunction m ≤ Nat.card (centerPolySubsemiring R M)`).
- `Papers.«arxiv-2505.00664».exists_matrix_order_and_card_centerPoly_ge_landau`: coupled
  finite-semiring Theorem 17 (`∃ M, landauFunction m ≤ elemOrder M ∧`
  `landauFunction m ≤ Nat.card (centerPolySubsemiring R M)`).
- `Papers.«arxiv-2505.00664».exists_matrix_order_gt_landau`,
  `Papers.«arxiv-2505.00664».exists_matrix_card_centerPoly_gt_landau`,
  `Papers.«arxiv-2505.00664».exists_matrix_order_and_card_centerPoly_gt_landau`: sharper strict
  bounds (`landauFunction n < ...`) for `1 ≤ n` and `[Nontrivial R] [Finite R]`.
- `Papers.«arxiv-2505.00664».matrix_order_eq_landau_zero`: boundary identity at `m = 0`.

## Source correspondence

- Theorem 17 (`Circulant_key_exchange_revised.tex`, lines 269–271, `\label{thm:landau}`):
  `exists_matrix_order_and_finset_centerPoly_ge_landau`,
  `exists_matrix_order_and_card_centerPoly_ge_landau`, `exists_matrix_order_ge_landau`,
  `exists_matrix_finset_centerPoly_ge_landau`, `exists_matrix_card_centerPoly_ge_landau`,
  bridged by `exists_finset_card_eq_elemOrder_centerPoly` and `elemOrder_le_card_centerPoly`
  (with sharper strict-inequality versions for `1 ≤ n` in `exists_matrix_order_gt_landau`,
  `exists_matrix_card_centerPoly_gt_landau`, `exists_matrix_order_and_card_centerPoly_gt_landau`,
  and the `m = 0` boundary case in `matrix_order_eq_landau_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2505_00664

open scoped BigOperators Finset

section LargeOrderMatrix

private lemma nat_le_two_pow_sub_one {c : ℕ} (hc : 1 ≤ c) : c ≤ 2 ^ (c - 1) := by
  induction c with
  | zero => omega
  | succ c ih =>
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · have h1 := ih (Nat.one_le_iff_ne_zero.mpr hc0)
      have h2 : c - 1 + 1 = c := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hc0)
      calc
        c + 1 ≤ 2 ^ (c - 1) + 2 ^ (c - 1) := by omega
        _ = 2 ^ (c - 1 + 1) := by ring
        _ = 2 ^ c := by rw [h2]

private lemma orderOf_perm_le_two_pow_sub_one :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), orderOf σ ≤ 2 ^ (n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro σ
    by_cases hn2 : n < 2
    · have hsub : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
      have h1 : σ = 1 := Subsingleton.elim σ 1
      subst h1
      rw [orderOf_one]
      exact Nat.one_le_two_pow
    · classical
      let x₀ : Fin n := ⟨0, by omega⟩
      let O : Finset (Fin n) := Finset.univ.filter fun y ↦ Equiv.Perm.SameCycle σ x₀ y
      have hx₀_mem : x₀ ∈ O := by
        simp [O, Equiv.Perm.SameCycle.refl]
      let k := O.card
      have hk_pos : 1 ≤ k := Finset.card_pos.mpr ⟨x₀, hx₀_mem⟩
      have hk_le : k ≤ n := (Finset.card_le_univ O).trans_eq (Fintype.card_fin n)
      have hfix_O : ∀ y ∈ O, (σ ^ k) y = y := by
        let f : Fin (k + 1) → O := fun i ↦
          ⟨(σ ^ i.1) x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(i.1 : ℤ), rfl⟩⟩⟩
        have hnotinj : ¬ Function.Injective f := by
          intro hinj
          have hle := Fintype.card_le_of_injective f hinj
          simp [k] at hle
        rw [Function.Injective] at hnotinj
        push Not at hnotinj
        rcases hnotinj with ⟨i, j, hij, hne⟩
        have hpow_eq : (σ ^ i.1) x₀ = (σ ^ j.1) x₀ := congrArg Subtype.val hij
        have hd_pos : ∃ d : ℕ, 0 < d ∧ d ≤ k ∧ (σ ^ d) x₀ = x₀ := by
          rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
          · refine ⟨j.1 - i.1, Nat.sub_pos_of_lt hlt, by omega, ?_⟩
            apply (σ ^ i.1).injective
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
            exact hpow_eq.symm
          · exact absurd (Fin.ext heq) hne
          · refine ⟨i.1 - j.1, Nat.sub_pos_of_lt hgt, by omega, ?_⟩
            apply (σ ^ j.1).injective
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
            exact hpow_eq
        rcases hd_pos with ⟨d, hd0, hdk, hxd⟩
        have hsurj_d : ∀ y ∈ O, ∃ r < d, (σ ^ r) x₀ = y := by
          intro y hy
          rcases (Finset.mem_filter.mp hy).2 with ⟨t, rfl⟩
          let N := orderOf σ
          have hN : 0 < N := orderOf_pos σ
          have hnonneg : (0 : ℤ) ≤ t + ((N * t.natAbs : ℕ) : ℤ) := by
            rcases le_total 0 t with ht | ht
            · omega
            · have habs : (t.natAbs : ℤ) = -t := Int.ofNat_natAbs_of_nonpos ht
              have h2 : (t.natAbs : ℤ) ≤ ((N * t.natAbs : ℕ) : ℤ) := by
                exact_mod_cast Nat.le_mul_of_pos_left t.natAbs hN
              omega
          let m : ℕ := (t + ((N * t.natAbs : ℕ) : ℤ)).toNat
          have hm_eq : (m : ℤ) = t + ((N * t.natAbs : ℕ) : ℤ) := Int.toNat_of_nonneg hnonneg
          have htm : (σ ^ m) x₀ = (σ ^ t) x₀ := by
            rw [← zpow_natCast, hm_eq, zpow_add, Equiv.Perm.mul_apply, zpow_natCast,
              pow_mul, pow_orderOf_eq_one, one_pow, Equiv.Perm.one_apply]
          refine ⟨m % d, Nat.mod_lt m hd0, ?_⟩
          have hmod_pow : ∀ q : ℕ, (σ ^ (d * q)) x₀ = x₀ := by
            intro q
            induction q with
            | zero => simp
            | succ q ihq =>
              rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ihq, hxd]
          have hdiv : m = d * (m / d) + m % d := (Nat.div_add_mod m d).symm
          rw [← htm]
          conv_rhs => rw [hdiv, add_comm]
          rw [pow_add, Equiv.Perm.mul_apply, hmod_pow (m / d)]
        have hk_le_d : k ≤ d := by
          let g : O → Fin d := fun y ↦
            ⟨Classical.choose (hsurj_d y.1 y.2), (Classical.choose_spec (hsurj_d y.1 y.2)).1⟩
          have hginj : Function.Injective g := by
            intro y₁ y₂ hg
            have h1 := (Classical.choose_spec (hsurj_d y₁.1 y₁.2)).2
            have h2 := (Classical.choose_spec (hsurj_d y₂.1 y₂.2)).2
            have hv : Classical.choose (hsurj_d y₁.1 y₁.2) = Classical.choose (hsurj_d y₂.1 y₂.2) :=
              congrArg Fin.val hg
            ext
            rw [← h1, hv, h2]
          simpa [k] using Fintype.card_le_of_injective g hginj
        have hkd : k = d := by omega
        subst hkd
        intro y hy
        rcases (Finset.mem_filter.mp hy).2 with ⟨t, rfl⟩
        rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_comm, zpow_add,
          Equiv.Perm.mul_apply, zpow_natCast, hxd]
      by_cases hkn : k = n
      · have hO_univ : O = Finset.univ := Finset.eq_univ_of_card O (by simpa [k] using hkn)
        have hpow_one : σ ^ k = 1 := by
          ext y : 1
          exact hfix_O y (hO_univ ▸ Finset.mem_univ y)
        have hord_le : orderOf σ ≤ k := orderOf_le_of_pow_eq_one (by omega) hpow_one
        exact le_trans hord_le (by rw [hkn]; exact nat_le_two_pow_sub_one (by omega))
      · let m := n - k
        have hm_pos : 1 ≤ m := by omega
        have hm_lt : m < n := by omega
        have hcard_compl : Oᶜ.card = m := by
          rw [Finset.card_compl, Fintype.card_fin]
        let e : ↥Oᶜ ≃ Fin m :=
          Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard_compl)
        have hσ_compl : ∀ y : ↥Oᶜ, σ y.1 ∈ Oᶜ := by
          intro y
          have hy2 : y.1 ∈ Oᶜ := y.2
          rw [Finset.mem_compl] at hy2 ⊢
          intro hmem
          apply hy2
          simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
          exact hmem.trans (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩)
        let τ₀ : ↥Oᶜ ≃ ↥Oᶜ :=
          { toFun := fun y ↦ ⟨σ y.1, hσ_compl y⟩
            invFun := fun y ↦ ⟨σ⁻¹ y.1, by
              rw [Finset.mem_compl]
              intro hmem
              have hy2 := y.2
              rw [Finset.mem_compl] at hy2
              apply hy2
              simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
              exact hmem.trans ⟨1, by simp⟩⟩
            left_inv := fun y ↦ Subtype.ext (σ.symm_apply_apply y.1)
            right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.1) }
        let τ : Equiv.Perm (Fin m) := e.symm.trans (τ₀.trans e)
        have hτ_pow : ∀ t : ℕ, ∀ y : ↥Oᶜ, (τ ^ t) (e y) = e ((τ₀ ^ t) y) := by
          intro t
          induction t with
          | zero => intro y; simp
          | succ t iht =>
            intro y
            rw [pow_succ', Equiv.Perm.mul_apply, iht, pow_succ', Equiv.Perm.mul_apply]
            simp [τ]
        have hτ₀_pow : ∀ t : ℕ, ∀ y : ↥Oᶜ, ((τ₀ ^ t) y).1 = (σ ^ t) y.1 := by
          intro t
          induction t with
          | zero => intro y; simp
          | succ t iht =>
            intro y
            rw [pow_succ', Equiv.Perm.mul_apply]
            change σ ((τ₀ ^ t) y).1 = (σ ^ (t + 1)) y.1
            rw [iht, ← Equiv.Perm.mul_apply, ← pow_succ']
        have hτ_ord := ih m hm_lt τ
        have hτ_ord_pos : 0 < orderOf τ := orderOf_pos τ
        have hpow_one : σ ^ (k * orderOf τ) = 1 := by
          ext y : 1
          by_cases hy : y ∈ O
          · rw [pow_mul, Equiv.Perm.coe_pow]
            exact Function.iterate_fixed (hfix_O y hy) (orderOf τ)
          · have hyc : y ∈ Oᶜ := Finset.mem_compl.mpr hy
            have h1 := hτ_pow (orderOf τ) ⟨y, hyc⟩
            rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at h1
            have h2 := congrArg Subtype.val (e.injective h1.symm)
            rw [hτ₀_pow] at h2
            rw [mul_comm, pow_mul, Equiv.Perm.coe_pow]
            exact Function.iterate_fixed h2 k
        have hk_gt0 : 0 < k := by omega
        have hord_le : orderOf σ ≤ k * orderOf τ :=
          orderOf_le_of_pow_eq_one (Nat.mul_pos hk_gt0 hτ_ord_pos) hpow_one
        calc
          orderOf σ ≤ k * orderOf τ := hord_le
          _ ≤ 2 ^ (k - 1) * 2 ^ (m - 1) :=
            Nat.mul_le_mul (nat_le_two_pow_sub_one hk_pos) hτ_ord
          _ = 2 ^ ((k - 1) + (m - 1)) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)

private lemma orderOf_perm_lt_two_pow {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    orderOf σ < 2 ^ n - 1 := by
  have hle := orderOf_perm_le_two_pow_sub_one n σ
  have h1 : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    have : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    calc
      2 ^ n = 2 ^ (n - 1 + 1) := by rw [this]
      _ = 2 ^ (n - 1) + 2 ^ (n - 1) := by ring
  have h2 : 2 ≤ 2 ^ (n - 1) := by
    have hpow : 2 ^ 1 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
    simpa using hpow
  omega

/-- For `1 ≤ n` and any nontrivial semiring `R`, the `n × n` nilpotent Jordan matrix `J_n(0)`
has `elemOrder J_n(0) = n + 1 > n`. -/
private def nilpotentShiftMatrix (R : Type*) [Semiring R] (n : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.1 + 1 = j.1 then 1 else 0

private lemma nilpotentShiftMatrix_pow_apply {R : Type*} [Semiring R] {n : ℕ} (k : ℕ)
    (i j : Fin n) :
    (nilpotentShiftMatrix R n ^ k) i j = if i.1 + k = j.1 then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    simp [Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases h : i.1 + (k + 1) = j.1
    · simp only [h, ↓reduceIte]
      have hlt : i.1 + k < n := by omega
      rw [Finset.sum_eq_single ⟨i.1 + k, hlt⟩]
      · rw [ih]
        simp [nilpotentShiftMatrix, show i.1 + k + 1 = j.1 by omega]
      · intro b _ hb
        rw [ih]
        have hb' : b.1 ≠ i.1 + k := fun h' ↦ hb (Fin.ext h')
        by_cases h1 : i.1 + k = b.1
        · exact absurd h1.symm hb'
        · simp [h1]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [ih]
      by_cases hb : i.1 + k = b.1
      · have hne : b.1 + 1 ≠ j.1 := by omega
        simp [nilpotentShiftMatrix, hb, hne]
      · simp [hb]

private lemma elemOrder_nilpotentShiftMatrix {R : Type*} [Semiring R] [Nontrivial R] [Finite R]
    {n : ℕ} (hn : 1 ≤ n) :
    n < elemOrder (nilpotentShiftMatrix R n) := by
  by_contra hle
  push Not at hle
  obtain ⟨k, hkm, heq⟩ := elemOrder_spec (nilpotentShiftMatrix R n)
  have h1 := congrFun (congrFun heq ⟨0, by omega⟩) ⟨k, by omega⟩
  rw [nilpotentShiftMatrix_pow_apply, nilpotentShiftMatrix_pow_apply] at h1
  simp only [Nat.zero_add, ↓reduceIte] at h1
  have hne : elemOrder (nilpotentShiftMatrix R n) ≠ k := ne_of_gt hkm
  simp only [hne, ↓reduceIte] at h1
  exact one_ne_zero h1

private lemma exists_matrix_order_gt_of_fixed_point (R : Type*) [Semiring R] [Nontrivial R]
    [Finite R] {n : ℕ} (σ : Equiv.Perm (Fin n)) (i₀ : Fin n) (hfix : σ i₀ = i₀) :
    orderOf σ < elemOrder (Matrix.of fun u v : Fin n ↦
      if u = i₀ then (0 : R) else (σ.permMatrix R) u v) := by
  classical
  let M : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun u v ↦ if u = i₀ then 0 else (σ.permMatrix R) u v
  have hpow : ∀ k : ℕ, 1 ≤ k →
      ∀ u v : Fin n, (M ^ k) u v = if u = i₀ then 0 else ((σ ^ k).permMatrix R) u v := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      intro u v
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [M]
      · rw [pow_succ, Matrix.mul_apply]
        by_cases hu : u = i₀
        · subst hu
          simp only [↓reduceIte]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          rw [ih (Nat.one_le_iff_ne_zero.mpr hk0) u x]
          simp
        · simp only [hu, ↓reduceIte]
          have hσu : (σ ^ k) u ≠ i₀ := by
            intro h
            apply hu
            have hfix_k : (σ ^ k) i₀ = i₀ := Function.iterate_fixed hfix k
            exact (σ ^ k).injective (h.trans hfix_k.symm)
          rw [Finset.sum_eq_single ((σ ^ k) u)]
          · rw [ih (Nat.one_le_iff_ne_zero.mpr hk0) u ((σ ^ k) u)]
            simp [M, hu, hσu, Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
              pow_succ']
          · intro x _ hx
            rw [ih (Nat.one_le_iff_ne_zero.mpr hk0) u x]
            simp [hu, Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
              Ne.symm hx]
          · intro hm
            exact absurd (Finset.mem_univ _) hm
  by_contra hle
  push Not at hle
  obtain ⟨k, hkm, heq⟩ := elemOrder_spec M
  set mOrd := elemOrder M
  rcases eq_or_ne k 0 with rfl | hk0
  · have h01 := congrFun (congrFun heq i₀) i₀
    rw [pow_zero, Matrix.one_apply_eq, hpow _ (Nat.zero_lt_of_lt hkm) i₀ i₀] at h01
    simp at h01
  · have hσ_pow : σ ^ k = σ ^ mOrd := by
      refine Equiv.Perm.ext fun u ↦ ?_
      by_cases hu : u = i₀
      · subst hu
        exact (Function.iterate_fixed hfix k).trans (Function.iterate_fixed hfix mOrd).symm
      · have h1 := congrFun (congrFun heq u) ((σ ^ k) u)
        rw [hpow k (Nat.one_le_iff_ne_zero.mpr hk0) u _,
          hpow mOrd (le_trans (Nat.one_le_iff_ne_zero.mpr hk0) (le_of_lt hkm)) u _] at h1
        simp only [hu, ↓reduceIte, Equiv.Perm.permMatrix, Equiv.toPEquiv_apply,
          PEquiv.toMatrix_apply, Option.mem_def, Option.some.injEq] at h1
        split_ifs at h1 with h
        · exact h.symm
        · exact absurd h1 one_ne_zero
    have hdvd : orderOf σ ∣ (mOrd - k) := by
      rw [orderOf_dvd_iff_pow_eq_one]
      have hmul : σ ^ k * σ ^ (mOrd - k) = σ ^ k * 1 := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hkm), mul_one, hσ_pow]
      exact mul_left_cancel hmul
    have hord_le : orderOf σ ≤ mOrd - k := Nat.le_of_dvd (Nat.sub_pos_of_lt hkm) hdvd
    omega

private lemma exists_matrix_order_gt_of_charZero (R : Type*) [Semiring R] [Nontrivial R] [Finite R]
    (hchar : ∀ m : ℕ, m ≠ 0 → (m : R) ≠ 0)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (i₀ j₀ : Fin n) (hnot_same : ¬ Equiv.Perm.SameCycle σ i₀ j₀) :
    orderOf σ < elemOrder (σ.permMatrix R + Matrix.single i₀ j₀ 1) := by
  classical
  have hi₀j₀ : i₀ ≠ j₀ := fun h ↦ hnot_same (h ▸ Equiv.Perm.SameCycle.refl σ i₀)
  let P : Matrix (Fin n) (Fin n) R := σ.permMatrix R
  let E : Matrix (Fin n) (Fin n) R := Matrix.single i₀ j₀ 1
  let M : Matrix (Fin n) (Fin n) R := P + E
  have hP_pow : ∀ k : ℕ, P ^ k = (σ ^ k).permMatrix R := by
    intro k
    induction k with
    | zero => simp [P]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, ← Matrix.permMatrix_mul]
      have hcomm : σ * σ ^ k = σ ^ k * σ := (pow_succ' σ k).symm.trans (pow_succ σ k)
      rw [hcomm]
  have hE_mul_P_mul_E : ∀ k : ℕ, E * P ^ k * E = 0 := by
    intro k
    ext u v
    rw [hP_pow k]
    simp only [E, Matrix.mul_apply, Matrix.single, Matrix.of_apply, Equiv.Perm.permMatrix,
      Equiv.toPEquiv_apply, PEquiv.toMatrix_apply, Option.mem_def, Option.some.injEq]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxv : i₀ = x ∧ j₀ = v
    · rcases hxv with ⟨rfl, rfl⟩
      have hinner : ∑ y : Fin n,
          (if i₀ = u ∧ j₀ = y then (1 : R) else 0) * (if (σ ^ k) y = i₀ then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases huy : i₀ = u ∧ j₀ = y
        · rcases huy with ⟨rfl, rfl⟩
          have hne : (σ ^ k) j₀ ≠ i₀ :=
            fun h ↦ hnot_same (Equiv.Perm.SameCycle.symm ⟨(k : ℤ), by simpa using h⟩)
          simp [hne]
        · have hzero : (if i₀ = u ∧ j₀ = y then (1 : R) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h huy
          rw [hzero, zero_mul]
      rw [hinner, zero_mul]
    · have hzero : (if i₀ = x ∧ j₀ = v then (1 : R) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hxv
      rw [hzero, mul_zero]
  have hM_pow : ∀ k : ℕ,
      M ^ k = P ^ k + ∑ t ∈ Finset.range k, P ^ t * E * P ^ (k - 1 - t) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, add_mul, mul_add, mul_add]
      have h1 : (∑ t ∈ Finset.range k, P ^ t * E * P ^ (k - 1 - t)) * P =
          ∑ t ∈ Finset.range k, P ^ t * E * P ^ (k - t) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.mem_range] at ht
        rw [mul_assoc, ← pow_succ, show k - 1 - t + 1 = k - t by omega]
      have h2 : (∑ t ∈ Finset.range k, P ^ t * E * P ^ (k - 1 - t)) * E = 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have hassoc : P ^ t * E * P ^ (k - 1 - t) * E = P ^ t * (E * P ^ (k - 1 - t) * E) := by
          simp only [mul_assoc]
        rw [hassoc, hE_mul_P_mul_E, mul_zero]
      have hk0 : k + 1 - 1 - k = 0 := by omega
      rw [h1, h2, add_zero, ← pow_succ, Finset.sum_range_succ, hk0, pow_zero, mul_one]
      have hidx : (∑ x ∈ Finset.range k, P ^ x * E * P ^ (k + 1 - 1 - x)) =
          ∑ t ∈ Finset.range k, P ^ t * E * P ^ (k - t) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [show k + 1 - 1 - x = k - x by omega]
      rw [hidx, add_assoc (P ^ (k + 1)), add_comm (P ^ k * E)]
  have hSame_entry : ∀ {u v : Fin n} (k : ℕ),
      Equiv.Perm.SameCycle σ u v →
      (∑ t ∈ Finset.range k, P ^ t * E * P ^ (k - 1 - t)) u v = 0 := by
    intro u v k huv
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [hP_pow t, hP_pow (k - 1 - t)]
    simp only [E, Matrix.mul_apply, Matrix.single, Matrix.of_apply, Equiv.Perm.permMatrix,
      Equiv.toPEquiv_apply, PEquiv.toMatrix_apply, Option.mem_def, Option.some.injEq]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hinner : ∑ y : Fin n,
        (if (σ ^ t) u = y then (1 : R) else 0) * (if i₀ = y ∧ j₀ = x then 1 else 0) *
        (if (σ ^ (k - 1 - t)) x = v then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : i₀ = y ∧ j₀ = x
      · rcases hy with ⟨rfl, rfl⟩
        by_cases hux : (σ ^ t) u = i₀
        · by_cases hxv : (σ ^ (k - 1 - t)) j₀ = v
          · have h1 : Equiv.Perm.SameCycle σ u i₀ := ⟨(t : ℤ), by simpa using hux⟩
            have h2 : Equiv.Perm.SameCycle σ j₀ v := ⟨(k - 1 - t : ℕ), by simpa using hxv⟩
            exact absurd (h1.symm.trans (huv.trans h2.symm)) hnot_same
          · have hzero : (if (σ ^ (k - 1 - t)) j₀ = v then (1 : R) else 0) = 0 :=
              ite_eq_right_iff.mpr fun h ↦ absurd h hxv
            rw [hzero, mul_zero]
        · have hzero : (if (σ ^ t) u = i₀ then (1 : R) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h hux
          rw [hzero, zero_mul, zero_mul]
      · have hzero : (if i₀ = y ∧ j₀ = x then (1 : R) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hy
        rw [hzero, mul_zero, zero_mul]
    rw [← Finset.sum_mul] at hinner
    exact hinner
  by_contra hle
  push Not at hle
  obtain ⟨k, hkm, heq⟩ := elemOrder_spec M
  set mOrd := elemOrder M
  have hP_eq : P ^ k = P ^ mOrd := by
    ext u v
    by_cases huv : Equiv.Perm.SameCycle σ u v
    · have hk_u := congrFun (congrFun heq u) v
      rw [hM_pow k, hM_pow mOrd, Matrix.add_apply, Matrix.add_apply,
        hSame_entry k huv, hSame_entry mOrd huv, add_zero, add_zero] at hk_u
      exact hk_u
    · rw [hP_pow k, hP_pow mOrd]
      simp only [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
        Option.mem_def, Option.some.injEq]
      have hk_ne : (σ ^ k) u ≠ v := fun h ↦ huv ⟨(k : ℤ), by simpa using h⟩
      have hm_ne : (σ ^ mOrd) u ≠ v := fun h ↦ huv ⟨(mOrd : ℤ), by simpa using h⟩
      simp [hk_ne, hm_ne]
  have hσ_pow : σ ^ k = σ ^ mOrd := by
    rw [hP_pow k, hP_pow mOrd] at hP_eq
    refine Equiv.Perm.ext fun x ↦ ?_
    have hx := congrFun (congrFun hP_eq x) ((σ ^ k) x)
    simp only [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
      Option.mem_def, Option.some.injEq, ↓reduceIte] at hx
    split_ifs at hx with h
    · exact h.symm
    · exact absurd hx one_ne_zero
  have hdvd : orderOf σ ∣ (mOrd - k) := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have hmul : σ ^ k * σ ^ (mOrd - k) = σ ^ k * 1 := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hkm), mul_one, hσ_pow]
    exact mul_left_cancel hmul
  have hord_le_diff : orderOf σ ≤ mOrd - k := Nat.le_of_dvd (Nat.sub_pos_of_lt hkm) hdvd
  have hk_zero : k = 0 := by omega
  have hdiff_eq : mOrd = orderOf σ := by omega
  subst hk_zero
  rw [hdiff_eq] at heq
  set g := orderOf σ
  let C₁ := Finset.univ.filter fun u : Fin n ↦ Equiv.Perm.SameCycle σ i₀ u
  let C₂ := Finset.univ.filter fun v : Fin n ↦ Equiv.Perm.SameCycle σ j₀ v
  have hsum_zero : ∑ u ∈ C₁, ∑ v ∈ C₂, (M ^ 0) u v = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
    simp only [C₁, C₂, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    have huv : u ≠ v := fun h ↦ hnot_same (hu.trans (h ▸ hv.symm))
    simp [huv]
  have hsum_g : ∑ u ∈ C₁, ∑ v ∈ C₂, (M ^ g) u v = (g : R) := by
    have hterm : ∀ u ∈ C₁, ∀ v ∈ C₂,
        (M ^ g) u v = ∑ t ∈ Finset.range g,
          if (σ ^ t) u = i₀ ∧ (σ ^ (g - 1 - t)) j₀ = v then (1 : R) else 0 := by
      intro u hu v hv
      simp only [C₁, C₂, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      rw [hM_pow g, Matrix.add_apply]
      have hP0 : (P ^ g) u v = 0 := by
        rw [hP_pow g]
        simp only [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
          Option.mem_def, Option.some.injEq]
        have hne : (σ ^ g) u ≠ v := fun h ↦ by
          have hsc : Equiv.Perm.SameCycle σ u v := ⟨(g : ℤ), by simpa using h⟩
          exact hnot_same (hu.trans (hsc.trans hv.symm))
        simp [hne]
      rw [hP0, zero_add, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hP_pow t, hP_pow (g - 1 - t)]
      simp only [E, Matrix.mul_apply, Matrix.single, Matrix.of_apply, Equiv.Perm.permMatrix,
        Equiv.toPEquiv_apply, PEquiv.toMatrix_apply, Option.mem_def, Option.some.injEq]
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single i₀]
        · split_ifs <;> simp_all
        · intro y _ hy
          simp [Ne.symm hy]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x _ hx
        rw [Finset.sum_eq_zero, zero_mul]
        intro y _
        simp [Ne.symm hx]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    calc
      ∑ u ∈ C₁, ∑ v ∈ C₂, (M ^ g) u v
          = ∑ u ∈ C₁, ∑ v ∈ C₂, ∑ t ∈ Finset.range g,
              if (σ ^ t) u = i₀ ∧ (σ ^ (g - 1 - t)) j₀ = v then (1 : R) else 0 :=
            Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ hterm u hu v hv
      _ = ∑ u ∈ C₁, ∑ t ∈ Finset.range g, ∑ v ∈ C₂,
            if (σ ^ t) u = i₀ ∧ (σ ^ (g - 1 - t)) j₀ = v then (1 : R) else 0 :=
            Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
      _ = ∑ t ∈ Finset.range g, ∑ u ∈ C₁, ∑ v ∈ C₂,
            if (σ ^ t) u = i₀ ∧ (σ ^ (g - 1 - t)) j₀ = v then (1 : R) else 0 :=
            Finset.sum_comm
      _ = ∑ t ∈ Finset.range g, (1 : R) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            let u₀ : Fin n := (σ⁻¹ ^ t) i₀
            let v₀ : Fin n := (σ ^ (g - 1 - t)) j₀
            have hu₀_eq : (σ ^ t) u₀ = i₀ := by
              dsimp only [u₀]
              induction t with
              | zero => simp
              | succ t iht =>
                rw [pow_succ, pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
                have hinv_self : σ (σ⁻¹ ((σ⁻¹ ^ t) i₀)) = (σ⁻¹ ^ t) i₀ := by
                  change (σ * σ⁻¹) ((σ⁻¹ ^ t) i₀) = (σ⁻¹ ^ t) i₀
                  rw [mul_inv_cancel, Equiv.Perm.one_apply]
                rw [hinv_self]
                exact iht (Finset.mem_range.mpr (by
                  have ht1 := Finset.mem_range.mp ‹t + 1 ∈ Finset.range g›
                  omega))
            have hu₀_mem : u₀ ∈ C₁ := by
              simp only [C₁, Finset.mem_filter, Finset.mem_univ, true_and]
              exact Equiv.Perm.SameCycle.symm ⟨(t : ℤ), by simpa using hu₀_eq⟩
            have hv₀_mem : v₀ ∈ C₂ := by
              simp only [C₂, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨(g - 1 - t : ℕ), rfl⟩
            rw [Finset.sum_eq_single u₀]
            · rw [Finset.sum_eq_single v₀]
              · simp [hu₀_eq, v₀]
              · intro v _ hv
                simp [v₀, Ne.symm hv]
              · intro hm; exact absurd hv₀_mem hm
            · intro u _ hu
              refine Finset.sum_eq_zero fun v _ ↦ ?_
              have hne_u : (σ ^ t) u ≠ i₀ := by
                intro h
                apply hu
                apply (σ ^ t).injective
                exact h.trans hu₀_eq.symm
              simp [hne_u]
            · intro hm; exact absurd hu₀_mem hm
      _ = (g : R) := by simp
  rw [heq] at hsum_zero
  rw [hsum_zero] at hsum_g
  exact hchar g (orderOf_pos σ).ne' hsum_g.symm

private lemma exists_matrix_order_gt_of_charPos (R : Type*) [Semiring R] [Nontrivial R] [Finite R]
    (hchar : ∃ m : ℕ, 0 < m ∧ (m : R) = 0)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ M : Matrix (Fin n) (Fin n) R, landauFunction n < elemOrder M := by
  classical
  let m₀ := Nat.find hchar
  have hm₀_pos : 0 < m₀ := (Nat.find_spec hchar).1
  have hm₀_zero : (m₀ : R) = 0 := (Nat.find_spec hchar).2
  have hm₀_ge2 : 2 ≤ m₀ := by
    by_contra hlt
    have hm1 : m₀ = 1 := by omega
    rw [hm1, Nat.cast_one] at hm₀_zero
    exact one_ne_zero hm₀_zero
  let negR : R → R := fun x ↦ ((m₀ - 1 : ℕ) : R) * x
  let subR : R → R → R := fun x y ↦ x + negR y
  have hneg_add : ∀ x : R, negR x + x = 0 := fun x ↦ by
    dsimp only [negR]
    have h1 : ((m₀ - 1 : ℕ) : R) * x + x = (((m₀ - 1 + 1 : ℕ) : R)) * x := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [h1, Nat.sub_add_cancel (by omega), hm₀_zero, zero_mul]
  have hadd_neg : ∀ x : R, x + negR x = 0 := fun x ↦ by rw [add_comm, hneg_add]
  have hneg_neg : ∀ x : R, negR (negR x) = x := fun x ↦ by
    calc
      negR (negR x) = negR (negR x) + (x + negR x) := by rw [hadd_neg, add_zero]
      _ = (negR (negR x) + negR x) + x := by ac_rfl
      _ = x := by rw [hneg_add, zero_add]
  have hneg_mul_left : ∀ x y : R, negR x * y = negR (x * y) := fun x y ↦ by
    dsimp only [negR]
    rw [mul_assoc]
  have hneg_mul_right : ∀ x y : R, x * negR y = negR (x * y) := fun x y ↦ by
    calc
      x * negR y = x * negR y + (x * y + negR (x * y)) := by rw [hadd_neg, add_zero]
      _ = x * (negR y + y) + negR (x * y) := by rw [← add_assoc, ← mul_add]
      _ = negR (x * y) := by rw [hneg_add, mul_zero, zero_add]
  have hneg_add_dist : ∀ x y : R, negR (x + y) = negR x + negR y := fun x y ↦ by
    dsimp only [negR]
    exact mul_add _ x y
  let p := m₀.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_dvd : p ∣ m₀ := Nat.minFac_dvd m₀
  let cp : RingCon R :=
    { r := fun x y ↦ ∃ q : R, subR x y = (p : R) * q
      iseqv :=
        { refl := fun x ↦ ⟨0, by dsimp only [subR]; rw [hadd_neg, mul_zero]⟩
          symm := by
            rintro x y ⟨q, hq⟩
            refine ⟨negR q, ?_⟩
            calc
              subR y x = y + negR x := rfl
              _ = negR (x + negR y) := by rw [hneg_add_dist, hneg_neg, add_comm]
              _ = negR (subR x y) := rfl
              _ = negR ((p : R) * q) := by rw [hq]
              _ = (p : R) * negR q := (hneg_mul_right _ _).symm
          trans := by
            rintro x y z ⟨q₁, h₁⟩ ⟨q₂, h₂⟩
            refine ⟨q₁ + q₂, ?_⟩
            calc
              subR x z = x + (negR y + y) + negR z := by rw [hneg_add, add_zero]
              _ = subR x y + subR y z := by dsimp only [subR]; ac_rfl
              _ = (p : R) * q₁ + (p : R) * q₂ := by rw [h₁, h₂]
              _ = (p : R) * (q₁ + q₂) := (mul_add _ _ _).symm }
      add' := by
        rintro w x y z ⟨q₁, h₁⟩ ⟨q₂, h₂⟩
        refine ⟨q₁ + q₂, ?_⟩
        calc
          subR (w + y) (x + z) = (w + y) + (negR x + negR z) := by
            dsimp only [subR]; rw [hneg_add_dist]
          _ = subR w x + subR y z := by dsimp only [subR]; ac_rfl
          _ = (p : R) * q₁ + (p : R) * q₂ := by rw [h₁, h₂]
          _ = (p : R) * (q₁ + q₂) := (mul_add _ _ _).symm
      mul' := by
        rintro w x y z ⟨q₁, h₁⟩ ⟨q₂, h₂⟩
        refine ⟨q₁ * y + x * q₂, ?_⟩
        have hp_comm : ∀ r : R, r * (p : R) = (p : R) * r :=
          fun r ↦ (Nat.cast_commute p r).symm
        calc
          subR (w * y) (x * z) = w * y + (negR (x * y) + x * y) + negR (x * z) := by
            dsimp only [subR]; rw [hneg_add, add_zero]
          _ = subR w x * y + x * subR y z := by
            dsimp only [subR]; rw [add_mul, mul_add, hneg_mul_left, hneg_mul_right]; ac_rfl
          _ = ((p : R) * q₁) * y + x * ((p : R) * q₂) := by rw [h₁, h₂]
          _ = (p : R) * (q₁ * y) + (x * (p : R)) * q₂ := by simp [mul_assoc]
          _ = (p : R) * (q₁ * y) + ((p : R) * x) * q₂ := by rw [hp_comm x]
          _ = (p : R) * (q₁ * y + x * q₂) := by simp [mul_add, mul_assoc] }
  have hquot_nontriv : Nontrivial cp.Quotient := by
    refine ⟨⟨(1 : R), (0 : R), fun h ↦ ?_⟩⟩
    rw [RingCon.eq] at h
    rcases h with ⟨q, hq⟩
    have h1 : (1 : R) = (p : R) * q := by
      dsimp only [subR, negR] at hq
      simpa using hq
    have hdiv_pos : 0 < m₀ / p := Nat.div_pos (Nat.le_of_dvd hm₀_pos hp_dvd) hp_prime.pos
    have hdiv_lt : m₀ / p < m₀ := Nat.div_lt_self hm₀_pos hp_prime.one_lt
    have hdiv_zero : ((m₀ / p : ℕ) : R) = 0 := by
      calc
        ((m₀ / p : ℕ) : R) = ((m₀ / p : ℕ) : R) * 1 := (mul_one _).symm
        _ = ((m₀ / p : ℕ) : R) * ((p : R) * q) := by rw [h1]
        _ = (((m₀ / p) * p : ℕ) : R) * q := by rw [← mul_assoc, ← Nat.cast_mul]
        _ = (m₀ : R) * q := by rw [Nat.div_mul_cancel hp_dvd]
        _ = 0 := by rw [hm₀_zero, zero_mul]
    exact Nat.find_min hchar hdiv_lt ⟨hdiv_pos, hdiv_zero⟩
  let negQ : cp.Quotient → cp.Quotient :=
    Quotient.map' negR fun x y ⟨q, hq⟩ ↦ ⟨negR q, by
      calc
        subR (negR x) (negR y) = negR (subR x y) := by
          dsimp only [subR]; rw [hneg_add_dist]
        _ = negR ((p : R) * q) := by rw [hq]
        _ = (p : R) * negR q := (hneg_mul_right _ _).symm⟩
  let _ : Neg cp.Quotient := ⟨negQ⟩
  let Qring : Ring cp.Quotient :=
    { neg := negQ
      sub := fun a b ↦ a + negQ b
      sub_eq_add_neg := fun _ _ ↦ rfl
      neg_add_cancel := fun x ↦ Quotient.inductionOn' x fun r ↦ by
        change ((negR r + r : R) : cp.Quotient) = 0
        rw [hneg_add]
        rfl
      zsmul := zsmulRec
      zsmul_zero' := fun _ ↦ rfl
      zsmul_succ' := fun _ _ ↦ rfl
      zsmul_neg' := fun _ _ ↦ rfl }
  let _ : Ring cp.Quotient := Qring
  have hp_quot : (p : cp.Quotient) = 0 := by
    change ((p : R) : cp.Quotient) = ((0 : R) : cp.Quotient)
    rw [RingCon.eq]
    refine ⟨1, ?_⟩
    dsimp only [subR, negR]
    simp
  have : CharP cp.Quotient p := by
    refine ⟨fun m ↦ ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩⟩
    · by_contra hndvd
      have hcop : Nat.Coprime p m := hp_prime.coprime_iff_not_dvd.mpr hndvd
      let f : Fin p → Fin p := fun a ↦ ⟨(a.1 * m) % p, Nat.mod_lt _ hp_prime.pos⟩
      have hfinj : Function.Injective f := by
        intro a₁ a₂ hfeq
        have hmod_eq : (a₁.1 * m) % p = (a₂.1 * m) % p := congrArg Fin.val hfeq
        rcases lt_trichotomy a₁.1 a₂.1 with hlt | heq | hgt
        · have hdvd_sub : p ∣ (a₂.1 - a₁.1) * m := by
            rw [Nat.mul_sub_right_distrib]
            exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right m (le_of_lt hlt))).mp hmod_eq
          rcases hp_prime.dvd_mul.mp hdvd_sub with h1 | h2
          · exact absurd (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) h1) (by omega)
          · exact absurd h2 hndvd
        · exact Fin.ext heq
        · have hdvd_sub : p ∣ (a₁.1 - a₂.1) * m := by
            rw [Nat.mul_sub_right_distrib]
            exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right m (le_of_lt hgt))).mp hmod_eq.symm
          rcases hp_prime.dvd_mul.mp hdvd_sub with h1 | h2
          · exact absurd (Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) h1) (by omega)
          · exact absurd h2 hndvd
      have hfsurj : Function.Surjective f := (Finite.injective_iff_bijective.mp hfinj).2
      obtain ⟨a, ha⟩ := hfsurj ⟨1, hp_prime.one_lt⟩
      have ha_mod : (a.1 * m) % p = 1 := congrArg Fin.val ha
      have h1_zero : (1 : cp.Quotient) = 0 := by
        have hmod := Nat.div_add_mod (a.1 * m) p
        have hcast : ((a.1 * m : ℕ) : cp.Quotient) = 0 := by
          rw [Nat.cast_mul, hm, mul_zero]
        rw [← hmod, Nat.cast_add, Nat.cast_mul, hp_quot, zero_mul, zero_add, ha_mod,
          Nat.cast_one] at hcast
        exact hcast
      exact zero_ne_one h1_zero.symm
    · rcases hm with ⟨k, rfl⟩
      rw [Nat.cast_mul, hp_quot, zero_mul]
  let ι : ZMod p →+* cp.Quotient := ZMod.castHom (dvd_refl p) cp.Quotient
  have hι_inj : Function.Injective ι := RingHom.injective ι
  have hfinrank : Module.finrank (ZMod p) (GaloisField p n) = n := GaloisField.finrank p (by omega)
  have hcardK : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  have : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
  have hcard_units : Nat.card (GaloisField p n)ˣ = p ^ n - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcardK]
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField p n)ˣ)
  have hu_ord : orderOf u = p ^ n - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, hcard_units]
  let α : GaloisField p n := (u : GaloisField p n)
  let b0 := Module.finBasis (ZMod p) (GaloisField p n)
  let b : Module.Basis (Fin n) (ZMod p) (GaloisField p n) := b0.reindex (finCongr hfinrank)
  let M₀ : Matrix (Fin n) (Fin n) (ZMod p) :=
    LinearMap.toMatrix b b (LinearMap.mulLeft (ZMod p) α)
  have hM₀_pow : ∀ k : ℕ, M₀ ^ k =
      LinearMap.toMatrix b b (LinearMap.mulLeft (ZMod p) (α ^ k)) := by
    intro k
    induction k with
    | zero => simp [M₀]
    | succ k ih =>
      rw [pow_succ, ih, ← LinearMap.toMatrix_mul]
      congr 1
      ext x
      simp [pow_succ]
  have hM₀_ord : elemOrder M₀ = p ^ n - 1 := by
    rw [← hu_ord]
    have heq_iff : ∀ k m : ℕ, M₀ ^ k = M₀ ^ m ↔ u ^ k = u ^ m := by
      intro k m
      rw [hM₀_pow k, hM₀_pow m]
      constructor
      · intro h
        have hlin : LinearMap.mulLeft (ZMod p) (α ^ k) = LinearMap.mulLeft (ZMod p) (α ^ m) :=
          (LinearMap.toMatrix b b).injective h
        have hval : ((u ^ k : (GaloisField p n)ˣ) : GaloisField p n) =
            ((u ^ m : (GaloisField p n)ˣ) : GaloisField p n) := by
          simpa [α] using LinearMap.congr_fun hlin (1 : GaloisField p n)
        exact Units.val_injective hval
      · intro h
        have hval : α ^ k = α ^ m := by
          dsimp only [α]
          rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, h]
        rw [hval]
    refine le_antisymm ?_ ?_
    · have h0 : M₀ ^ 0 = M₀ ^ orderOf u :=
        (heq_iff 0 (orderOf u)).mpr (by rw [pow_zero, pow_orderOf_eq_one])
      rw [pow_zero] at h0
      exact elemOrder_le_of_pow_eq (orderOf_pos u) (orderOf_pos u) h0
    · obtain ⟨k, hkm, heq⟩ := elemOrder_spec M₀
      have hu_eq : u ^ k = u ^ elemOrder M₀ := (heq_iff k _).mp heq
      have hdvd : orderOf u ∣ (elemOrder M₀ - k) := by
        rw [orderOf_dvd_iff_pow_eq_one]
        have hmul : u ^ k * u ^ (elemOrder M₀ - k) = u ^ k * 1 := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hkm), mul_one, hu_eq]
        exact mul_left_cancel hmul
      exact le_trans (Nat.le_of_dvd (Nat.sub_pos_of_lt hkm) hdvd) (Nat.sub_le _ _)
  let M : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ (ZMod.val (M₀ i j) : R)
  have hmap_M : M.map cp.mk' = M₀.map ι := by
    ext i j
    simp only [M, Matrix.map_apply, Matrix.of_apply, ι, ZMod.castHom_apply, ZMod.cast_eq_val]
    rfl
  have hM_ord_ge : elemOrder M₀ ≤ elemOrder M := by
    obtain ⟨k, hkm, heq⟩ := elemOrder_spec M
    have hmap_pow : ∀ t : ℕ, (M ^ t).map cp.mk' = (M₀ ^ t).map ι := by
      intro t
      induction t with
      | zero =>
        ext i j
        simp [Matrix.one_apply, apply_ite]
      | succ t ih =>
        rw [pow_succ, ← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply,
          RingHom.mapMatrix_apply, ih, hmap_M, ← RingHom.mapMatrix_apply,
          ← RingHom.mapMatrix_apply, ← map_mul, ← pow_succ, RingHom.mapMatrix_apply]
    have hpow_eq0 : M₀ ^ k = M₀ ^ elemOrder M := by
      have h1 := congrArg (Matrix.map · cp.mk') heq
      rw [hmap_pow k, hmap_pow (elemOrder M)] at h1
      ext i j
      exact hι_inj (congrFun (congrFun h1 i) j)
    exact elemOrder_le_of_pow_eq (elemOrder_pos M) hkm hpow_eq0
  have h2pow_le : 2 ^ n - 1 ≤ p ^ n - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_left hp_prime.two_le n) 1
  obtain ⟨σ, hσ⟩ := exists_perm_orderOf_eq_landauFunction n
  refine ⟨M, ?_⟩
  rw [← hσ]
  have hlt2 := orderOf_perm_lt_two_pow hn σ
  omega

private lemma permMatrix_pow (R : Type*) [Semiring R] {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (k : ℕ) :
    (σ.permMatrix R) ^ k = (σ ^ k).permMatrix R := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, ← Matrix.permMatrix_mul]
    have hcomm : σ * σ ^ k = σ ^ k * σ := (pow_succ' σ k).symm.trans (pow_succ σ k)
    rw [hcomm]

private lemma permMatrix_injective (R : Type*) [Semiring R] [Nontrivial R] {m : ℕ} :
    Function.Injective (fun σ : Equiv.Perm (Fin m) ↦ σ.permMatrix R) := by
  intro τ₁ τ₂ h
  refine Equiv.Perm.ext fun x ↦ ?_
  have hx := congrFun (congrFun h x) (τ₁ x)
  simp only [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
    Option.mem_def, Option.some.injEq, ↓reduceIte] at hx
  split_ifs at hx with heq
  · exact heq.symm
  · exact absurd hx one_ne_zero

private lemma elemOrder_permMatrix (R : Type*) [Semiring R] [Nontrivial R] {m : ℕ}
    (σ : Equiv.Perm (Fin m)) :
    elemOrder (σ.permMatrix R) = orderOf σ := by
  set M := σ.permMatrix R
  have hmem : orderOf σ ∈ { t : ℕ | 0 < t ∧ ∃ k < t, M ^ k = M ^ t } := by
    refine ⟨orderOf_pos σ, 0, orderOf_pos σ, ?_⟩
    rw [pow_zero, permMatrix_pow, pow_orderOf_eq_one]
    simp
  have hle : elemOrder M ≤ orderOf σ := Nat.sInf_le hmem
  obtain ⟨_, k, hkm, heq⟩ := Nat.sInf_mem ⟨orderOf σ, hmem⟩
  change k < elemOrder M at hkm
  change M ^ k = M ^ elemOrder M at heq
  rw [permMatrix_pow, permMatrix_pow] at heq
  have hσ_pow : σ ^ k = σ ^ elemOrder M := permMatrix_injective R heq
  have hdvd : orderOf σ ∣ (elemOrder M - k) := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have hmul : σ ^ k * σ ^ (elemOrder M - k) = σ ^ k * 1 := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hkm), mul_one, hσ_pow]
    exact mul_left_cancel hmul
  have hge : orderOf σ ≤ elemOrder M - k := Nat.le_of_dvd (Nat.sub_pos_of_lt hkm) hdvd
  omega

/-- Every matrix `M` spans a finite subset of `centerPolySubsemiring R M` of cardinality equal
to `elemOrder M`, given by the powers `M ^ k` for `k < elemOrder M`. -/
theorem exists_finset_card_eq_elemOrder_centerPoly (R : Type*) [Semiring R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) :
    ∃ S : Finset (centerPolySubsemiring R M), S.card = elemOrder M := by
  classical
  let f : ℕ → centerPolySubsemiring R M :=
    fun k ↦ ⟨M ^ k, pow_mem_centerPolySubsemiring R M k⟩
  have hinj : Set.InjOn f (Finset.range (elemOrder M)) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact pow_injOn_Iio_elemOrder M hi hj (congrArg Subtype.val hij)
  refine ⟨(Finset.range (elemOrder M)).image f, ?_⟩
  rw [Finset.card_image_of_injOn hinj, Finset.card_range]

/-- Over a finite semiring `R`, the order of a matrix `M` is bounded above by the cardinality of
the polynomial subsemiring `centerPolySubsemiring R M`. -/
theorem elemOrder_le_card_centerPoly (R : Type*) [Semiring R] [Finite R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) :
    elemOrder M ≤ Nat.card (centerPolySubsemiring R M) := by
  classical
  cases nonempty_fintype R
  obtain ⟨S, hS⟩ := exists_finset_card_eq_elemOrder_centerPoly R M
  rw [← hS, Nat.card_eq_fintype_card]
  exact Finset.card_le_univ S

/-- **Existence of matrices with order at least Landau's function**: for every `m : ℕ` and any
nontrivial semiring `R`, there exists `M : Matrix (Fin m) (Fin m) R` such that
`landauFunction m ≤ elemOrder M`. -/
theorem exists_matrix_order_ge_landau (R : Type*) [Semiring R] [Nontrivial R] (m : ℕ) :
    ∃ M : Matrix (Fin m) (Fin m) R, landauFunction m ≤ elemOrder M := by
  obtain ⟨σ, hσ⟩ := exists_perm_orderOf_eq_landauFunction m
  refine ⟨σ.permMatrix R, ?_⟩
  rw [elemOrder_permMatrix, hσ]

/-- **Coupled large-order and polynomial-subsemiring cardinality bound**: for every `m : ℕ` and
any nontrivial semiring `R` (finite or infinite), there exists a single
`M : Matrix (Fin m) (Fin m) R` satisfying both `landauFunction m ≤ elemOrder M` and
`landauFunction m ≤ S.card` for some `S : Finset (centerPolySubsemiring R M)`. -/
theorem exists_matrix_order_and_finset_centerPoly_ge_landau
    (R : Type*) [Semiring R] [Nontrivial R] (m : ℕ) :
    ∃ M : Matrix (Fin m) (Fin m) R,
      landauFunction m ≤ elemOrder M ∧
      ∃ S : Finset (centerPolySubsemiring R M), landauFunction m ≤ S.card := by
  obtain ⟨M, hM⟩ := exists_matrix_order_ge_landau R m
  obtain ⟨S, hS⟩ := exists_finset_card_eq_elemOrder_centerPoly R M
  exact ⟨M, hM, S, by rw [hS]; exact hM⟩

/-- **Finite subset of `C_R[M]` of cardinality at least `g(m)`**: for every `m : ℕ` and any
nontrivial semiring `R` (finite or infinite), there exist `M : Matrix (Fin m) (Fin m) R` and
`S : Finset (centerPolySubsemiring R M)` with `landauFunction m ≤ S.card`. -/
theorem exists_matrix_finset_centerPoly_ge_landau (R : Type*) [Semiring R] [Nontrivial R]
    (m : ℕ) :
    ∃ (M : Matrix (Fin m) (Fin m) R) (S : Finset (centerPolySubsemiring R M)),
      landauFunction m ≤ S.card := by
  obtain ⟨M, _, S, hS⟩ := exists_matrix_order_and_finset_centerPoly_ge_landau R m
  exact ⟨M, S, hS⟩

/-- **Coupled large-order and cardinality bound over finite semirings**: for every `m : ℕ` and
any finite nontrivial semiring `R`, there exists `M : Matrix (Fin m) (Fin m) R` satisfying both
`landauFunction m ≤ elemOrder M` and
`landauFunction m ≤ Nat.card (centerPolySubsemiring R M)`. -/
theorem exists_matrix_order_and_card_centerPoly_ge_landau
    (R : Type*) [Semiring R] [Nontrivial R] [Finite R] (m : ℕ) :
    ∃ M : Matrix (Fin m) (Fin m) R,
      landauFunction m ≤ elemOrder M ∧
      landauFunction m ≤ Nat.card (centerPolySubsemiring R M) := by
  obtain ⟨M, hM⟩ := exists_matrix_order_ge_landau R m
  exact ⟨M, hM, le_trans hM (elemOrder_le_card_centerPoly R M)⟩

/-- **Cardinality of `C_R[M]` is at least `g(m)`**: for every `m : ℕ` and any finite nontrivial
semiring `R`, there exists `M : Matrix (Fin m) (Fin m) R` such that
`landauFunction m ≤ Nat.card (centerPolySubsemiring R M)`. -/
theorem exists_matrix_card_centerPoly_ge_landau (R : Type*) [Semiring R] [Nontrivial R] [Finite R]
    (m : ℕ) :
    ∃ M : Matrix (Fin m) (Fin m) R,
      landauFunction m ≤ Nat.card (centerPolySubsemiring R M) := by
  obtain ⟨M, _, hM⟩ := exists_matrix_order_and_card_centerPoly_ge_landau R m
  exact ⟨M, hM⟩

/-- **Existence of large-order matrices**: for every `1 ≤ n` and any finite nontrivial semiring
`R`, there exists `M : Matrix (Fin n) (Fin n) R` whose order is strictly larger than Landau's
function `g(n)`. -/
theorem exists_matrix_order_gt_landau (R : Type*) [Semiring R] [Nontrivial R] [Finite R]
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ M : Matrix (Fin n) (Fin n) R, landauFunction n < elemOrder M := by
  obtain ⟨σ, hσ⟩ := exists_perm_orderOf_eq_landauFunction n
  by_cases hcyc : landauFunction n ≤ n
  · exact ⟨nilpotentShiftMatrix R n, lt_of_le_of_lt hcyc (elemOrder_nilpotentShiftMatrix hn)⟩
  · push Not at hcyc
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      subst hn1
      have h1 : orderOf σ = 1 := by simp [Subsingleton.elim σ 1]
      rw [h1] at hσ
      omega
    by_cases hfix : ∃ i₀ : Fin n, σ i₀ = i₀
    · rcases hfix with ⟨i₀, hi₀⟩
      refine ⟨Matrix.of fun u v : Fin n ↦ if u = i₀ then (0 : R) else (σ.permMatrix R) u v, ?_⟩
      rw [← hσ]
      exact exists_matrix_order_gt_of_fixed_point R σ i₀ hi₀
    · push Not at hfix
      by_cases hchar : ∀ m : ℕ, m ≠ 0 → (m : R) ≠ 0
      · have h0 : Fin n := ⟨0, by omega⟩
        have hnot_same : ∃ j₀ : Fin n, ¬ Equiv.Perm.SameCycle σ h0 j₀ := by
          by_contra hall
          push Not at hall
          have hcyc_h0 : σ.IsCycle := ⟨h0, hfix h0, fun x _ ↦ hall x⟩
          have hle_n : orderOf σ ≤ n := by
            rw [hcyc_h0.orderOf]
            exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
          omega
        rcases hnot_same with ⟨j₀, hj₀⟩
        refine ⟨σ.permMatrix R + Matrix.single h0 j₀ 1, ?_⟩
        rw [← hσ]
        exact exists_matrix_order_gt_of_charZero R hchar σ h0 j₀ hj₀
      · push Not at hchar
        rcases hchar with ⟨m, hm_ne, hm_zero⟩
        exact exists_matrix_order_gt_of_charPos R ⟨m, Nat.pos_of_ne_zero hm_ne, hm_zero⟩ hn2

/-- **Coupled strict large-order and cardinality bound**: for `1 ≤ n` and any finite nontrivial
semiring `R`, there exists `M : Matrix (Fin n) (Fin n) R` satisfying both
`landauFunction n < elemOrder M` and
`landauFunction n < Nat.card (centerPolySubsemiring R M)`. -/
theorem exists_matrix_order_and_card_centerPoly_gt_landau
    (R : Type*) [Semiring R] [Nontrivial R] [Finite R] {n : ℕ} (hn : 1 ≤ n) :
    ∃ M : Matrix (Fin n) (Fin n) R,
      landauFunction n < elemOrder M ∧
      landauFunction n < Nat.card (centerPolySubsemiring R M) := by
  obtain ⟨M, hM⟩ := exists_matrix_order_gt_landau R hn
  exact ⟨M, hM, lt_of_lt_of_le hM (elemOrder_le_card_centerPoly R M)⟩

/-- **Cardinality of `C_R[M]` exceeds `g(n)`**: for `1 ≤ n` and any finite nontrivial semiring `R`,
there exists `M : Matrix (Fin n) (Fin n) R` such that
`landauFunction n < Nat.card (centerPolySubsemiring R M)`. -/
theorem exists_matrix_card_centerPoly_gt_landau (R : Type*) [Semiring R] [Nontrivial R] [Finite R]
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ M : Matrix (Fin n) (Fin n) R,
      landauFunction n < Nat.card (centerPolySubsemiring R M) := by
  obtain ⟨M, _, hM⟩ := exists_matrix_order_and_card_centerPoly_gt_landau R hn
  exact ⟨M, hM⟩

/-- **Boundary equality at `m = 0`**: for `m = 0` and any semiring `R`, every `0 × 0` matrix `M`
has `elemOrder M = 1 = landauFunction 0` (so `m = 0` gives equality rather than strict
inequality). -/
theorem matrix_order_eq_landau_zero (R : Type*) [Semiring R] (M : Matrix (Fin 0) (Fin 0) R) :
    elemOrder M = landauFunction 0 ∧ ¬ landauFunction 0 < elemOrder M := by
  have hord : elemOrder M = 1 := by
    refine le_antisymm ?_ (elemOrder_pos M)
    exact elemOrder_le_of_pow_eq (m := 1) (k := 0) (by decide) (by decide) (Subsingleton.elim _ _)
  have hg0 : landauFunction 0 = 1 := by
    rw [landauFunction_def]
    have hset : Set.range (fun σ : Equiv.Perm (Fin 0) ↦ orderOf σ) = {1} := by
      ext m
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨σ, rfl⟩
        simp [Subsingleton.elim σ 1]
      · rintro rfl
        exact ⟨1, orderOf_one⟩
    rw [hset, csSup_singleton]
  omega

end LargeOrderMatrix

end Papers.arxiv_2505_00664
