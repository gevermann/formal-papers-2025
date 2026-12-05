module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge A. Guccione, Juan J. Guccione,
   Christian Valqui, "Cohomology of linear cycle sets when the adjoint group is finite abelian",
   arXiv:2506.12341, https://arxiv.org/abs/2506.12341, DOI:
   https://doi.org/10.1016/j.jalgebra.2026.05.001. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12341.CyclicTrivialBridge

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Socle Extensions of Trivial Cyclic Prime-Power Cycle Sets (Sections 4.1 and 4.2)

Classification of admissible extension actions $\blackdiamond$ (with $\Yleft = 0$) and explicit
computation of $\mathrm{Ho}^2_{\blackdiamond}(H, I)$ (group isomorphisms, complete irredundant
families of $2$-cocycle representatives $(\alpha_\gamma, -f_{\mathfrak{f}_0})$, and closed-form
action and cocycle evaluations) for $H = \mathrm{TrivialLeftBrace}(\mathbb{Z}/p^\eta\mathbb{Z})$
and $I = \mathbb{Z}/p^r\mathbb{Z}$ in the regimes:
- **Section 4.1**: $r \le \eta$ when $p \ne 2$, and $r \le \min(2, \eta)$ when $p = 2$.
- **Section 4.2**: $\eta < r$ when $p \ne 2$, and $(\eta, r) = (1, 2)$ when $p = 2$.

## Main declarations

- **Shared prime-power helpers**:
  `two_le_prime_pow`, `zmod_prime_pow_eq_zero_of_le`, `int_not_dvd_natCast`, `int_not_dvd_one`,
  `exists_inv_zmod_prime_pow`, `cyclicTrivialEnd_pow_from_hbd`.
- **Section 4.1 (`r ≤ η`, `p = 2 → r ≤ 2`)**:
  `exists_unique_action_prime_pow_le`, `cohomologyH2PrimePowLeZeroEquiv`,
  `prime_pow_le_zero_spec`, `cohomologyH2PrimePowLeNeZeroEquiv`,
  `prime_pow_le_ne_zero_spec`, `prime_pow_extensions_le`.
- **Section 4.2 (`p ≠ 2 → η < r`, `p = 2 → η = 1 ∧ r = 2`)**:
  `exists_unique_action_prime_pow_gt`, `cohomologyH2PrimePowGtZeroEquiv`,
  `prime_pow_gt_zero_spec`, `cohomologyH2PrimePowGtOddGeEquiv`,
  `prime_pow_gt_odd_ge_spec`, `cohomologyH2PrimePowGtTwoEquiv`,
  `prime_pow_gt_two_spec`, `cohomologyH2PrimePowGtLtEquiv`, `prime_pow_gt_lt_spec`,
  `prime_pow_extensions_gt`.

## Source correspondence

From `Coh_Linear_Cycle_Sets_Adjoint_Group_Finite_Abelian_21-09-25.tex`:
- Section 4.1, unlabelled Proposition (lines 1620–1649):
  `exists_unique_action_prime_pow_le`, `cohomologyH2PrimePowLeZeroEquiv`,
  `prime_pow_le_zero_spec`, `cohomologyH2PrimePowLeNeZeroEquiv`,
  `prime_pow_le_ne_zero_spec`, `prime_pow_extensions_le`.
- Section 4.2, Proposition `\label{prop 4.10}` (lines 1651–1732):
  `exists_unique_action_prime_pow_gt`,
  `cohomologyH2PrimePowGtZeroEquiv`, `prime_pow_gt_zero_spec`,
  `cohomologyH2PrimePowGtOddGeEquiv`, `prime_pow_gt_odd_ge_spec`,
  `cohomologyH2PrimePowGtTwoEquiv`, `prime_pow_gt_two_spec`,
  `cohomologyH2PrimePowGtLtEquiv`, `prime_pow_gt_lt_spec`, `prime_pow_extensions_gt`.

## Formalization Notes

- **Section 4 convention `\mathds{N} = {1, 2, ...}`**: $\eta, r \in \mathds{N}$ denote positive
  integers (`1 ≤ η`, `1 ≤ r`).
- **Section 4.2, `\label{caso p=2,...}` (line 1669)**: for $p = 2$, $(\eta, r) = (1, 2)$, $k = 1$,
  $f_{\mathfrak{f}_0}(h, h') = \mathfrak{f}_0 h h'$ holds on canonical representatives
  $0 \le h, h' < 2$ (`h.toAdd.val`, `h'.toAdd.val` in `prime_pow_gt_two_spec`), whereas at the
  non-canonical integer $h = 2$, $\sum_{j<2} 3^j \cdot 1 \cdot 1 = 0 \ne 2$ in $\mathbb{Z}_4$
  (`exists_counterexample_prop410_two_h_ge_two`).
-/

public section

namespace Papers.arxiv_2506_12341

/-! ### 1. Shared prime-power endomorphism and divisibility helpers -/

section SharedPrimePowHelpers

/-- For prime `p` and `1 ≤ η`, `2 ≤ p ^ η`. -/
theorem two_le_prime_pow {p η : ℕ} (hp : p.Prime) (hη : 1 ≤ η) : 2 ≤ p ^ η :=
  (show 2 ≤ p ^ 1 by simpa using hp.two_le).trans (Nat.pow_le_pow_right hp.pos hη)

/-- When `r ≤ η`, `(p : ZMod (p ^ r)) ^ η = 0`. -/
theorem zmod_prime_pow_eq_zero_of_le {p r η : ℕ} (hrη : r ≤ η) :
    (p : ZMod (p ^ r)) ^ η = 0 := by
  rw [← Nat.cast_pow]; exact (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p hrη)

/-- Lifting non-divisibility `¬ p ∣ s` from `ℕ` to `ℤ`. -/
theorem int_not_dvd_natCast {p s : ℕ} (hs : ¬ p ∣ s) : ¬ (p : ℤ) ∣ (s : ℤ) :=
  fun h ↦ hs (Int.natCast_dvd_natCast.mp h)

/-- No prime `p` divides `1` in `ℤ`. -/
theorem int_not_dvd_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 :=
  int_not_dvd_natCast (s := 1) hp.not_dvd_one

/-- Existence of an integer inverse modulo `p ^ r` for any `s` with `¬ p ∣ s`. -/
theorem exists_inv_zmod_prime_pow {p r s : ℕ} (hp : p.Prime) (hs : ¬ p ∣ s) :
    ∃ s' : ℤ, (s' : ZMod (p ^ r)) * (s : ZMod (p ^ r)) = 1 := by
  have hcop_nat : Nat.Coprime s (p ^ r) := (hp.coprime_iff_not_dvd.mpr hs).symm.pow_right r
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hcop_nat
  refine ⟨a, ?_⟩
  have h := congrArg (fun z : ℤ ↦ (z : ZMod (p ^ r))) hab
  push_cast at h
  rw [← Nat.cast_pow, ZMod.natCast_self, mul_zero, add_zero] at h
  exact h

/-- Extracting `a ^ (p ^ η) = 1` from `bd = zmodMulActionBd (p ^ η) (p ^ r) a` (`1 ≤ η`). -/
theorem cyclicTrivialEnd_pow_from_hbd {p η r : ℕ} (hp : p.Prime) (hη : 1 ≤ η)
    {a : ZMod (p ^ r)}
    {bd : TrivialLeftBrace (ZMod (p ^ η)) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hbd : bd = zmodMulActionBd (p ^ η) (p ^ r) a)
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (p ^ η))) (ZMod (p ^ r)) bd 0) :
    a ^ (p ^ η) = 1 := by
  have hd : 2 ≤ p ^ η := two_le_prime_pow hp hη
  have : NeZero (p ^ η) := ⟨by omega⟩
  have hEnd := cyclicTrivialEnd_pow_eq_one hAct
  rw [addMonoidEndZMod_pow_eq_one_iff] at hEnd
  have hval : cyclicTrivialEnd hAct 1 = a := by
    rw [cyclicTrivialEnd_apply, hbd, zmodMulActionBd_apply]
    have h1 : (1 : ZMod (p ^ η)).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [h1, pow_one, mul_one]
  rwa [← hval]

/-- Injectivity of `a ↦ zmodMulActionBd d m a` when `2 ≤ d`. -/
theorem action_eval_at_one {d m : ℕ} (hd : 2 ≤ d) (a₁ a₂ : ZMod m)
    (heq : zmodMulActionBd d m a₁ = zmodMulActionBd d m a₂) : a₁ = a₂ := by
  have : NeZero d := ⟨by omega⟩
  have h1 : (1 : ZMod d).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hpt := congrFun (congrFun heq (TrivialLeftBrace.ofAdd 1)) 1
  simpa [zmodMulActionBd_apply, h1] using hpt

/-- Kernel and range of `cyclicTrivialEnd hAct - 1` when `a - 1 = p ^ e * s` (`e ≤ r`, `¬ p ∣ s`).
-/
theorem sub_one_ker_and_range_primePow {p η r e : ℕ} (hp : p.Prime) (hη : 1 ≤ η) (her : e ≤ r)
    {a : ZMod (p ^ r)} {s : ℤ} (hs : ¬ (p : ℤ) ∣ s)
    (hasub : a - 1 = (p : ZMod (p ^ r)) ^ e * s)
    {bd : TrivialLeftBrace (ZMod (p ^ η)) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hbd : bd = zmodMulActionBd (p ^ η) (p ^ r) a)
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (p ^ η))) (ZMod (p ^ r)) bd 0) :
    ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - e))).range ∧
      ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).range =
        (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - (r - e)))).range := by
  have hd : 2 ≤ p ^ η := two_le_prime_pow hp hη
  have : NeZero (p ^ η) := ⟨by omega⟩
  have ha := cyclicTrivialEnd_pow_from_hbd hp hη hbd hAct
  have hsub := cyclicTrivialEnd_sub_one_eq_mulLeft ha hbd hAct
  rw [hasub] at hsub
  exact ⟨by rw [hsub]; exact ker_mulLeft_primePow_mul hp her hs,
    by rw [hsub, range_mulLeft_primePow_mul hp hs, show r - (r - e) = e by omega]⟩

/-- Range and kernel of `(p ^ η) • 1` on `ZMod (p ^ r)` when `η ≤ r`. -/
theorem nsmul_primePow_range_and_ker {p η r : ℕ} [NeZero p] (hηr : η ≤ r) :
    (((p ^ η) • (1 : AddMonoid.End (ZMod (p ^ r)))) : ZMod (p ^ r) →+ _).range =
        (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - (r - η)))).range ∧
      (((p ^ η) • (1 : AddMonoid.End (ZMod (p ^ r)))) : ZMod (p ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - η))).range := by
  have hd_hom : (((p ^ η) • (1 : AddMonoid.End (ZMod (p ^ r)))) : ZMod (p ^ r) →+ _) =
      AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ η) := by
    rw [nsmul_one_endZMod_eq_mulLeft, Nat.cast_pow]
  exact ⟨by rw [hd_hom, show r - (r - η) = η by omega],
    by rw [hd_hom]; exact ker_mulLeft_primePow hηr⟩

end SharedPrimePowHelpers

/-! ### 2. Section 4.1: `r ≤ η` (`p ≠ 2`) and `r ≤ min 2 η` (`p = 2`) -/

section Section41

/-- Classification of admissible socle actions on `H = TrivialLeftBrace (ZMod (p ^ η))` and
`I = ZMod (p ^ r)` when `1 ≤ r ≤ η` and `p = 2 → r ≤ 2`: there exists a unique `k < p ^ (r - 1)`
such that `h ⬝ y = (1 + p * k) ^ h * y`. -/
theorem exists_unique_action_prime_pow_le {p η r : ℕ} (hp : p.Prime) (hη : 1 ≤ η) (hr : 1 ≤ r)
    (hrη : r ≤ η) (hr2 : p = 2 → r ≤ 2)
    {bd : TrivialLeftBrace (ZMod (p ^ η)) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (p ^ η))) (ZMod (p ^ r)) bd 0) :
    ∃! k : ℕ, k < p ^ (r - 1) ∧
      bd = zmodMulActionBd (p ^ η) (p ^ r) ((1 + p * k : ℕ) : ZMod (p ^ r)) := by
  have hd : 2 ≤ p ^ η := two_le_prime_pow hp hη
  have : NeZero (p ^ η) := ⟨by omega⟩
  let a := (cyclicTrivialActionZModEquiv (p ^ η) (p ^ r)).symm ⟨bd, hAct⟩
  have hbd_a : bd = zmodMulActionBd (p ^ η) (p ^ r) a.1 :=
    (congrArg Subtype.val ((cyclicTrivialActionZModEquiv (p ^ η) (p ^ r)).apply_symm_apply
      ⟨bd, hAct⟩)).symm
  have hmin : min (r - 1) η = r - 1 := min_eq_left (by omega)
  have hex : ∃ k < p ^ (r - 1), a.1 = ((1 + p * k : ℕ) : ZMod (p ^ r)) := by
    by_cases hp2 : p = 2
    · subst hp2
      obtain ⟨k, hk, hEq⟩ := (pow_two_pow_eq_one_iff_le_two_zmod hr (hr2 rfl) a.1).mp a.2
      exact ⟨k, by simpa [hmin] using hk,
        by simpa [hmin, show r - (r - 1) = 1 by omega] using hEq⟩
    · obtain ⟨k, hk, hEq⟩ := (pow_prime_pow_eq_one_iff_odd_zmod hp hp2 hr a.1).mp a.2
      exact ⟨k, by simpa [hmin] using hk,
        by simpa [hmin, show r - (r - 1) = 1 by omega] using hEq⟩
  obtain ⟨k, hk, ha_eq⟩ := hex
  refine ⟨k, ⟨hk, hbd_a.trans (by rw [ha_eq])⟩, fun k' ⟨hk', hbd'⟩ ↦ ?_⟩
  have heq := action_eval_at_one hd ((1 + p * k' : ℕ) : ZMod (p ^ r))
    ((1 + p * k : ℕ) : ZMod (p ^ r)) (hbd'.symm.trans (hbd_a.trans (by rw [ha_eq])))
  exact nat_one_add_prime_pow_mul_inj hp (e := 1) le_rfl hr
    (by simpa using hk') (by simpa using hk) (by simpa using heq)

private lemma le_zero_data {p η r : ℕ} (hp : p.Prime) (hη : 1 ≤ η) (hrη : r ≤ η)
    {bd : TrivialLeftBrace (ZMod (p ^ η)) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hbd : bd = zmodMulActionBd (p ^ η) (p ^ r) 1)
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (p ^ η))) (ZMod (p ^ r)) bd 0) :
    (0 : ℤ) • (cyclicTrivialEnd hAct - 1) = (p ^ η) • (1 : AddMonoid.End (ZMod (p ^ r))) ∧
      ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - r))).range ∧
      (normEnd (cyclicTrivialEnd hAct) (p ^ η) : ZMod (p ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - r))).range ∧
      ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).range =
        (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - 0))).range := by
  have hd : 2 ≤ p ^ η := two_le_prime_pow hp hη
  have : NeZero (p ^ η) := ⟨by omega⟩
  have ha : (1 : ZMod (p ^ r)) ^ (p ^ η) = 1 := one_pow _
  have hpz : ((p ^ η : ℕ) : ZMod (p ^ r)) = 0 := by
    rw [Nat.cast_pow]; exact zmod_prime_pow_eq_zero_of_le hrη
  have hsub : ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _) =
      AddMonoidHom.mulLeft 0 := by simpa using cyclicTrivialEnd_sub_one_eq_mulLeft ha hbd hAct
  have hN : (normEnd (cyclicTrivialEnd hAct) (p ^ η) : ZMod (p ^ r) →+ _) =
      AddMonoidHom.mulLeft 0 := by
    rw [normEnd_cyclicTrivialEnd_eq_mulLeft ha hbd hAct]; congr 1; simp [hpz]
  exact ⟨zsmul_sub_one_eq_nsmul_one_of_eq ha hbd hAct (by simp [hpz]),
    hsub ▸ ker_mulLeft_zero_eq_range_pow_zero p r,
    hN ▸ ker_mulLeft_zero_eq_range_pow_zero p r,
    hsub ▸ range_mulLeft_zero_eq_range_pow_self p r⟩

/-- Additive isomorphism `ZMod (p ^ r) × ZMod (p ^ r) ≃+ CohomologyH2Socle hAct` when `r ≤ η` and
`k = 0` (`a = 1`). -/
noncomputable def cohomologyH2PrimePowLeZeroEquiv {p η r : ℕ} (hp : p.Prime) (hη : 1 ≤ η)
    (hrη : r ≤ η) {bd : TrivialLeftBrace (ZMod (p ^ η)) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hbd : bd = zmodMulActionBd (p ^ η) (p ^ r) 1)
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (p ^ η))) (ZMod (p ^ r)) bd 0) :
    ZMod (p ^ r) × ZMod (p ^ r) ≃+ CohomologyH2Socle hAct :=
  let d := le_zero_data hp hη hrη hbd hAct
  cyclicCaseACohomEquiv (k₁ := r) (k₂ := r) (m := 0) (n := r) hp (two_le_prime_pow hp hη) hAct
    d.1 d.2.1 d.2.2.1 d.2.2.2 le_rfl (Nat.zero_le r) le_rfl 1 (int_not_dvd_one hp)
    (Nat.sub_zero r).symm

/-- Representative parametrization and closed-form action/cocycle formulas when `r ≤ η` and
`k = 0` (`a = 1`). -/
theorem prime_pow_le_zero_spec {p η r : ℕ} (hp : p.Prime) (hη : 1 ≤ η) (hrη : r ≤ η)
    {bd : TrivialLeftBrace (ZMod (p ^ η)) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hbd : bd = zmodMulActionBd (p ^ η) (p ^ r) 1)
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (p ^ η))) (ZMod (p ^ r)) bd 0) :
    IsCyclicCocycleParam (two_le_prime_pow hp hη) hAct (p ^ r) (p ^ r)
        (fun z₁ z₂ ↦ ((z₁ : ZMod (p ^ r)), (z₂ : ZMod (p ^ r)))) ∧
      (∀ h y, bd h y = y) ∧
      ∀ 𝔣₀ h l,
        (cyclicTrivialF (p ^ η) (cyclicTrivialEnd hAct) 𝔣₀).1 (h, l) =
          𝔣₀ * (h.toAdd.val : ZMod (p ^ r)) * (l.toAdd.val : ZMod (p ^ r)) := by
  have hd : 2 ≤ p ^ η := two_le_prime_pow hp hη
  have : NeZero (p ^ η) := ⟨by omega⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  let d := le_zero_data hp hη hrη hbd hAct
  refine ⟨isCyclicCocycleParam_of_equiv hd hAct
      (cohomologyH2PrimePowLeZeroEquiv hp hη hrη hbd hAct) _ fun z₁ _ z₂ _ ↦ ?_,
    fun h y ↦ by rw [hbd, zmodMulActionBd_apply, one_pow, one_mul],
    fun 𝔣₀ h l ↦ ?_⟩
  · simpa [cohomologyH2PrimePowLeZeroEquiv] using
      cyclicCaseACohomEquiv_apply_intCast (k₁ := r) (k₂ := r) (m := 0) (n := r) hp hd hAct
        d.1 d.2.1 d.2.2.1 d.2.2.2 le_rfl (Nat.zero_le r) le_rfl 1 (int_not_dvd_one hp)
        (Nat.sub_zero r).symm z₁ z₂
  · rw [cyclicTrivialEnd_eq_mulLeft (one_pow _) hbd hAct, cyclicTrivialF_mulLeft_apply]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring

private lemma le_ne_zero_data {p η r k u s : ℕ} (hp : p.Prime) (hη : 1 ≤ η) (hrη : r ≤ η)
    (hu : u < r - 1) (hs : ¬ p ∣ s) (hk : k = p ^ u * s)
    {bd : TrivialLeftBrace (ZMod (p ^ η)) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hbd : bd = zmodMulActionBd (p ^ η) (p ^ r) ((1 + p * k : ℕ) : ZMod (p ^ r)))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (p ^ η))) (ZMod (p ^ r)) bd 0) :
    (0 : ℤ) • (cyclicTrivialEnd hAct - 1) = (p ^ η) • (1 : AddMonoid.End (ZMod (p ^ r))) ∧
      ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - (u + 1)))).range ∧
      (normEnd (cyclicTrivialEnd hAct) (p ^ η) : ZMod (p ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - r))).range ∧
      ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).range =
        (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - (r - u - 1)))).range := by
  have hd : 2 ≤ p ^ η := two_le_prime_pow hp hη
  have : NeZero (p ^ η) := ⟨by omega⟩
  set a : ZMod (p ^ r) := ((1 + p * k : ℕ) : ZMod (p ^ r))
  have ha := cyclicTrivialEnd_pow_from_hbd hp hη hbd hAct
  have hpz : ((p ^ η : ℕ) : ZMod (p ^ r)) = 0 := by
    rw [Nat.cast_pow]; exact zmod_prime_pow_eq_zero_of_le hrη
  have hasub : a - 1 = (p : ZMod (p ^ r)) ^ (u + 1) * ((s : ℤ) : ZMod (p ^ r)) := by
    dsimp only [a]; rw [hk]; push_cast; rw [pow_succ']; ring
  obtain ⟨hk₁, hrng⟩ := sub_one_ker_and_range_primePow hp hη (by omega)
    (int_not_dvd_natCast hs) hasub hbd hAct
  have hN : (normEnd (cyclicTrivialEnd hAct) (p ^ η) : ZMod (p ^ r) →+ _) =
      AddMonoidHom.mulLeft 0 := by
    rw [normEnd_cyclicTrivialEnd_eq_mulLeft ha hbd hAct]
    congr 1; simpa [a] using sum_geom_one_add_mul_prime_eq_zero hp hrη k
  exact ⟨zsmul_sub_one_eq_nsmul_one_of_eq ha hbd hAct (by simp [hpz]),
    hk₁, hN ▸ ker_mulLeft_zero_eq_range_pow_zero p r,
    by simpa [show r - (r - (u + 1)) = r - (r - u - 1) by omega] using hrng⟩

/-- Additive isomorphism `ZMod (p ^ (u + 1)) × ZMod (p ^ (u + 1)) ≃+ CohomologyH2Socle hAct` when
`r ≤ η` and `k = p ^ u * s` (`u < r - 1`, `¬ p ∣ s`). -/
noncomputable def cohomologyH2PrimePowLeNeZeroEquiv {p η r k u s : ℕ} (hp : p.Prime)
    (hη : 1 ≤ η) (hrη : r ≤ η) (hu : u < r - 1) (hs : ¬ p ∣ s) (hk : k = p ^ u * s)
    {bd : TrivialLeftBrace (ZMod (p ^ η)) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hbd : bd = zmodMulActionBd (p ^ η) (p ^ r) ((1 + p * k : ℕ) : ZMod (p ^ r)))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (p ^ η))) (ZMod (p ^ r)) bd 0) :
    ZMod (p ^ (u + 1)) × ZMod (p ^ (u + 1)) ≃+ CohomologyH2Socle hAct :=
  let d := le_ne_zero_data hp hη hrη hu hs hk hbd hAct
  cyclicCaseACohomEquiv (k₁ := u + 1) (k₂ := u + 1) (m := r - u - 1) (n := r) hp
    (two_le_prime_pow hp hη) hAct d.1 d.2.1 d.2.2.1 d.2.2.2
    (by omega) (by omega) le_rfl 1 (int_not_dvd_one hp) (by omega)

/-- Representative parametrization and closed-form action/cocycle formulas when `r ≤ η` and
`k = p ^ u * s` (`u < r - 1`, `¬ p ∣ s`). -/
theorem prime_pow_le_ne_zero_spec {p η r k u s : ℕ} (hp : p.Prime) (hη : 1 ≤ η) (hrη : r ≤ η)
    (hu : u < r - 1) (hs : ¬ p ∣ s) (hk : k = p ^ u * s)
    {bd : TrivialLeftBrace (ZMod (p ^ η)) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hbd : bd = zmodMulActionBd (p ^ η) (p ^ r) ((1 + p * k : ℕ) : ZMod (p ^ r)))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (p ^ η))) (ZMod (p ^ r)) bd 0) :
    IsCyclicCocycleParam (two_le_prime_pow hp hη) hAct (p ^ (u + 1)) (p ^ (u + 1))
        (fun z₁ z₂ ↦
          (((p ^ (r - u - 1) * z₁ : ℕ) : ZMod (p ^ r)), (z₂ : ZMod (p ^ r)))) ∧
      (∀ h y, bd h y =
        (∑ i ∈ Finset.range (h.toAdd.val + 1),
          (h.toAdd.val.choose i : ZMod (p ^ r)) * (p : ZMod (p ^ r)) ^ i *
            (k : ZMod (p ^ r)) ^ i) * y) ∧
      ∀ 𝔣₀ h l,
        (cyclicTrivialF (p ^ η) (cyclicTrivialEnd hAct) 𝔣₀).1 (h, l) =
          (∑ ℓ ∈ Finset.range h.toAdd.val,
            (h.toAdd.val.choose (ℓ + 1) : ZMod (p ^ r)) *
              (p : ZMod (p ^ r)) ^ ((u + 1) * ℓ) * (s : ZMod (p ^ r)) ^ ℓ) *
            𝔣₀ * (l.toAdd.val : ZMod (p ^ r)) := by
  have hd : 2 ≤ p ^ η := two_le_prime_pow hp hη
  have : NeZero (p ^ η) := ⟨by omega⟩
  have : NeZero (p ^ (u + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have ha := cyclicTrivialEnd_pow_from_hbd hp hη hbd hAct
  let d := le_ne_zero_data hp hη hrη hu hs hk hbd hAct
  refine ⟨isCyclicCocycleParam_of_equiv hd hAct
      (cohomologyH2PrimePowLeNeZeroEquiv hp hη hrη hu hs hk hbd hAct) _ fun z₁ _ z₂ _ ↦ ?_,
    fun h y ↦ ?_, fun 𝔣₀ h l ↦ ?_⟩
  · have hev := cyclicCaseACohomEquiv_apply_intCast (k₁ := u + 1) (k₂ := u + 1)
      (m := r - u - 1) (n := r) hp hd hAct d.1 d.2.1 d.2.2.1 d.2.2.2
      (by omega) (by omega) le_rfl 1 (int_not_dvd_one hp) (by omega) z₁ z₂
    have hγ_cast :
        (((p : ℤ) ^ (r - (u + 1)) * z₁ + 0 * ((p : ℤ) ^ (r - r) * 1 * z₂) : ℤ) : ZMod (p ^ r)) =
          ((p ^ (r - u - 1) * z₁ : ℕ) : ZMod (p ^ r)) := by
      rw [show r - (u + 1) = r - u - 1 by omega]; push_cast; ring
    have h𝔣_cast : (((p : ℤ) ^ (r - r) * 1 * z₂ : ℤ) : ZMod (p ^ r)) = (z₂ : ZMod (p ^ r)) := by
      simp
    simpa only [cohomologyH2PrimePowLeNeZeroEquiv, hγ_cast, h𝔣_cast, Int.cast_natCast]
      using hev
  · rw [hbd, zmodMulActionBd_apply]; congr 1
    rw [show ((1 + p * k : ℕ) : ZMod (p ^ r)) = 1 + (p : ZMod (p ^ r)) * k by push_cast; rfl,
      one_add_pow_eq_sum_choose]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  · rw [cyclicTrivialEnd_eq_mulLeft ha hbd hAct, cyclicTrivialF_mulLeft_apply]; congr 2
    rw [show ((1 + p * k : ℕ) : ZMod (p ^ r)) =
        1 + (p : ZMod (p ^ r)) ^ (u + 1) * s by rw [hk]; push_cast; rw [pow_succ']; ring,
      sum_geom_one_add]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [mul_pow, ← pow_mul]; ring

/-- Complete Section 4.1 classification of socle actions and `H²` cocycle representatives when
`1 ≤ r ≤ η` and `p = 2 → r ≤ 2`. -/
theorem prime_pow_extensions_le {p η r : ℕ} (hp : p.Prime) (hη : 1 ≤ η) (hr : 1 ≤ r)
    (hrη : r ≤ η) (hr2 : p = 2 → r ≤ 2)
    {bd : TrivialLeftBrace (ZMod (p ^ η)) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (p ^ η))) (ZMod (p ^ r)) bd 0) :
    ∃! k : ℕ, k < p ^ (r - 1) ∧
      bd = zmodMulActionBd (p ^ η) (p ^ r) ((1 + p * k : ℕ) : ZMod (p ^ r)) ∧
      ((k = 0 →
          IsCyclicCocycleParam (two_le_prime_pow hp hη) hAct (p ^ r) (p ^ r)
              (fun z₁ z₂ ↦ ((z₁ : ZMod (p ^ r)), (z₂ : ZMod (p ^ r)))) ∧
            (∀ h y, bd h y = y) ∧
            ∀ 𝔣₀ h l,
              (cyclicTrivialF (p ^ η) (cyclicTrivialEnd hAct) 𝔣₀).1 (h, l) =
                𝔣₀ * (h.toAdd.val : ZMod (p ^ r)) * (l.toAdd.val : ZMod (p ^ r))) ∧
        (k ≠ 0 → ∃! us : ℕ × ℕ, us.1 < r - 1 ∧ ¬ p ∣ us.2 ∧ k = p ^ us.1 * us.2 ∧
          IsCyclicCocycleParam (two_le_prime_pow hp hη) hAct (p ^ (us.1 + 1)) (p ^ (us.1 + 1))
              (fun z₁ z₂ ↦
                (((p ^ (r - us.1 - 1) * z₁ : ℕ) : ZMod (p ^ r)), (z₂ : ZMod (p ^ r)))) ∧
            (∀ h y, bd h y =
              (∑ i ∈ Finset.range (h.toAdd.val + 1),
                (h.toAdd.val.choose i : ZMod (p ^ r)) * (p : ZMod (p ^ r)) ^ i *
                  (k : ZMod (p ^ r)) ^ i) * y) ∧
            ∀ 𝔣₀ h l,
              (cyclicTrivialF (p ^ η) (cyclicTrivialEnd hAct) 𝔣₀).1 (h, l) =
                (∑ ℓ ∈ Finset.range h.toAdd.val,
                  (h.toAdd.val.choose (ℓ + 1) : ZMod (p ^ r)) *
                    (p : ZMod (p ^ r)) ^ ((us.1 + 1) * ℓ) * (us.2 : ZMod (p ^ r)) ^ ℓ) *
                  𝔣₀ * (l.toAdd.val : ZMod (p ^ r)))) := by
  obtain ⟨k, ⟨hk, hbd⟩, huniq⟩ := exists_unique_action_prime_pow_le hp hη hr hrη hr2 hAct
  refine ⟨k, ⟨hk, hbd, ?_, ?_⟩, fun k' ⟨hk', hbd', _, _⟩ ↦ huniq k' ⟨hk', hbd'⟩⟩
  · rintro rfl
    exact prime_pow_le_zero_spec hp hη hrη (by simpa using hbd) hAct
  · intro hk0
    obtain ⟨us, ⟨hu, hs, hkeq⟩, hus_uniq⟩ := exists_unique_prime_pow_mul_not_dvd hp hk0 hk
    refine ⟨us, ⟨hu, hs, hkeq, prime_pow_le_ne_zero_spec hp hη hrη hu hs hkeq hbd hAct⟩,
      fun us' ⟨hu', hs', hkeq', _⟩ ↦ hus_uniq us' ⟨hu', hs', hkeq'⟩⟩

end Section41

/-! ### 3. Section 4.2: `η < r` (`p ≠ 2`) and `(η, r) = (1, 2)` (`p = 2`) -/

section Section42

/-- Classification of admissible socle actions on `H = TrivialLeftBrace (ZMod (p ^ η))` and
`I = ZMod (p ^ r)` when `p ≠ 2 → η < r` and `p = 2 → η = 1 ∧ r = 2`: there exists a unique
`k < p ^ η` such that `h ⬝ y = (1 + p ^ (r - η) * k) ^ h * y`. -/
theorem exists_unique_action_prime_pow_gt {p η r : ℕ} (hp : p.Prime) (hη : 1 ≤ η)
    (hodd : p ≠ 2 → η < r) (htwo : p = 2 → η = 1 ∧ r = 2)
    {bd : TrivialLeftBrace (ZMod (p ^ η)) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (p ^ η))) (ZMod (p ^ r)) bd 0) :
    ∃! k : ℕ, k < p ^ η ∧
      bd = zmodMulActionBd (p ^ η) (p ^ r) ((1 + p ^ (r - η) * k : ℕ) : ZMod (p ^ r)) := by
  have hηr : η < r := by
    by_cases hp2 : p = 2
    · obtain ⟨h1, h2⟩ := htwo hp2; omega
    · exact hodd hp2
  have hd : 2 ≤ p ^ η := two_le_prime_pow hp hη
  have : NeZero (p ^ η) := ⟨by omega⟩
  let a := (cyclicTrivialActionZModEquiv (p ^ η) (p ^ r)).symm ⟨bd, hAct⟩
  have hbd_a : bd = zmodMulActionBd (p ^ η) (p ^ r) a.1 :=
    (congrArg Subtype.val ((cyclicTrivialActionZModEquiv (p ^ η) (p ^ r)).apply_symm_apply
      ⟨bd, hAct⟩)).symm
  have hmin : min (r - 1) η = η := min_eq_right (by omega)
  have hex : ∃ k < p ^ η, a.1 = ((1 + p ^ (r - η) * k : ℕ) : ZMod (p ^ r)) := by
    by_cases hp2 : p = 2
    · obtain ⟨h1, h2⟩ := htwo hp2
      subst hp2; subst h1; subst h2
      obtain ⟨k, hk, hEq⟩ :=
        (pow_two_pow_eq_one_iff_le_two_zmod (by omega) le_rfl a.1).mp a.2
      exact ⟨k, by simpa using hk, by simpa using hEq⟩
    · obtain ⟨k, hk, hEq⟩ :=
        (pow_prime_pow_eq_one_iff_odd_zmod hp hp2 (by omega) a.1).mp a.2
      exact ⟨k, by simpa [hmin] using hk, by simpa [hmin] using hEq⟩
  obtain ⟨k, hk, ha_eq⟩ := hex
  refine ⟨k, ⟨hk, hbd_a.trans (by rw [ha_eq])⟩, fun k' ⟨hk', hbd'⟩ ↦ ?_⟩
  have heq := action_eval_at_one hd ((1 + p ^ (r - η) * k' : ℕ) : ZMod (p ^ r))
    ((1 + p ^ (r - η) * k : ℕ) : ZMod (p ^ r)) (hbd'.symm.trans (hbd_a.trans (by rw [ha_eq])))
  exact nat_one_add_prime_pow_mul_inj hp (e := r - η) (by omega) (Nat.sub_le r η)
    (by simpa [show r - (r - η) = η by omega] using hk')
    (by simpa [show r - (r - η) = η by omega] using hk) heq

private lemma gt_zero_data {p η r : ℕ} (hp : p.Prime) (hη : 1 ≤ η) (hηr : η < r)
    {bd : TrivialLeftBrace (ZMod (p ^ η)) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hbd : bd = zmodMulActionBd (p ^ η) (p ^ r) 1)
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (p ^ η))) (ZMod (p ^ r)) bd 0) :
    cyclicTrivialEnd hAct - 1 = (0 : ℤ) • ((p ^ η) • (1 : AddMonoid.End (ZMod (p ^ r)))) ∧
      (((0 : ℤ) • normEnd (cyclicTrivialEnd hAct) (p ^ η) : AddMonoid.End (ZMod (p ^ r))) :
          ZMod (p ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - r))).range ∧
      (((p ^ η) • (1 : AddMonoid.End (ZMod (p ^ r)))) : ZMod (p ^ r) →+ _).range =
        (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - (r - η)))).range ∧
      (((p ^ η) • (1 : AddMonoid.End (ZMod (p ^ r)))) : ZMod (p ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - η))).range := by
  have hd : 2 ≤ p ^ η := two_le_prime_pow hp hη
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ η) := ⟨by omega⟩
  have ha : (1 : ZMod (p ^ r)) ^ (p ^ η) = 1 := one_pow _
  have hcN : (((0 : ℤ) • normEnd (cyclicTrivialEnd hAct) (p ^ η) :
      AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _) = AddMonoidHom.mulLeft 0 := by
    simpa using zsmul_normEnd_cyclicTrivialEnd_eq_mulLeft ha hbd hAct 0
  obtain ⟨hrng, hk₂⟩ := nsmul_primePow_range_and_ker (p := p) hηr.le
  exact ⟨sub_one_eq_zsmul_nsmul_one_of_eq ha hbd hAct (by simp),
    hcN ▸ ker_mulLeft_zero_eq_range_pow_zero p r, hrng, hk₂⟩

/-- Additive isomorphism `ZMod (p ^ η) × ZMod (p ^ η) ≃+ CohomologyH2Socle hAct` for any prime `p`,
`1 ≤ η < r`, and `a = 1` (`k = 0`). -/
noncomputable def cohomologyH2PrimePowGtZeroEquiv {p η r : ℕ} (hp : p.Prime) (hη : 1 ≤ η)
    (hηr : η < r) {bd : TrivialLeftBrace (ZMod (p ^ η)) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hbd : bd = zmodMulActionBd (p ^ η) (p ^ r) 1)
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (p ^ η))) (ZMod (p ^ r)) bd 0) :
    ZMod (p ^ η) × ZMod (p ^ η) ≃+ CohomologyH2Socle hAct :=
  let d := gt_zero_data hp hη hηr hbd hAct
  cyclicCaseBCohomEquiv (k₁ := η) (k₂ := η) (m := r - η) (n := r) hp (two_le_prime_pow hp hη) hAct
    d.1 d.2.1 d.2.2.1 d.2.2.2 (Nat.sub_le r η) le_rfl 1 (int_not_dvd_one hp) (by omega) hηr.le

/-- Representative parametrization and closed-form action/cocycle formulas for any prime `p`,
`1 ≤ η < r`, and `a = 1` (`k = 0`). -/
theorem prime_pow_gt_zero_spec {p η r : ℕ} (hp : p.Prime) (hη : 1 ≤ η) (hηr : η < r)
    {bd : TrivialLeftBrace (ZMod (p ^ η)) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hbd : bd = zmodMulActionBd (p ^ η) (p ^ r) 1)
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (p ^ η))) (ZMod (p ^ r)) bd 0) :
    IsCyclicCocycleParam (two_le_prime_pow hp hη) hAct (p ^ η) (p ^ η)
        (fun z₁ z₂ ↦ ((z₁ : ZMod (p ^ r)), ((p ^ (r - η) * z₂ : ℕ) : ZMod (p ^ r)))) ∧
      (∀ h y, bd h y = y) ∧
      ∀ 𝔣₀ h l,
        (cyclicTrivialF (p ^ η) (cyclicTrivialEnd hAct) 𝔣₀).1 (h, l) =
          𝔣₀ * (h.toAdd.val : ZMod (p ^ r)) * (l.toAdd.val : ZMod (p ^ r)) := by
  have hd : 2 ≤ p ^ η := two_le_prime_pow hp hη
  have : NeZero (p ^ η) := ⟨by omega⟩
  let d := gt_zero_data hp hη hηr hbd hAct
  refine ⟨isCyclicCocycleParam_of_equiv hd hAct
      (cohomologyH2PrimePowGtZeroEquiv hp hη hηr hbd hAct) _ fun z₁ _ z₂ _ ↦ ?_,
    fun h y ↦ by rw [hbd, zmodMulActionBd_apply, one_pow, one_mul],
    fun 𝔣₀ h l ↦ ?_⟩
  · have hev := cyclicCaseBCohomEquiv_apply_intCast (k₁ := η) (k₂ := η) (m := r - η) (n := r)
      hp hd hAct d.1 d.2.1 d.2.2.1 d.2.2.2 (Nat.sub_le r η) le_rfl 1 (int_not_dvd_one hp)
      (by omega) hηr.le z₁ z₂
    have hγ_cast : (((p : ℤ) ^ (r - r) * 1 * z₁ : ℤ) : ZMod (p ^ r)) = (z₁ : ZMod (p ^ r)) := by
      simp
    have h𝔣_cast :
        (((p : ℤ) ^ (r - η) * z₂ + 0 * ((p : ℤ) ^ (r - r) * 1 * z₁) : ℤ) : ZMod (p ^ r)) =
          ((p ^ (r - η) * z₂ : ℕ) : ZMod (p ^ r)) := by push_cast; ring
    simpa only [cohomologyH2PrimePowGtZeroEquiv, hγ_cast, h𝔣_cast, Int.cast_natCast]
      using hev
  · rw [cyclicTrivialEnd_eq_mulLeft (one_pow _) hbd hAct, cyclicTrivialF_mulLeft_apply]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring

private lemma gt_odd_ge_data {p η r k u s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hη : 1 ≤ η)
    (hηr : η < r) (hu : u < η) (hs : ¬ p ∣ s) (hk : k = p ^ u * s) (hge : 2 * η ≤ r + u)
    {bd : TrivialLeftBrace (ZMod (p ^ η)) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hbd : bd = zmodMulActionBd (p ^ η) (p ^ r) ((1 + p ^ (r - η) * k : ℕ) : ZMod (p ^ r)))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (p ^ η))) (ZMod (p ^ r)) bd 0) :
    let c : ℤ := (p : ℤ) ^ (r + u - 2 * η) * s
    cyclicTrivialEnd hAct - 1 = c • ((p ^ η) • (1 : AddMonoid.End (ZMod (p ^ r)))) ∧
      ((c • normEnd (cyclicTrivialEnd hAct) (p ^ η) : AddMonoid.End (ZMod (p ^ r))) :
          ZMod (p ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - (r - η + u)))).range ∧
      (((p ^ η) • (1 : AddMonoid.End (ZMod (p ^ r)))) : ZMod (p ^ r) →+ _).range =
        (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - (r - η)))).range ∧
      (((p ^ η) • (1 : AddMonoid.End (ZMod (p ^ r)))) : ZMod (p ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - η))).range := by
  have hd : 2 ≤ p ^ η := two_le_prime_pow hp hη
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ η) := ⟨by omega⟩
  set a : ZMod (p ^ r) := ((1 + p ^ (r - η) * k : ℕ) : ZMod (p ^ r))
  have ha := cyclicTrivialEnd_pow_from_hbd hp hη hbd hAct
  set c : ℤ := (p : ℤ) ^ (r + u - 2 * η) * s
  have hc : cyclicTrivialEnd hAct - 1 =
      c • ((p ^ η) • (1 : AddMonoid.End (ZMod (p ^ r)))) := by
    refine sub_one_eq_zsmul_nsmul_one_of_eq ha hbd hAct ?_
    dsimp only [a, c]; rw [hk]; push_cast
    rw [show (p : ZMod (p ^ r)) ^ (r + u - 2 * η) * s * (p : ZMod (p ^ r)) ^ η =
        (p : ZMod (p ^ r)) ^ ((r + u - 2 * η) + η) * s by rw [pow_add]; ring,
      show (r + u - 2 * η) + η = (r - η) + u by omega, pow_add]; ring
  have hN_sum : ∑ j ∈ Finset.range (p ^ η), a ^ j = (p ^ η : ZMod (p ^ r)) := by
    have ha' : a = (1 + (p ^ (r - η + u) * s : ℕ) : ZMod (p ^ r)) := by
      dsimp only [a]; rw [hk]; push_cast; rw [pow_add]; ring
    simpa [ha'] using sum_geom_one_add_prime_pow_odd (r := r) (η := η) (u := u) (s := s)
      hp hp2 hηr
  have hcN : ((c • normEnd (cyclicTrivialEnd hAct) (p ^ η) : AddMonoid.End (ZMod (p ^ r))) :
      ZMod (p ^ r) →+ _) =
      AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - η + u) * (s : ℤ)) := by
    rw [zsmul_normEnd_cyclicTrivialEnd_eq_mulLeft ha hbd hAct c, hN_sum]
    congr 1; dsimp only [c]; push_cast
    rw [show (p : ZMod (p ^ r)) ^ (r + u - 2 * η) * s * (p : ZMod (p ^ r)) ^ η =
        (p : ZMod (p ^ r)) ^ ((r + u - 2 * η) + η) * s by rw [pow_add]; ring,
      show (r + u - 2 * η) + η = r - η + u by omega]
  obtain ⟨hrng, hk₂⟩ := nsmul_primePow_range_and_ker (p := p) hηr.le
  exact ⟨hc, by rw [hcN]; exact ker_mulLeft_primePow_mul hp (by omega) (int_not_dvd_natCast hs),
    hrng, hk₂⟩

/-- Additive isomorphism `ZMod (p ^ u) × ZMod (p ^ η) ≃+ CohomologyH2Socle hAct` when `p ≠ 2`,
`1 ≤ η < r`, `k = p ^ u * s` (`u < η`, `¬ p ∣ s`), and `2 * η ≤ r + u`. -/
noncomputable def cohomologyH2PrimePowGtOddGeEquiv {p η r k u s : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hη : 1 ≤ η) (hηr : η < r) (hu : u < η) (hs : ¬ p ∣ s) (hk : k = p ^ u * s)
    (hge : 2 * η ≤ r + u)
    {bd : TrivialLeftBrace (ZMod (p ^ η)) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hbd : bd = zmodMulActionBd (p ^ η) (p ^ r) ((1 + p ^ (r - η) * k : ℕ) : ZMod (p ^ r)))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (p ^ η))) (ZMod (p ^ r)) bd 0) :
    ZMod (p ^ u) × ZMod (p ^ η) ≃+ CohomologyH2Socle hAct :=
  let d := gt_odd_ge_data hp hp2 hη hηr hu hs hk hge hbd hAct
  cyclicCaseBCohomEquiv (k₁ := u) (k₂ := η) (m := r - η) (n := r - η + u) hp
    (two_le_prime_pow hp hη) hAct d.1 d.2.1 d.2.2.1 d.2.2.2
    (by omega) (by omega) 1 (int_not_dvd_one hp) (by omega) hηr.le

/-- Representative parametrization and closed-form action/cocycle formulas when `p ≠ 2`,
`1 ≤ η < r`, `k = p ^ u * s` (`u < η`, `¬ p ∣ s`), and `2 * η ≤ r + u`. -/
theorem prime_pow_gt_odd_ge_spec {p η r k u s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hη : 1 ≤ η)
    (hηr : η < r) (hu : u < η) (hs : ¬ p ∣ s) (hk : k = p ^ u * s) (hge : 2 * η ≤ r + u)
    {bd : TrivialLeftBrace (ZMod (p ^ η)) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hbd : bd = zmodMulActionBd (p ^ η) (p ^ r) ((1 + p ^ (r - η) * k : ℕ) : ZMod (p ^ r)))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (p ^ η))) (ZMod (p ^ r)) bd 0) :
    IsCyclicCocycleParam (two_le_prime_pow hp hη) hAct (p ^ u) (p ^ η)
        (fun z₁ z₂ ↦
          (((p ^ (η - u) * z₁ : ℕ) : ZMod (p ^ r)),
            ((p ^ (r - η) * (z₂ + s * z₁) : ℕ) : ZMod (p ^ r)))) ∧
      (∀ h y, bd h y =
        y + (p : ZMod (p ^ r)) ^ (r - η + u) * (s : ZMod (p ^ r)) *
          (h.toAdd.val : ZMod (p ^ r)) * y) ∧
      ∀ γ 𝔣₀,
        ((cyclicStdSymmCocycle (two_le_prime_pow hp hη) γ).1,
          -cyclicTrivialF (p ^ η) (cyclicTrivialEnd hAct) 𝔣₀) ∈ twoCocycles hAct →
        ∀ h l, (cyclicTrivialF (p ^ η) (cyclicTrivialEnd hAct) 𝔣₀).1 (h, l) =
          𝔣₀ * (h.toAdd.val : ZMod (p ^ r)) * (l.toAdd.val : ZMod (p ^ r)) := by
  have hd : 2 ≤ p ^ η := two_le_prime_pow hp hη
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ u) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ η) := ⟨by omega⟩
  set a : ZMod (p ^ r) := ((1 + p ^ (r - η) * k : ℕ) : ZMod (p ^ r))
  have ha := cyclicTrivialEnd_pow_from_hbd hp hη hbd hAct
  let d := gt_odd_ge_data hp hp2 hη hηr hu hs hk hge hbd hAct
  refine ⟨isCyclicCocycleParam_of_equiv hd hAct
      (cohomologyH2PrimePowGtOddGeEquiv hp hp2 hη hηr hu hs hk hge hbd hAct) _
        fun z₁ _ z₂ _ ↦ ?_,
    fun h y ↦ ?_, fun γ 𝔣₀ hcoc h l ↦ ?_⟩
  · have hev := cyclicCaseBCohomEquiv_apply_intCast (k₁ := u) (k₂ := η) (m := r - η)
      (n := r - η + u) hp hd hAct d.1 d.2.1 d.2.2.1 d.2.2.2
      (by omega) (by omega) 1 (int_not_dvd_one hp) (by omega) hηr.le z₁ z₂
    have hγ_cast :
        (((p : ℤ) ^ (r - (r - η + u)) * 1 * z₁ : ℤ) : ZMod (p ^ r)) =
          ((p ^ (η - u) * z₁ : ℕ) : ZMod (p ^ r)) := by
      rw [show r - (r - η + u) = η - u by omega]; push_cast; ring
    have h𝔣_cast :
        (((p : ℤ) ^ (r - η) * z₂ + ((p : ℤ) ^ (r + u - 2 * η) * s) *
            ((p : ℤ) ^ (r - (r - η + u)) * 1 * z₁) : ℤ) : ZMod (p ^ r)) =
          ((p ^ (r - η) * (z₂ + s * z₁) : ℕ) : ZMod (p ^ r)) := by
      rw [show r - (r - η + u) = η - u by omega]; push_cast
      rw [show (p : ZMod (p ^ r)) ^ (r + u - 2 * η) * s * ((p : ZMod (p ^ r)) ^ (η - u) * 1 * z₁) =
          (p : ZMod (p ^ r)) ^ ((r + u - 2 * η) + (η - u)) * s * z₁ by rw [pow_add]; ring,
        show (r + u - 2 * η) + (η - u) = r - η by omega]; ring
    simpa only [cohomologyH2PrimePowGtOddGeEquiv, hγ_cast, h𝔣_cast, Int.cast_natCast]
      using hev
  · rw [hbd, zmodMulActionBd_apply]
    have ha_eq : a = 1 + ((p ^ (r - η + u) * s : ℕ) : ZMod (p ^ r)) := by
      dsimp only [a]; rw [hk]; push_cast; rw [pow_add]; ring
    rw [ha_eq]
    have hpow := one_add_pow_mul_eq_of_le (p := p) (r := r) (e := r - η + u) (by omega) s
      h.toAdd.val
    push_cast at hpow ⊢; rw [hpow]; ring
  · have hT2 : normEnd (cyclicTrivialEnd hAct) (p ^ η) 𝔣₀ = 0 :=
      ((cyclicStdSymmCocycle_pair_neg_mem_twoCocycles_iff hd hAct γ 𝔣₀).mp hcoc).2
    have hN_sum : ∑ j ∈ Finset.range (p ^ η), a ^ j = (p ^ η : ZMod (p ^ r)) := by
      have ha' : a = (1 + (p ^ (r - η + u) * s : ℕ) : ZMod (p ^ r)) := by
        dsimp only [a]; rw [hk]; push_cast; rw [pow_add]; ring
      simpa [ha'] using sum_geom_one_add_prime_pow_odd (r := r) (η := η) (u := u) (s := s)
        hp hp2 hηr
    have hker : 𝔣₀ ∈ (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - η))).range := by
      have hN := congrArg (fun f : ZMod (p ^ r) →+ ZMod (p ^ r) ↦ f 𝔣₀)
        (normEnd_cyclicTrivialEnd_eq_mulLeft ha hbd hAct)
      change normEnd (cyclicTrivialEnd hAct) (p ^ η) 𝔣₀ = _ at hN
      rw [hN_sum, hT2] at hN
      have hm : 𝔣₀ ∈ (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ η)).ker := hN.symm
      rwa [ker_mulLeft_primePow hηr.le] at hm
    obtain ⟨w, hw⟩ := hker
    have ha_mul : ∀ j : ℕ, a ^ j * 𝔣₀ = 𝔣₀ := fun j ↦ by
      have ha1 : a * 𝔣₀ = 𝔣₀ := by
        have hp0 := zmod_prime_pow_eq_zero_of_le (p := p) (r := r) (η := 2 * r - 2 * η + u)
          (by omega)
        have hw' : (p : ZMod (p ^ r)) ^ (r - η) * w = 𝔣₀ := hw
        rw [← hw']; dsimp only [a]; rw [hk]; push_cast
        have hexp : (p : ZMod (p ^ r)) ^ (r - η) * ((p : ZMod (p ^ r)) ^ u * s) *
            ((p : ZMod (p ^ r)) ^ (r - η) * w) =
            (p : ZMod (p ^ r)) ^ (2 * r - 2 * η + u) * (s * w) := by
          rw [show 2 * r - 2 * η + u = (r - η) + u + (r - η) by omega, pow_add, pow_add]; ring
        linear_combination hexp + (s * w) * hp0
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', mul_assoc, ih, ha1]
    rw [cyclicTrivialEnd_eq_mulLeft ha hbd hAct, cyclicTrivialF_mulLeft_apply, Finset.sum_mul]
    simp_rw [ha_mul]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma gt_two_data
    {bd : TrivialLeftBrace (ZMod 2) → ZMod 4 → ZMod 4}
    (hbd : bd = zmodMulActionBd 2 4 3)
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod 2)) (ZMod 4) bd 0) :
    cyclicTrivialEnd hAct - 1 = (1 : ℤ) • (2 • (1 : AddMonoid.End (ZMod (2 ^ 2)))) ∧
      (((1 : ℤ) • normEnd (cyclicTrivialEnd hAct) 2 : AddMonoid.End (ZMod (2 ^ 2))) :
          ZMod (2 ^ 2) →+ _).ker =
        (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ 2)) ^ (2 - 2))).range ∧
      ((2 • (1 : AddMonoid.End (ZMod (2 ^ 2)))) : ZMod (2 ^ 2) →+ _).range =
        (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ 2)) ^ (2 - 1))).range ∧
      ((2 • (1 : AddMonoid.End (ZMod (2 ^ 2)))) : ZMod (2 ^ 2) →+ _).ker =
        (AddMonoidHom.mulLeft ((2 : ZMod (2 ^ 2)) ^ (2 - 1))).range := by
  have ha : (3 : ZMod (2 ^ 2)) ^ 2 = 1 := by decide
  have hcN : (((1 : ℤ) • normEnd (cyclicTrivialEnd hAct) 2 : AddMonoid.End (ZMod (2 ^ 2))) :
      ZMod (2 ^ 2) →+ _) = AddMonoidHom.mulLeft (0 : ZMod (2 ^ 2)) := by
    have hsum : ((1 : ℤ) : ZMod (2 ^ 2)) * ∑ j ∈ Finset.range 2, (3 : ZMod (2 ^ 2)) ^ j = 0 :=
      by decide
    rw [zsmul_normEnd_cyclicTrivialEnd_eq_mulLeft ha hbd hAct 1, hsum]
  have hrk := nsmul_primePow_range_and_ker (p := 2) (η := 1) (r := 2) (by omega)
  exact ⟨sub_one_eq_zsmul_nsmul_one_of_eq ha hbd hAct (by decide),
    hcN ▸ ker_mulLeft_zero_eq_range_pow_zero 2 2, hrk.1, hrk.2⟩

/-- Additive isomorphism `ZMod 2 × ZMod 2 ≃+ CohomologyH2Socle hAct` for `p = 2`, `(η, r) = (1, 2)`,
and `k = 1` (`a = 3`). -/
noncomputable def cohomologyH2PrimePowGtTwoEquiv
    {bd : TrivialLeftBrace (ZMod 2) → ZMod 4 → ZMod 4}
    (hbd : bd = zmodMulActionBd 2 4 3)
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod 2)) (ZMod 4) bd 0) :
    ZMod 2 × ZMod 2 ≃+ CohomologyH2Socle hAct :=
  let d := gt_two_data hbd hAct
  cyclicCaseBCohomEquiv (p := 2) (r := 2) (d := 2) (k₁ := 1) (k₂ := 1) (m := 1) (n := 2)
    Nat.prime_two le_rfl hAct d.1 d.2.1 d.2.2.1 d.2.2.2
    (by omega) le_rfl 1 (by decide) rfl (by omega)

/-- Representative parametrization and closed-form action/cocycle formulas for `p = 2`,
`(η, r) = (1, 2)`, and `k = 1` (`a = 3`). -/
theorem prime_pow_gt_two_spec
    {bd : TrivialLeftBrace (ZMod 2) → ZMod 4 → ZMod 4}
    (hbd : bd = zmodMulActionBd 2 4 3)
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod 2)) (ZMod 4) bd 0) :
    IsCyclicCocycleParam (le_rfl : 2 ≤ 2) hAct 2 2
        (fun z₁ z₂ ↦ ((z₁ : ZMod 4), ((2 * z₂ + z₁ : ℕ) : ZMod 4))) ∧
      (∀ h y, bd h y = (1 + 2 * (h.toAdd.val : ZMod 4)) * y) ∧
      ∀ 𝔣₀ h l,
        (cyclicTrivialF 2 (cyclicTrivialEnd hAct) 𝔣₀).1 (h, l) =
          𝔣₀ * (h.toAdd.val : ZMod 4) * (l.toAdd.val : ZMod 4) := by
  have ha : (3 : ZMod 4) ^ 2 = 1 := by decide
  let d := gt_two_data hbd hAct
  refine ⟨isCyclicCocycleParam_of_equiv (N₁ := 2 ^ 1) (N₂ := 2 ^ 1) le_rfl hAct
      (cohomologyH2PrimePowGtTwoEquiv hbd hAct) _ fun z₁ _ z₂ _ ↦ ?_,
    fun h y ↦ ?_, fun 𝔣₀ h l ↦ ?_⟩
  · have hev := cyclicCaseBCohomEquiv_apply_intCast (p := 2) (r := 2) (d := 2)
      (k₁ := 1) (k₂ := 1) (m := 1) (n := 2) Nat.prime_two le_rfl hAct
      d.1 d.2.1 d.2.2.1 d.2.2.2 (by omega) le_rfl 1 (by decide) rfl (by omega) z₁ z₂
    have hγ_cast :
        (((2 : ℤ) ^ (2 - 2) * 1 * (z₁ : ℤ) : ℤ) : ZMod (2 ^ 2)) = (z₁ : ZMod (2 ^ 2)) := by
      push_cast; ring
    have h𝔣_cast :
        (((2 : ℤ) ^ (2 - 1) * (z₂ : ℤ) + 1 * ((2 : ℤ) ^ (2 - 2) * 1 * (z₁ : ℤ)) : ℤ) :
            ZMod (2 ^ 2)) = ((2 * z₂ + z₁ : ℕ) : ZMod (2 ^ 2)) := by
      push_cast; ring
    simpa only [cohomologyH2PrimePowGtTwoEquiv, Nat.cast_ofNat, hγ_cast, h𝔣_cast,
      Int.cast_natCast] using hev
  · rw [hbd, zmodMulActionBd_apply]
    have hlt : h.toAdd.val < 2 := h.toAdd.val_lt
    interval_cases h.toAdd.val <;> simp
    ring
  · rw [cyclicTrivialEnd_eq_mulLeft ha hbd hAct, cyclicTrivialF_mulLeft_apply]
    have hlt : h.toAdd.val < 2 := h.toAdd.val_lt
    interval_cases h.toAdd.val <;> simp [mul_comm 𝔣₀]

private lemma gt_lt_data {p η r k u s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hη : 1 ≤ η)
    (hηr : η < r) (hu : u < η) (hs : ¬ p ∣ s) (hk : k = p ^ u * s) (hlt : r + u < 2 * η)
    {bd : TrivialLeftBrace (ZMod (p ^ η)) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hbd : bd = zmodMulActionBd (p ^ η) (p ^ r) ((1 + p ^ (r - η) * k : ℕ) : ZMod (p ^ r)))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (p ^ η))) (ZMod (p ^ r)) bd 0) :
    let s' : ℤ := Classical.choose (exists_inv_zmod_prime_pow (r := r) hp hs)
    let c : ℤ := (p : ℤ) ^ (2 * η - r - u) * s'
    c • (cyclicTrivialEnd hAct - 1) = (p ^ η) • (1 : AddMonoid.End (ZMod (p ^ r))) ∧
      ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - (r - η + u)))).range ∧
      (normEnd (cyclicTrivialEnd hAct) (p ^ η) : ZMod (p ^ r) →+ _).ker =
        (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - η))).range ∧
      ((cyclicTrivialEnd hAct - 1 : AddMonoid.End (ZMod (p ^ r))) : ZMod (p ^ r) →+ _).range =
        (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - (η - u)))).range := by
  have hd : 2 ≤ p ^ η := two_le_prime_pow hp hη
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ η) := ⟨by omega⟩
  set a : ZMod (p ^ r) := ((1 + p ^ (r - η) * k : ℕ) : ZMod (p ^ r))
  have ha := cyclicTrivialEnd_pow_from_hbd hp hη hbd hAct
  let s' : ℤ := Classical.choose (exists_inv_zmod_prime_pow (r := r) hp hs)
  have hs' : (s' : ZMod (p ^ r)) * (s : ZMod (p ^ r)) = 1 :=
    Classical.choose_spec (exists_inv_zmod_prime_pow (r := r) hp hs)
  let c : ℤ := (p : ℤ) ^ (2 * η - r - u) * s'
  have hasub : a - 1 = (p : ZMod (p ^ r)) ^ (r - η + u) * ((s : ℤ) : ZMod (p ^ r)) := by
    dsimp only [a]; rw [hk]; push_cast; rw [pow_add]; ring
  have hc : c • (cyclicTrivialEnd hAct - 1) =
      (p ^ η) • (1 : AddMonoid.End (ZMod (p ^ r))) := by
    refine zsmul_sub_one_eq_nsmul_one_of_eq ha hbd hAct ?_
    rw [hasub]; dsimp only [c]; push_cast
    calc (p : ZMod (p ^ r)) ^ (2 * η - r - u) * s' *
          ((p : ZMod (p ^ r)) ^ (r - η + u) * s)
        = (p : ZMod (p ^ r)) ^ ((2 * η - r - u) + (r - η + u)) *
            ((s' : ZMod (p ^ r)) * s) := by rw [pow_add]; ring
      _ = (p : ZMod (p ^ r)) ^ η := by
          rw [show (2 * η - r - u) + (r - η + u) = η by omega, hs', mul_one]
  obtain ⟨hk₁, hrng⟩ := sub_one_ker_and_range_primePow hp hη (by omega)
    (int_not_dvd_natCast hs) hasub hbd hAct
  have hN_sum : ∑ j ∈ Finset.range (p ^ η), a ^ j = (p ^ η : ZMod (p ^ r)) := by
    have ha' : a = (1 + (p ^ (r - η + u) * s : ℕ) : ZMod (p ^ r)) := by
      dsimp only [a]; rw [hk]; push_cast; rw [pow_add]; ring
    simpa [ha'] using sum_geom_one_add_prime_pow_odd (r := r) (η := η) (u := u) (s := s)
      hp hp2 hηr
  have hk₂ : (normEnd (cyclicTrivialEnd hAct) (p ^ η) : ZMod (p ^ r) →+ _).ker =
      (AddMonoidHom.mulLeft ((p : ZMod (p ^ r)) ^ (r - η))).range := by
    rw [normEnd_cyclicTrivialEnd_eq_mulLeft ha hbd hAct, hN_sum]
    exact ker_mulLeft_primePow hηr.le
  exact ⟨hc, hk₁, hk₂,
    by simpa [show r - (r - (r - η + u)) = r - (η - u) by omega] using hrng⟩

/-- Additive isomorphism `ZMod (p ^ (r - η + u)) × ZMod (p ^ u) ≃+ CohomologyH2Socle hAct` when
`p ≠ 2`, `1 ≤ η < r`, `k = p ^ u * s` (`u < η`, `¬ p ∣ s`), and `r + u < 2 * η`. -/
noncomputable def cohomologyH2PrimePowGtLtEquiv {p η r k u s : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hη : 1 ≤ η) (hηr : η < r) (hu : u < η) (hs : ¬ p ∣ s) (hk : k = p ^ u * s)
    (hlt : r + u < 2 * η)
    {bd : TrivialLeftBrace (ZMod (p ^ η)) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hbd : bd = zmodMulActionBd (p ^ η) (p ^ r) ((1 + p ^ (r - η) * k : ℕ) : ZMod (p ^ r)))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (p ^ η))) (ZMod (p ^ r)) bd 0) :
    ZMod (p ^ (r - η + u)) × ZMod (p ^ u) ≃+ CohomologyH2Socle hAct :=
  let d := gt_lt_data hp hp2 hη hηr hu hs hk hlt hbd hAct
  cyclicCaseACohomEquiv (k₁ := r - η + u) (k₂ := u) (m := η - u) (n := η) hp
    (two_le_prime_pow hp hη) hAct d.1 d.2.1 d.2.2.1 d.2.2.2
    (by omega) (Nat.sub_le η u) hηr.le s (int_not_dvd_natCast hs) (by omega)

/-- Representative parametrization and closed-form action/cocycle formulas when `1 ≤ η`,
`p ≠ 2 → η < r`, `p = 2 → η = 1 ∧ r = 2`, `k = p ^ u * s` (`u < η`, `¬ p ∣ s`), and
`r + u < 2 * η` (which forces `p ≠ 2`). -/
theorem prime_pow_gt_lt_spec {p η r k u s : ℕ} (hp : p.Prime) (hη : 1 ≤ η)
    (hodd : p ≠ 2 → η < r) (htwo : p = 2 → η = 1 ∧ r = 2)
    (hu : u < η) (hs : ¬ p ∣ s) (hk : k = p ^ u * s) (hlt : r + u < 2 * η)
    {bd : TrivialLeftBrace (ZMod (p ^ η)) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hbd : bd = zmodMulActionBd (p ^ η) (p ^ r) ((1 + p ^ (r - η) * k : ℕ) : ZMod (p ^ r)))
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (p ^ η))) (ZMod (p ^ r)) bd 0) :
    p ≠ 2 ∧
      IsCyclicCocycleParam (two_le_prime_pow hp hη) hAct (p ^ (r - η + u)) (p ^ u)
        (fun z₁ z₂ ↦
          (((p ^ (η - u) * (z₁ + z₂) : ℕ) : ZMod (p ^ r)),
            ((p ^ (r - η) * s * z₂ : ℕ) : ZMod (p ^ r)))) ∧
      (∀ h y, bd h y =
        (∑ i ∈ Finset.range (h.toAdd.val + 1),
          (h.toAdd.val.choose i : ZMod (p ^ r)) *
            (p : ZMod (p ^ r)) ^ ((r - η + u) * i) * (s : ZMod (p ^ r)) ^ i) * y) ∧
      ∀ 𝔣₀ h l,
        (cyclicTrivialF (p ^ η) (cyclicTrivialEnd hAct) 𝔣₀).1 (h, l) =
          (∑ ℓ ∈ Finset.range h.toAdd.val,
            (p : ZMod (p ^ r)) ^ ((r - η + u) * ℓ) * (s : ZMod (p ^ r)) ^ ℓ *
              (h.toAdd.val.choose (ℓ + 1) : ZMod (p ^ r))) *
            𝔣₀ * (l.toAdd.val : ZMod (p ^ r)) := by
  have hp2 : p ≠ 2 := fun h2 ↦ by obtain ⟨h1, hr2⟩ := htwo h2; omega
  have hηr : η < r := hodd hp2
  have hd : 2 ≤ p ^ η := two_le_prime_pow hp hη
  have : NeZero (p ^ η) := ⟨by omega⟩
  have : NeZero (p ^ (r - η + u)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ u) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have ha := cyclicTrivialEnd_pow_from_hbd hp hη hbd hAct
  let s' : ℤ := Classical.choose (exists_inv_zmod_prime_pow (r := r) hp hs)
  have hs' : (s' : ZMod (p ^ r)) * (s : ZMod (p ^ r)) = 1 :=
    Classical.choose_spec (exists_inv_zmod_prime_pow (r := r) hp hs)
  let d := gt_lt_data hp hp2 hη hηr hu hs hk hlt hbd hAct
  refine ⟨hp2, isCyclicCocycleParam_of_equiv hd hAct
      (cohomologyH2PrimePowGtLtEquiv hp hp2 hη hηr hu hs hk hlt hbd hAct) _
        fun z₁ _ z₂ _ ↦ ?_,
    fun h y ↦ ?_, fun 𝔣₀ h l ↦ ?_⟩
  · have hev := cyclicCaseACohomEquiv_apply_intCast (k₁ := r - η + u) (k₂ := u) (m := η - u)
      (n := η) hp (two_le_prime_pow hp hη) hAct d.1 d.2.1 d.2.2.1 d.2.2.2
      (by omega) (Nat.sub_le η u) hηr.le s (int_not_dvd_natCast hs) (by omega) z₁ z₂
    have hγ_cast :
        (((p : ℤ) ^ (r - (r - η + u)) * z₁ + ((p : ℤ) ^ (2 * η - r - u) * s') *
            ((p : ℤ) ^ (r - η) * s * z₂) : ℤ) : ZMod (p ^ r)) =
          ((p ^ (η - u) * (z₁ + z₂) : ℕ) : ZMod (p ^ r)) := by
      rw [show r - (r - η + u) = η - u by omega]; push_cast
      have hmid : (p : ZMod (p ^ r)) ^ (2 * η - r - u) * s' *
          ((p : ZMod (p ^ r)) ^ (r - η) * s * z₂) =
          (p : ZMod (p ^ r)) ^ (η - u) * ((s' : ZMod (p ^ r)) * s) * z₂ := by
        rw [show η - u = (2 * η - r - u) + (r - η) by omega, pow_add]; ring
      rw [hmid, hs', mul_one]; ring
    have h𝔣_cast :
        (((p : ℤ) ^ (r - η) * s * z₂ : ℤ) : ZMod (p ^ r)) =
          ((p ^ (r - η) * s * z₂ : ℕ) : ZMod (p ^ r)) := by push_cast; ring
    dsimp only [s'] at hγ_cast
    simpa only [cohomologyH2PrimePowGtLtEquiv, hγ_cast, h𝔣_cast, Int.cast_natCast] using hev
  · rw [hbd, zmodMulActionBd_apply]; congr 1
    rw [show ((1 + p ^ (r - η) * k : ℕ) : ZMod (p ^ r)) =
        1 + (p : ZMod (p ^ r)) ^ (r - η + u) * s by rw [hk]; push_cast; rw [pow_add]; ring,
      one_add_pow_eq_sum_choose]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← pow_mul]; ring
  · rw [cyclicTrivialEnd_eq_mulLeft ha hbd hAct, cyclicTrivialF_mulLeft_apply]; congr 2
    rw [show ((1 + p ^ (r - η) * k : ℕ) : ZMod (p ^ r)) =
        1 + (p : ZMod (p ^ r)) ^ (r - η + u) * s by rw [hk]; push_cast; rw [pow_add]; ring,
      sum_geom_one_add]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [mul_pow, ← pow_mul]; ring

/-- Complete Section 4.2 classification of socle actions and `H²` cocycle representatives when
`p ≠ 2 → η < r` and `p = 2 → η = 1 ∧ r = 2`. -/
theorem prime_pow_extensions_gt {p η r : ℕ} (hp : p.Prime) (hη : 1 ≤ η)
    (hodd : p ≠ 2 → η < r) (htwo : p = 2 → η = 1 ∧ r = 2)
    {bd : TrivialLeftBrace (ZMod (p ^ η)) → ZMod (p ^ r) → ZMod (p ^ r)}
    (hAct : LeftBrace.IsExtensionAction (TrivialLeftBrace (ZMod (p ^ η))) (ZMod (p ^ r)) bd 0) :
    ∃! k : ℕ, k < p ^ η ∧
      bd = zmodMulActionBd (p ^ η) (p ^ r) ((1 + p ^ (r - η) * k : ℕ) : ZMod (p ^ r)) ∧
      ((k = 0 →
          IsCyclicCocycleParam (two_le_prime_pow hp hη) hAct (p ^ η) (p ^ η)
              (fun z₁ z₂ ↦ ((z₁ : ZMod (p ^ r)), ((p ^ (r - η) * z₂ : ℕ) : ZMod (p ^ r)))) ∧
            (∀ h y, bd h y = y) ∧
            ∀ 𝔣₀ h l,
              (cyclicTrivialF (p ^ η) (cyclicTrivialEnd hAct) 𝔣₀).1 (h, l) =
                𝔣₀ * (h.toAdd.val : ZMod (p ^ r)) * (l.toAdd.val : ZMod (p ^ r))) ∧
        (k ≠ 0 → ∃! us : ℕ × ℕ, us.1 < η ∧ ¬ p ∣ us.2 ∧ k = p ^ us.1 * us.2 ∧
          ((p ≠ 2 → 2 * η ≤ r + us.1 →
              IsCyclicCocycleParam (two_le_prime_pow hp hη) hAct (p ^ us.1) (p ^ η)
                  (fun z₁ z₂ ↦
                    (((p ^ (η - us.1) * z₁ : ℕ) : ZMod (p ^ r)),
                      ((p ^ (r - η) * (z₂ + us.2 * z₁) : ℕ) : ZMod (p ^ r)))) ∧
                (∀ h y, bd h y =
                  y + (p : ZMod (p ^ r)) ^ (r - η + us.1) * (us.2 : ZMod (p ^ r)) *
                    (h.toAdd.val : ZMod (p ^ r)) * y)) ∧
            (p = 2 → 2 * η ≤ r + us.1 → k = 1 ∧
              IsCyclicCocycleParam (two_le_prime_pow hp hη) hAct 2 2
                (fun z₁ z₂ ↦ ((z₁ : ZMod (p ^ r)), ((2 * z₂ + z₁ : ℕ) : ZMod (p ^ r))))) ∧
            (r + us.1 < 2 * η → p ≠ 2 ∧
              IsCyclicCocycleParam (two_le_prime_pow hp hη) hAct (p ^ (r - η + us.1)) (p ^ us.1)
                  (fun z₁ z₂ ↦
                    (((p ^ (η - us.1) * (z₁ + z₂) : ℕ) : ZMod (p ^ r)),
                      ((p ^ (r - η) * us.2 * z₂ : ℕ) : ZMod (p ^ r)))) ∧
                (∀ h y, bd h y =
                  (∑ i ∈ Finset.range (h.toAdd.val + 1),
                    (h.toAdd.val.choose i : ZMod (p ^ r)) *
                      (p : ZMod (p ^ r)) ^ ((r - η + us.1) * i) *
                      (us.2 : ZMod (p ^ r)) ^ i) * y) ∧
                ∀ 𝔣₀ h l,
                  (cyclicTrivialF (p ^ η) (cyclicTrivialEnd hAct) 𝔣₀).1 (h, l) =
                    (∑ ℓ ∈ Finset.range h.toAdd.val,
                      (p : ZMod (p ^ r)) ^ ((r - η + us.1) * ℓ) * (us.2 : ZMod (p ^ r)) ^ ℓ *
                        (h.toAdd.val.choose (ℓ + 1) : ZMod (p ^ r))) *
                      𝔣₀ * (l.toAdd.val : ZMod (p ^ r)))))) := by
  have hηr : η < r := by
    by_cases hp2 : p = 2
    · obtain ⟨h1, h2⟩ := htwo hp2; omega
    · exact hodd hp2
  obtain ⟨k, ⟨hk, hbd⟩, huniq⟩ := exists_unique_action_prime_pow_gt hp hη hodd htwo hAct
  refine ⟨k, ⟨hk, hbd, ?_, ?_⟩, fun k' ⟨hk', hbd', _, _⟩ ↦ huniq k' ⟨hk', hbd'⟩⟩
  · rintro rfl
    exact prime_pow_gt_zero_spec hp hη hηr (by simpa using hbd) hAct
  · intro hk0
    obtain ⟨us, ⟨hu, hs, hkeq⟩, hus_uniq⟩ := exists_unique_prime_pow_mul_not_dvd hp hk0 hk
    refine ⟨us, ⟨hu, hs, hkeq, ?_, ?_, ?_⟩, fun us' ⟨hu', hs', hkeq', _⟩ ↦
      hus_uniq us' ⟨hu', hs', hkeq'⟩⟩
    · intro hp2 hge
      have hspec := prime_pow_gt_odd_ge_spec hp hp2 hη hηr hu hs hkeq hge hbd hAct
      exact ⟨hspec.1, hspec.2.1⟩
    · intro hp2 _
      obtain ⟨hη1, hr2⟩ := htwo hp2
      subst hp2; subst hη1; subst hr2
      have hk1 : k = 1 := by omega
      subst hk1
      have hspec := prime_pow_gt_two_spec (by simpa using hbd) hAct
      exact ⟨rfl, hspec.1⟩
    · intro hlt
      exact prime_pow_gt_lt_spec hp hη hodd htwo hu hs hkeq hlt hbd hAct

end Section42

end Papers.arxiv_2506_12341
