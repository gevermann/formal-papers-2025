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

public import Papers.arxiv_2506_12341.PrimePowerSubquotients
public import Papers.arxiv_2506_12341.TrivialCohomology

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Trivial Left Brace Cohomology Examples for `I = ZMod p` and `I = ZMod (p ^ 2)`

Full formalization of the two multi-generator trivial left brace cohomology examples from
Section 3.3 of the source paper, wired directly into `CohomologyH2` / `CohomologyH2Socle` via
`cohomologyDataEquiv`, `TrivialCohomology`, and `PrimePowerSubquotients`:

- **Example 3.5 (`I = ℤ / p ℤ`)**: for a trivial left brace
  $H \simeq_+ \prod_{i=1}^n \mathbb{Z}/p^{\eta_i}\mathbb{Z}$ with $p$ prime and $\eta_i \ge 1$,
  every admissible extension action pair $(\blackdiamond, \Yleft)$ is automatically trivial
  ($A_i = \mathrm{Id}$, $B_i = 0$, $\Yleft = 0$), the cohomology operators $T_1, T_2, T_3, S$ all
  vanish, $\mathrm{Ho}^2_{\blackdiamond,\Yleft}(H, \mathbb{Z}/p\mathbb{Z}) \simeq_+
  (\mathbb{Z}/p\mathbb{Z})^n \times (\mathbb{Z}/p\mathbb{Z})^{n \times n}$, and every
  $2$-cocycle component $f$ is explicitly bilinear on the additive basis.
- **Example 3.6 (`I = ℤ / p^2 ℤ`, `n = 2`)**: for a trivial left brace
  $H \simeq_+ \mathbb{Z}/p^{\eta_1}\mathbb{Z} \times \mathbb{Z}/p^{\eta_2}\mathbb{Z}$ with $p$
  prime, $\eta_1, \eta_2 \ge 2$, and $\Yleft = 0$, each $A_i$ is multiplication by $1 + p b_i$
  with $0 \le b_i < p$. When some $b_i \ne 0$, renaming indices if needed so $b_1 \ne 0$ and
  applying the shear automorphism `ex36Shear` yields
  $\mathrm{Ho}^2_{\blackdiamond}(H, \mathbb{Z}/p^2\mathbb{Z}) \simeq_+
  p\mathbb{Z}_{p^2} \oplus p\mathbb{Z}_{p^2} \oplus (\mathbb{Z}_{p^2}/p\mathbb{Z}_{p^2}) \oplus
  (\mathbb{Z}_{p^2}/p\mathbb{Z}_{p^2}) \oplus p\mathbb{Z}_{p^2} \oplus p\mathbb{Z}_{p^2}$;
  when $b_1 = b_2 = 0$, all operators vanish and
  $\mathrm{Ho}^2_{\blackdiamond}(H, \mathbb{Z}/p^2\mathbb{Z}) \simeq_+
  (\mathbb{Z}/p^2\mathbb{Z})^2 \times (\mathbb{Z}/p^2\mathbb{Z})^4$.

## Main declarations

- **Example 3.5 (`I = ZMod p`)**: `exampleZp_endA_eq_one`, `exampleZp_endB_eq_zero`,
  `exampleZp_bd_eq_id`, `exampleZp_yl_eq_zero`, `exampleZp_cohomT1_eq_zero`,
  `exampleZp_cohomT2_eq_zero`, `exampleZp_cohomT3_eq_zero`, `exampleZp_cohomS_eq_zero`,
  `exampleZpCohomologyH2Equiv`, `exampleZpCohomologyH2Equiv_def`,
  `exampleZpCohomologyH2Equiv_apply`, `exampleZp_cocycle_formula`, `exists_nontrivial_exampleZp`.
- **Example 3.6 (`I = ZMod (p ^ 2)`, `n = 2`)**: `exampleZp2_exists_params`, `ex36DataEquiv`,
  `ex36PairEquiv`, `ex36T1CodEquiv`, `ex36T2CodEquiv`, `ex36T3CodEquiv`, `exampleZp2_cohomT1_eq`,
  `exampleZp2_cohomT2_eq`, `exampleZp2_cohomT3_eq`, `exampleZp2_cohomS_eq`,
  `exists_inv_mod_prime`, `primeSqMultipleSubgroup`, `exampleZp2NonzeroCohomologyH2Equiv`,
  `exampleZp2NonzeroCohomologyH2Equiv_mk`, `exampleZp2ExistsEquiv_of_ne_zero`,
  `exampleZp2Zero_cohomT1_eq_zero`, `exampleZp2Zero_cohomT2_eq_zero`,
  `exampleZp2Zero_cohomT3_eq_zero`, `exampleZp2Zero_cohomS_eq_zero`,
  `exampleZp2ZeroCohomologyH2Equiv`, `exampleZp2ZeroCohomologyH2Equiv_def`,
  `exampleZp2ZeroCohomologyH2Equiv_apply`, `exampleZp2ZeroCohomologyH2TupleEquiv`,
  `exampleZp2ZeroCohomologyH2TupleEquiv_def`, `exists_nontrivial_exampleZp2_nonzero`,
  `exists_nontrivial_exampleZp2_zero`.

## Source correspondence

From `Coh_Linear_Cycle_Sets_Adjoint_Group_Finite_Abelian_21-09-25.tex`, Section 3.3
(lines 1487–1521):
- Example `\label{caso trivial I= Zp}` (lines 1487–1494): `exampleZp_endA_eq_one`,
  `exampleZp_endB_eq_zero`, `exampleZp_bd_eq_id`, `exampleZp_yl_eq_zero`,
  `exampleZp_cohomT1_eq_zero`, `exampleZp_cohomT2_eq_zero`, `exampleZp_cohomT3_eq_zero`,
  `exampleZp_cohomS_eq_zero`, `exampleZpCohomologyH2Equiv`, `exampleZp_cocycle_formula`.
- Example `\label{caso trivial I= Zp^2}` (lines 1496–1521): `exampleZp2_exists_params`,
  `exampleZp2_cohomT1_eq`, `exampleZp2_cohomT2_eq`, `exampleZp2_cohomT3_eq`,
  `exampleZp2_cohomS_eq`, `exampleZp2NonzeroCohomologyH2Equiv`,
  `exampleZp2ExistsEquiv_of_ne_zero`, `exampleZp2ZeroCohomologyH2Equiv`,
  `exampleZp2ZeroCohomologyH2TupleEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_12341

section PrivateHelpers

private lemma prime_pow_ge_two {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) : 2 ≤ p ^ e :=
  hp.two_le.trans (Nat.le_self_pow (by omega) p)

private lemma prime_pow_ge_one {p e : ℕ} (hp : p.Prime) : 1 ≤ p ^ e :=
  Nat.one_le_pow e p hp.pos

private lemma orderedEndProd_one {n : ℕ} {I : Type*} [AddCommGroup I] (e : Fin n → ℕ) :
    orderedEndProd (fun _ : Fin n ↦ (1 : AddMonoid.End I)) e = 1 := by
  induction n with
  | zero => exact orderedEndProd_zero _ _
  | succ n ih =>
    rw [orderedEndProd_succ, one_pow, one_mul]
    exact ih (fun i ↦ e i.succ)

private lemma tailEndProd_one {n : ℕ} {I : Type*} [AddCommGroup I] (k : Fin n → ℕ) (j : Fin n) :
    tailEndProd (fun _ : Fin n ↦ (1 : AddMonoid.End I)) k j = 1 := by
  rw [tailEndProd_def]
  exact orderedEndProd_one _

private lemma end_mulLeft_apply {R : Type*} [NonUnitalNonAssocSemiring R] (a x : R) :
    AddMonoid.End.mulLeft a x = a * x := rfl

private lemma addMonoidHom_mulLeft_apply {R : Type*} [NonUnitalNonAssocSemiring R] (a x : R) :
    AddMonoidHom.mulLeft a x = a * x := rfl

/-- When all four cohomology operators `T₁, T₂, T₃, S` vanish on a trivial left brace `H`,
`cohomologyDataEquiv` simplifies to a direct additive equivalence
`((Fin n → I) × (Fin n → Fin n → I)) ≃+ CohomologyH2 hAct`. -/
noncomputable def cohomologyH2EquivOfZeroMaps {n : ℕ} {d : Fin n → ℕ}
    {H I : Type*} [LeftBrace H] [AddCommGroup I]
    {bd : H → I → I} {yl : I → H → I}
    (hTriv : LeftBrace.IsTrivial H) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (hT1 : cohomT1 hAct eAdd hd (trivialMulEquiv hTriv eAdd) = 0)
    (hT2 : cohomT2 hAct eAdd hd (trivialMulEquiv hTriv eAdd) = 0)
    (hT3 : cohomT3 hAct eAdd hd (trivialMulEquiv hTriv eAdd) = 0)
    (hS : cohomS hAct eAdd (trivialMulEquiv hTriv eAdd) = 0) :
    (Fin n → I) × (Fin n → Fin n → I) ≃+ CohomologyH2 hAct :=
  let eMul := trivialMulEquiv hTriv eAdd
  let hr : ∀ i, 1 ≤ d i := fun i ↦ by have := hd i; omega
  let K := (cohomT1 hAct eAdd hd eMul).ker ⊓
    (cohomT2 hAct eAdd hd eMul).ker ⊓ (cohomT3 hAct eAdd hd eMul).ker
  let hK : K = ⊤ := by
    simp only [K, eMul, hT1, hT2, hT3, AddMonoidHom.ker_zero, inf_top_eq]
  let hB : (cohomS hAct eAdd eMul).range.addSubgroupOf K = ⊥ := by
    ext ⟨x, hx⟩
    simp only [AddSubgroup.mem_addSubgroupOf, eMul, hS, AddMonoidHom.range_zero,
      AddSubgroup.mem_bot, Subtype.ext_iff, ZeroMemClass.coe_zero]
  let eTop : (Fin n → I) × (Fin n → Fin n → I) ≃+ ↥K :=
    AddSubgroup.topEquiv.symm.trans (AddEquiv.addSubgroupCongr hK.symm)
  let eQuot : ↥K ≃+ ↥K ⧸ (cohomS hAct eAdd eMul).range.addSubgroupOf K :=
    QuotientAddGroup.quotientBot.symm.trans (QuotientAddGroup.quotientAddEquivOfEq hB.symm)
  (eTop.trans eQuot).trans (cohomologyDataEquiv hAct eAdd hd eMul hr)

private lemma cohomologyH2EquivOfZeroMaps_apply {n : ℕ} {d : Fin n → ℕ}
    {H I : Type*} [LeftBrace H] [AddCommGroup I]
    {bd : H → I → I} {yl : I → H → I}
    (hTriv : LeftBrace.IsTrivial H) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (hT1 : cohomT1 hAct eAdd hd (trivialMulEquiv hTriv eAdd) = 0)
    (hT2 : cohomT2 hAct eAdd hd (trivialMulEquiv hTriv eAdd) = 0)
    (hT3 : cohomT3 hAct eAdd hd (trivialMulEquiv hTriv eAdd) = 0)
    (hS : cohomS hAct eAdd (trivialMulEquiv hTriv eAdd) = 0)
    (x : (Fin n → I) × (Fin n → Fin n → I))
    (hx : x ∈ (cohomT1 hAct eAdd hd (trivialMulEquiv hTriv eAdd)).ker ⊓
      (cohomT2 hAct eAdd hd (trivialMulEquiv hTriv eAdd)).ker ⊓
      (cohomT3 hAct eAdd hd (trivialMulEquiv hTriv eAdd)).ker) :
    cohomologyH2EquivOfZeroMaps hTriv eAdd hd hAct hT1 hT2 hT3 hS x =
      CohomologyH2.mk (cohomDataToTwoCocycle hAct eAdd hd (trivialMulEquiv hTriv eAdd)
        (fun i ↦ by have := hd i; omega) ⟨x, hx⟩) := by
  dsimp only [cohomologyH2EquivOfZeroMaps]
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.trans_apply]
  change cohomologyDataEquiv hAct eAdd hd (trivialMulEquiv hTriv eAdd)
      (fun i ↦ by have := hd i; omega) (QuotientAddGroup.mk ⟨x, _⟩) = _
  rw [cohomologyDataEquiv_mk]

end PrivateHelpers

/-! ### 1. Example `\label{caso trivial I= Zp}` (`I = ZMod p`) -/

section ExampleZp

variable {p n : ℕ} {η : Fin n → ℕ} {H : Type*} [LeftBrace H]
variable {bd : H → ZMod p → ZMod p} {yl : ZMod p → H → ZMod p}

private lemma zmod_prime_end_eq_one_of_pow_prime_pow (hp : p.Prime) {e : ℕ}
    {M : AddMonoid.End (ZMod p)} (hM : M ^ (p ^ e) = 1) : M = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : (M 1) ^ (p ^ e) = 1 := (addMonoidEndZMod_pow_eq_one_iff M (p ^ e)).mp hM
  rw [ZMod.pow_card_pow] at h1
  exact (addMonoidEndZModRingEquiv p).injective (by simpa using h1)

/-- Example `\label{caso trivial I= Zp}` (line 1488): for prime $p$ and any admissible extension
action on $I = \mathbb{Z}/p\mathbb{Z}$ by a trivial left brace
$H \simeq_+ \prod_i \mathbb{Z}/p^{\eta_i}\mathbb{Z}$, each generator endomorphism $A_i$ equals
$\mathrm{Id}$. -/
theorem exampleZp_endA_eq_one (hp : p.Prime) (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin n, ZMod (p ^ η i)) ≃+ H)
    (hAct : LeftBrace.IsExtensionAction H (ZMod p) bd yl) (i : Fin n) :
    endA eAdd hAct i = 1 :=
  zmod_prime_end_eq_one_of_pow_prime_pow hp
    ((isTrivialActionEndos_of_isExtensionAction hTriv eAdd hAct).pow_eq_one i)

/-- Example `\label{caso trivial I= Zp}` (line 1493): for prime $p$ and any admissible extension
action on $I = \mathbb{Z}/p\mathbb{Z}$, $(\mathrm{Id} - B_i)^{p^{\eta_i}} = \mathrm{Id}$
automatically forces $B_i = 0$. -/
theorem exampleZp_endB_eq_zero (hp : p.Prime) (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin n, ZMod (p ^ η i)) ≃+ H)
    (hAct : LeftBrace.IsExtensionAction H (ZMod p) bd yl) (i : Fin n) :
    endB eAdd hAct i = 0 := by
  have hsub := (isTrivialActionEndos_of_isExtensionAction hTriv eAdd hAct).sub_mul_pow_eq_one i
  rw [exampleZp_endA_eq_one hp hTriv eAdd hAct i, one_mul] at hsub
  have h1 : (1 : AddMonoid.End (ZMod p)) - endB eAdd hAct i = 1 :=
    zmod_prime_end_eq_one_of_pow_prime_pow hp hsub
  exact sub_eq_self.mp h1

/-- Example `\label{caso trivial I= Zp}`: the left action $\blackdiamond$ is automatically
trivial (`bd = fun _ y ↦ y`). -/
theorem exampleZp_bd_eq_id (hp : p.Prime) (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin n, ZMod (p ^ η i)) ≃+ H)
    (hAct : LeftBrace.IsExtensionAction H (ZMod p) bd yl) :
    bd = fun _ y ↦ y := by
  have : ∀ i, NeZero (p ^ η i) := fun i ↦ ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← trivialActionBd_endA hTriv eAdd hAct]
  ext h y
  rw [trivialActionBd_apply]
  have hA : endA eAdd hAct = fun _ ↦ 1 := funext (exampleZp_endA_eq_one hp hTriv eAdd hAct)
  rw [hA, orderedEndProd_one]
  rfl

/-- Example `\label{caso trivial I= Zp}` (line 1493): the right action $\Yleft$ is automatically
zero (`yl = 0`). -/
theorem exampleZp_yl_eq_zero (hp : p.Prime) (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin n, ZMod (p ^ η i)) ≃+ H)
    (hAct : LeftBrace.IsExtensionAction H (ZMod p) bd yl) :
    yl = 0 := by
  have : ∀ i, NeZero (p ^ η i) := fun i ↦ ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← trivialActionYl_endB eAdd hAct]
  ext y h
  rw [trivialActionYl_apply]
  simp [exampleZp_endB_eq_zero hp hTriv eAdd hAct]

private lemma prime_pow_nsmul_zmod_eq_zero {e : ℕ} (he : 1 ≤ e) (z : ZMod p) :
    p ^ e • z = 0 := by
  rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff (p ^ e) p).mpr (dvd_pow_self p (by omega)), zero_mul]

/-- Example `\label{caso trivial I= Zp}` (line 1489): $T_1 = 0$ on `ZMod p`. -/
theorem exampleZp_cohomT1_eq_zero (hp : p.Prime) (hη : ∀ i, 1 ≤ η i)
    (hTriv : LeftBrace.IsTrivial H) (eAdd : (∀ i : Fin n, ZMod (p ^ η i)) ≃+ H)
    (hd : ∀ i, 2 ≤ p ^ η i) (hAct : LeftBrace.IsExtensionAction H (ZMod p) bd yl) :
    cohomT1 hAct eAdd hd (trivialMulEquiv hTriv eAdd) = 0 := by
  ext x j i
  rw [cohomT1_trivial_apply hTriv hAct eAdd hd, exampleZp_endA_eq_one hp hTriv eAdd hAct j,
    prime_pow_nsmul_zmod_eq_zero (hη i)]
  simp

/-- Example `\label{caso trivial I= Zp}` (line 1489): $T_2 = 0$ on `ZMod p`. -/
theorem exampleZp_cohomT2_eq_zero (hp : p.Prime) (hη : ∀ i, 1 ≤ η i)
    (hTriv : LeftBrace.IsTrivial H) (eAdd : (∀ i : Fin n, ZMod (p ^ η i)) ≃+ H)
    (hd : ∀ i, 2 ≤ p ^ η i) (hAct : LeftBrace.IsExtensionAction H (ZMod p) bd yl) :
    cohomT2 hAct eAdd hd (trivialMulEquiv hTriv eAdd) = 0 := by
  rcases exampleZp_yl_eq_zero hp hTriv eAdd hAct with rfl
  ext x j i
  rw [cohomT2_trivial_socle_apply hTriv hAct eAdd hd, exampleZp_endA_eq_one hp hTriv eAdd hAct j]
  simpa using prime_pow_nsmul_zmod_eq_zero (hη j) (x.2 j i)

/-- Example `\label{caso trivial I= Zp}` (line 1489): $T_3 = 0$ on `ZMod p`. -/
theorem exampleZp_cohomT3_eq_zero (hp : p.Prime)
    (hTriv : LeftBrace.IsTrivial H) (eAdd : (∀ i : Fin n, ZMod (p ^ η i)) ≃+ H)
    (hd : ∀ i, 2 ≤ p ^ η i) (hAct : LeftBrace.IsExtensionAction H (ZMod p) bd yl) :
    cohomT3 hAct eAdd hd (trivialMulEquiv hTriv eAdd) = 0 := by
  rcases exampleZp_yl_eq_zero hp hTriv eAdd hAct with rfl
  ext x q k
  rw [cohomT3_trivial_socle_apply hTriv hAct eAdd hd,
    exampleZp_endA_eq_one hp hTriv eAdd hAct q.1.1,
    exampleZp_endA_eq_one hp hTriv eAdd hAct q.1.2]
  simp

/-- Example `\label{caso trivial I= Zp}` (line 1489): $S = 0$ on `ZMod p`. -/
theorem exampleZp_cohomS_eq_zero (hp : p.Prime) (hη : ∀ i, 1 ≤ η i)
    (hTriv : LeftBrace.IsTrivial H) (eAdd : (∀ i : Fin n, ZMod (p ^ η i)) ≃+ H)
    (hAct : LeftBrace.IsExtensionAction H (ZMod p) bd yl) :
    cohomS hAct eAdd (trivialMulEquiv hTriv eAdd) = 0 := by
  rcases exampleZp_yl_eq_zero hp hTriv eAdd hAct with rfl
  have hd : ∀ i, 2 ≤ p ^ η i := fun i ↦ prime_pow_ge_two hp (hη i)
  refine AddMonoidHom.ext fun t₀ ↦ ?_
  rw [cohomS_trivial_socle_apply hTriv hAct eAdd hd]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ funext fun i ↦ ?_)
  · simpa using prime_pow_nsmul_zmod_eq_zero (hη i) (t₀ i)
  · simp [exampleZp_endA_eq_one hp hTriv eAdd hAct]

/-- Example `\label{caso trivial I= Zp}` (line 1489): full additive cohomology isomorphism
`((Fin n → ZMod p) × (Fin n → Fin n → ZMod p)) ≃+ CohomologyH2 hAct` induced by
`cohomologyDataEquiv` (applies verbatim to `CohomologyH2Socle hAct` when `yl = 0`). -/
noncomputable def exampleZpCohomologyH2Equiv (hp : p.Prime) (hη : ∀ i, 1 ≤ η i)
    (hTriv : LeftBrace.IsTrivial H) (eAdd : (∀ i : Fin n, ZMod (p ^ η i)) ≃+ H)
    (hAct : LeftBrace.IsExtensionAction H (ZMod p) bd yl) :
    (Fin n → ZMod p) × (Fin n → Fin n → ZMod p) ≃+ CohomologyH2 hAct :=
  let hd : ∀ i, 2 ≤ p ^ η i := fun i ↦ prime_pow_ge_two hp (hη i)
  cohomologyH2EquivOfZeroMaps hTriv eAdd hd hAct
    (exampleZp_cohomT1_eq_zero hp hη hTriv eAdd hd hAct)
    (exampleZp_cohomT2_eq_zero hp hη hTriv eAdd hd hAct)
    (exampleZp_cohomT3_eq_zero hp hTriv eAdd hd hAct)
    (exampleZp_cohomS_eq_zero hp hη hTriv eAdd hAct)

/-- Definitional equation for `exampleZpCohomologyH2Equiv`. -/
theorem exampleZpCohomologyH2Equiv_def (hp : p.Prime) (hη : ∀ i, 1 ≤ η i)
    (hTriv : LeftBrace.IsTrivial H) (eAdd : (∀ i : Fin n, ZMod (p ^ η i)) ≃+ H)
    (hAct : LeftBrace.IsExtensionAction H (ZMod p) bd yl) (hd : ∀ i, 2 ≤ p ^ η i) :
    exampleZpCohomologyH2Equiv hp hη hTriv eAdd hAct =
      cohomologyH2EquivOfZeroMaps hTriv eAdd hd hAct
        (exampleZp_cohomT1_eq_zero hp hη hTriv eAdd hd hAct)
        (exampleZp_cohomT2_eq_zero hp hη hTriv eAdd hd hAct)
        (exampleZp_cohomT3_eq_zero hp hTriv eAdd hd hAct)
        (exampleZp_cohomS_eq_zero hp hη hTriv eAdd hAct) := by
  rfl

/-- Explicit evaluation of `exampleZpCohomologyH2Equiv` on a generator-data pair `x`. -/
theorem exampleZpCohomologyH2Equiv_apply (hp : p.Prime) (hη : ∀ i, 1 ≤ η i)
    (hTriv : LeftBrace.IsTrivial H) (eAdd : (∀ i : Fin n, ZMod (p ^ η i)) ≃+ H)
    (hAct : LeftBrace.IsExtensionAction H (ZMod p) bd yl)
    (x : (Fin n → ZMod p) × (Fin n → Fin n → ZMod p))
    (hd : ∀ i, 2 ≤ p ^ η i) (hr : ∀ i, 1 ≤ p ^ η i)
    (hx : x ∈ (cohomT1 hAct eAdd hd (trivialMulEquiv hTriv eAdd)).ker ⊓
      (cohomT2 hAct eAdd hd (trivialMulEquiv hTriv eAdd)).ker ⊓
      (cohomT3 hAct eAdd hd (trivialMulEquiv hTriv eAdd)).ker) :
    exampleZpCohomologyH2Equiv hp hη hTriv eAdd hAct x =
      CohomologyH2.mk (cohomDataToTwoCocycle hAct eAdd hd
        (trivialMulEquiv hTriv eAdd) hr ⟨x, hx⟩) :=
  cohomologyH2EquivOfZeroMaps_apply hTriv eAdd hd hAct
    (exampleZp_cohomT1_eq_zero hp hη hTriv eAdd hd hAct)
    (exampleZp_cohomT2_eq_zero hp hη hTriv eAdd hd hAct)
    (exampleZp_cohomT3_eq_zero hp hTriv eAdd hd hAct)
    (exampleZp_cohomS_eq_zero hp hη hTriv eAdd hAct) x hx

/-- Example `\label{caso trivial I= Zp}` (line 1491): explicit bilinear cocycle evaluation
`f(∑ k_j e_j, ∑ λ_i e_i) = ∑_j ∑_i (k_j * λ_i) • f(e_j, e_i)`. -/
theorem exampleZp_cocycle_formula (hp : p.Prime) (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin n, ZMod (p ^ η i)) ≃+ H) (hd : ∀ i, 2 ≤ p ^ η i)
    (hAct : LeftBrace.IsExtensionAction H (ZMod p) bd yl)
    {γ : Fin n → ZMod p} {f : AddGroup.pointedTwoCochains H (ZMod p)}
    (hcoc : ((stdSymmCocycleOn eAdd hd γ).1, -f) ∈ twoCocycles hAct)
    {k lam : Fin n → ℕ} (hk : ∀ j : Fin n, k j < p ^ η j)
    (hlam : ∀ i : Fin n, lam i < p ^ η i) :
    f.1 (∑ j : Fin n, k j • addBasis eAdd j, ∑ i : Fin n, lam i • addBasis eAdd i) =
      ∑ j : Fin n, ∑ i : Fin n, (k j * lam i) • f.1 (addBasis eAdd j, addBasis eAdd i) := by
  rcases exampleZp_yl_eq_zero hp hTriv eAdd hAct with rfl
  rw [trivial_socle_cocycle_formula hTriv hAct eAdd hd hcoc hk hlam]
  have hA : endA eAdd hAct = fun _ ↦ 1 := funext (exampleZp_endA_eq_one hp hTriv eAdd hAct)
  simp only [hA, one_pow, tailEndProd_one, mul_one, AddMonoid.End.one_apply, Finset.sum_const,
    Finset.card_range, Finset.smul_sum, mul_nsmul']

end ExampleZp

/-! ### 2. Example `\label{caso trivial I= Zp^2}` (`I = ZMod (p ^ 2)`, `n = 2`) -/

section ExampleZp2

private lemma zmod_prime_sq_pow_eq_one_exists {p η : ℕ} (hp : p.Prime) (hη : 1 ≤ η)
    (a : ZMod (p ^ 2)) (ha : a ^ (p ^ η) = 1) :
    ∃ b < p, a = 1 + (p : ZMod (p ^ 2)) * (b : ZMod (p ^ 2)) := by
  have hmin : min (2 - 1) η = 1 := by omega
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨b, hb, rfl⟩ := (pow_two_pow_eq_one_iff_le_two_zmod (r := 2) (η := η)
      (by decide) le_rfl a).mp ha
    rw [hmin, pow_one] at hb
    exact ⟨b, hb, by simp [hmin]⟩
  · obtain ⟨b, hb, rfl⟩ := (pow_prime_pow_eq_one_iff_odd_zmod hp hp2 (r := 2) (η := η)
      (by decide) a).mp ha
    rw [hmin, pow_one] at hb
    exact ⟨b, hb, by simp [hmin]⟩

/-- Example `\label{caso trivial I= Zp^2}` (line 1496): for prime $p$ and $\eta_1, \eta_2 \ge 2$,
every admissible socle extension action on $I = \mathbb{Z}/p^2\mathbb{Z}$ has generator
endomorphisms $A_i = \mathrm{mulLeft}(1 + p b_i)$ for some $0 \le b_1, b_2 < p$. -/
theorem exampleZp2_exists_params {p η₁ η₂ : ℕ} (hp : p.Prime) (hη₁ : 2 ≤ η₁) (hη₂ : 2 ≤ η₂)
    {H : Type*} [LeftBrace H] (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin 2, ZMod (![p ^ η₁, p ^ η₂] i)) ≃+ H)
    {bd : H → ZMod (p ^ 2) → ZMod (p ^ 2)}
    (hAct : LeftBrace.IsExtensionAction H (ZMod (p ^ 2)) bd 0) :
    ∃ b₁ b₂ : ℕ, b₁ < p ∧ b₂ < p ∧
      endA eAdd hAct 0 = AddMonoid.End.mulLeft (1 + (p : ZMod (p ^ 2)) * b₁) ∧
      endA eAdd hAct 1 = AddMonoid.End.mulLeft (1 + (p : ZMod (p ^ 2)) * b₂) := by
  have hEnd := isTrivialActionEndos_of_isExtensionAction hTriv eAdd hAct
  have ha0 : (endA eAdd hAct 0 1) ^ (p ^ η₁) = 1 :=
    (addMonoidEndZMod_pow_eq_one_iff (endA eAdd hAct 0) (p ^ η₁)).mp (hEnd.pow_eq_one 0)
  have ha1 : (endA eAdd hAct 1 1) ^ (p ^ η₂) = 1 :=
    (addMonoidEndZMod_pow_eq_one_iff (endA eAdd hAct 1) (p ^ η₂)).mp (hEnd.pow_eq_one 1)
  obtain ⟨b₁, hb₁, h0⟩ := zmod_prime_sq_pow_eq_one_exists hp (by omega) _ ha0
  obtain ⟨b₂, hb₂, h1⟩ := zmod_prime_sq_pow_eq_one_exists hp (by omega) _ ha1
  refine ⟨b₁, b₂, hb₁, hb₂, ?_, ?_⟩
  · rw [← h0]; exact addMonoidEndZMod_eq_mulLeft (endA eAdd hAct 0)
  · rw [← h1]; exact addMonoidEndZMod_eq_mulLeft (endA eAdd hAct 1)

/-- Additive equivalence identifying `((Fin 2 → I) × (Fin 2 → Fin 2 → I))` with `I^6` in the
coordinate order `(y₁, y₂, y₁₁, y₁₂, y₂₁, y₂₂) = (γ 0, γ 1, f 0 0, f 0 1, f 1 0, f 1 1)`. -/
def ex36DataEquiv (I : Type*) [AddCommGroup I] :
    (Fin 2 → I) × (Fin 2 → Fin 2 → I) ≃+ I × I × I × I × I × I where
  toFun x := (x.1 0, x.1 1, x.2 0 0, x.2 0 1, x.2 1 0, x.2 1 1)
  invFun y := (![y.1, y.2.1], ![![y.2.2.1, y.2.2.2.1], ![y.2.2.2.2.1, y.2.2.2.2.2]])
  left_inv x := Prod.ext (funext fun i ↦ by fin_cases i <;> rfl)
    (funext fun j ↦ funext fun i ↦ by fin_cases j <;> fin_cases i <;> rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Definitional equation for `ex36DataEquiv`. -/
theorem ex36DataEquiv_def (I : Type*) [AddCommGroup I] :
    ⇑(ex36DataEquiv I) = fun x ↦ (x.1 0, x.1 1, x.2 0 0, x.2 0 1, x.2 1 0, x.2 1 1) := by rfl

@[simp, grind =]
theorem ex36DataEquiv_apply (I : Type*) [AddCommGroup I]
    (x : (Fin 2 → I) × (Fin 2 → Fin 2 → I)) :
    ex36DataEquiv I x = (x.1 0, x.1 1, x.2 0 0, x.2 0 1, x.2 1 0, x.2 1 1) := by rfl

@[simp, grind =]
theorem ex36DataEquiv_symm_apply (I : Type*) [AddCommGroup I]
    (y : I × I × I × I × I × I) :
    (ex36DataEquiv I).symm y =
      (![y.1, y.2.1], ![![y.2.2.1, y.2.2.2.1], ![y.2.2.2.2.1, y.2.2.2.2.2]]) := by rfl

/-- Additive equivalence identifying `Fin 2 → I` with `I × I`. -/
def ex36PairEquiv (I : Type*) [AddCommGroup I] : (Fin 2 → I) ≃+ I × I where
  toFun t := (t 0, t 1)
  invFun y := ![y.1, y.2]
  left_inv t := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Definitional equation for `ex36PairEquiv`. -/
theorem ex36PairEquiv_def (I : Type*) [AddCommGroup I] :
    ⇑(ex36PairEquiv I) = fun t ↦ (t 0, t 1) := by rfl

@[simp, grind =]
theorem ex36PairEquiv_apply (I : Type*) [AddCommGroup I] (t : Fin 2 → I) :
    ex36PairEquiv I t = (t 0, t 1) := by rfl

@[simp, grind =]
theorem ex36PairEquiv_symm_apply (I : Type*) [AddCommGroup I] (y : I × I) :
    (ex36PairEquiv I).symm y = ![y.1, y.2] := by rfl

/-- Additive equivalence identifying the codomain of `cohomT1` for `n = 2` with `I^4` in order
`(T₁ 0 0, T₁ 1 0, T₁ 0 1, T₁ 1 1)`. -/
def ex36T1CodEquiv (I : Type*) [AddCommGroup I] :
    (Fin 2 → Fin 2 → I) ≃+ I × I × I × I where
  toFun g := (g 0 0, g 1 0, g 0 1, g 1 1)
  invFun y := ![![y.1, y.2.2.1], ![y.2.1, y.2.2.2]]
  left_inv g := funext fun j ↦ funext fun i ↦ by fin_cases j <;> fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem ex36T1CodEquiv_apply (I : Type*) [AddCommGroup I] (g : Fin 2 → Fin 2 → I) :
    ex36T1CodEquiv I g = (g 0 0, g 1 0, g 0 1, g 1 1) := by rfl

/-- Additive equivalence identifying the codomain of `cohomT2` for `n = 2` with `I^4` in order
`(T₂ 0 0, T₂ 0 1, T₂ 1 0, T₂ 1 1)`. -/
def ex36T2CodEquiv (I : Type*) [AddCommGroup I] :
    (Fin 2 → Fin 2 → I) ≃+ I × I × I × I where
  toFun g := (g 0 0, g 0 1, g 1 0, g 1 1)
  invFun y := ![![y.1, y.2.1], ![y.2.2.1, y.2.2.2]]
  left_inv g := funext fun j ↦ funext fun i ↦ by fin_cases j <;> fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem ex36T2CodEquiv_apply (I : Type*) [AddCommGroup I] (g : Fin 2 → Fin 2 → I) :
    ex36T2CodEquiv I g = (g 0 0, g 0 1, g 1 0, g 1 1) := by rfl

/-- Additive equivalence identifying the codomain of `cohomT3` for `n = 2` with `I × I`. -/
def ex36T3CodEquiv (I : Type*) [AddCommGroup I] :
    ({q : Fin 2 × Fin 2 // q.1 < q.2} → Fin 2 → I) ≃+ I × I where
  toFun g := (g ⟨(0, 1), by decide⟩ 0, g ⟨(0, 1), by decide⟩ 1)
  invFun y _ k := ![y.1, y.2] k
  left_inv g := funext fun ⟨⟨i, j⟩, hij⟩ ↦ funext fun k ↦ by
    fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
    fin_cases k <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem ex36T3CodEquiv_apply (I : Type*) [AddCommGroup I]
    (g : {q : Fin 2 × Fin 2 // q.1 < q.2} → Fin 2 → I) :
    ex36T3CodEquiv I g = (g ⟨(0, 1), by decide⟩ 0, g ⟨(0, 1), by decide⟩ 1) := by rfl

/-- For prime `p` and `2 ≤ η₁, η₂`, both cyclic orders `![p ^ η₁, p ^ η₂] i` are at least `2`. -/
theorem ex36_hd {p η₁ η₂ : ℕ} (hp : p.Prime) (hη₁ : 2 ≤ η₁) (hη₂ : 2 ≤ η₂) :
    ∀ i : Fin 2, 2 ≤ ![p ^ η₁, p ^ η₂] i := fun i ↦ by
  fin_cases i
  · exact prime_pow_ge_two hp (by omega)
  · exact prime_pow_ge_two hp (by omega)

/-- Bridge between `cohomT1` and `ex36T1` under `ex36DataEquiv` and `ex36T1CodEquiv`. -/
theorem exampleZp2_cohomT1_eq {p η₁ η₂ b₁ b₂ : ℕ}
    {H : Type*} [LeftBrace H] (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin 2, ZMod (![p ^ η₁, p ^ η₂] i)) ≃+ H)
    (hd : ∀ i : Fin 2, 2 ≤ ![p ^ η₁, p ^ η₂] i)
    {bd : H → ZMod (p ^ 2) → ZMod (p ^ 2)}
    (hAct : LeftBrace.IsExtensionAction H (ZMod (p ^ 2)) bd 0)
    (hA0 : endA eAdd hAct 0 = AddMonoid.End.mulLeft (1 + (p : ZMod (p ^ 2)) * b₁))
    (hA1 : endA eAdd hAct 1 = AddMonoid.End.mulLeft (1 + (p : ZMod (p ^ 2)) * b₂))
    (x : (Fin 2 → ZMod (p ^ 2)) × (Fin 2 → Fin 2 → ZMod (p ^ 2))) :
    ex36T1CodEquiv (ZMod (p ^ 2)) (cohomT1 hAct eAdd hd (trivialMulEquiv hTriv eAdd) x) =
      ex36T1 p η₁ η₂ b₁ b₂ (ex36DataEquiv (ZMod (p ^ 2)) x) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
  · change cohomT1 hAct eAdd hd (trivialMulEquiv hTriv eAdd) x _ _ = _
    rw [cohomT1_trivial_socle_apply hTriv hAct eAdd hd]
    simp only [ex36T1_apply, ex36DataEquiv_apply, hA0, hA1, end_mulLeft_apply, nsmul_eq_mul,
      Nat.cast_pow, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- Bridge between `cohomT2` and `ex36T2` under `ex36DataEquiv` and `ex36T2CodEquiv`. -/
theorem exampleZp2_cohomT2_eq {p η₁ η₂ b₁ b₂ : ℕ}
    {H : Type*} [LeftBrace H] (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin 2, ZMod (![p ^ η₁, p ^ η₂] i)) ≃+ H)
    (hd : ∀ i : Fin 2, 2 ≤ ![p ^ η₁, p ^ η₂] i)
    {bd : H → ZMod (p ^ 2) → ZMod (p ^ 2)}
    (hAct : LeftBrace.IsExtensionAction H (ZMod (p ^ 2)) bd 0)
    (hA0 : endA eAdd hAct 0 = AddMonoid.End.mulLeft (1 + (p : ZMod (p ^ 2)) * b₁))
    (hA1 : endA eAdd hAct 1 = AddMonoid.End.mulLeft (1 + (p : ZMod (p ^ 2)) * b₂))
    (x : (Fin 2 → ZMod (p ^ 2)) × (Fin 2 → Fin 2 → ZMod (p ^ 2))) :
    ex36T2CodEquiv (ZMod (p ^ 2)) (cohomT2 hAct eAdd hd (trivialMulEquiv hTriv eAdd) x) =
      ex36T2 p η₁ η₂ b₁ b₂ (ex36DataEquiv (ZMod (p ^ 2)) x) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
  · change cohomT2 hAct eAdd hd (trivialMulEquiv hTriv eAdd) x _ _ = _
    rw [cohomT2_trivial_socle_apply hTriv hAct eAdd hd]
    simp only [ex36T2_apply, ex36DataEquiv_apply, hA0, hA1, addMonoidEndZMod_pow_apply,
      end_mulLeft_apply, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_mul]

/-- Bridge between `cohomT3` and `ex36T3` under `ex36DataEquiv` and `ex36T3CodEquiv`. -/
theorem exampleZp2_cohomT3_eq {p η₁ η₂ b₁ b₂ : ℕ}
    {H : Type*} [LeftBrace H] (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin 2, ZMod (![p ^ η₁, p ^ η₂] i)) ≃+ H)
    (hd : ∀ i : Fin 2, 2 ≤ ![p ^ η₁, p ^ η₂] i)
    {bd : H → ZMod (p ^ 2) → ZMod (p ^ 2)}
    (hAct : LeftBrace.IsExtensionAction H (ZMod (p ^ 2)) bd 0)
    (hA0 : endA eAdd hAct 0 = AddMonoid.End.mulLeft (1 + (p : ZMod (p ^ 2)) * b₁))
    (hA1 : endA eAdd hAct 1 = AddMonoid.End.mulLeft (1 + (p : ZMod (p ^ 2)) * b₂))
    (x : (Fin 2 → ZMod (p ^ 2)) × (Fin 2 → Fin 2 → ZMod (p ^ 2))) :
    ex36T3CodEquiv (ZMod (p ^ 2)) (cohomT3 hAct eAdd hd (trivialMulEquiv hTriv eAdd) x) =
      ex36T3 p b₁ b₂ (ex36DataEquiv (ZMod (p ^ 2)) x) := by
  refine Prod.ext ?_ ?_ <;>
  · change cohomT3 hAct eAdd hd (trivialMulEquiv hTriv eAdd) x ⟨(0, 1), by decide⟩ _ = _
    rw [cohomT3_trivial_socle_apply hTriv hAct eAdd hd]
    simp only [ex36T3_apply, ex36DataEquiv_apply, hA0, hA1, end_mulLeft_apply]
    ring

/-- Bridge between `cohomS` and `ex36S` under `ex36PairEquiv` and `ex36DataEquiv`. -/
theorem exampleZp2_cohomS_eq {p η₁ η₂ b₁ b₂ : ℕ}
    {H : Type*} [LeftBrace H] (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin 2, ZMod (![p ^ η₁, p ^ η₂] i)) ≃+ H)
    (hd : ∀ i : Fin 2, 2 ≤ ![p ^ η₁, p ^ η₂] i)
    {bd : H → ZMod (p ^ 2) → ZMod (p ^ 2)}
    (hAct : LeftBrace.IsExtensionAction H (ZMod (p ^ 2)) bd 0)
    (hA0 : endA eAdd hAct 0 = AddMonoid.End.mulLeft (1 + (p : ZMod (p ^ 2)) * b₁))
    (hA1 : endA eAdd hAct 1 = AddMonoid.End.mulLeft (1 + (p : ZMod (p ^ 2)) * b₂))
    (t₀ : Fin 2 → ZMod (p ^ 2)) :
    ex36DataEquiv (ZMod (p ^ 2)) (cohomS hAct eAdd (trivialMulEquiv hTriv eAdd) t₀) =
      ex36S p η₁ η₂ b₁ b₂ (ex36PairEquiv (ZMod (p ^ 2)) t₀) := by
  rw [cohomS_trivial_socle_apply hTriv hAct eAdd hd]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  all_goals simp only [ex36S_apply, ex36DataEquiv_apply, ex36PairEquiv_apply, hA0, hA1,
    end_mulLeft_apply, nsmul_eq_mul, Nat.cast_pow, Matrix.cons_val_zero, Matrix.cons_val_one]
  all_goals ring

/-- Existence of a modular inverse $0 < d_0 < p$ with $d_0 b \equiv 1 \pmod p$ for prime $p$ and
$0 < b < p$. -/
theorem exists_inv_mod_prime {p b : ℕ} (hp : p.Prime) (hb : b ≠ 0) (hblt : b < p) :
    ∃ d₀ : ℕ, 0 < d₀ ∧ d₀ < p ∧ d₀ * b ≡ 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ b := (ZMod.natCast_eq_zero_iff b p).mp h
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hb) hblt hdvd
  let d₀ := ((b : ZMod p)⁻¹).val
  have hd0_ne : d₀ ≠ 0 := by
    intro h
    have hz : ((b : ZMod p)⁻¹) = 0 := by
      calc (b : ZMod p)⁻¹ = ((d₀ : ℕ) : ZMod p) := (ZMod.natCast_zmod_val _).symm
        _ = 0 := by rw [h, Nat.cast_zero]
    exact inv_ne_zero hb0 hz
  refine ⟨d₀, Nat.pos_of_ne_zero hd0_ne, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hb0]

/-- Subgroup $p\mathbb{Z}_{p^2} \le \mathbb{Z}_{p^2}$, defined as the range of left multiplication
by $p$ on `ZMod (p ^ 2)`. -/
abbrev primeSqMultipleSubgroup (p : ℕ) : AddSubgroup (ZMod (p ^ 2)) :=
  (AddMonoidHom.mulLeft (p : ZMod (p ^ 2))).range

private lemma mul_p_mul_eq_zero_iff_mem_pSub {p b : ℕ} (hp : p.Prime) (hb : b ≠ 0) (hblt : b < p)
    (z : ZMod (p ^ 2)) :
    (p * b : ZMod (p ^ 2)) * z = 0 ↔ z ∈ primeSqMultipleSubgroup p := by
  have hndvd : ¬ (p : ℤ) ∣ (b : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hb) hblt
  have hker := ker_mulLeft_primePow_mul (r := 2) (k := 1) hp (by decide) hndvd
  have hmem : z ∈ (AddMonoidHom.mulLeft ((p : ZMod (p ^ 2)) ^ 1 * (b : ℤ))).ker ↔
      z ∈ (AddMonoidHom.mulLeft ((p : ZMod (p ^ 2)) ^ (2 - 1))).range := by
    rw [hker]
  simpa [pow_one, AddMonoidHom.mem_ker, addMonoidHom_mulLeft_apply, primeSqMultipleSubgroup]
    using hmem

private lemma neg_mul_p_mul_eq_zero_of_mem_pSub {p b : ℕ} {z : ZMod (p ^ 2)}
    (hz : z ∈ primeSqMultipleSubgroup p) : -(p * b : ZMod (p ^ 2)) * z = 0 := by
  obtain ⟨w, rfl⟩ := hz
  change -(p * b : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * w) = 0
  have hp2 : (p : ZMod (p ^ 2)) * p = 0 := by
    rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
  calc -(p * b : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * w)
      = -((p : ZMod (p ^ 2)) * p) * (b * w) := by ring
    _ = 0 := by rw [hp2, neg_zero, zero_mul]

private lemma mem_pSub_iff_exists_mul_p_mul {p b : ℕ} (hp : p.Prime) (hb : b ≠ 0) (hblt : b < p)
    (z : ZMod (p ^ 2)) :
    z ∈ primeSqMultipleSubgroup p ↔ ∃ x : ZMod (p ^ 2), (p * b : ZMod (p ^ 2)) * x = z := by
  have hndvd : ¬ (p : ℤ) ∣ (b : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hb) hblt
  have hrng := range_mulLeft_primePow_mul (r := 2) (k := 1) hp hndvd
  have hmem : z ∈ (AddMonoidHom.mulLeft ((p : ZMod (p ^ 2)) ^ 1 * (b : ℤ))).range ↔
      z ∈ (AddMonoidHom.mulLeft ((p : ZMod (p ^ 2)) ^ 1)).range := by
    rw [hrng]
  simpa [pow_one, AddMonoidHom.mem_range, addMonoidHom_mulLeft_apply, primeSqMultipleSubgroup]
    using hmem.symm

private lemma ex36_mem_ker_iff {p η₁ η₂ b₁ b₂ d₀ : ℕ} (hp : p.Prime)
    (hη₁ : 2 ≤ η₁) (hη₂ : 2 ≤ η₂) (hb₁ : b₁ ≠ 0) (hb₁lt : b₁ < p)
    (hd₀ : d₀ * b₁ ≡ 1 [MOD p])
    {H : Type*} [LeftBrace H] (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin 2, ZMod (![p ^ η₁, p ^ η₂] i)) ≃+ H)
    {bd : H → ZMod (p ^ 2) → ZMod (p ^ 2)}
    (hAct : LeftBrace.IsExtensionAction H (ZMod (p ^ 2)) bd 0)
    (hA0 : endA eAdd hAct 0 = AddMonoid.End.mulLeft (1 + (p : ZMod (p ^ 2)) * b₁))
    (hA1 : endA eAdd hAct 1 = AddMonoid.End.mulLeft (1 + (p : ZMod (p ^ 2)) * b₂))
    (x : (Fin 2 → ZMod (p ^ 2)) × (Fin 2 → Fin 2 → ZMod (p ^ 2))) :
    x ∈ (cohomT1 hAct eAdd (ex36_hd hp hη₁ hη₂) (trivialMulEquiv hTriv eAdd)).ker ⊓
        (cohomT2 hAct eAdd (ex36_hd hp hη₁ hη₂) (trivialMulEquiv hTriv eAdd)).ker ⊓
        (cohomT3 hAct eAdd (ex36_hd hp hη₁ hη₂) (trivialMulEquiv hTriv eAdd)).ker ↔
      ((ex36Shear p d₀ b₂).symm (ex36DataEquiv (ZMod (p ^ 2)) x)).1 ∈
          primeSqMultipleSubgroup p ∧
      ((ex36Shear p d₀ b₂).symm (ex36DataEquiv (ZMod (p ^ 2)) x)).2.1 ∈
          primeSqMultipleSubgroup p ∧
      ((ex36Shear p d₀ b₂).symm (ex36DataEquiv (ZMod (p ^ 2)) x)).2.2.2.2.1 ∈
          primeSqMultipleSubgroup p ∧
      ((ex36Shear p d₀ b₂).symm (ex36DataEquiv (ZMod (p ^ 2)) x)).2.2.2.2.2 ∈
          primeSqMultipleSubgroup p := by
  let hd := ex36_hd hp hη₁ hη₂
  let eMul := trivialMulEquiv hTriv eAdd
  let y := (ex36Shear p d₀ b₂).symm (ex36DataEquiv (ZMod (p ^ 2)) x)
  have hx_eq : ex36DataEquiv (ZMod (p ^ 2)) x =
      ex36Shear p d₀ b₂ (y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2) :=
    ((ex36Shear p d₀ b₂).apply_symm_apply _).symm
  have hsh := ex36_shear_formulas (b₁ := b₁) (b₂ := b₂) hp hη₁ hη₂ hd₀ y.1 y.2.1 y.2.2.1 y.2.2.2.1
    y.2.2.2.2.1 y.2.2.2.2.2 0 0
  have hT1_iff : cohomT1 hAct eAdd hd eMul x = 0 ↔
      ex36T1 p η₁ η₂ b₁ b₂ (ex36DataEquiv (ZMod (p ^ 2)) x) = 0 := by
    rw [← exampleZp2_cohomT1_eq hTriv eAdd hd hAct hA0 hA1,
      ← (ex36T1CodEquiv (ZMod (p ^ 2))).map_eq_zero_iff]
  have hT2_iff : cohomT2 hAct eAdd hd eMul x = 0 ↔
      ex36T2 p η₁ η₂ b₁ b₂ (ex36DataEquiv (ZMod (p ^ 2)) x) = 0 := by
    rw [← exampleZp2_cohomT2_eq hTriv eAdd hd hAct hA0 hA1,
      ← (ex36T2CodEquiv (ZMod (p ^ 2))).map_eq_zero_iff]
  have hT3_iff : cohomT3 hAct eAdd hd eMul x = 0 ↔
      ex36T3 p b₁ b₂ (ex36DataEquiv (ZMod (p ^ 2)) x) = 0 := by
    rw [← exampleZp2_cohomT3_eq hTriv eAdd hd hAct hA0 hA1,
      ← (ex36T3CodEquiv (ZMod (p ^ 2))).map_eq_zero_iff]
  change x ∈ (cohomT1 hAct eAdd hd eMul).ker ⊓ (cohomT2 hAct eAdd hd eMul).ker ⊓
      (cohomT3 hAct eAdd hd eMul).ker ↔
    y.1 ∈ primeSqMultipleSubgroup p ∧ y.2.1 ∈ primeSqMultipleSubgroup p ∧
    y.2.2.2.2.1 ∈ primeSqMultipleSubgroup p ∧ y.2.2.2.2.2 ∈ primeSqMultipleSubgroup p
  simp only [AddSubgroup.mem_inf, AddMonoidHom.mem_ker, hT1_iff, hT2_iff, hT3_iff, hx_eq,
    hsh.1, hsh.2.1, hsh.2.2.1]
  constructor
  · rintro ⟨⟨h1, -⟩, h3⟩
    have hy1 : (p * b₁ : ZMod (p ^ 2)) * y.1 = 0 := by
      have := congrArg Prod.fst h1; simpa using this
    have hy2 : (p * b₁ : ZMod (p ^ 2)) * y.2.1 = 0 := by
      have := congrArg (fun t ↦ t.2.2.1) h1; simpa using this
    have hy21 : (p * b₁ : ZMod (p ^ 2)) * y.2.2.2.2.1 = 0 := congrArg Prod.fst h3
    have hy22 : (p * b₁ : ZMod (p ^ 2)) * y.2.2.2.2.2 = 0 := congrArg Prod.snd h3
    exact ⟨(mul_p_mul_eq_zero_iff_mem_pSub hp hb₁ hb₁lt y.1).mp hy1,
      (mul_p_mul_eq_zero_iff_mem_pSub hp hb₁ hb₁lt y.2.1).mp hy2,
      (mul_p_mul_eq_zero_iff_mem_pSub hp hb₁ hb₁lt y.2.2.2.2.1).mp hy21,
      (mul_p_mul_eq_zero_iff_mem_pSub hp hb₁ hb₁lt y.2.2.2.2.2).mp hy22⟩
  · rintro ⟨hy1, hy2, hy21, hy22⟩
    refine ⟨⟨?_, rfl⟩, ?_⟩
    · refine Prod.ext (neg_mul_p_mul_eq_zero_of_mem_pSub hy1)
        (Prod.ext (neg_mul_p_mul_eq_zero_of_mem_pSub hy1)
          (Prod.ext (neg_mul_p_mul_eq_zero_of_mem_pSub hy2)
            (neg_mul_p_mul_eq_zero_of_mem_pSub hy2)))
    · exact Prod.ext ((mul_p_mul_eq_zero_iff_mem_pSub hp hb₁ hb₁lt y.2.2.2.2.1).mpr hy21)
        ((mul_p_mul_eq_zero_iff_mem_pSub hp hb₁ hb₁lt y.2.2.2.2.2).mpr hy22)

/-- Example `\label{caso trivial I= Zp^2}` (Case 1, lines 1497–1519): when $b_1 \ne 0$ and
$d_0 b_1 \equiv 1 \pmod p$, the shear automorphism `ex36Shear p d₀ b₂` induces an explicit
additive isomorphism from `CohomologyH2Socle hAct` onto
`pℤ_{p^2} × pℤ_{p^2} × (ℤ_{p^2}/pℤ_{p^2}) × (ℤ_{p^2}/pℤ_{p^2}) × pℤ_{p^2} × pℤ_{p^2}`. -/
noncomputable def exampleZp2NonzeroCohomologyH2Equiv {p η₁ η₂ b₁ b₂ d₀ : ℕ} (hp : p.Prime)
    (hη₁ : 2 ≤ η₁) (hη₂ : 2 ≤ η₂) (hb₁ : b₁ ≠ 0) (hb₁lt : b₁ < p)
    (hd₀ : d₀ * b₁ ≡ 1 [MOD p])
    {H : Type*} [LeftBrace H] (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin 2, ZMod (![p ^ η₁, p ^ η₂] i)) ≃+ H)
    {bd : H → ZMod (p ^ 2) → ZMod (p ^ 2)}
    (hAct : LeftBrace.IsExtensionAction H (ZMod (p ^ 2)) bd 0)
    (hA0 : endA eAdd hAct 0 = AddMonoid.End.mulLeft (1 + (p : ZMod (p ^ 2)) * b₁))
    (hA1 : endA eAdd hAct 1 = AddMonoid.End.mulLeft (1 + (p : ZMod (p ^ 2)) * b₂)) :
    CohomologyH2Socle hAct ≃+
      primeSqMultipleSubgroup p × primeSqMultipleSubgroup p ×
      (ZMod (p ^ 2) ⧸ primeSqMultipleSubgroup p) × (ZMod (p ^ 2) ⧸ primeSqMultipleSubgroup p) ×
      primeSqMultipleSubgroup p × primeSqMultipleSubgroup p :=
  let hd := ex36_hd hp hη₁ hη₂
  let hr : ∀ i : Fin 2, 1 ≤ ![p ^ η₁, p ^ η₂] i := fun i ↦ by have := hd i; omega
  let eMul := trivialMulEquiv hTriv eAdd
  let K := (cohomT1 hAct eAdd hd eMul).ker ⊓
    (cohomT2 hAct eAdd hd eMul).ker ⊓ (cohomT3 hAct eAdd hd eMul).ker
  let B := (cohomS hAct eAdd eMul).range.addSubgroupOf K
  let pSub := primeSqMultipleSubgroup p
  let Target := pSub × pSub × (ZMod (p ^ 2) ⧸ pSub) × (ZMod (p ^ 2) ⧸ pSub) × pSub × pSub
  let coord : K →+ Target :=
    { toFun := fun x ↦
        let y := (ex36Shear p d₀ b₂).symm (ex36DataEquiv (ZMod (p ^ 2)) x.1)
        have hy := (ex36_mem_ker_iff hp hη₁ hη₂ hb₁ hb₁lt hd₀ hTriv eAdd hAct hA0 hA1 x.1).mp x.2
        (⟨y.1, hy.1⟩, ⟨y.2.1, hy.2.1⟩, QuotientAddGroup.mk y.2.2.1,
          QuotientAddGroup.mk y.2.2.2.1, ⟨y.2.2.2.2.1, hy.2.2.1⟩, ⟨y.2.2.2.2.2, hy.2.2.2⟩)
      map_zero' := by
        ext <;> simp [QuotientAddGroup.mk_zero]
      map_add' := fun a b ↦ by
        simp only [AddSubgroup.coe_add, map_add, Prod.fst_add, Prod.snd_add,
          QuotientAddGroup.mk_add]
        rfl }
  have hker_coord : ∀ x : K, coord x = 0 ↔ x ∈ B := fun x ↦ by
    set y := (ex36Shear p d₀ b₂).symm (ex36DataEquiv (ZMod (p ^ 2)) x.1)
    have hcoord0 : coord x = 0 ↔
        y.1 = 0 ∧ y.2.1 = 0 ∧ y.2.2.1 ∈ pSub ∧ y.2.2.2.1 ∈ pSub ∧
        y.2.2.2.2.1 = 0 ∧ y.2.2.2.2.2 = 0 := by
      constructor
      · intro h
        refine ⟨congrArg (fun t : Target ↦ t.1.1) h,
          congrArg (fun t : Target ↦ t.2.1.1) h,
          (QuotientAddGroup.eq_zero_iff y.2.2.1).mp (congrArg (fun t : Target ↦ t.2.2.1) h),
          (QuotientAddGroup.eq_zero_iff y.2.2.2.1).mp (congrArg (fun t : Target ↦ t.2.2.2.1) h),
          congrArg (fun t : Target ↦ t.2.2.2.2.1.1) h,
          congrArg (fun t : Target ↦ t.2.2.2.2.2.1) h⟩
      · rintro ⟨h1, h2, h11, h12, h21, h22⟩
        refine Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2)
          (Prod.ext ((QuotientAddGroup.eq_zero_iff y.2.2.1).mpr h11)
            (Prod.ext ((QuotientAddGroup.eq_zero_iff y.2.2.2.1).mpr h12)
              (Prod.ext (Subtype.ext h21) (Subtype.ext h22)))))
    rw [hcoord0]
    constructor
    · rintro ⟨hy1, hy2, hy11, hy12, hy21, hy22⟩
      obtain ⟨x₁, hx₁⟩ := (mem_pSub_iff_exists_mul_p_mul hp hb₁ hb₁lt _).mp hy11
      obtain ⟨x₂, hx₂⟩ := (mem_pSub_iff_exists_mul_p_mul hp hb₁ hb₁lt _).mp hy12
      refine ⟨(ex36PairEquiv (ZMod (p ^ 2))).symm (x₁, x₂), ?_⟩
      apply (ex36DataEquiv (ZMod (p ^ 2))).injective
      apply (ex36Shear p d₀ b₂).symm.injective
      rw [exampleZp2_cohomS_eq hTriv eAdd hd hAct hA0 hA1, AddEquiv.apply_symm_apply]
      have hS := (ex36_shear_formulas (b₁ := b₁) (b₂ := b₂) hp hη₁ hη₂ hd₀ 0 0 0 0 0 0 x₁ x₂).2.2.2
      rw [hS]
      exact Prod.ext hy1.symm (Prod.ext hy2.symm (Prod.ext hx₁ (Prod.ext hx₂
        (Prod.ext hy21.symm hy22.symm))))
    · rintro ⟨t₀, ht₀⟩
      have ht₀' : x.1 = cohomS hAct eAdd eMul t₀ := ht₀.symm
      have hy_eq : y = (ex36Shear p d₀ b₂).symm (ex36S p η₁ η₂ b₁ b₂
          (ex36PairEquiv (ZMod (p ^ 2)) t₀)) := by
        dsimp only [y]
        rw [ht₀', exampleZp2_cohomS_eq hTriv eAdd hd hAct hA0 hA1]
      have hS := (ex36_shear_formulas (b₁ := b₁) (b₂ := b₂) hp hη₁ hη₂ hd₀
        0 0 0 0 0 0 (t₀ 0) (t₀ 1)).2.2.2
      rw [ex36PairEquiv_apply, hS] at hy_eq
      rw [hy_eq]
      exact ⟨rfl, rfl, (mem_pSub_iff_exists_mul_p_mul hp hb₁ hb₁lt _).mpr ⟨t₀ 0, rfl⟩,
        (mem_pSub_iff_exists_mul_p_mul hp hb₁ hb₁lt _).mpr ⟨t₀ 1, rfl⟩, rfl, rfl⟩
  let liftHom : (↥K ⧸ B) →+ Target :=
    QuotientAddGroup.lift B coord fun x hx ↦ (hker_coord x).mpr hx
  let qEquiv : (↥K ⧸ B) ≃+ Target := AddEquiv.ofBijective liftHom <| by
    refine ⟨?_, ?_⟩
    · rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro q hq
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      exact (QuotientAddGroup.eq_zero_iff x).mpr ((hker_coord x).mp hq)
    · rintro ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩, q₁₁, q₁₂, ⟨y₂₁, hy₂₁⟩, ⟨y₂₂, hy₂₂⟩⟩
      obtain ⟨y₁₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁₁
      obtain ⟨y₁₂, rfl⟩ := QuotientAddGroup.mk_surjective q₁₂
      let x₀ := (ex36DataEquiv (ZMod (p ^ 2))).symm
        (ex36Shear p d₀ b₂ (y₁, y₂, y₁₁, y₁₂, y₂₁, y₂₂))
      have hx₀ : x₀ ∈ K := by
        rw [ex36_mem_ker_iff hp hη₁ hη₂ hb₁ hb₁lt hd₀ hTriv eAdd hAct hA0 hA1]
        simpa [x₀] using ⟨hy₁, hy₂, hy₂₁, hy₂₂⟩
      refine ⟨QuotientAddGroup.mk ⟨x₀, hx₀⟩, ?_⟩
      change coord ⟨x₀, hx₀⟩ = _
      simp [coord, x₀]
  (cohomologyDataEquiv hAct eAdd hd eMul hr).symm.trans qEquiv

/-- Explicit evaluation of `exampleZp2NonzeroCohomologyH2Equiv` on a generator-data cohomology
class `cohomologyDataEquiv ... (QuotientAddGroup.mk x)`. -/
theorem exampleZp2NonzeroCohomologyH2Equiv_mk {p η₁ η₂ b₁ b₂ d₀ : ℕ} (hp : p.Prime)
    (hη₁ : 2 ≤ η₁) (hη₂ : 2 ≤ η₂) (hb₁ : b₁ ≠ 0) (hb₁lt : b₁ < p)
    (hd₀ : d₀ * b₁ ≡ 1 [MOD p])
    {H : Type*} [LeftBrace H] (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin 2, ZMod (![p ^ η₁, p ^ η₂] i)) ≃+ H)
    {bd : H → ZMod (p ^ 2) → ZMod (p ^ 2)}
    (hAct : LeftBrace.IsExtensionAction H (ZMod (p ^ 2)) bd 0)
    (hA0 : endA eAdd hAct 0 = AddMonoid.End.mulLeft (1 + (p : ZMod (p ^ 2)) * b₁))
    (hA1 : endA eAdd hAct 1 = AddMonoid.End.mulLeft (1 + (p : ZMod (p ^ 2)) * b₂))
    (x : ↥((cohomT1 hAct eAdd (ex36_hd hp hη₁ hη₂) (trivialMulEquiv hTriv eAdd)).ker ⊓
      (cohomT2 hAct eAdd (ex36_hd hp hη₁ hη₂) (trivialMulEquiv hTriv eAdd)).ker ⊓
      (cohomT3 hAct eAdd (ex36_hd hp hη₁ hη₂) (trivialMulEquiv hTriv eAdd)).ker)) :
    let y := (ex36Shear p d₀ b₂).symm (ex36DataEquiv (ZMod (p ^ 2)) x.1)
    let out := exampleZp2NonzeroCohomologyH2Equiv hp hη₁ hη₂ hb₁ hb₁lt hd₀ hTriv eAdd hAct
      hA0 hA1 (cohomologyDataEquiv hAct eAdd (ex36_hd hp hη₁ hη₂) (trivialMulEquiv hTriv eAdd)
        (fun i ↦ by have := ex36_hd hp hη₁ hη₂ i; omega) (QuotientAddGroup.mk x))
    out.1.1 = y.1 ∧ out.2.1.1 = y.2.1 ∧ out.2.2.1 = QuotientAddGroup.mk y.2.2.1 ∧
      out.2.2.2.1 = QuotientAddGroup.mk y.2.2.2.1 ∧
      out.2.2.2.2.1.1 = y.2.2.2.2.1 ∧ out.2.2.2.2.2.1 = y.2.2.2.2.2 := by
  dsimp only [exampleZp2NonzeroCohomologyH2Equiv]
  rw [AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private def swapFin2ZMod (d₁ d₂ : ℕ) :
    (∀ i : Fin 2, ZMod (![d₂, d₁] i)) ≃+ (∀ i : Fin 2, ZMod (![d₁, d₂] i)) where
  toFun v i := match i with
    | ⟨0, _⟩ => v 1
    | ⟨1, _⟩ => v 0
  invFun u i := match i with
    | ⟨0, _⟩ => u 1
    | ⟨1, _⟩ => u 0
  left_inv v := funext fun i ↦ by fin_cases i <;> rfl
  right_inv u := funext fun i ↦ by fin_cases i <;> rfl
  map_add' _ _ := funext fun i ↦ by fin_cases i <;> rfl

private lemma endA_swapFin2ZMod_zero {d₁ d₂ : ℕ} {H I : Type*} [LeftBrace H] [AddCommGroup I]
    (eAdd : (∀ i : Fin 2, ZMod (![d₁, d₂] i)) ≃+ H)
    {bd : H → I → I} {yl : I → H → I} (hAct : LeftBrace.IsExtensionAction H I bd yl) :
    endA ((swapFin2ZMod d₁ d₂).trans eAdd) hAct 0 = endA eAdd hAct 1 := by
  ext y
  rw [endA_apply, endA_apply, addBasis_apply, addBasis_apply]
  refine congrArg (fun h ↦ bd (eAdd h) y) ?_
  funext i; fin_cases i <;> rfl

private lemma endA_swapFin2ZMod_one {d₁ d₂ : ℕ} {H I : Type*} [LeftBrace H] [AddCommGroup I]
    (eAdd : (∀ i : Fin 2, ZMod (![d₁, d₂] i)) ≃+ H)
    {bd : H → I → I} {yl : I → H → I} (hAct : LeftBrace.IsExtensionAction H I bd yl) :
    endA ((swapFin2ZMod d₁ d₂).trans eAdd) hAct 1 = endA eAdd hAct 0 := by
  ext y
  rw [endA_apply, endA_apply, addBasis_apply, addBasis_apply]
  refine congrArg (fun h ↦ bd (eAdd h) y) ?_
  funext i; fin_cases i <;> rfl

/-- Example `\label{caso trivial I= Zp^2}` (Case 1, symmetric form, line 1496): if either
$b_1 \ne 0$ or $b_2 \ne 0$, renaming indices if necessary yields an additive equivalence from
`CohomologyH2Socle hAct` onto
`pℤ_{p^2} × pℤ_{p^2} × (ℤ_{p^2}/pℤ_{p^2}) × (ℤ_{p^2}/pℤ_{p^2}) × pℤ_{p^2} × pℤ_{p^2}`. -/
theorem exampleZp2ExistsEquiv_of_ne_zero {p η₁ η₂ b₁ b₂ : ℕ} (hp : p.Prime)
    (hη₁ : 2 ≤ η₁) (hη₂ : 2 ≤ η₂) (hb₁lt : b₁ < p) (hb₂lt : b₂ < p)
    {H : Type*} [LeftBrace H] (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin 2, ZMod (![p ^ η₁, p ^ η₂] i)) ≃+ H)
    {bd : H → ZMod (p ^ 2) → ZMod (p ^ 2)}
    (hAct : LeftBrace.IsExtensionAction H (ZMod (p ^ 2)) bd 0)
    (hA0 : endA eAdd hAct 0 = AddMonoid.End.mulLeft (1 + (p : ZMod (p ^ 2)) * b₁))
    (hA1 : endA eAdd hAct 1 = AddMonoid.End.mulLeft (1 + (p : ZMod (p ^ 2)) * b₂))
    (hne : b₁ ≠ 0 ∨ b₂ ≠ 0) :
    Nonempty (CohomologyH2Socle hAct ≃+
      primeSqMultipleSubgroup p × primeSqMultipleSubgroup p ×
      (ZMod (p ^ 2) ⧸ primeSqMultipleSubgroup p) × (ZMod (p ^ 2) ⧸ primeSqMultipleSubgroup p) ×
      primeSqMultipleSubgroup p × primeSqMultipleSubgroup p) := by
  rcases hne with hb₁ | hb₂
  · obtain ⟨d₀, -, -, hd₀⟩ := exists_inv_mod_prime hp hb₁ hb₁lt
    exact ⟨exampleZp2NonzeroCohomologyH2Equiv hp hη₁ hη₂ hb₁ hb₁lt hd₀ hTriv eAdd hAct hA0 hA1⟩
  · obtain ⟨d₀, -, -, hd₀⟩ := exists_inv_mod_prime hp hb₂ hb₂lt
    let eSwap := (swapFin2ZMod (p ^ η₁) (p ^ η₂)).trans eAdd
    have hS0 : endA eSwap hAct 0 = AddMonoid.End.mulLeft (1 + (p : ZMod (p ^ 2)) * b₂) := by
      rw [endA_swapFin2ZMod_zero, hA1]
    have hS1 : endA eSwap hAct 1 = AddMonoid.End.mulLeft (1 + (p : ZMod (p ^ 2)) * b₁) := by
      rw [endA_swapFin2ZMod_one, hA0]
    exact ⟨exampleZp2NonzeroCohomologyH2Equiv hp hη₂ hη₁ hb₂ hb₂lt hd₀ hTriv eSwap hAct hS0 hS1⟩

private lemma prime_pow_nsmul_zmod_sq_eq_zero {p e : ℕ} (he : 2 ≤ e) (z : ZMod (p ^ 2)) :
    p ^ e • z = 0 := by
  rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff (p ^ e) (p ^ 2)).mpr (pow_dvd_pow p he), zero_mul]

/-- Example `\label{caso trivial I= Zp^2}` (Case 2, line 1520): $T_1 = 0$ when $b_1 = b_2 = 0$
(i.e. $A_0 = A_1 = \mathrm{Id}$). -/
theorem exampleZp2Zero_cohomT1_eq_zero {p η₁ η₂ : ℕ} (hη₁ : 2 ≤ η₁) (hη₂ : 2 ≤ η₂)
    {H : Type*} [LeftBrace H] (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin 2, ZMod (![p ^ η₁, p ^ η₂] i)) ≃+ H)
    (hd : ∀ i : Fin 2, 2 ≤ ![p ^ η₁, p ^ η₂] i)
    {bd : H → ZMod (p ^ 2) → ZMod (p ^ 2)}
    (hAct : LeftBrace.IsExtensionAction H (ZMod (p ^ 2)) bd 0)
    (hA0 : endA eAdd hAct 0 = 1) (hA1 : endA eAdd hAct 1 = 1) :
    cohomT1 hAct eAdd hd (trivialMulEquiv hTriv eAdd) = 0 := by
  ext x j i
  rw [cohomT1_trivial_socle_apply hTriv hAct eAdd hd]
  fin_cases j <;> fin_cases i <;>
    simp [hA0, hA1, prime_pow_nsmul_zmod_sq_eq_zero hη₁, prime_pow_nsmul_zmod_sq_eq_zero hη₂]

/-- Example `\label{caso trivial I= Zp^2}` (Case 2, line 1520): $T_2 = 0$ when $b_1 = b_2 = 0$. -/
theorem exampleZp2Zero_cohomT2_eq_zero {p η₁ η₂ : ℕ} (hη₁ : 2 ≤ η₁) (hη₂ : 2 ≤ η₂)
    {H : Type*} [LeftBrace H] (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin 2, ZMod (![p ^ η₁, p ^ η₂] i)) ≃+ H)
    (hd : ∀ i : Fin 2, 2 ≤ ![p ^ η₁, p ^ η₂] i)
    {bd : H → ZMod (p ^ 2) → ZMod (p ^ 2)}
    (hAct : LeftBrace.IsExtensionAction H (ZMod (p ^ 2)) bd 0)
    (hA0 : endA eAdd hAct 0 = 1) (hA1 : endA eAdd hAct 1 = 1) :
    cohomT2 hAct eAdd hd (trivialMulEquiv hTriv eAdd) = 0 := by
  ext x j i
  rw [cohomT2_trivial_socle_apply hTriv hAct eAdd hd]
  fin_cases j <;>
    simpa [hA0, hA1] using prime_pow_nsmul_zmod_sq_eq_zero (by assumption) (x.2 _ i)

/-- Example `\label{caso trivial I= Zp^2}` (Case 2, line 1520): $T_3 = 0$ when $b_1 = b_2 = 0$. -/
theorem exampleZp2Zero_cohomT3_eq_zero {p η₁ η₂ : ℕ}
    {H : Type*} [LeftBrace H] (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin 2, ZMod (![p ^ η₁, p ^ η₂] i)) ≃+ H)
    (hd : ∀ i : Fin 2, 2 ≤ ![p ^ η₁, p ^ η₂] i)
    {bd : H → ZMod (p ^ 2) → ZMod (p ^ 2)}
    (hAct : LeftBrace.IsExtensionAction H (ZMod (p ^ 2)) bd 0)
    (hA0 : endA eAdd hAct 0 = 1) (hA1 : endA eAdd hAct 1 = 1) :
    cohomT3 hAct eAdd hd (trivialMulEquiv hTriv eAdd) = 0 := by
  ext x q k
  rw [cohomT3_trivial_socle_apply hTriv hAct eAdd hd]
  rcases q with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;> simp [hA0, hA1]

/-- Example `\label{caso trivial I= Zp^2}` (Case 2, line 1520): $S = 0$ when $b_1 = b_2 = 0$. -/
theorem exampleZp2Zero_cohomS_eq_zero {p η₁ η₂ : ℕ} (hp : p.Prime) (hη₁ : 2 ≤ η₁) (hη₂ : 2 ≤ η₂)
    {H : Type*} [LeftBrace H] (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin 2, ZMod (![p ^ η₁, p ^ η₂] i)) ≃+ H)
    {bd : H → ZMod (p ^ 2) → ZMod (p ^ 2)}
    (hAct : LeftBrace.IsExtensionAction H (ZMod (p ^ 2)) bd 0)
    (hA0 : endA eAdd hAct 0 = 1) (hA1 : endA eAdd hAct 1 = 1) :
    cohomS hAct eAdd (trivialMulEquiv hTriv eAdd) = 0 := by
  have hd := ex36_hd hp hη₁ hη₂
  refine AddMonoidHom.ext fun t₀ ↦ ?_
  rw [cohomS_trivial_socle_apply hTriv hAct eAdd hd]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ funext fun i ↦ ?_)
  · fin_cases i
    · simpa using prime_pow_nsmul_zmod_sq_eq_zero hη₁ (t₀ 0)
    · simpa using prime_pow_nsmul_zmod_sq_eq_zero hη₂ (t₀ 1)
  · fin_cases j <;> simp [hA0, hA1]

/-- Example `\label{caso trivial I= Zp^2}` (Case 2, line 1520): when $b_1 = b_2 = 0$
($A_0 = A_1 = \mathrm{Id}$), `CohomologyH2Socle hAct` is isomorphic to
`(Fin 2 → ZMod (p ^ 2)) × (Fin 2 → Fin 2 → ZMod (p ^ 2))`. -/
noncomputable def exampleZp2ZeroCohomologyH2Equiv {p η₁ η₂ : ℕ} (hp : p.Prime)
    (hη₁ : 2 ≤ η₁) (hη₂ : 2 ≤ η₂)
    {H : Type*} [LeftBrace H] (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin 2, ZMod (![p ^ η₁, p ^ η₂] i)) ≃+ H)
    {bd : H → ZMod (p ^ 2) → ZMod (p ^ 2)}
    (hAct : LeftBrace.IsExtensionAction H (ZMod (p ^ 2)) bd 0)
    (hA0 : endA eAdd hAct 0 = 1) (hA1 : endA eAdd hAct 1 = 1) :
    (Fin 2 → ZMod (p ^ 2)) × (Fin 2 → Fin 2 → ZMod (p ^ 2)) ≃+ CohomologyH2Socle hAct :=
  let hd := ex36_hd hp hη₁ hη₂
  cohomologyH2EquivOfZeroMaps hTriv eAdd hd hAct
    (exampleZp2Zero_cohomT1_eq_zero hη₁ hη₂ hTriv eAdd hd hAct hA0 hA1)
    (exampleZp2Zero_cohomT2_eq_zero hη₁ hη₂ hTriv eAdd hd hAct hA0 hA1)
    (exampleZp2Zero_cohomT3_eq_zero hTriv eAdd hd hAct hA0 hA1)
    (exampleZp2Zero_cohomS_eq_zero hp hη₁ hη₂ hTriv eAdd hAct hA0 hA1)

/-- Definitional equation for `exampleZp2ZeroCohomologyH2Equiv`. -/
theorem exampleZp2ZeroCohomologyH2Equiv_def {p η₁ η₂ : ℕ} (hp : p.Prime)
    (hη₁ : 2 ≤ η₁) (hη₂ : 2 ≤ η₂)
    {H : Type*} [LeftBrace H] (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin 2, ZMod (![p ^ η₁, p ^ η₂] i)) ≃+ H)
    {bd : H → ZMod (p ^ 2) → ZMod (p ^ 2)}
    (hAct : LeftBrace.IsExtensionAction H (ZMod (p ^ 2)) bd 0)
    (hA0 : endA eAdd hAct 0 = 1) (hA1 : endA eAdd hAct 1 = 1) :
    exampleZp2ZeroCohomologyH2Equiv hp hη₁ hη₂ hTriv eAdd hAct hA0 hA1 =
      cohomologyH2EquivOfZeroMaps hTriv eAdd (ex36_hd hp hη₁ hη₂) hAct
        (exampleZp2Zero_cohomT1_eq_zero hη₁ hη₂ hTriv eAdd (ex36_hd hp hη₁ hη₂) hAct hA0 hA1)
        (exampleZp2Zero_cohomT2_eq_zero hη₁ hη₂ hTriv eAdd (ex36_hd hp hη₁ hη₂) hAct hA0 hA1)
        (exampleZp2Zero_cohomT3_eq_zero hTriv eAdd (ex36_hd hp hη₁ hη₂) hAct hA0 hA1)
        (exampleZp2Zero_cohomS_eq_zero hp hη₁ hη₂ hTriv eAdd hAct hA0 hA1) := by rfl

@[simp, grind =]
theorem exampleZp2ZeroCohomologyH2Equiv_apply {p η₁ η₂ : ℕ} (hp : p.Prime)
    (hη₁ : 2 ≤ η₁) (hη₂ : 2 ≤ η₂)
    {H : Type*} [LeftBrace H] (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin 2, ZMod (![p ^ η₁, p ^ η₂] i)) ≃+ H)
    {bd : H → ZMod (p ^ 2) → ZMod (p ^ 2)}
    (hAct : LeftBrace.IsExtensionAction H (ZMod (p ^ 2)) bd 0)
    (hA0 : endA eAdd hAct 0 = 1) (hA1 : endA eAdd hAct 1 = 1)
    (x : (Fin 2 → ZMod (p ^ 2)) × (Fin 2 → Fin 2 → ZMod (p ^ 2)))
    (hx : x ∈ (cohomT1 hAct eAdd (ex36_hd hp hη₁ hη₂) (trivialMulEquiv hTriv eAdd)).ker ⊓
      (cohomT2 hAct eAdd (ex36_hd hp hη₁ hη₂) (trivialMulEquiv hTriv eAdd)).ker ⊓
      (cohomT3 hAct eAdd (ex36_hd hp hη₁ hη₂) (trivialMulEquiv hTriv eAdd)).ker) :
    exampleZp2ZeroCohomologyH2Equiv hp hη₁ hη₂ hTriv eAdd hAct hA0 hA1 x =
      CohomologyH2.mk (cohomDataToTwoCocycle hAct eAdd (ex36_hd hp hη₁ hη₂)
        (trivialMulEquiv hTriv eAdd) (fun i ↦ by have := ex36_hd hp hη₁ hη₂ i; omega) ⟨x, hx⟩) :=
  cohomologyH2EquivOfZeroMaps_apply hTriv eAdd (ex36_hd hp hη₁ hη₂) hAct
    (exampleZp2Zero_cohomT1_eq_zero hη₁ hη₂ hTriv eAdd (ex36_hd hp hη₁ hη₂) hAct hA0 hA1)
    (exampleZp2Zero_cohomT2_eq_zero hη₁ hη₂ hTriv eAdd (ex36_hd hp hη₁ hη₂) hAct hA0 hA1)
    (exampleZp2Zero_cohomT3_eq_zero hTriv eAdd (ex36_hd hp hη₁ hη₂) hAct hA0 hA1)
    (exampleZp2Zero_cohomS_eq_zero hp hη₁ hη₂ hTriv eAdd hAct hA0 hA1) x hx

/-- Example `\label{caso trivial I= Zp^2}` (Case 2, 6-tuple form `I^2 × I^4`, line 1520). -/
noncomputable def exampleZp2ZeroCohomologyH2TupleEquiv {p η₁ η₂ : ℕ} (hp : p.Prime)
    (hη₁ : 2 ≤ η₁) (hη₂ : 2 ≤ η₂)
    {H : Type*} [LeftBrace H] (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin 2, ZMod (![p ^ η₁, p ^ η₂] i)) ≃+ H)
    {bd : H → ZMod (p ^ 2) → ZMod (p ^ 2)}
    (hAct : LeftBrace.IsExtensionAction H (ZMod (p ^ 2)) bd 0)
    (hA0 : endA eAdd hAct 0 = 1) (hA1 : endA eAdd hAct 1 = 1) :
    (ZMod (p ^ 2) × ZMod (p ^ 2)) ×
      (ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2)) ≃+
      CohomologyH2Socle hAct :=
  let e24 : (ZMod (p ^ 2) × ZMod (p ^ 2)) ×
      (ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2) × ZMod (p ^ 2)) ≃+
      (Fin 2 → ZMod (p ^ 2)) × (Fin 2 → Fin 2 → ZMod (p ^ 2)) :=
    (ex36PairEquiv (ZMod (p ^ 2))).symm.prodCongr (ex36T2CodEquiv (ZMod (p ^ 2))).symm
  e24.trans (exampleZp2ZeroCohomologyH2Equiv hp hη₁ hη₂ hTriv eAdd hAct hA0 hA1)

/-- Definitional equation for `exampleZp2ZeroCohomologyH2TupleEquiv`. -/
theorem exampleZp2ZeroCohomologyH2TupleEquiv_def {p η₁ η₂ : ℕ} (hp : p.Prime)
    (hη₁ : 2 ≤ η₁) (hη₂ : 2 ≤ η₂)
    {H : Type*} [LeftBrace H] (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin 2, ZMod (![p ^ η₁, p ^ η₂] i)) ≃+ H)
    {bd : H → ZMod (p ^ 2) → ZMod (p ^ 2)}
    (hAct : LeftBrace.IsExtensionAction H (ZMod (p ^ 2)) bd 0)
    (hA0 : endA eAdd hAct 0 = 1) (hA1 : endA eAdd hAct 1 = 1) :
    exampleZp2ZeroCohomologyH2TupleEquiv hp hη₁ hη₂ hTriv eAdd hAct hA0 hA1 =
      ((ex36PairEquiv (ZMod (p ^ 2))).symm.prodCongr
        (ex36T2CodEquiv (ZMod (p ^ 2))).symm).trans
        (exampleZp2ZeroCohomologyH2Equiv hp hη₁ hη₂ hTriv eAdd hAct hA0 hA1) := by rfl

end ExampleZp2

/-! ### 3. Positive non-vacuity witnesses -/

section Witnesses

private def trivialBraceAddEquiv {n : ℕ} (d : Fin n → ℕ) :
    (∀ i : Fin n, ZMod (d i)) ≃+ TrivialLeftBrace (∀ i : Fin n, ZMod (d i)) where
  toFun := TrivialLeftBrace.ofAdd
  invFun := TrivialLeftBrace.toAdd
  left_inv _ := rfl
  right_inv _ := TrivialLeftBrace.ext rfl
  map_add' _ _ := rfl

/-- Positive non-vacuity witness for Example `\label{caso trivial I= Zp}`: on $p = 2$, $n = 2$,
$\eta = (1, 1)$, $H = \mathrm{TrivialLeftBrace}(\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z})$, and $I = \mathbb{Z}/2\mathbb{Z}$, both $H$ and `CohomologyH2Socle hAct`
are nontrivial, and there is a nonzero $2$-cocycle component $f$ with a nonzero bilinear
evaluation. -/
theorem exists_nontrivial_exampleZp :
    ∃ (H : Type) (instH : LeftBrace H) (_hTriv : @LeftBrace.IsTrivial H instH)
      (eAdd : (∀ i : Fin 2, ZMod (2 ^ (![1, 1] i))) ≃+ H)
      (bd : H → ZMod 2 → ZMod 2)
      (hAct : @LeftBrace.IsExtensionAction H (ZMod 2) instH inferInstance bd 0)
      (γ : Fin 2 → ZMod 2) (f : AddGroup.pointedTwoCochains H (ZMod 2))
      (hd : ∀ i : Fin 2, 2 ≤ 2 ^ (![1, 1] i))
      (_hcoc : ((stdSymmCocycleOn eAdd hd γ).1, -f) ∈ twoCocycles hAct)
      (k lam : Fin 2 → ℕ) (_hk : ∀ j, k j < 2 ^ (![1, 1] j))
      (_hlam : ∀ i, lam i < 2 ^ (![1, 1] i)),
      Nontrivial H ∧ Nontrivial (CohomologyH2Socle hAct) ∧ f ≠ 0 ∧
        f.1 (∑ j : Fin 2, k j • addBasis eAdd j, ∑ i : Fin 2, lam i • addBasis eAdd i) ≠ 0 ∧
        f.1 (∑ j : Fin 2, k j • addBasis eAdd j, ∑ i : Fin 2, lam i • addBasis eAdd i) =
          ∑ j : Fin 2, ∑ i : Fin 2,
            (k j * lam i) • f.1 (addBasis eAdd j, addBasis eAdd i) := by
  let d : Fin 2 → ℕ := fun i ↦ 2 ^ (![1, 1] i)
  let H := TrivialLeftBrace (∀ i : Fin 2, ZMod (d i))
  let eAdd : (∀ i : Fin 2, ZMod (d i)) ≃+ H := trivialBraceAddEquiv d
  have hη : ∀ i : Fin 2, 1 ≤ ![1, 1] i := fun i ↦ by fin_cases i <;> decide
  have hd : ∀ i : Fin 2, 2 ≤ d i := fun i ↦ prime_pow_ge_two Nat.prime_two (hη i)
  have hr : ∀ i : Fin 2, 1 ≤ d i := fun i ↦ prime_pow_ge_one Nat.prime_two
  have : ∀ i : Fin 2, NeZero (d i) := fun i ↦ ⟨by have := hr i; omega⟩
  have hEnd : IsTrivialActionEndos d (fun _ : Fin 2 ↦ (1 : AddMonoid.End (ZMod 2))) 0 :=
    (isTrivialActionEndos_zero_iff _).mpr ⟨fun _ ↦ one_pow _, fun _ _ ↦ Commute.one_left _⟩
  have hyl0 : trivialActionYl eAdd (0 : Fin 2 → AddMonoid.End (ZMod 2)) = 0 := by
    ext y h; simp [trivialActionYl_apply]
  let bd := trivialActionBd eAdd (fun _ : Fin 2 ↦ (1 : AddMonoid.End (ZMod 2)))
  have hAct : LeftBrace.IsExtensionAction H (ZMod 2) bd 0 := by
    rw [← hyl0]
    exact isExtensionAction_trivialAction TrivialLeftBrace.isTrivial eAdd hEnd
  let eMul := trivialMulEquiv TrivialLeftBrace.isTrivial eAdd
  let x₀ : (Fin 2 → ZMod 2) × (Fin 2 → Fin 2 → ZMod 2) := (0, fun _ _ ↦ 1)
  have hx₀ : x₀ ∈ (cohomT1 hAct eAdd hd eMul).ker ⊓ (cohomT2 hAct eAdd hd eMul).ker ⊓
      (cohomT3 hAct eAdd hd eMul).ker := by
    rw [exampleZp_cohomT1_eq_zero Nat.prime_two hη TrivialLeftBrace.isTrivial eAdd hd hAct,
      exampleZp_cohomT2_eq_zero Nat.prime_two hη TrivialLeftBrace.isTrivial eAdd hd hAct,
      exampleZp_cohomT3_eq_zero Nat.prime_two TrivialLeftBrace.isTrivial eAdd hd hAct]
    simp
  let f : AddGroup.pointedTwoCochains H (ZMod 2) := fConstructed hAct eAdd hd eMul x₀.1 x₀.2
  have hcoc : ((stdSymmCocycleOn eAdd hd x₀.1).1, -f) ∈ twoCocycles hAct := by
    have h := (cohomDataToTwoCocycle hAct eAdd hd eMul hr ⟨x₀, hx₀⟩).2
    rwa [cohomDataToTwoCocycle_def] at h
  have hf_basis : ∀ j i : Fin 2, f.1 (addBasis eAdd j, addBasis eAdd i) = 1 := fun j i ↦ by
    have hT1 : ∀ j' i' : Fin 2,
        d i' • x₀.2 j' i' + ∑ r ∈ Finset.Ico 1 (d i'),
          (stdSymmCocycleOn eAdd hd x₀.1).1.1
            (YangBaxter.CycleSet.sigma (mulBasis eMul j') (addBasis eAdd i'),
              r • YangBaxter.CycleSet.sigma (mulBasis eMul j') (addBasis eAdd i')) -
          bd (mulBasis eMul j') (x₀.1 i') = 0 := fun j' i' ↦ by
      have h := congrFun (congrFun hx₀.1.1 j') i'
      rwa [cohomT1_apply, Pi.zero_apply, Pi.zero_apply] at h
    have hcomm : ∀ i' j' k' : Fin 2,
        fMagmaF bd 0 eAdd hd eMul x₀.1 x₀.2 (.of j') (.of k') (addBasis eAdd i') =
        fMagmaF bd 0 eAdd hd eMul x₀.1 x₀.2 (.of k') (.of j') (addBasis eAdd i') := by
      intro i' j' k'
      rcases lt_trichotomy j' k' with hjk | rfl | hkj
      · have h := congrFun (congrFun hx₀.2 ⟨(j', k'), hjk⟩) i'
        rw [cohomT3_apply, Pi.zero_apply, Pi.zero_apply] at h
        exact (sub_eq_zero.mp h).symm
      · rfl
      · have h := congrFun (congrFun hx₀.2 ⟨(k', j'), hkj⟩) i'
        rw [cohomT3_apply, Pi.zero_apply, Pi.zero_apply] at h
        exact sub_eq_zero.mp h
    have hord : ∀ i' j' : Fin 2,
        ∑ ℓ ∈ Finset.range (d j'),
          bd (mulBasis eMul j' ^ (d j' - 1 - ℓ))
            (f1Induced eAdd hd eMul x₀.1 x₀.2 j'
              (YangBaxter.CycleSet.sigma (mulBasis eMul j' ^ ℓ) (addBasis eAdd i'))) +
        ∑ ℓ ∈ Finset.Ico 1 (d j'),
          (0 : ZMod 2 → H → ZMod 2)
            (bd (mulBasis eMul j' ^ ℓ)
              (f1Induced eAdd hd eMul x₀.1 x₀.2 j' (mulShift (mulBasis eMul j') ℓ)))
            (addBasis eAdd i') -
        ∑ ℓ ∈ Finset.Ico 1 (d j'),
          (0 : ZMod 2 → H → ZMod 2)
            (bd (mulBasis eMul j' ^ (ℓ + 1))
              ((stdSymmCocycleOn eAdd hd x₀.1).1.1
                (mulBasis eMul j', mulShift (mulBasis eMul j') ℓ)))
            (addBasis eAdd i') = 0 := fun i' j' ↦ by
      have h := congrFun (congrFun hx₀.1.2 j') i'
      rwa [cohomT2_apply, Pi.zero_apply, Pi.zero_apply] at h
    have hb := fConstructed_mulBasis_addBasis hAct eAdd hd eMul hT1 hr hcomm hord j i
    rwa [mulBasis_trivialMulEquiv] at hb
  let k : Fin 2 → ℕ := ![1, 0]
  let lam : Fin 2 → ℕ := ![1, 0]
  have hk : ∀ j : Fin 2, k j < d j := fun j ↦ by fin_cases j <;> decide
  have hlam : ∀ i : Fin 2, lam i < d i := fun i ↦ by fin_cases i <;> decide
  have hform := exampleZp_cocycle_formula Nat.prime_two TrivialLeftBrace.isTrivial eAdd hd hAct
    hcoc hk hlam
  have heval_ne :
      f.1 (∑ j : Fin 2, k j • addBasis eAdd j, ∑ i : Fin 2, lam i • addBasis eAdd i) ≠ 0 := by
    rw [hform]
    simp only [hf_basis, Fin.sum_univ_two, k, lam, Matrix.cons_val_zero, Matrix.cons_val_one]
    decide
  have hf_ne : f ≠ 0 := fun h0 ↦
    heval_ne (by rw [h0]; rfl)
  have hntH : Nontrivial H :=
    ⟨⟨TrivialLeftBrace.ofAdd 0, TrivialLeftBrace.ofAdd (fun _ ↦ 1), fun h ↦
      absurd (congrFun (congrArg TrivialLeftBrace.toAdd h) 0) (by decide)⟩⟩
  let eCoh := exampleZpCohomologyH2Equiv Nat.prime_two hη TrivialLeftBrace.isTrivial eAdd hAct
  have hntH2 : Nontrivial (CohomologyH2Socle hAct) :=
    ⟨⟨eCoh 0, eCoh x₀, fun h ↦
      absurd (congrFun (congrFun (congrArg Prod.snd (eCoh.injective h)) 0) 0) (by decide)⟩⟩
  exact ⟨H, inferInstance, TrivialLeftBrace.isTrivial, eAdd, bd, hAct, x₀.1, f, hd, hcoc,
    k, lam, hk, hlam, hntH, hntH2, hf_ne, heval_ne, hform⟩

/-- Positive non-vacuity witness for Example `\label{caso trivial I= Zp^2}` Case 1: for $p = 2$,
$\eta_1 = \eta_2 = 2$, $b_1 = b_2 = 1$, $d_0 = 1$, $H$ is nontrivial, `ex36Shear 2 1 1` is a
nontrivial automorphism, and `CohomologyH2Socle hAct` is nontrivial. -/
theorem exists_nontrivial_exampleZp2_nonzero :
    ∃ (H : Type) (instH : LeftBrace H) (_hTriv : @LeftBrace.IsTrivial H instH)
      (eAdd : (∀ i : Fin 2, ZMod (![2 ^ 2, 2 ^ 2] i)) ≃+ H)
      (bd : H → ZMod (2 ^ 2) → ZMod (2 ^ 2))
      (hAct : @LeftBrace.IsExtensionAction H (ZMod (2 ^ 2)) instH inferInstance bd 0),
      Nontrivial H ∧
        endA eAdd hAct 0 = AddMonoid.End.mulLeft (1 + (2 : ZMod (2 ^ 2)) * (1 : ℕ)) ∧
        endA eAdd hAct 1 = AddMonoid.End.mulLeft (1 + (2 : ZMod (2 ^ 2)) * (1 : ℕ)) ∧
        ex36Shear 2 1 1 ≠ AddEquiv.refl _ ∧
        Nontrivial (CohomologyH2Socle hAct) := by
  let d : Fin 2 → ℕ := ![2 ^ 2, 2 ^ 2]
  let H := TrivialLeftBrace (∀ i : Fin 2, ZMod (d i))
  let eAdd : (∀ i : Fin 2, ZMod (d i)) ≃+ H := trivialBraceAddEquiv d
  have : ∀ i : Fin 2, NeZero (d i) := fun i ↦ by fin_cases i <;> exact ⟨by decide⟩
  let A : Fin 2 → AddMonoid.End (ZMod (2 ^ 2)) :=
    fun _ ↦ AddMonoid.End.mulLeft (1 + (2 : ZMod (2 ^ 2)) * (1 : ℕ))
  have hEnd : IsTrivialActionEndos d A 0 := (isTrivialActionEndos_zero_iff A).mpr
    ⟨fun i ↦ by
      rw [addMonoidEndZMod_pow_eq_one_iff]
      fin_cases i <;> decide,
     fun _ _ ↦ Commute.refl _⟩
  have hyl0 : trivialActionYl eAdd (0 : Fin 2 → AddMonoid.End (ZMod (2 ^ 2))) = 0 := by
    ext y h; simp [trivialActionYl_apply]
  let bd := trivialActionBd eAdd A
  have hAct : LeftBrace.IsExtensionAction H (ZMod (2 ^ 2)) bd 0 := by
    rw [← hyl0]
    exact isExtensionAction_trivialAction TrivialLeftBrace.isTrivial eAdd hEnd
  have hA : endA eAdd hAct = A := by
    have hEq := endA_trivialActionBd TrivialLeftBrace.isTrivial eAdd hEnd
    ext i y
    exact congrArg (fun f : Fin 2 → AddMonoid.End (ZMod (2 ^ 2)) ↦ f i y) hEq
  have hA0 : endA eAdd hAct 0 = AddMonoid.End.mulLeft (1 + (2 : ZMod (2 ^ 2)) * (1 : ℕ)) :=
    congrFun hA 0
  have hA1 : endA eAdd hAct 1 = AddMonoid.End.mulLeft (1 + (2 : ZMod (2 ^ 2)) * (1 : ℕ)) :=
    congrFun hA 1
  have hshear_ne : ex36Shear 2 1 1 ≠ AddEquiv.refl _ := by
    intro h
    have hv := congrArg (fun e ↦ (e (0, 0, 1, 0, 0, 0)).2.2.2.2.1) h
    revert hv; decide
  have hntH : Nontrivial H :=
    ⟨⟨TrivialLeftBrace.ofAdd 0, TrivialLeftBrace.ofAdd (fun _ ↦ 1), fun h ↦
      absurd (congrFun (congrArg TrivialLeftBrace.toAdd h) 0) (by decide)⟩⟩
  let eCoh := exampleZp2NonzeroCohomologyH2Equiv Nat.prime_two le_rfl le_rfl (by decide)
    (by decide) (by decide : 1 * 1 ≡ 1 [MOD 2]) TrivialLeftBrace.isTrivial eAdd hAct hA0 hA1
  let v2 : primeSqMultipleSubgroup 2 := ⟨(2 : ZMod (2 ^ 2)), ⟨1, by decide⟩⟩
  have hntH2 : Nontrivial (CohomologyH2Socle hAct) :=
    ⟨⟨eCoh.symm 0, eCoh.symm (v2, 0, 0, 0, 0, 0), fun h ↦
      absurd (congrArg (fun t ↦ t.1.1) (eCoh.symm.injective h)) (by decide)⟩⟩
  exact ⟨H, inferInstance, TrivialLeftBrace.isTrivial, eAdd, bd, hAct, hntH, hA0, hA1,
    hshear_ne, hntH2⟩

/-- Positive non-vacuity witness for Example `\label{caso trivial I= Zp^2}` Case 2: for $p = 2$,
$\eta_1 = \eta_2 = 2$, $b_1 = b_2 = 0$, both $H$ and `CohomologyH2Socle hAct` are nontrivial. -/
theorem exists_nontrivial_exampleZp2_zero :
    ∃ (H : Type) (instH : LeftBrace H) (_hTriv : @LeftBrace.IsTrivial H instH)
      (eAdd : (∀ i : Fin 2, ZMod (![2 ^ 2, 2 ^ 2] i)) ≃+ H)
      (bd : H → ZMod (2 ^ 2) → ZMod (2 ^ 2))
      (hAct : @LeftBrace.IsExtensionAction H (ZMod (2 ^ 2)) instH inferInstance bd 0),
      Nontrivial H ∧
        endA eAdd hAct 0 = 1 ∧ endA eAdd hAct 1 = 1 ∧
        Nontrivial (CohomologyH2Socle hAct) := by
  let d : Fin 2 → ℕ := ![2 ^ 2, 2 ^ 2]
  let H := TrivialLeftBrace (∀ i : Fin 2, ZMod (d i))
  let eAdd : (∀ i : Fin 2, ZMod (d i)) ≃+ H := trivialBraceAddEquiv d
  have : ∀ i : Fin 2, NeZero (d i) := fun i ↦ by fin_cases i <;> exact ⟨by decide⟩
  let A : Fin 2 → AddMonoid.End (ZMod (2 ^ 2)) := fun _ ↦ 1
  have hEnd : IsTrivialActionEndos d A 0 := (isTrivialActionEndos_zero_iff A).mpr
    ⟨fun _ ↦ one_pow _, fun _ _ ↦ Commute.one_left _⟩
  have hyl0 : trivialActionYl eAdd (0 : Fin 2 → AddMonoid.End (ZMod (2 ^ 2))) = 0 := by
    ext y h; simp [trivialActionYl_apply]
  let bd := trivialActionBd eAdd A
  have hAct : LeftBrace.IsExtensionAction H (ZMod (2 ^ 2)) bd 0 := by
    rw [← hyl0]
    exact isExtensionAction_trivialAction TrivialLeftBrace.isTrivial eAdd hEnd
  have hA : endA eAdd hAct = A := by
    have hEq := endA_trivialActionBd TrivialLeftBrace.isTrivial eAdd hEnd
    ext i y
    exact congrArg (fun f : Fin 2 → AddMonoid.End (ZMod (2 ^ 2)) ↦ f i y) hEq
  have hA0 : endA eAdd hAct 0 = 1 := congrFun hA 0
  have hA1 : endA eAdd hAct 1 = 1 := congrFun hA 1
  have hntH : Nontrivial H :=
    ⟨⟨TrivialLeftBrace.ofAdd 0, TrivialLeftBrace.ofAdd (fun _ ↦ 1), fun h ↦
      absurd (congrFun (congrArg TrivialLeftBrace.toAdd h) 0) (by decide)⟩⟩
  let eCoh := exampleZp2ZeroCohomologyH2Equiv Nat.prime_two le_rfl le_rfl
    TrivialLeftBrace.isTrivial eAdd hAct hA0 hA1
  have hntH2 : Nontrivial (CohomologyH2Socle hAct) :=
    ⟨⟨eCoh 0, eCoh (fun _ ↦ 1, 0), fun h ↦
      absurd (congrFun (congrArg Prod.fst (eCoh.injective h)) 0) (by decide)⟩⟩
  exact ⟨H, inferInstance, TrivialLeftBrace.isTrivial, eAdd, bd, hAct, hntH, hA0, hA1, hntH2⟩

end Witnesses

end Papers.arxiv_2506_12341
