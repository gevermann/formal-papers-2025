module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rusiru Gambheera, Daniel Vallières,
   "Iwasawa theory for branched $\mathbb{Z}_{p}$-towers of finite graphs and Ihara zeta and
   $L$-functions", arXiv:2508.07373, https://arxiv.org/abs/2508.07373v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07373.EquivariantInduction

/-!
# Example 4.13 and Failure of Equivariant Inflation (`(4.15)`)

Formalizes Example 4.13 (`\label{ex222}`, `(4.13)` `\label{equiv_H}`, `(4.14)` `\label{ga_H}`)
and the counterexample to equivariant inflation (`(4.15)` `\label{failure_inf}`) in §4.6 of
Gambheera and Vallières (`arXiv:2508.07373v1`) over arbitrary characteristic-zero fields $K$.

## Formalization Notes

In §4.6 just before `(4.15)` (line 1280 of `Ihara_Zeta_function_approach.tex`), the display for
$\eta_{(Y_H, \Gamma)}(u)$ omits the $+ \mathbf{Q} u^2$ contribution from $\mathbf{Q} = I_2$ and
prints $1 - 2 N_\Gamma u^2$ instead of $\det(\mathbf{I} - \mathbf{A} u + \mathbf{Q} u^2) =
1 - 2 a u^2 + u^4$, where $a$ is the nontrivial element of $\Gamma = G / H$. Both the exact
polynomial `ex222_equivEta_quotient` and the refutation `ex222_equivEta_quotient_ne_paper_display`
are proved below, together with `(4.15)` (`failure_inf`).
-/

public section
open scoped BigOperators Matrix Polynomial
namespace Papers.arxiv_2508_07373
noncomputable section
open Finset Polynomial PowerSeries TauCeti TauCeti.SerreGraph

/-! ### Helper Identities for Idempotent Power Series Exponents and `ex11` -/

private lemma powerSeriesPow_isIdempotent {A : Type*} [CommRing A] [Algebra ℚ A]
    {e : A} (he : IsIdempotentElem e) (P : A⟦X⟧) (hP : PowerSeries.constantCoeff P = 1) :
    powerSeriesPow P e = 1 + PowerSeries.C e * (P - 1) := by
  have heq : e * e = e := he.eq
  have hpow : ∀ n : ℕ, 1 ≤ n → (PowerSeries.C e * (P - 1)) ^ n = PowerSeries.C e * (P - 1) ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases n with _ | n
      · simp
      · rw [pow_succ, ih (by omega), mul_mul_mul_comm, ← map_mul (PowerSeries.C), heq, ← pow_succ]
  have hlog : logPowerSeries A (1 + PowerSeries.C e * (P - 1)) =
      PowerSeries.C e * logPowerSeries A P := by
    ext k; rw [coeff_logPowerSeries, PowerSeries.coeff_C_mul, coeff_logPowerSeries]
    split_ifs with hk; · rw [mul_zero]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [add_sub_cancel_left, hpow n (Finset.mem_Icc.mp hn).1, PowerSeries.coeff_C_mul]
    rw [← mul_assoc, ← mul_assoc]; congr 1; rw [mul_comm _ e]
  rw [powerSeriesPow_def, ← hlog, expPowerSeries_logPowerSeries (by simp [hP])]

private def ex11_eval_lm (K : Type*) [Field K] (g : ex11Group) :
    MonoidAlgebra K ex11Group →ₗ[K] K where
  toFun x := x.coeff g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma ex11_coeff_lm_eq {K : Type*} [Field K] {x y : MonoidAlgebra K ex11Group}
    (h : ∀ g : ex11Group, ex11_eval_lm K g x = ex11_eval_lm K g y) : x = y := by
  apply MonoidAlgebra.ext; ext g; exact h g

/-! ### Example 4.13: Subgroup `H = G₂ = ⟨2̄⟩` -/

section Example413

/-- Identity element `0̄` of the order-two subgroup `H = ex11Subgroup2`. -/
@[expose] def ex222H_elem0 : ex11Subgroup2 :=
  ⟨Multiplicative.ofAdd 0, (mem_ex11Subgroup2_iff _).mpr (Or.inl rfl)⟩

/-- Nontrivial element `2̄` of the order-two subgroup `H = ex11Subgroup2`. -/
@[expose] def ex222H_elem2 : ex11Subgroup2 :=
  ⟨Multiplicative.ofAdd 2, (mem_ex11Subgroup2_iff _).mpr (Or.inr rfl)⟩

/-- Explicit bijection `Fin 2 ≃ ex11Subgroup2` sending `0 ↦ 0̄`, `1 ↦ 2̄`. -/
@[expose] def ex222HEquivFin2 : Fin 2 ≃ ex11Subgroup2 where
  toFun | 0 => ex222H_elem0 | 1 => ex222H_elem2
  invFun h := if h.1 = Multiplicative.ofAdd 0 then 0 else 1
  left_inv i := by fin_cases i <;> decide
  right_inv := fun ⟨g, hg⟩ ↦ by
    rcases (mem_ex11Subgroup2_iff g).mp hg with rfl | rfl
    · exact Subtype.ext rfl
    · exact Subtype.ext (by
        change (if (Multiplicative.ofAdd 2 : ex11Group) = Multiplicative.ofAdd 0
          then ex222H_elem0 else ex222H_elem2).1 = _
        have h20 : (Multiplicative.ofAdd 2 : ex11Group) ≠ Multiplicative.ofAdd 0 := by decide
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h20]; rfl)

/-- Scoped `Fintype` instance on `ex11Subgroup2`. -/
scoped instance instFintypeEx222H : Fintype ex11Subgroup2 :=
  Fintype.ofEquiv (Fin 2) ex222HEquivFin2

/-- Scoped `DecidableEq` instance on `ex11Subgroup2`. -/
scoped instance instDecidableEqEx222H : DecidableEq ex11Subgroup2 := inferInstance

/-- Scoped `DecidablePred` instance for membership in `ex11Subgroup2`. -/
scoped instance instDecidableMemEx222H : DecidablePred (· ∈ ex11Subgroup2) :=
  fun g ↦ decidable_of_iff' _ (mem_ex11Subgroup2_iff g)

private lemma ex222_eq_by_H_coeff {K : Type*} [CommRing K] {x y : MonoidAlgebra K ex11Subgroup2}
    (h0 : x.coeff ex222H_elem0 = y.coeff ex222H_elem0)
    (h2 : x.coeff ex222H_elem2 = y.coeff ex222H_elem2) : x = y := by
  apply MonoidAlgebra.ext; ext h
  rcases h with ⟨g, hg⟩
  rcases (mem_ex11Subgroup2_iff g).mp hg with rfl | rfl
  · exact h0
  · exact h2

private lemma ex222_H_ne : ex222H_elem0 ≠ ex222H_elem2 := by decide

private lemma ex222_H_elem_mul_self : ex222H_elem2 * ex222H_elem2 = ex222H_elem0 := by
  apply Subtype.ext; decide

private lemma ex222_H_subgroupNorm_top (K : Type*) [CommRing K] :
    subgroupNorm K (⊤ : Subgroup ex11Subgroup2) =
      MonoidAlgebra.single ex222H_elem0 1 + MonoidAlgebra.single ex222H_elem2 1 := by
  let _ := Fintype.ofFinite (⊤ : Subgroup ex11Subgroup2)
  rw [subgroupNorm_eq_subgroupCharSum, TauCeti.subgroupCharSum_def]
  let eTop : ex11Subgroup2 ≃ (⊤ : Subgroup ex11Subgroup2) :=
    ⟨fun h ↦ ⟨h, Subgroup.mem_top h⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [← Equiv.sum_comp eTop, ← Equiv.sum_comp ex222HEquivFin2, Fin.sum_univ_two]
  simp [eTop, ex222HEquivFin2, MonoidAlgebra.of_apply]

private lemma ex222_H_subgroupIdem_top (K : Type*) [Field K] :
    subgroupIdem K (⊤ : Subgroup ex11Subgroup2) =
      (2 : K)⁻¹ • (MonoidAlgebra.single ex222H_elem0 1 + MonoidAlgebra.single ex222H_elem2 1) := by
  rw [subgroupIdem_def, ex222_H_subgroupNorm_top, Subgroup.card_top, ex11_card_subgroup2,
    Nat.cast_ofNat]

private lemma ex222_H_subgroupIdem_bot (K : Type*) [Field K] :
    subgroupIdem K (⊥ : Subgroup ex11Subgroup2) = 1 := by
  classical
  let _ := Fintype.ofFinite (⊥ : Subgroup ex11Subgroup2)
  rw [subgroupIdem_def, subgroupNorm_eq_subgroupCharSum, TauCeti.subgroupCharSum_def]
  let uBot : Unique (⊥ : Subgroup ex11Subgroup2) :=
    ⟨⟨⟨1, Subgroup.one_mem _⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (Subgroup.mem_bot.mp hx)⟩
  rw [Subgroup.card_bot, Nat.cast_one, inv_one, one_smul, @Finset.univ_unique _ _ uBot,
    Finset.sum_singleton]
  simp only [MonoidHom.one_apply, one_smul, MonoidAlgebra.of_apply, MonoidAlgebra.one_def]
  rfl

/-- Explicit 4-vertex model of `Y_H = quotientGraph ex11Subgroup2 ex11Graph` matching
`w₁ = (v₁, 0̄), w₂ = (v₁, 1̄), w₃ = (v₂, H), w₄ = (v₂, 1̄ + H)`. -/
@[expose] def ex222RepFin : Fin 4 → ex11Graph.V
  | 0 => ⟨0, QuotientGroup.mk (Multiplicative.ofAdd 0)⟩
  | 1 => ⟨0, QuotientGroup.mk (Multiplicative.ofAdd 1)⟩
  | 2 => ⟨1, QuotientGroup.mk (Multiplicative.ofAdd 0)⟩
  | 3 => ⟨1, QuotientGroup.mk (Multiplicative.ofAdd 1)⟩

/-- Coordinate code in `Fin 4` of a vertex of `ex11Graph` modulo `H`. -/
@[expose] def ex222VCode (w : ex11Graph.V) : Fin 4 :=
  match w with
  | ⟨0, c⟩ => Quotient.liftOn' c (fun σ ↦ if σ ∈ ex11Subgroup2 then 0 else 1) fun σ₁ σ₂ h12 ↦ by
      have hs : σ₁⁻¹ * σ₂ = 1 := Subgroup.mem_bot.mp (QuotientGroup.leftRel_apply.mp h12)
      have heq : σ₁ = σ₂ := inv_mul_eq_one.mp hs
      subst heq; rfl
  | ⟨1, c⟩ => Quotient.liftOn' c (fun σ ↦ if σ ∈ ex11Subgroup2 then 2 else 3) fun σ₁ σ₂ h12 ↦ by
      have hm : σ₁⁻¹ * σ₂ ∈ ex11Subgroup2 := QuotientGroup.leftRel_apply.mp h12
      have hiff : σ₁ ∈ ex11Subgroup2 ↔ σ₂ ∈ ex11Subgroup2 :=
        ⟨fun h1 ↦ by simpa using ex11Subgroup2.mul_mem h1 hm,
         fun h2 ↦ by have := ex11Subgroup2.mul_mem h2 (ex11Subgroup2.inv_mem hm)
                     simpa [mul_assoc] using this⟩
      simp only [hiff]

private lemma ex11_group_cases (g : ex11Group) :
    g = Multiplicative.ofAdd 0 ∨ g = Multiplicative.ofAdd 1 ∨
      g = Multiplicative.ofAdd 2 ∨ g = Multiplicative.ofAdd 3 := by
  revert g; decide

private lemma ex222_mul_mem_H_iff {h σ : ex11Group} (hh : h ∈ ex11Subgroup2) :
    h * σ ∈ ex11Subgroup2 ↔ σ ∈ ex11Subgroup2 :=
  ⟨fun hmul ↦ by simpa using ex11Subgroup2.mul_mem (ex11Subgroup2.inv_mem hh) hmul,
   fun hσ ↦ ex11Subgroup2.mul_mem hh hσ⟩

private lemma ex222VCode_mk_0 (σ : ex11Group) :
    ex222VCode (⟨0, QuotientGroup.mk σ⟩ : ex11Graph.V) = if σ ∈ ex11Subgroup2 then 0 else 1 := rfl

private lemma ex222VCode_mk_1 (σ : ex11Group) :
    ex222VCode (⟨1, QuotientGroup.mk σ⟩ : ex11Graph.V) = if σ ∈ ex11Subgroup2 then 2 else 3 := rfl

private lemma ex222VCode_mk (i : Fin 4) : ex222VCode (ex222RepFin i) = i := by
  have hm0 : (Multiplicative.ofAdd 0 : ex11Group) ∈ ex11Subgroup2 :=
    (mem_ex11Subgroup2_iff _).mpr (Or.inl rfl)
  have hm1 : (Multiplicative.ofAdd 1 : ex11Group) ∉ ex11Subgroup2 := by
    rw [mem_ex11Subgroup2_iff]; decide
  fin_cases i
  · change ex222VCode ⟨0, QuotientGroup.mk (Multiplicative.ofAdd 0)⟩ = 0
    rw [ex222VCode_mk_0, ite_eq_left hm0]
  · change ex222VCode ⟨0, QuotientGroup.mk (Multiplicative.ofAdd 1)⟩ = 1
    rw [ex222VCode_mk_0, ite_eq_right hm1]
  · change ex222VCode ⟨1, QuotientGroup.mk (Multiplicative.ofAdd 0)⟩ = 2
    rw [ex222VCode_mk_1, ite_eq_left hm0]
  · change ex222VCode ⟨1, QuotientGroup.mk (Multiplicative.ofAdd 1)⟩ = 3
    rw [ex222VCode_mk_1, ite_eq_right hm1]

/-- Explicit bijection `(quotientGraph ex11Subgroup2 ex11Graph).V ≃ Fin 4`. -/
@[expose] def ex222QuotVEquiv : (quotientGraph ex11Subgroup2 ex11Graph).V ≃ Fin 4 where
  toFun q := Quotient.liftOn' q ex222VCode fun w₁ w₂ ⟨h, hh⟩ ↦ by
    rcases w₁ with ⟨v₁, c₁⟩; rcases w₂ with ⟨v₂, c₂⟩
    change (⟨v₂, (h : ex11Group) • c₂⟩ : ex11Graph.V) = ⟨v₁, c₁⟩ at hh
    have hv : v₂ = v₁ := (VoltageVertex.mk.inj hh).1; subst hv
    have hc : (h : ex11Group) • c₂ = c₁ := eq_of_heq (VoltageVertex.mk.inj hh).2; subst hc
    induction c₂ using Quotient.inductionOn' with
    | h σ =>
      fin_cases v₂
      · change ex222VCode ⟨0, QuotientGroup.mk ((h : ex11Group) * σ)⟩ =
          ex222VCode ⟨0, QuotientGroup.mk σ⟩
        rw [ex222VCode_mk_0, ex222VCode_mk_0]; simp only [ex222_mul_mem_H_iff h.2]
      · change ex222VCode ⟨1, QuotientGroup.mk ((h : ex11Group) * σ)⟩ =
          ex222VCode ⟨1, QuotientGroup.mk σ⟩
        rw [ex222VCode_mk_1, ex222VCode_mk_1]; simp only [ex222_mul_mem_H_iff h.2]
  invFun i := Quotient.mk (MulAction.orbitRel ex11Subgroup2 ex11Graph.V) (ex222RepFin i)
  left_inv q := by
    induction q using Quotient.inductionOn' with
    | h w =>
      rcases w with ⟨v, c⟩
      induction c using Quotient.inductionOn' with
      | h σ =>
        fin_cases v <;> rcases ex11_group_cases σ with rfl | rfl | rfl | rfl
        · change Quotient.mk _ (ex222RepFin (ex222VCode ⟨0, QuotientGroup.mk _⟩)) = _
          rw [ex222VCode_mk_0, ite_eq_left (by rw [mem_ex11Subgroup2_iff]; decide)]; rfl
        · change Quotient.mk _ (ex222RepFin (ex222VCode ⟨0, QuotientGroup.mk _⟩)) = _
          rw [ex222VCode_mk_0, ite_eq_right (by rw [mem_ex11Subgroup2_iff]; decide)]; rfl
        · change Quotient.mk _ (ex222RepFin (ex222VCode ⟨0, QuotientGroup.mk _⟩)) = _
          rw [ex222VCode_mk_0, ite_eq_left (by rw [mem_ex11Subgroup2_iff]; decide)]
          exact (Quotient.sound (s := MulAction.orbitRel ex11Subgroup2 ex11Graph.V)
            ⟨ex222H_elem2, rfl⟩).symm
        · change Quotient.mk _ (ex222RepFin (ex222VCode ⟨0, QuotientGroup.mk _⟩)) = _
          rw [ex222VCode_mk_0, ite_eq_right (by rw [mem_ex11Subgroup2_iff]; decide)]
          exact (Quotient.sound (s := MulAction.orbitRel ex11Subgroup2 ex11Graph.V)
            ⟨ex222H_elem2, rfl⟩).symm
        · change Quotient.mk _ (ex222RepFin (ex222VCode ⟨1, QuotientGroup.mk _⟩)) = _
          rw [ex222VCode_mk_1, ite_eq_left (by rw [mem_ex11Subgroup2_iff]; decide)]; rfl
        · change Quotient.mk _ (ex222RepFin (ex222VCode ⟨1, QuotientGroup.mk _⟩)) = _
          rw [ex222VCode_mk_1, ite_eq_right (by rw [mem_ex11Subgroup2_iff]; decide)]; rfl
        · change Quotient.mk _ (ex222RepFin (ex222VCode ⟨1, QuotientGroup.mk _⟩)) = _
          rw [ex222VCode_mk_1, ite_eq_left (by rw [mem_ex11Subgroup2_iff]; decide)]
          exact (Quotient.sound (s := MulAction.orbitRel ex11Subgroup2 ex11Graph.V)
            ⟨ex222H_elem2, rfl⟩).symm
        · change Quotient.mk _ (ex222RepFin (ex222VCode ⟨1, QuotientGroup.mk _⟩)) = _
          rw [ex222VCode_mk_1, ite_eq_right (by rw [mem_ex11Subgroup2_iff]; decide)]
          exact (Quotient.sound (s := MulAction.orbitRel ex11Subgroup2 ex11Graph.V)
            ⟨ex222H_elem2, rfl⟩).symm
  right_inv i := by
    change ex222VCode (ex222RepFin i) = i
    exact ex222VCode_mk i

/-- The quotient graph `Y_H = H \ Y` of Example 4.13 has `4` vertices. -/
theorem ex222_card_quotientV : Nat.card (quotientGraph ex11Subgroup2 ex11Graph).V = 4 := by
  rw [Nat.card_congr ex222QuotVEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Orbit-representative section `w₁, w₂, w₃, w₄` for `Y_H` in Example 4.13. -/
@[expose] def ex222Rep (q : (quotientGraph ex11Subgroup2 ex11Graph).V) : ex11Graph.V :=
  ex222RepFin (ex222QuotVEquiv q)

theorem ex222Rep_spec (q : (quotientGraph ex11Subgroup2 ex11Graph).V) :
    Quotient.mk (MulAction.orbitRel ex11Subgroup2 ex11Graph.V) (ex222Rep q) = q :=
  ex222QuotVEquiv.symm_apply_apply q

/-- Scoped `Fintype` instance on `(quotientGraph ex11Subgroup2 ex11Graph).V`. -/
scoped instance instFintypeEx222QuotV :
    Fintype (quotientGraph ex11Subgroup2 ex11Graph).V :=
  Fintype.ofEquiv (Fin 4) ex222QuotVEquiv.symm

/-- Scoped `Finite` instance on `(quotientGraph ex11Subgroup2 ex11Graph).V`. -/
scoped instance instFiniteEx222QuotV :
    Finite (quotientGraph ex11Subgroup2 ex11Graph).V :=
  Finite.of_fintype _

/-- Scoped `DecidableEq` instance on `(quotientGraph ex11Subgroup2 ex11Graph).V`. -/
scoped instance instDecidableEqEx222QuotV :
    DecidableEq (quotientGraph ex11Subgroup2 ex11Graph).V :=
  ex222QuotVEquiv.decidableEq

private lemma ex222_stabilizer_rep (i : Fin 4) :
    MulAction.stabilizer ex11Subgroup2 (ex222RepFin i) = if i.1 < 2 then ⊥ else ⊤ := by
  have hs0 : ex11Subgroups 0 = ⊥ := rfl
  have hs1 : ex11Subgroups 1 = ex11Subgroup2 := rfl
  fin_cases i
  · ext ⟨h, hh⟩; rw [MulAction.mem_stabilizer_iff]
    change (⟨0, QuotientGroup.mk (h * Multiplicative.ofAdd 0)⟩ : ex11Graph.V) =
      ⟨0, QuotientGroup.mk (Multiplicative.ofAdd 0)⟩ ↔ (⟨h, hh⟩ : ex11Subgroup2) = 1
    simp only [VoltageVertex.mk.injEq, heq_eq_eq, true_and, QuotientGroup.eq, hs0, Subgroup.mem_bot,
      Subtype.ext_iff, OneMemClass.coe_one]
    have h01 : (Multiplicative.ofAdd 0 : ex11Group) = 1 := rfl
    rw [h01, mul_one, mul_one, inv_eq_one]
  · ext ⟨h, hh⟩; rw [MulAction.mem_stabilizer_iff]
    change (⟨0, QuotientGroup.mk (h * Multiplicative.ofAdd 1)⟩ : ex11Graph.V) =
      ⟨0, QuotientGroup.mk (Multiplicative.ofAdd 1)⟩ ↔ (⟨h, hh⟩ : ex11Subgroup2) = 1
    simp only [VoltageVertex.mk.injEq, heq_eq_eq, true_and, QuotientGroup.eq, hs0, Subgroup.mem_bot,
      Subtype.ext_iff, OneMemClass.coe_one]
    constructor
    · intro h1; have h1' := inv_mul_eq_one.mp h1; simpa using h1'.symm
    · intro h1; subst h1; simp
  · ext ⟨h, hh⟩; rw [MulAction.mem_stabilizer_iff]
    simp only [Fin.reduceFinMk, Nat.lt_irrefl, ↓reduceIte, Subgroup.mem_top, iff_true]
    change (⟨1, QuotientGroup.mk (h * Multiplicative.ofAdd 0)⟩ : ex11Graph.V) =
      ⟨1, QuotientGroup.mk (Multiplicative.ofAdd 0)⟩
    congr 1; apply QuotientGroup.eq.mpr
    rw [hs1]
    have hm : (h * Multiplicative.ofAdd 0)⁻¹ * Multiplicative.ofAdd 0 = h⁻¹ := by
      rw [mul_comm h, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    rw [hm]; exact ex11Subgroup2.inv_mem hh
  · ext ⟨h, hh⟩; rw [MulAction.mem_stabilizer_iff]
    simp only [Fin.reduceFinMk, Nat.not_lt_of_ge (by decide : 2 ≤ 3), ↓reduceIte,
      Subgroup.mem_top, iff_true]
    change (⟨1, QuotientGroup.mk (h * Multiplicative.ofAdd 1)⟩ : ex11Graph.V) =
      ⟨1, QuotientGroup.mk (Multiplicative.ofAdd 1)⟩
    congr 1; apply QuotientGroup.eq.mpr
    rw [hs1]
    have hm : (h * Multiplicative.ofAdd 1)⁻¹ * Multiplicative.ofAdd 1 = h⁻¹ := by
      rw [mul_comm h, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    rw [hm]; exact ex11Subgroup2.inv_mem hh

private lemma ex222_adjCount_rep (i j : Fin 4) (h : ex11Subgroup2) :
    adjCount ex11Graph (ex222RepFin i) ((h : ex11Group) • ex222RepFin j) =
      if (i.1 < 2 ↔ ¬ (j.1 < 2)) then 1 else 0 := by
  rcases h with ⟨g, hg⟩
  rcases (mem_ex11Subgroup2_iff g).mp hg with rfl | rfl
  · fin_cases i <;> fin_cases j <;>
      (change adjCount ex11Graph ⟨_, QuotientGroup.mk _⟩
        ⟨_, QuotientGroup.mk (Multiplicative.ofAdd 0 * _)⟩ = _;
       rw [ex11_adjCount_mk]; decide)
  · fin_cases i <;> fin_cases j <;>
      (change adjCount ex11Graph ⟨_, QuotientGroup.mk _⟩
        ⟨_, QuotientGroup.mk (Multiplicative.ofAdd 2 * _)⟩ = _;
       rw [ex11_adjCount_mk]; decide)

/-- Explicit `4 × 4` equivariant adjacency matrix `𝐀` for `(Y, H)` in Example 4.13. -/
theorem ex222_equivAdjMatrix (K : Type*) [Field K] :
    (equivAdjMatrix K ex11Subgroup2 ex11Graph ex222Rep).submatrix
        ex222QuotVEquiv.symm ex222QuotVEquiv.symm =
      !![0, 0, subgroupNorm K (⊤ : Subgroup ex11Subgroup2),
          subgroupNorm K (⊤ : Subgroup ex11Subgroup2);
         0, 0, subgroupNorm K (⊤ : Subgroup ex11Subgroup2),
          subgroupNorm K (⊤ : Subgroup ex11Subgroup2);
         subgroupIdem K (⊤ : Subgroup ex11Subgroup2),
          subgroupIdem K (⊤ : Subgroup ex11Subgroup2), 0, 0;
         subgroupIdem K (⊤ : Subgroup ex11Subgroup2),
          subgroupIdem K (⊤ : Subgroup ex11Subgroup2), 0, 0] := by
  have hsum_H : (∑ σ : ex11Subgroup2, MonoidAlgebra.single σ⁻¹ (1 : K)) =
      subgroupNorm K (⊤ : Subgroup ex11Subgroup2) := by
    rw [Fintype.sum_equiv (Equiv.inv ex11Subgroup2) _ (fun σ ↦ MonoidAlgebra.single σ (1 : K))
      (fun _ ↦ by simp), ← Equiv.sum_comp ex222HEquivFin2, Fin.sum_univ_two,
      ex222_H_subgroupNorm_top]; rfl
  apply Matrix.ext; intro i j
  simp only [Matrix.submatrix_apply, equivAdjMatrix_apply, ellMap_permBasisVec]
  have hrep_i : ex222Rep (ex222QuotVEquiv.symm i) = ex222RepFin i := by
    simp [ex222Rep, ex222QuotVEquiv.apply_symm_apply]
  have hrep_j : ex222Rep (ex222QuotVEquiv.symm j) = ex222RepFin j := by
    simp [ex222Rep, ex222QuotVEquiv.apply_symm_apply]
  rw [hrep_i, hrep_j, ex222_stabilizer_rep]
  have hadj : ∀ σ : ex11Subgroup2,
      adjCount ex11Graph (ex222RepFin i) (σ • ex222RepFin j) =
        if (i.1 < 2 ↔ ¬ (j.1 < 2)) then 1 else 0 :=
    fun σ ↦ ex222_adjCount_rep i j σ
  simp_rw [hadj]
  fin_cases i <;> fin_cases j <;> simp [hsum_H, subgroupIdem_def]

/-- Explicit `4 × 4` equivariant matrix `𝐐` for `(Y, H)` in Example 4.13. -/
theorem ex222_equivQMatrix (K : Type*) [Field K] :
    (equivQMatrix K ex11Subgroup2 ex11Graph ex222Rep).submatrix
        ex222QuotVEquiv.symm ex222QuotVEquiv.symm =
      !![1, 0, 0, 0;
         0, 1, 0, 0;
         0, 0, (3 : K) • subgroupIdem K (⊤ : Subgroup ex11Subgroup2), 0;
         0, 0, 0, (3 : K) • subgroupIdem K (⊤ : Subgroup ex11Subgroup2)] := by
  have hrep (i : Fin 4) : ex222Rep (ex222QuotVEquiv.symm i) = ex222RepFin i := by
    simp [ex222Rep, ex222QuotVEquiv.apply_symm_apply]
  have hstab (i : Fin 4) :
      orbitStabilizer ex11Subgroup2 (ex222QuotVEquiv.symm i) =
        if i.1 < 2 then ⊥ else ⊤ := by
    rw [← ex222Rep_spec (ex222QuotVEquiv.symm i), orbitStabilizer_mk, hrep, ex222_stabilizer_rep]
  have hval (i : Fin 4) : valency ex11Graph (ex222RepFin i) = if i.1 < 2 then 2 else 4 := by
    fin_cases i <;>
      (change valency ex11Graph ⟨_, QuotientGroup.mk _⟩ = _; rw [ex11_valency_mk]; decide)
  apply Matrix.ext; intro i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.submatrix_apply, equivQMatrix_apply_eq, hrep, hstab, hval]
    fin_cases i <;> simp [ex222_H_subgroupIdem_bot, Algebra.smul_def, map_ofNat] <;> norm_num
  · have hne : ex222QuotVEquiv.symm i ≠ ex222QuotVEquiv.symm j :=
      fun h ↦ hij (ex222QuotVEquiv.symm.injective h)
    simp only [Matrix.submatrix_apply, equivQMatrix_apply_ne K ex11Subgroup2 ex11Graph ex222Rep hne]
    fin_cases i <;> fin_cases j <;> simp_all

private lemma ex222_H_norm_mul_self (K : Type*) [CommRing K] :
    subgroupNorm K (⊤ : Subgroup ex11Subgroup2) * subgroupNorm K (⊤ : Subgroup ex11Subgroup2) =
      (2 : K) • subgroupNorm K (⊤ : Subgroup ex11Subgroup2) := by
  rw [ex222_H_subgroupNorm_top K, add_mul, mul_add, mul_add,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one,
    show ex222H_elem0 * ex222H_elem0 = ex222H_elem0 from rfl,
    show ex222H_elem0 * ex222H_elem2 = ex222H_elem2 from rfl,
    show ex222H_elem2 * ex222H_elem0 = ex222H_elem2 from mul_one _,
    ex222_H_elem_mul_self, two_smul]
  apply ex222_eq_by_H_coeff
  · simp [ex222_H_ne]
  · simp [ex222_H_ne.symm]

private lemma ex222_H_single_coeff_eq {K : Type*} [CommRing K] (a b : ex11Subgroup2) (c : K) :
    (MonoidAlgebra.single a c).coeff b = if a = b then c else 0 := by
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Example 4.13 (`(4.13)` `\label{equiv_H}`):
`η_{(Y, H)}(u) = 1 + (0̄ - 2̄) u² - 2⁻¹ (9·0̄ + 11·2̄) u⁴ + 9 e_H u⁸ ∈ K[H][u]`. -/
theorem ex222_equivEta (K : Type*) [Field K] [CharZero K] :
    equivEta K ex11Subgroup2 ex11Graph =
      1 + Polynomial.C (MonoidAlgebra.single ex222H_elem0 (1 : K) -
          MonoidAlgebra.single ex222H_elem2 (1 : K)) * Polynomial.X ^ 2 -
        Polynomial.C ((2 : K)⁻¹ • ((9 : K) • MonoidAlgebra.single ex222H_elem0 (1 : K) +
          (11 : K) • MonoidAlgebra.single ex222H_elem2 (1 : K))) * Polynomial.X ^ 4 +
        Polynomial.C ((9 : K) • subgroupIdem K (⊤ : Subgroup ex11Subgroup2)) *
          Polynomial.X ^ 8 := by
  rw [equi_exp K ex11Subgroup2 ex11Graph ex222Rep ex222Rep_spec,
    ← Matrix.det_submatrix_equiv_self ex222QuotVEquiv.symm]
  have hsub :
      (1 - (equivAdjMatrix K ex11Subgroup2 ex11Graph ex222Rep).map
          (fun r ↦ Polynomial.C r * Polynomial.X) +
        (equivQMatrix K ex11Subgroup2 ex11Graph ex222Rep).map
          (fun r ↦ Polynomial.C r * Polynomial.X ^ 2)).submatrix
        ex222QuotVEquiv.symm ex222QuotVEquiv.symm =
      1 - ((equivAdjMatrix K ex11Subgroup2 ex11Graph ex222Rep).submatrix
          ex222QuotVEquiv.symm ex222QuotVEquiv.symm).map
          (fun r ↦ Polynomial.C r * Polynomial.X) +
        ((equivQMatrix K ex11Subgroup2 ex11Graph ex222Rep).submatrix
          ex222QuotVEquiv.symm ex222QuotVEquiv.symm).map
          (fun r ↦ Polynomial.C r * Polynomial.X ^ 2) := by
    apply Matrix.ext; intro i j
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
      Matrix.one_apply, ex222QuotVEquiv.symm.injective.eq_iff]
  rw [hsub, ex222_equivAdjMatrix, ex222_equivQMatrix]
  set N := subgroupNorm K (⊤ : Subgroup ex11Subgroup2)
  set e := subgroupIdem K (⊤ : Subgroup ex11Subgroup2)
  let a : Polynomial (MonoidAlgebra K ex11Subgroup2) := 1 + Polynomial.X ^ 2
  let d : Polynomial (MonoidAlgebra K ex11Subgroup2) :=
    1 + Polynomial.C ((3 : K) • e) * Polynomial.X ^ 2
  let b : Polynomial (MonoidAlgebra K ex11Subgroup2) := -(Polynomial.C N * Polynomial.X)
  let c : Polynomial (MonoidAlgebra K ex11Subgroup2) := -(Polynomial.C e * Polynomial.X)
  have hmat_eq : (1 - (!![0, 0, N, N; 0, 0, N, N; e, e, 0, 0; e, e, 0, 0]).map
        (fun r ↦ Polynomial.C r * Polynomial.X) +
      (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, (3 : K) • e, 0; 0, 0, 0, (3 : K) • e]).map
        (fun r ↦ Polynomial.C r * Polynomial.X ^ 2) :
      Matrix (Fin 4) (Fin 4) (Polynomial (MonoidAlgebra K ex11Subgroup2))) =
      !![a, 0, b, b; 0, a, b, b; c, c, d, 0; c, c, 0, d] := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, a, b, c, d];
       first
       | (rw [Matrix.one_apply_eq]; simp only [Polynomial.C_0, Polynomial.C_1]; ring)
       | (rw [Matrix.one_apply_ne (by decide)]; simp only [Polynomial.C_0]; ring))
  rw [hmat_eq]
  have he_sq : e * e = e := (isIdempotentElem_subgroupIdem (⊤ : Subgroup ex11Subgroup2)).eq
  have heN : e = (2 : K)⁻¹ • N := by
    change subgroupIdem K (⊤ : Subgroup ex11Subgroup2) = (2 : K)⁻¹ • subgroupNorm K ⊤
    rw [subgroupIdem_def, Subgroup.card_top, ex11_card_subgroup2, Nat.cast_ofNat]
  have hN_mul_e : N * e = N := by
    rw [heN, mul_smul_comm, ex222_H_norm_mul_self, smul_smul]; norm_num; rfl
  have hdet_alg : (!![a, 0, b, b; 0, a, b, b; c, c, d, 0; c, c, 0, d] :
      Matrix (Fin 4) (Fin 4) (Polynomial (MonoidAlgebra K ex11Subgroup2))).det =
      (a * a) * (d * d) - 4 * a * (b * c) * d := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      pow_zero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      one_mul, Fin.succAbove_zero, Matrix.det_fin_three, Matrix.submatrix_apply,
      Fin.succ_zero_eq_one, Matrix.cons_val_one, Fin.succ_one_eq_two, Matrix.cons_val,
      Fin.reduceSucc, mul_zero, sub_zero, zero_mul, add_zero, Nat.one_mod, pow_one,
      Fin.succAbove, Fin.castSucc_zero, zero_lt_one, ↓reduceIte, Fin.castSucc_one,
      lt_self_iff_false, Fin.reduceCastSucc, Fin.lt_one_iff, Fin.reduceEq, sub_self, zero_sub,
      Nat.reduceMod, even_two, Even.neg_pow, one_pow, Fin.reduceLT, add_sub_cancel_right,
      mul_neg, Nat.mod_succ, zero_add]
    ring
  have hbc : b * c = Polynomial.C N * Polynomial.X ^ 2 := by
    dsimp only [b, c]
    rw [show -(Polynomial.C N * Polynomial.X) = (-Polynomial.C N) * Polynomial.X by ring,
      show -(Polynomial.C e * Polynomial.X) = (-Polynomial.C e) * Polynomial.X by ring,
      mul_mul_mul_comm, neg_mul_neg, ← Polynomial.C_mul, hN_mul_e, sq]
  have hnat_C (n : ℕ) (r : K) (x : MonoidAlgebra K ex11Subgroup2) :
      (n : Polynomial (MonoidAlgebra K ex11Subgroup2)) * Polynomial.C (r • x) =
        Polynomial.C (((n : K) * r) • x) := by
    rw [← map_natCast Polynomial.C n, ← Polynomial.C_mul,
      show ((n : MonoidAlgebra K ex11Subgroup2) * (r • x)) = ((n : K) * r) • x by
        rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K n (r • x), smul_smul]]
  have h9 : (3 : K) • e * ((3 : K) • e) = (9 : K) • e := by
    rw [smul_mul_smul_comm, he_sq]; norm_num
  have hed : d * d = 1 + Polynomial.C ((6 : K) • e) * Polynomial.X ^ 2 +
      Polynomial.C ((9 : K) • e) * Polynomial.X ^ 4 := by
    dsimp only [d]
    have hd2 : (2 : (MonoidAlgebra K ex11Subgroup2)[X]) * (Polynomial.C ((3 : K) • e) *
        Polynomial.X ^ 2) = Polynomial.C ((6 : K) • e) * Polynomial.X ^ 2 := by
      rw [← mul_assoc, ← Nat.cast_ofNat (R := (MonoidAlgebra K ex11Subgroup2)[X]), hnat_C]; norm_num
    have hd4 : (Polynomial.C ((3 : K) • e) * Polynomial.X ^ 2) ^ 2 =
        Polynomial.C ((9 : K) • e) * Polynomial.X ^ 4 := by
      rw [mul_pow, ← Polynomial.C_pow, sq, h9, ← pow_mul]
    linear_combination hd2 + hd4
  have h4N : (4 : Polynomial (MonoidAlgebra K ex11Subgroup2)) * a * (b * c) * d =
      Polynomial.C ((4 : K) • N) * Polynomial.X ^ 2 +
        (Polynomial.C ((4 : K) • N) + Polynomial.C ((12 : K) • N)) * Polynomial.X ^ 4 +
        Polynomial.C ((12 : K) • N) * Polynomial.X ^ 6 := by
    rw [hbc]; dsimp only [a, d]
    have hNd : Polynomial.C N * (1 + Polynomial.C ((3 : K) • e) * Polynomial.X ^ 2) =
        Polynomial.C N + Polynomial.C ((3 : K) • N) * Polynomial.X ^ 2 := by
      rw [mul_add, mul_one, ← mul_assoc, ← Polynomial.C_mul, mul_smul_comm, hN_mul_e]
    have h4s : (4 : Polynomial (MonoidAlgebra K ex11Subgroup2)) * Polynomial.C N =
        Polynomial.C ((4 : K) • N) := by
      have h := hnat_C 4 1 N; simp only [Nat.cast_ofNat, one_smul, mul_one] at h; exact h
    have h12s : (4 : Polynomial (MonoidAlgebra K ex11Subgroup2)) * Polynomial.C ((3 : K) • N) =
        Polynomial.C ((12 : K) • N) := by
      rw [← Nat.cast_ofNat (R := (MonoidAlgebra K ex11Subgroup2)[X]), hnat_C]; norm_num
    calc (4 : (MonoidAlgebra K ex11Subgroup2)[X]) * (1 + Polynomial.X ^ 2) *
          (Polynomial.C N * Polynomial.X ^ 2) * (1 + Polynomial.C ((3 : K) • e) * Polynomial.X ^ 2)
      _ = (1 + Polynomial.X ^ 2) * Polynomial.X ^ 2 *
            (4 * (Polynomial.C N * (1 + Polynomial.C ((3 : K) • e) * Polynomial.X ^ 2))) := by ring
      _ = (1 + Polynomial.X ^ 2) * Polynomial.X ^ 2 *
            (Polynomial.C ((4 : K) • N) + Polynomial.C ((12 : K) • N) * Polynomial.X ^ 2) := by
          rw [hNd, mul_add, h4s, ← mul_assoc, h12s]
      _ = _ := by ring
  have haa : a * a = 1 + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 4 := by dsimp [a]; ring
  rw [hdet_alg, haa, hed, h4N]
  have h2_6 : (2 : Polynomial (MonoidAlgebra K ex11Subgroup2)) * Polynomial.C ((6 : K) • e) =
      Polynomial.C ((12 : K) • e) := by
    rw [← Nat.cast_ofNat (R := (MonoidAlgebra K ex11Subgroup2)[X]), hnat_C]; norm_num
  have h2_9 : (2 : Polynomial (MonoidAlgebra K ex11Subgroup2)) * Polynomial.C ((9 : K) • e) =
      Polynomial.C ((18 : K) • e) := by
    rw [← Nat.cast_ofNat (R := (MonoidAlgebra K ex11Subgroup2)[X]), hnat_C]; norm_num
  have hN_top : N = MonoidAlgebra.single ex222H_elem0 (1 : K) +
      MonoidAlgebra.single ex222H_elem2 (1 : K) := ex222_H_subgroupNorm_top K
  have h2e : (2 : K) • e = N := by
    rw [heN, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  have hc2 : 2 + (6 : K) • e - (4 : K) • N =
      MonoidAlgebra.single ex222H_elem0 (1 : K) - MonoidAlgebra.single ex222H_elem2 (1 : K) := by
    rw [show (6 : K) • e = (3 : K) • ((2 : K) • e) by rw [smul_smul]; norm_num, h2e,
      show (2 : MonoidAlgebra K ex11Subgroup2) =
        (2 : K) • MonoidAlgebra.single ex222H_elem0 1 by
          rw [Algebra.smul_def, map_ofNat, show ex222H_elem0 = (1 : ex11Subgroup2) from rfl,
            ← MonoidAlgebra.one_def, mul_one], hN_top]
    module
  have hc4 : 1 + (12 : K) • e + (9 : K) • e - ((4 : K) • N + (12 : K) • N) =
      -((2 : K)⁻¹ • ((9 : K) • MonoidAlgebra.single ex222H_elem0 (1 : K) +
        (11 : K) • MonoidAlgebra.single ex222H_elem2 (1 : K))) := by
    have h_half (n : K) : n • N = (2 : K)⁻¹ • ((2 * n) • N) := by
      rw [smul_smul, inv_mul_cancel_left₀ two_ne_zero]
    rw [show (1 : MonoidAlgebra K ex11Subgroup2) =
        (2 : K)⁻¹ • ((2 : K) • MonoidAlgebra.single ex222H_elem0 (1 : K)) by
          rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, MonoidAlgebra.one_def]; rfl,
      heN, smul_comm (12 : K) (2 : K)⁻¹ N, smul_comm (9 : K) (2 : K)⁻¹ N,
      h_half 4, h_half 12, hN_top]
    module
  have hc6 : (6 : K) • e + (18 : K) • e - (12 : K) • N = 0 := by
    rw [show (6 : K) • e + (18 : K) • e = (12 : K) • ((2 : K) • e) by
      rw [← add_smul, smul_smul]; norm_num, h2e, sub_self]
  calc (1 + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 4) *
        (1 + Polynomial.C ((6 : K) • e) * Polynomial.X ^ 2 +
          Polynomial.C ((9 : K) • e) * Polynomial.X ^ 4) -
        (Polynomial.C ((4 : K) • N) * Polynomial.X ^ 2 +
          (Polynomial.C ((4 : K) • N) + Polynomial.C ((12 : K) • N)) * Polynomial.X ^ 4 +
          Polynomial.C ((12 : K) • N) * Polynomial.X ^ 6)
    _ = 1 + (2 + Polynomial.C ((6 : K) • e) - Polynomial.C ((4 : K) • N)) * Polynomial.X ^ 2 +
          (1 + 2 * Polynomial.C ((6 : K) • e) + Polynomial.C ((9 : K) • e) -
            (Polynomial.C ((4 : K) • N) + Polynomial.C ((12 : K) • N))) * Polynomial.X ^ 4 +
          (Polynomial.C ((6 : K) • e) + 2 * Polynomial.C ((9 : K) • e) -
            Polynomial.C ((12 : K) • N)) * Polynomial.X ^ 6 +
          Polynomial.C ((9 : K) • e) * Polynomial.X ^ 8 := by ring
    _ = 1 + Polynomial.C (2 + (6 : K) • e - (4 : K) • N) * Polynomial.X ^ 2 +
          Polynomial.C (1 + (12 : K) • e + (9 : K) • e - ((4 : K) • N + (12 : K) • N)) *
            Polynomial.X ^ 4 +
          Polynomial.C ((6 : K) • e + (18 : K) • e - (12 : K) • N) * Polynomial.X ^ 6 +
          Polynomial.C ((9 : K) • e) * Polynomial.X ^ 8 := by
        simp only [h2_6, h2_9, Polynomial.C_sub, Polynomial.C_add, Polynomial.C_1,
          Polynomial.C_ofNat]
    _ = _ := by rw [hc2, hc4, hc6, map_neg, map_zero]; ring

/-- Bijection `Fin 2 ≃ ex11Group ⧸ ex11Subgroup2` matching `(0̄, 1̄)`. -/
@[expose] def ex222QuotCosetEquivFin2 : Fin 2 ≃ ex11Group ⧸ ex11Subgroup2 where
  toFun | 0 => QuotientGroup.mk (Multiplicative.ofAdd 0)
        | 1 => QuotientGroup.mk (Multiplicative.ofAdd 1)
  invFun q := Quotient.liftOn' q (fun σ ↦ if σ ∈ ex11Subgroup2 then 0 else 1)
    fun σ₁ σ₂ h12 ↦ by
      have hm : σ₁⁻¹ * σ₂ ∈ ex11Subgroup2 := QuotientGroup.leftRel_apply.mp h12
      have hiff : σ₁ ∈ ex11Subgroup2 ↔ σ₂ ∈ ex11Subgroup2 :=
        ⟨fun h1 ↦ by simpa using ex11Subgroup2.mul_mem h1 hm,
         fun h2 ↦ by have := ex11Subgroup2.mul_mem h2 (ex11Subgroup2.inv_mem hm)
                     simpa [mul_assoc] using this⟩
      simp only [hiff]
  left_inv i := by
    fin_cases i
    · change (if (Multiplicative.ofAdd 0 : ex11Group) ∈ ex11Subgroup2 then (0 : Fin 2) else 1) = 0
      exact ite_eq_left (by rw [mem_ex11Subgroup2_iff]; decide)
    · change (if (Multiplicative.ofAdd 1 : ex11Group) ∈ ex11Subgroup2 then (0 : Fin 2) else 1) = 1
      exact ite_eq_right (by rw [mem_ex11Subgroup2_iff]; decide)
  right_inv q := by
    induction q using Quotient.inductionOn' with
    | h σ =>
      rcases ex11_group_cases σ with rfl | rfl | rfl | rfl
      · change QuotientGroup.mk (if (Multiplicative.ofAdd 0 : ex11Group) ∈ ex11Subgroup2
          then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1) = _
        rw [ite_eq_left (by rw [mem_ex11Subgroup2_iff]; decide)]
      · change QuotientGroup.mk (if (Multiplicative.ofAdd 1 : ex11Group) ∈ ex11Subgroup2
          then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1) = _
        rw [ite_eq_right (by rw [mem_ex11Subgroup2_iff]; decide)]
      · change QuotientGroup.mk (if (Multiplicative.ofAdd 2 : ex11Group) ∈ ex11Subgroup2
          then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1) = _
        rw [ite_eq_left (by rw [mem_ex11Subgroup2_iff]; decide)]
        exact QuotientGroup.eq.mpr ((mem_ex11Subgroup2_iff _).mpr (Or.inr rfl))
      · change QuotientGroup.mk (if (Multiplicative.ofAdd 3 : ex11Group) ∈ ex11Subgroup2
          then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1) = _
        rw [ite_eq_right (by rw [mem_ex11Subgroup2_iff]; decide)]
        exact QuotientGroup.eq.mpr ((mem_ex11Subgroup2_iff _).mpr (Or.inr rfl))

/-- Ordered coset representatives `(0̄, 1̄)` for `ex11Group ⧸ ex11Subgroup2`. -/
@[expose] def ex222CosetRep : Fin 2 → ex11Group
  | 0 => Multiplicative.ofAdd 0
  | 1 => Multiplicative.ofAdd 1

/-- Verification that `ex222CosetRep` lifts to `ex222QuotCosetEquivFin2`. -/
theorem ex222CosetRep_spec (i : Fin 2) :
    (QuotientGroup.mk (ex222CosetRep i) : ex11Group ⧸ ex11Subgroup2) =
      ex222QuotCosetEquivFin2 i := by
  fin_cases i <;> rfl

/-- Explicit `2 × 2` multiplication matrix of `η_{(Y, G)}(u)` over `K[H][u]` with respect to
the coset basis `(0̄, 1̄)`. -/
theorem ex222_lmulMatrix_equivEta (K : Type*) [Field K] [CharZero K] :
    let b := subgroupCosetBasisOfRep K ex11Subgroup2 ex222QuotCosetEquivFin2 ex222CosetRep
      ex222CosetRep_spec
    let d : Polynomial (MonoidAlgebra K ex11Subgroup2) :=
      1 + Polynomial.C ((2 : K)⁻¹ • (MonoidAlgebra.single ex222H_elem0 (1 : K) -
          MonoidAlgebra.single ex222H_elem2 (1 : K))) * Polynomial.X ^ 2 +
        Polynomial.C ((3 : K) • subgroupIdem K (⊤ : Subgroup ex11Subgroup2)) * Polynomial.X ^ 4
    let o : Polynomial (MonoidAlgebra K ex11Subgroup2) :=
      -(Polynomial.C ((2 : K) • subgroupNorm K (⊤ : Subgroup ex11Subgroup2)) * Polynomial.X ^ 2)
    LinearMap.toMatrix (polyBasis b) (polyBasis b)
        (Algebra.lmul (Polynomial (MonoidAlgebra K ex11Subgroup2))
          (Polynomial (MonoidAlgebra K ex11Group)) (equivEta K ex11Group ex11Graph)) =
      !![d, o; o, d] := by
  intro b d o
  have heta : equivEta K ex11Group ex11Graph =
      algebraMap (MonoidAlgebra K ex11Subgroup2)[X] (MonoidAlgebra K ex11Group)[X] d +
        algebraMap (MonoidAlgebra K ex11Subgroup2)[X] (MonoidAlgebra K ex11Group)[X] o *
          Polynomial.C (MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : K)) := by
    rw [ex11_equivEta]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    have hd_coeff :
        (algebraMap (MonoidAlgebra K ex11Subgroup2)[X] (MonoidAlgebra K ex11Group)[X] d).coeff k =
          subgroupAlgHom K ex11Subgroup2 (d.coeff k) := by
      change (Polynomial.map (subgroupAlgHom K ex11Subgroup2).toRingHom d).coeff k = _
      exact Polynomial.coeff_map _ k
    have ho_coeff :
        (algebraMap (MonoidAlgebra K ex11Subgroup2)[X] (MonoidAlgebra K ex11Group)[X] o *
          Polynomial.C (MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : K))).coeff k =
          subgroupAlgHom K ex11Subgroup2 (o.coeff k) *
            MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : K) := by
      change (Polynomial.map (subgroupAlgHom K ex11Subgroup2).toRingHom o * _).coeff k = _
      rw [Polynomial.coeff_mul_C, Polynomial.coeff_map]; rfl
    rw [Polynomial.coeff_add]
    conv_rhs => rw [Polynomial.coeff_add, hd_coeff, ho_coeff]
    rcases k with _ | _ | _ | _ | _ | k
    · simp [d, o]
    · simp only [d, o, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_neg, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
        ite_eq_right (by decide : (1 : ℕ) ≠ 2), ite_eq_right (by decide : (1 : ℕ) ≠ 4),
        add_zero, neg_zero, map_zero, zero_mul]
    · simp only [d, o, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow,
        ite_eq_right (by decide : (2 : ℕ) ≠ 0), ite_eq_right (by decide : (2 : ℕ) ≠ 4),
        ↓reduceIte, zero_add, add_zero, Polynomial.coeff_neg, map_sub, map_smul,
        subgroupAlgHom_single, ex222_H_subgroupNorm_top]
      rw [map_neg, map_smul, map_add, subgroupAlgHom_single, subgroupAlgHom_single, neg_mul,
        smul_mul_assoc, add_mul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        mul_one, show (ex222H_elem0 : ex11Group) = Multiplicative.ofAdd 0 from rfl,
        show (ex222H_elem2 : ex11Group) = Multiplicative.ofAdd 2 from rfl,
        show Multiplicative.ofAdd 0 * Multiplicative.ofAdd 1 = (Multiplicative.ofAdd 1 : ex11Group)
          from rfl,
        show Multiplicative.ofAdd 2 * Multiplicative.ofAdd 1 = (Multiplicative.ofAdd 3 : ex11Group)
          from by decide]
      refine ex11_coeff_lm_eq fun g ↦ ?_
      simp only [map_add, map_sub, map_neg, map_smul, smul_eq_mul]
      field_simp; ring
    · simp only [d, o, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow,
        ite_eq_right (by decide : (3 : ℕ) ≠ 0), ite_eq_right (by decide : (3 : ℕ) ≠ 2),
        ite_eq_right (by decide : (3 : ℕ) ≠ 4), add_zero, Polynomial.coeff_neg, neg_zero,
        map_zero, zero_mul]
    · simp only [d, o, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow,
        ite_eq_right (by decide : (4 : ℕ) ≠ 0), ite_eq_right (by decide : (4 : ℕ) ≠ 2),
        ↓reduceIte, zero_add, add_zero, Polynomial.coeff_neg, neg_zero, map_zero, zero_mul,
        map_smul, map_add, ex222_H_subgroupIdem_top, subgroupAlgHom_single]
      rw [smul_smul, div_eq_mul_inv]; rfl
    · simp only [d, o, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_neg, ite_eq_right (by omega : k + 5 ≠ 0),
        ite_eq_right (by omega : k + 5 ≠ 2), ite_eq_right (by omega : k + 5 ≠ 4),
        add_zero, neg_zero, map_zero, zero_mul]
  have hm_eq (j : Fin 2) : Algebra.lmul (MonoidAlgebra K ex11Subgroup2)[X]
      (MonoidAlgebra K ex11Group)[X] (equivEta K ex11Group ex11Graph) (polyBasis b j) =
      d • polyBasis b j +
        o • (Polynomial.C (MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : K)) *
          polyBasis b j) := by
    change equivEta K ex11Group ex11Graph * polyBasis b j = _
    rw [heta, add_mul, mul_assoc, Algebra.smul_def, Algebra.smul_def]
  have hprod0 : Polynomial.C (MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : K)) *
      polyBasis b 0 = polyBasis b 1 := by
    rw [polyBasis_apply, polyBasis_apply, subgroupCosetBasisOfRep_apply,
      subgroupCosetBasisOfRep_apply, ← Polynomial.C_mul, MonoidAlgebra.single_mul_single]
    change Polynomial.C (MonoidAlgebra.single (Multiplicative.ofAdd 1 * ex222CosetRep 0)
      ((1 : K) * 1)) = Polynomial.C (MonoidAlgebra.single (ex222CosetRep 1) (1 : K))
    rw [show Multiplicative.ofAdd 1 * ex222CosetRep 0 = ex222CosetRep 1 from rfl, one_mul]
  have hprod1 : Polynomial.C (MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : K)) *
      polyBasis b 1 = Polynomial.C (MonoidAlgebra.single ex222H_elem2 (1 : K)) • polyBasis b 0 := by
    rw [polyBasis_apply, polyBasis_apply, subgroupCosetBasisOfRep_apply,
      subgroupCosetBasisOfRep_apply, ← Polynomial.C_mul]
    have hmul : (MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : K) *
        MonoidAlgebra.single (ex222CosetRep 1) (1 : K)) =
        subgroupAlgHom K ex11Subgroup2 (MonoidAlgebra.single ex222H_elem2 1) := by
      rw [subgroupAlgHom_single, MonoidAlgebra.single_mul_single, one_mul]; rfl
    rw [hmul, Algebra.smul_def]
    change Polynomial.C (subgroupAlgHom K ex11Subgroup2 (MonoidAlgebra.single ex222H_elem2 1)) =
      Polynomial.map (subgroupAlgHom K ex11Subgroup2).toRingHom
        (Polynomial.C (MonoidAlgebra.single ex222H_elem2 (1 : K))) *
        Polynomial.C (MonoidAlgebra.single (ex222CosetRep 0) (1 : K))
    rw [Polynomial.map_C, show ex222CosetRep 0 = (1 : ex11Group) from rfl,
      ← MonoidAlgebra.one_def, Polynomial.C_1, mul_one]; rfl
  have ho_mul : o * Polynomial.C (MonoidAlgebra.single ex222H_elem2 (1 : K)) = o := by
    dsimp only [o]
    rw [show -(Polynomial.C ((2 : K) • subgroupNorm K ⊤) * Polynomial.X ^ 2) *
        Polynomial.C (MonoidAlgebra.single ex222H_elem2 (1 : K)) =
        -((Polynomial.C ((2 : K) • subgroupNorm K ⊤) *
          Polynomial.C (MonoidAlgebra.single ex222H_elem2 (1 : K))) * Polynomial.X ^ 2) by ring,
      ← Polynomial.C_mul, smul_mul_assoc, ex222_H_subgroupNorm_top]
    congr 3
    rw [add_mul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
      show ex222H_elem0 * ex222H_elem2 = ex222H_elem2 from Subtype.ext (by decide),
      ex222_H_elem_mul_self, add_comm]
  apply Matrix.ext; intro i j
  rw [LinearMap.toMatrix_apply, hm_eq]
  fin_cases j
  · dsimp only [Fin.zero_eta]
    rw [hprod0, map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, (polyBasis b).repr_self, (polyBasis b).repr_self]
    fin_cases i <;> simp
  · dsimp only [Fin.mk_one]
    rw [hprod1, smul_smul, ho_mul, map_add, map_smul, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.smul_apply, (polyBasis b).repr_self, (polyBasis b).repr_self]
    fin_cases i <;> simp

/-- Direct check of Theorem 4.12 for Example 4.13: `N_{G/H}(η_{(Y,G)}(u)) = η_{(Y,H)}(u)`. -/
theorem ex222_relNormPoly_equivEta (K : Type*) [Field K] [CharZero K] :
    relNormPoly K ex11Group ex11Subgroup2 (equivEta K ex11Group ex11Graph) =
      equivEta K ex11Subgroup2 ex11Graph :=
  relNormPoly_equivEta K ex11Group ex11Subgroup2 ex11Graph

private lemma ex11_equivEulerChar (K : Type*) [Field K] [CharZero K] :
    equivEulerChar K ex11Group ex11Graph = -(1 - subgroupIdem K ex11Subgroup2) := by
  let _ : Fintype (quotientGraph ex11Group ex11Graph).V :=
    Fintype.ofEquiv (Fin 2) ex11QuotIso.equivV.symm
  have _ : Finite (quotientGraph ex11Group ex11Graph).E := Quotient.finite _
  let _ : Fintype (quotientGraph ex11Group ex11Graph).E := Fintype.ofFinite _
  rw [exp_equi_euler_char_free K ex11Group ex11Graph,
    ← Equiv.sum_comp ex11QuotIso.equivV.symm, Fin.sum_univ_two]
  have hstab (i : Fin 2) :
      orbitStabilizer ex11Group (ex11QuotIso.equivV.symm i) = ex11Subgroups i := by
    rw [← ex11Rep_spec (ex11QuotIso.equivV.symm i), orbitStabilizer_mk]
    exact stabilizer_voltageGraph_vertex ex11BaseGraph ex11Subgroups i 1
  have hgeom : Nat.card (quotientGraph ex11Group ex11Graph).GeomEdge = 2 := by
    have hcard := Nat.card_congr ex11QuotIso.equivE
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
    have h2 := two_mul_card_geomEdge (quotientGraph ex11Group ex11Graph)
    have hbase : Fintype.card ex11BaseGraph.E = 4 := Fintype.card_fin 4
    rw [hcard, hbase] at h2; omega
  have hs0 : ex11Subgroups 0 = ⊥ := rfl
  have hs1 : ex11Subgroups 1 = ex11Subgroup2 := rfl
  rw [hstab 0, hstab 1, hs0, hs1, ex11_subgroupIdem_bot, hgeom, Nat.cast_ofNat]; ring

/-- Closed form for `γ_{(Y, G)}(u)` in Example 4.13: `1 + 2⁻¹ (-0̄ + 2̄) u²`. -/
theorem ex11_equivGamma (K : Type*) [Field K] [CharZero K] :
    equivGamma K ex11Group ex11Graph =
      1 + PowerSeries.C ((2 : K)⁻¹ • (-MonoidAlgebra.single (Multiplicative.ofAdd 0) (1 : K) +
        MonoidAlgebra.single (Multiplicative.ofAdd 2) (1 : K))) * PowerSeries.X ^ 2 := by
  let _ : IsScalarTower ℚ K (MonoidAlgebra K ex11Group) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  rw [equivGamma_def, ex11_equivEulerChar K, neg_neg,
    powerSeriesPow_isIdempotent ((isIdempotentElem_subgroupIdem ex11Subgroup2).one_sub) _ (by simp)]
  have h1e : -(1 - subgroupIdem K ex11Subgroup2) =
      (2 : K)⁻¹ • (-MonoidAlgebra.single (Multiplicative.ofAdd 0) (1 : K) +
        MonoidAlgebra.single (Multiplicative.ofAdd 2) (1 : K)) := by
    rw [ex11_subgroupIdem_subgroup2, MonoidAlgebra.one_def,
      show (1 : ex11Group) = Multiplicative.ofAdd 0 from rfl]
    refine ex11_coeff_lm_eq fun g ↦ ?_
    simp only [map_add, map_sub, map_neg, map_smul, smul_eq_mul]
    field_simp; ring
  rw [show PowerSeries.C (1 - subgroupIdem K ex11Subgroup2) *
      (1 - (PowerSeries.X : (MonoidAlgebra K ex11Group)⟦X⟧) ^ 2 - 1) =
      PowerSeries.C (-(1 - subgroupIdem K ex11Subgroup2)) * PowerSeries.X ^ 2 by
    rw [map_neg]; ring, h1e]

/-- Example 4.13 (`(4.14)` `\label{ga_H}`):
`γ_{(Y, H)}(u) = 1 + (-0̄ + 2̄) u² + 2⁻¹ (0̄ - 2̄) u⁴ ∈ K[H]⟦u⟧`. -/
theorem ex222_equivGamma (K : Type*) [Field K] [CharZero K] :
    equivGamma K ex11Subgroup2 ex11Graph =
      1 + PowerSeries.C (-MonoidAlgebra.single ex222H_elem0 (1 : K) +
          MonoidAlgebra.single ex222H_elem2 (1 : K)) * PowerSeries.X ^ 2 +
        PowerSeries.C ((2 : K)⁻¹ • (MonoidAlgebra.single ex222H_elem0 (1 : K) -
          MonoidAlgebra.single ex222H_elem2 (1 : K))) * PowerSeries.X ^ 4 := by
  let _ : IsScalarTower ℚ K (MonoidAlgebra K ex11Subgroup2) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have heul : equivEulerChar K ex11Subgroup2 ex11Graph =
      -((2 : ℕ) • (1 - subgroupIdem K (⊤ : Subgroup ex11Subgroup2))) := by
    rw [← eul_and_T K ex11Group ex11Subgroup2 ex11Graph, ex11_equivEulerChar K, map_neg]; congr 1
    have hidx : ex11Subgroup2.index = 2 := by
      have hmul := Subgroup.index_mul_card ex11Subgroup2
      have hG : Nat.card ex11Group = 4 := by rw [Nat.card_eq_fintype_card]; decide
      rw [hG, ex11_card_subgroup2] at hmul; omega
    have hm0 : (Multiplicative.ofAdd 0 : ex11Group) ∈ ex11Subgroup2 :=
      (mem_ex11Subgroup2_iff _).mpr (Or.inl rfl)
    have hm2 : (Multiplicative.ofAdd 2 : ex11Group) ∈ ex11Subgroup2 :=
      (mem_ex11Subgroup2_iff _).mpr (Or.inr rfl)
    have htr1 : relTrace K ex11Group ex11Subgroup2 (1 : MonoidAlgebra K ex11Group) =
        (2 : ℕ) • (1 : MonoidAlgebra K ex11Subgroup2) := by
      rw [MonoidAlgebra.one_def, show (1 : ex11Group) = Multiplicative.ofAdd 0 from rfl,
        relTrace_single, dite_eq_left hm0, hidx, two_nsmul]
      change (2 : K) • MonoidAlgebra.single ex222H_elem0 (1 : K) =
        MonoidAlgebra.single (1 : ex11Subgroup2) 1 + MonoidAlgebra.single (1 : ex11Subgroup2) 1
      rw [show ex222H_elem0 = (1 : ex11Subgroup2) from rfl, two_smul]
    have htr_sub : relTrace K ex11Group ex11Subgroup2 (subgroupIdem K ex11Subgroup2) =
        (2 : K)⁻¹ • (relTrace K ex11Group ex11Subgroup2
          (MonoidAlgebra.single (Multiplicative.ofAdd 0) 1) +
          relTrace K ex11Group ex11Subgroup2
            (MonoidAlgebra.single (Multiplicative.ofAdd 2) 1)) := by
      rw [ex11_subgroupIdem_subgroup2 K, LinearMap.map_smul_of_tower, map_add]
    rw [map_sub, htr1, htr_sub, relTrace_single, relTrace_single,
      dite_eq_left hm0, dite_eq_left hm2, hidx, ex222_H_subgroupIdem_top]
    rw [MonoidAlgebra.one_def, show (1 : ex11Subgroup2) = ex222H_elem0 from rfl]
    simp only [two_nsmul, Nat.cast_smul_eq_nsmul K 2]
    have hsubm0 : (⟨Multiplicative.ofAdd 0, hm0⟩ : ex11Subgroup2) = ex222H_elem0 := rfl
    have hsubm2 : (⟨Multiplicative.ofAdd 2, hm2⟩ : ex11Subgroup2) = ex222H_elem2 := rfl
    rw [hsubm0, hsubm2]
    apply ex222_eq_by_H_coeff
    · simp [ex222_H_ne]; ring
    · simp [ex222_H_ne.symm]
  set f := 1 - subgroupIdem K (⊤ : Subgroup ex11Subgroup2)
  have hf : IsIdempotentElem f :=
    (isIdempotentElem_subgroupIdem (⊤ : Subgroup ex11Subgroup2)).one_sub
  rw [equivGamma_def, heul, neg_neg, two_nsmul,
    powerSeriesPow_add (by simp : PowerSeries.constantCoeff
      (1 - (PowerSeries.X : (MonoidAlgebra K ex11Subgroup2)⟦X⟧) ^ 2) = 1),
    powerSeriesPow_isIdempotent hf _ (by simp)]
  have h1f : f = (2 : K)⁻¹ • (MonoidAlgebra.single ex222H_elem0 (1 : K) -
      MonoidAlgebra.single ex222H_elem2 (1 : K)) := by
    dsimp only [f]
    rw [ex222_H_subgroupIdem_top, MonoidAlgebra.one_def,
      show (1 : ex11Subgroup2) = ex222H_elem0 from rfl]
    apply ex222_eq_by_H_coeff
    · simp [ex222_H_ne]; ring
    · simp [ex222_H_ne.symm]
  have hpow : (1 + PowerSeries.C f * (1 - PowerSeries.X ^ 2 - 1)) *
      (1 + PowerSeries.C f * (1 - PowerSeries.X ^ 2 - 1)) =
      1 - PowerSeries.C ((2 : K) • f) * PowerSeries.X ^ 2 +
        PowerSeries.C f * PowerSeries.X ^ 4 := by
    have hf2 : PowerSeries.C f * PowerSeries.C f = PowerSeries.C f := by
      rw [← map_mul (PowerSeries.C), hf.eq]
    have h2f : 2 * PowerSeries.C f = PowerSeries.C ((2 : K) • f) := by
      rw [← map_ofNat (PowerSeries.C) 2, ← map_mul (PowerSeries.C), Algebra.smul_def]; rfl
    calc (1 + PowerSeries.C f * (1 - PowerSeries.X ^ 2 - 1)) *
          (1 + PowerSeries.C f * (1 - PowerSeries.X ^ 2 - 1))
      _ = (1 - PowerSeries.C f * PowerSeries.X ^ 2) *
            (1 - PowerSeries.C f * PowerSeries.X ^ 2) := by
          ring
      _ = 1 - 2 * PowerSeries.C f * PowerSeries.X ^ 2 +
            (PowerSeries.C f * PowerSeries.C f) * PowerSeries.X ^ 4 := by ring
      _ = 1 - PowerSeries.C ((2 : K) • f) * PowerSeries.X ^ 2 +
            PowerSeries.C f * PowerSeries.X ^ 4 := by
          rw [hf2, h2f]
  rw [hpow, h1f, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  have hneg : -(MonoidAlgebra.single ex222H_elem0 (1 : K) -
        MonoidAlgebra.single ex222H_elem2 (1 : K)) =
      -MonoidAlgebra.single ex222H_elem0 (1 : K) +
        MonoidAlgebra.single ex222H_elem2 (1 : K) := by abel
  rw [sub_eq_add_neg (1 : (MonoidAlgebra K ex11Subgroup2)⟦X⟧), ← neg_mul,
    ← map_neg (PowerSeries.C), hneg]

end Example413

/-! ### Failure of Equivariant Inflation (`(4.15)` `\label{failure_inf}`) -/

section FailureOfInflation

/-- Quotient group `Γ = G / H` (`ℤ/4ℤ / ⟨2̄⟩`) in Example 4.13 and `(4.15)`. -/
abbrev ex222QuotGroup : Type := ex11Group ⧸ ex11Subgroup2

/-- Unique nontrivial element `a = 1̄ + H` of `Γ = G / H`. -/
abbrev ex222QuotElem : ex222QuotGroup :=
  QuotientGroup.mk (Multiplicative.ofAdd (1 : ZMod 4))

/-- Explicit bijection `Fin 2 ≃ Γ` sending `0 ↦ 1`, `1 ↦ a`. -/
@[expose] def ex222ΓEquivFin2 : Fin 2 ≃ ex222QuotGroup where
  toFun i := if i = 0 then (1 : ex222QuotGroup) else ex222QuotElem
  invFun q := Quotient.liftOn' q (fun σ ↦ if σ ∈ ex11Subgroup2 then 0 else 1)
    fun σ₁ σ₂ h12 ↦ by
      have hm : σ₁⁻¹ * σ₂ ∈ ex11Subgroup2 := QuotientGroup.leftRel_apply.mp h12
      have hiff : σ₁ ∈ ex11Subgroup2 ↔ σ₂ ∈ ex11Subgroup2 :=
        ⟨fun h1 ↦ by simpa using ex11Subgroup2.mul_mem h1 hm,
         fun h2 ↦ by have := ex11Subgroup2.mul_mem h2 (ex11Subgroup2.inv_mem hm)
                     simpa [mul_assoc] using this⟩
      simp only [hiff]
  left_inv i := by
    fin_cases i
    · change (if (1 : ex11Group) ∈ ex11Subgroup2 then (0 : Fin 2) else 1) = 0
      exact ite_eq_left ex11Subgroup2.one_mem
    · change (if (Multiplicative.ofAdd 1 : ex11Group) ∈ ex11Subgroup2 then (0 : Fin 2) else 1) = 1
      exact ite_eq_right (by rw [mem_ex11Subgroup2_iff]; decide)
  right_inv q := by
    have hm0 : (Multiplicative.ofAdd 0 : ex11Group) ∈ ex11Subgroup2 :=
      (mem_ex11Subgroup2_iff _).mpr (Or.inl rfl)
    have hm1 : (Multiplicative.ofAdd 1 : ex11Group) ∉ ex11Subgroup2 := by
      rw [mem_ex11Subgroup2_iff]; decide
    have hm2 : (Multiplicative.ofAdd 2 : ex11Group) ∈ ex11Subgroup2 :=
      (mem_ex11Subgroup2_iff _).mpr (Or.inr rfl)
    have hm3 : (Multiplicative.ofAdd 3 : ex11Group) ∉ ex11Subgroup2 := by
      rw [mem_ex11Subgroup2_iff]; decide
    induction q using Quotient.inductionOn' with
    | h σ =>
      rcases ex11_group_cases σ with rfl | rfl | rfl | rfl
      · change (if (if (Multiplicative.ofAdd 0 : ex11Group) ∈ ex11Subgroup2
          then (0 : Fin 2) else 1) = 0 then (1 : ex222QuotGroup) else ex222QuotElem) = _
        have h : (if (Multiplicative.ofAdd 0 : ex11Group) ∈ ex11Subgroup2
          then (0 : Fin 2) else 1) = 0 := ite_eq_left hm0
        rw [h, ite_eq_left rfl]; rfl
      · change (if (if (Multiplicative.ofAdd 1 : ex11Group) ∈ ex11Subgroup2
          then (0 : Fin 2) else 1) = 0 then (1 : ex222QuotGroup) else ex222QuotElem) = _
        have h : (if (Multiplicative.ofAdd 1 : ex11Group) ∈ ex11Subgroup2
          then (0 : Fin 2) else 1) = 1 := ite_eq_right hm1
        rw [h, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      · change (if (if (Multiplicative.ofAdd 2 : ex11Group) ∈ ex11Subgroup2
          then (0 : Fin 2) else 1) = 0 then (1 : ex222QuotGroup) else ex222QuotElem) = _
        have h : (if (Multiplicative.ofAdd 2 : ex11Group) ∈ ex11Subgroup2
          then (0 : Fin 2) else 1) = 0 := ite_eq_left hm2
        rw [h, ite_eq_left rfl]
        exact ((QuotientGroup.eq_one_iff (Multiplicative.ofAdd 2)).mpr hm2).symm
      · change (if (if (Multiplicative.ofAdd 3 : ex11Group) ∈ ex11Subgroup2
          then (0 : Fin 2) else 1) = 0 then (1 : ex222QuotGroup) else ex222QuotElem) = _
        have h : (if (Multiplicative.ofAdd 3 : ex11Group) ∈ ex11Subgroup2
          then (0 : Fin 2) else 1) = 1 := ite_eq_right hm3
        rw [h, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
        exact QuotientGroup.eq.mpr ((mem_ex11Subgroup2_iff _).mpr (Or.inr rfl))

/-- Scoped `Fintype` instance on `ex222QuotGroup`. -/
scoped instance instFintypeEx222Γ : Fintype ex222QuotGroup :=
  Fintype.ofEquiv (Fin 2) ex222ΓEquivFin2

/-- Scoped `DecidableEq` instance on `ex222QuotGroup`. -/
scoped instance instDecidableEqEx222Γ : DecidableEq ex222QuotGroup := inferInstance

private lemma ex222_eq_by_Γ_coeff {K : Type*} [CommRing K] {x y : MonoidAlgebra K ex222QuotGroup}
    (h1 : x.coeff (1 : ex222QuotGroup) = y.coeff 1)
    (ha : x.coeff ex222QuotElem = y.coeff ex222QuotElem) : x = y := by
  apply MonoidAlgebra.ext; ext q
  rcases ex222ΓEquivFin2.surjective q with ⟨i, rfl⟩
  fin_cases i <;> assumption

private lemma ex222_Γ_ne : (1 : ex222QuotGroup) ≠ ex222QuotElem := by
  intro h; exact absurd h.symm (by rw [QuotientGroup.eq_one_iff, mem_ex11Subgroup2_iff]; decide)

private lemma ex222_Γ_a_mul_a : ex222QuotElem * ex222QuotElem = 1 := by
  change QuotientGroup.mk (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) = 1
  exact (QuotientGroup.eq_one_iff _).mpr ((mem_ex11Subgroup2_iff _).mpr (Or.inr rfl))

private lemma ex222_Γ_subgroupNorm_top (K : Type*) [CommRing K] :
    subgroupNorm K (⊤ : Subgroup ex222QuotGroup) =
      MonoidAlgebra.single (1 : ex222QuotGroup) 1 + MonoidAlgebra.single ex222QuotElem 1 := by
  let _ := Fintype.ofFinite (⊤ : Subgroup ex222QuotGroup)
  rw [subgroupNorm_eq_subgroupCharSum, TauCeti.subgroupCharSum_def]
  let eTop : ex222QuotGroup ≃ (⊤ : Subgroup ex222QuotGroup) :=
    ⟨fun q ↦ ⟨q, Subgroup.mem_top q⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [← Equiv.sum_comp eTop, ← Equiv.sum_comp ex222ΓEquivFin2, Fin.sum_univ_two]
  simp [eTop, ex222ΓEquivFin2, MonoidAlgebra.of_apply]

/-- Intermediate quotient graph `Y_H = H \ Y` of Example 4.13. -/
abbrev ex222YH : SerreGraph := quotientGraph ex11Subgroup2 ex11Graph

/-- Explicit bijection `Γ \ V_{Y_H} ≃ Fin 2` for Example 4.13 and `(4.15)`. -/
@[expose] def ex222YHQuotVEquiv : (quotientGraph ex222QuotGroup ex222YH).V ≃ Fin 2 where
  toFun q := Quotient.liftOn' q (fun w : ex222YH.V ↦ if (ex222QuotVEquiv w).1 < 2 then 0 else 1)
    fun w₁ w₂ ⟨γ, hγ⟩ ↦ by
      change γ • w₂ = w₁ at hγ; subst hγ
      induction w₂ using Quotient.inductionOn' with
      | h v =>
        induction γ using Quotient.inductionOn' with
        | h σ =>
          rcases v with ⟨b, c⟩
          induction c using Quotient.inductionOn' with
          | h τ =>
            have hc1 : ∀ (q : ex11Group ⧸ ex11Subgroups b),
                (ex222VCode (⟨b, q⟩ : ex11Graph.V)).1 < 2 ↔ b = 0 := by
              intro q; induction q using Quotient.inductionOn' with
              | h g =>
                fin_cases b
                · change (if g ∈ ex11Subgroup2 then (0 : Fin 4) else 1).1 < 2 ↔ (0 : Fin 2) = 0
                  split_ifs <;> decide
                · change (if g ∈ ex11Subgroup2 then (2 : Fin 4) else 3).1 < 2 ↔ (1 : Fin 2) = 0
                  split_ifs <;> decide
            change (if (ex222VCode (⟨b, QuotientGroup.mk (σ * τ)⟩ : ex11Graph.V)).1 < 2 then
              (0 : Fin 2) else 1) =
              if (ex222VCode (⟨b, QuotientGroup.mk τ⟩ : ex11Graph.V)).1 < 2 then 0 else 1
            simp only [hc1]
  invFun i := Quotient.mk (MulAction.orbitRel ex222QuotGroup ex222YH.V)
    (Quotient.mk (MulAction.orbitRel ex11Subgroup2 ex11Graph.V)
      (ex222RepFin (if i = 0 then 0 else 2)))
  left_inv q := by
    induction q using Quotient.inductionOn' with
    | h w =>
      induction w using Quotient.inductionOn' with
      | h v =>
        rcases v with ⟨b, c⟩
        induction c using Quotient.inductionOn' with
        | h σ =>
          have hb_lt : (ex222VCode (⟨b, QuotientGroup.mk σ⟩ : ex11Graph.V)).1 < 2 ↔ b = 0 := by
            fin_cases b
            · change (if σ ∈ ex11Subgroup2 then (0 : Fin 4) else 1).1 < 2 ↔ (0 : Fin 2) = 0
              split_ifs <;> decide
            · change (if σ ∈ ex11Subgroup2 then (2 : Fin 4) else 3).1 < 2 ↔ (1 : Fin 2) = 0
              split_ifs <;> decide
          fin_cases b
          · simp only [Fin.zero_eta, Fin.isValue] at hb_lt ⊢
            change Quotient.mk (MulAction.orbitRel ex222QuotGroup ex222YH.V)
              (Quotient.mk (MulAction.orbitRel ex11Subgroup2 ex11Graph.V)
                (ex222RepFin (if (if (ex222VCode ⟨0, QuotientGroup.mk σ⟩).1 < 2
                  then (0 : Fin 2) else 1) = 0 then 0 else 2))) = _
            have hv0 : (ex222VCode ⟨0, QuotientGroup.mk σ⟩).1 < 2 := hb_lt.mpr trivial
            rw [ite_eq_left hv0, ite_eq_left rfl]
            refine Quotient.sound (s := MulAction.orbitRel ex222QuotGroup ex222YH.V)
              ⟨QuotientGroup.mk σ⁻¹, Quotient.sound
                (s := MulAction.orbitRel ex11Subgroup2 ex11Graph.V) ⟨1, ?_⟩⟩
            change (1 : ex11Subgroup2) • (⟨0, QuotientGroup.mk (Multiplicative.ofAdd 0)⟩ :
              ex11Graph.V) = σ⁻¹ • (⟨0, QuotientGroup.mk σ⟩ : ex11Graph.V)
            rw [one_smul]
            change (⟨0, QuotientGroup.mk (Multiplicative.ofAdd 0)⟩ : ex11Graph.V) =
              ⟨0, QuotientGroup.mk (σ⁻¹ * σ)⟩
            rw [inv_mul_cancel]; rfl
          · simp only [Fin.mk_one, Fin.isValue] at hb_lt ⊢
            change Quotient.mk (MulAction.orbitRel ex222QuotGroup ex222YH.V)
              (Quotient.mk (MulAction.orbitRel ex11Subgroup2 ex11Graph.V)
                (ex222RepFin (if (if (ex222VCode ⟨1, QuotientGroup.mk σ⟩).1 < 2
                  then (0 : Fin 2) else 1) = 0 then 0 else 2))) = _
            have hv1 : ¬((ex222VCode ⟨1, QuotientGroup.mk σ⟩).1 < 2) := by
              rw [hb_lt]; decide
            rw [ite_eq_right hv1, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
            refine Quotient.sound (s := MulAction.orbitRel ex222QuotGroup ex222YH.V)
              ⟨QuotientGroup.mk σ⁻¹, Quotient.sound
                (s := MulAction.orbitRel ex11Subgroup2 ex11Graph.V) ⟨1, ?_⟩⟩
            change (1 : ex11Subgroup2) • (⟨1, QuotientGroup.mk (Multiplicative.ofAdd 0)⟩ :
              ex11Graph.V) = σ⁻¹ • (⟨1, QuotientGroup.mk σ⟩ : ex11Graph.V)
            rw [one_smul]
            change (⟨1, QuotientGroup.mk (Multiplicative.ofAdd 0)⟩ : ex11Graph.V) =
              ⟨1, QuotientGroup.mk (σ⁻¹ * σ)⟩
            rw [inv_mul_cancel]; rfl
  right_inv i := by
    fin_cases i
    · change (if (ex222VCode (ex222RepFin 0)).1 < 2 then (0 : Fin 2) else 1) = 0
      rw [ex222VCode_mk]; decide
    · change (if (ex222VCode (ex222RepFin 2)).1 < 2 then (0 : Fin 2) else 1) = 1
      rw [ex222VCode_mk]; decide

private def ex222YHRep (q : (quotientGraph ex222QuotGroup ex222YH).V) : ex222YH.V :=
  Quotient.mk (MulAction.orbitRel ex11Subgroup2 ex11Graph.V)
    (ex222RepFin (if ex222YHQuotVEquiv q = 0 then 0 else 2))

private lemma ex222YHRep_spec (q : (quotientGraph ex222QuotGroup ex222YH).V) :
    Quotient.mk (MulAction.orbitRel ex222QuotGroup ex222YH.V) (ex222YHRep q) = q :=
  ex222YHQuotVEquiv.symm_apply_apply q

private lemma ex222QuotCosetEquivFin2_eq_Γ (i : Fin 2) :
    ex222QuotCosetEquivFin2 i = ex222ΓEquivFin2 i := by
  fin_cases i <;> rfl

/-- Explicit bijection `ex222YH.E ≃ Fin 4 × ex222QuotGroup`. -/
@[expose] def ex222YHEEquiv : ex222YH.E ≃ Fin 4 × ex222QuotGroup where
  toFun e := Quotient.liftOn' e (fun p : ex11Graph.E ↦ (p.edge, QuotientGroup.mk p.label))
    fun p₁ p₂ ⟨h, hh⟩ ↦ by
      rcases p₁ with ⟨s₁, σ₁⟩; rcases p₂ with ⟨s₂, σ₂⟩
      change (⟨s₂, (h : ex11Group) * σ₂⟩ : ex11Graph.E) = ⟨s₁, σ₁⟩ at hh
      have hs : s₂ = s₁ := (VoltageDart.mk.inj hh).1
      have hσ : (h : ex11Group) * σ₂ = σ₁ := (VoltageDart.mk.inj hh).2
      subst hs hσ
      refine Prod.ext rfl ?_
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (h : ex11Group)).mpr h.2, one_mul]
  invFun p := Quotient.mk (MulAction.orbitRel ex11Subgroup2 ex11Graph.E)
    ⟨p.1, ex222CosetRep (ex222ΓEquivFin2.symm p.2)⟩
  left_inv e := by
    induction e using Quotient.inductionOn' with
    | h p =>
      rcases p with ⟨s, σ⟩
      let τ := ex222CosetRep (ex222ΓEquivFin2.symm (QuotientGroup.mk σ))
      have hmk : (QuotientGroup.mk τ : ex222QuotGroup) = QuotientGroup.mk σ := by
        dsimp only [τ]
        rw [ex222CosetRep_spec, ex222QuotCosetEquivFin2_eq_Γ, ex222ΓEquivFin2.apply_symm_apply]
      have hmem : σ * τ⁻¹ ∈ ex11Subgroup2 := by
        simpa [mul_comm] using QuotientGroup.eq.mp hmk
      change Quotient.mk (MulAction.orbitRel ex11Subgroup2 ex11Graph.E) ⟨s, τ⟩ =
        Quotient.mk (MulAction.orbitRel ex11Subgroup2 ex11Graph.E) ⟨s, σ⟩
      refine (Quotient.sound (s := MulAction.orbitRel ex11Subgroup2 ex11Graph.E)
        ⟨⟨σ * τ⁻¹, hmem⟩, ?_⟩).symm
      exact VoltageDart.ext rfl (by change (σ * τ⁻¹) * τ = σ; group)
  right_inv p := by
    rcases p with ⟨s, γ⟩
    refine Prod.ext rfl ?_
    change (QuotientGroup.mk (ex222CosetRep (ex222ΓEquivFin2.symm γ)) : ex222QuotGroup) = γ
    rw [ex222CosetRep_spec, ex222QuotCosetEquivFin2_eq_Γ, ex222ΓEquivFin2.apply_symm_apply]

private lemma ex222YHEEquiv_src (e : ex222YH.E) (v : Fin 2) (σ : ex11Group) :
    ex222YH.src e = Quotient.mk (MulAction.orbitRel ex11Subgroup2 ex11Graph.V)
        ⟨v, QuotientGroup.mk σ⟩ ↔
      ex11BaseGraph.src (ex222YHEEquiv e).1 = v ∧
        (ex222YHEEquiv e).2 = QuotientGroup.mk σ := by
  induction e using Quotient.inductionOn' with
  | h p =>
    rcases p with ⟨s, τ⟩
    change (Quotient.mk (MulAction.orbitRel ex11Subgroup2 ex11Graph.V)
        (ex11Graph.src ⟨s, τ⟩) = _) ↔ _
    constructor
    · intro hq
      obtain ⟨h, hh⟩ := Quotient.exact hq
      change (h : ex11Group) • (⟨v, QuotientGroup.mk σ⟩ : ex11Graph.V) =
        ⟨ex11BaseGraph.src s, QuotientGroup.mk τ⟩ at hh
      have hv : ex11BaseGraph.src s = v := (VoltageVertex.mk.inj hh).1.symm
      refine ⟨hv, ?_⟩
      have hsub_v : ex11Subgroups v ≤ ex11Subgroup2 := by
        fin_cases v
        · exact bot_le
        · exact le_rfl
      have hmk : (QuotientGroup.mk ((h : ex11Group) * σ) : ex222QuotGroup) =
          QuotientGroup.mk τ := by
        subst hv
        have hc : (QuotientGroup.mk ((h : ex11Group) * σ) :
            ex11Group ⧸ ex11Subgroups (ex11BaseGraph.src s)) = QuotientGroup.mk τ :=
          eq_of_heq (VoltageVertex.mk.inj hh).2
        exact QuotientGroup.eq.mpr (hsub_v (QuotientGroup.eq.mp hc))
      change (QuotientGroup.mk τ : ex222QuotGroup) = QuotientGroup.mk σ
      rw [← hmk, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (h : ex11Group)).mpr h.2, one_mul]
    · rintro ⟨hv, hmk⟩
      change ex11BaseGraph.src s = v at hv
      have hmem : τ * σ⁻¹ ∈ ex11Subgroup2 := by
        have hm := QuotientGroup.eq.mp hmk.symm
        simpa [mul_comm] using hm
      refine Quotient.sound ⟨⟨τ * σ⁻¹, hmem⟩, ?_⟩
      change (⟨v, QuotientGroup.mk ((τ * σ⁻¹) * σ)⟩ : ex11Graph.V) =
        ⟨ex11BaseGraph.src s, QuotientGroup.mk τ⟩
      rw [inv_mul_cancel_right, hv]

private lemma ex222YHEEquiv_tgt (e : ex222YH.E) (v : Fin 2) (σ : ex11Group) :
    ex222YH.tgt e = Quotient.mk (MulAction.orbitRel ex11Subgroup2 ex11Graph.V)
        ⟨v, QuotientGroup.mk σ⟩ ↔
      ex11BaseGraph.tgt (ex222YHEEquiv e).1 = v ∧
        (ex222YHEEquiv e).2 * QuotientGroup.mk' ex11Subgroup2 (ex11Voltage (ex222YHEEquiv e).1) =
          QuotientGroup.mk σ := by
  induction e using Quotient.inductionOn' with
  | h p =>
    rcases p with ⟨s, τ⟩
    have hrev : ex222YHEEquiv (ex222YH.rev (Quotient.mk _ ⟨s, τ⟩)) =
        (ex11BaseGraph.rev s,
          QuotientGroup.mk τ * QuotientGroup.mk' ex11Subgroup2 (ex11Voltage s)) := by
      change (ex11BaseGraph.rev s, QuotientGroup.mk (τ * ex11Voltage s)) = _
      rw [QuotientGroup.mk_mul]; rfl
    change ex222YH.src (ex222YH.rev (Quotient.mk _ ⟨s, τ⟩)) = _ ↔ _
    rw [ex222YHEEquiv_src, hrev]; rfl

/-- Scoped `Fintype` instance on `ex222YH.E`. -/
scoped instance instFintypeEx222YH_E : Fintype ex222YH.E :=
  Fintype.ofEquiv (Fin 4 × ex222QuotGroup) ex222YHEEquiv.symm

/-- Scoped `Fintype` instance on `(quotientGraph ex222QuotGroup ex222YH).V`. -/
scoped instance instFintypeEx222YHQuotV :
    Fintype (quotientGraph ex222QuotGroup ex222YH).V :=
  Fintype.ofEquiv (Fin 2) ex222YHQuotVEquiv.symm

/-- Scoped `DecidableEq` instance on `(quotientGraph ex222QuotGroup ex222YH).V`. -/
scoped instance instDecidableEqEx222YHQuotV :
    DecidableEq (quotientGraph ex222QuotGroup ex222YH).V :=
  ex222YHQuotVEquiv.decidableEq

/-- Exact polynomial determinant `η_{(Y_H, Γ)}(u) = 1 - 2 a u² + u⁴ ∈ K[Γ][u]`
(where `a = 1̄ + H` is the unique non-trivial element of `Γ = G / H`). -/
theorem ex222_equivEta_quotient (K : Type*) [Field K] [CharZero K] :
    equivEta K ex222QuotGroup ex222YH =
      1 - Polynomial.C ((2 : K) • MonoidAlgebra.single ex222QuotElem (1 : K)) * Polynomial.X ^ 2 +
        Polynomial.X ^ 4 := by
  classical
  rw [equi_exp K ex222QuotGroup ex222YH ex222YHRep ex222YHRep_spec,
    ← Matrix.det_submatrix_equiv_self ex222YHQuotVEquiv.symm]
  have hrep_eq (i : Fin 2) : ex222YHRep (ex222YHQuotVEquiv.symm i) =
      Quotient.mk (MulAction.orbitRel ex11Subgroup2 ex11Graph.V)
        ⟨i, QuotientGroup.mk (Multiplicative.ofAdd 0)⟩ := by
    fin_cases i <;> rfl
  let eProd : ex222YH.E ≃ Fin 4 × Fin 2 :=
    ex222YHEEquiv.trans (Equiv.prodCongr (Equiv.refl _) ex222ΓEquivFin2.symm)
  have heProd_symm (s : Fin 4) (b : Fin 2) :
      ex222YHEEquiv (eProd.symm (s, b)) = (s, ex222ΓEquivFin2 b) := by
    change ex222YHEEquiv (ex222YHEEquiv.symm (s, ex222ΓEquivFin2 b)) = _
    exact ex222YHEEquiv.apply_symm_apply _
  have heProd_snd (e : ex222YH.E) : ex222ΓEquivFin2 (eProd e).2 = (ex222YHEEquiv e).2 :=
    ex222ΓEquivFin2.apply_symm_apply _
  have hval_rep (i : Fin 2) : valency ex222YH (ex222YHRep (ex222YHQuotVEquiv.symm i)) = 2 := by
    let v0 : ex222YH.V := Quotient.mk (MulAction.orbitRel ex11Subgroup2 ex11Graph.V)
      ⟨i, QuotientGroup.mk (Multiplicative.ofAdd 0)⟩
    rw [hrep_eq i, @valency_eq_card_outgoingDarts ex222YH instFintypeEx222YH_E
      instDecidableEqEx222QuotV v0]
    have hcard_eq :
        (@outgoingDarts ex222YH instFintypeEx222YH_E instDecidableEqEx222QuotV v0).card =
          ((Finset.univ : Finset (Fin 4 × Fin 2)).filter fun p ↦
            ex11BaseGraph.src p.1 = i ∧ p.2 = 0).card := by
      refine Finset.card_bij (fun e _ ↦ eProd e) ?_ (fun _ _ _ _ h ↦ eProd.injective h) ?_
      · intro e he
        rw [mem_outgoingDarts, ex222YHEEquiv_src] at he
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.1, ?_⟩
        change ex222ΓEquivFin2.symm (ex222YHEEquiv e).2 = 0
        rw [he.2]; exact ex222ΓEquivFin2.symm_apply_eq.mpr rfl
      · rintro ⟨s, a⟩ hp
        obtain ⟨_, hs, ha⟩ := Finset.mem_filter.mp hp
        dsimp only at hs ha; subst ha
        refine ⟨eProd.symm (s, 0),
          (@mem_outgoingDarts ex222YH instFintypeEx222YH_E instDecidableEqEx222QuotV v0 _).mpr ?_,
          eProd.apply_symm_apply _⟩
        rw [ex222YHEEquiv_src, heProd_symm]; exact ⟨hs, rfl⟩
    rw [hcard_eq]
    fin_cases i <;> decide
  have hstab_rep (i : Fin 2) :
      MulAction.stabilizer ex222QuotGroup (ex222YHRep (ex222YHQuotVEquiv.symm i)) = ⊥ := by
    ext γ; simp only [Subgroup.mem_bot, hrep_eq i]
    induction γ using Quotient.inductionOn' with
    | h σ =>
      change (Quotient.mk (MulAction.orbitRel ex11Subgroup2 ex11Graph.V)
            (⟨i, QuotientGroup.mk (σ * Multiplicative.ofAdd 0)⟩ : ex11Graph.V) =
            Quotient.mk (MulAction.orbitRel ex11Subgroup2 ex11Graph.V)
              (⟨i, QuotientGroup.mk (Multiplicative.ofAdd 0)⟩ : ex11Graph.V)) ↔
            (QuotientGroup.mk σ : ex222QuotGroup) = 1
      constructor
      · intro hq
        obtain ⟨h, hh⟩ := Quotient.exact hq
        change (⟨i, QuotientGroup.mk ((h : ex11Group) * Multiplicative.ofAdd 0)⟩ :
          ex11Graph.V) = ⟨i, QuotientGroup.mk (σ * Multiplicative.ofAdd 0)⟩ at hh
        have hc : (QuotientGroup.mk ((h : ex11Group) * Multiplicative.ofAdd 0) :
            ex11Group ⧸ ex11Subgroups i) = QuotientGroup.mk (σ * Multiplicative.ofAdd 0) :=
          eq_of_heq (VoltageVertex.mk.inj hh).2
        have hsub : ex11Subgroups i ≤ ex11Subgroup2 := by
          fin_cases i
          · exact bot_le
          · exact le_rfl
        have hm2 : ((h : ex11Group) * Multiplicative.ofAdd 0)⁻¹ * (σ * Multiplicative.ofAdd 0) ∈
            ex11Subgroup2 := hsub (QuotientGroup.eq.mp hc)
        have hmk : (QuotientGroup.mk ((h : ex11Group) * Multiplicative.ofAdd 0) : ex222QuotGroup) =
            QuotientGroup.mk (σ * Multiplicative.ofAdd 0) := QuotientGroup.eq.mpr hm2
        have h01 : (Multiplicative.ofAdd 0 : ex11Group) = 1 := rfl
        have hh_eq : (QuotientGroup.mk (h : ex11Group) : ex222QuotGroup) = 1 :=
          (QuotientGroup.eq_one_iff (h : ex11Group)).mpr h.2
        rw [h01, mul_one, mul_one, hh_eq] at hmk
        exact hmk.symm
      · intro h1
        have hmem : σ ∈ ex11Subgroup2 := (QuotientGroup.eq_one_iff σ).mp h1
        refine Quotient.sound ⟨⟨σ, hmem⟩, ?_⟩
        change (⟨i, QuotientGroup.mk (σ * Multiplicative.ofAdd 0)⟩ : ex11Graph.V) =
          ⟨i, QuotientGroup.mk (σ * Multiplicative.ofAdd 0)⟩
        rfl
  have hadj_rep (i j : Fin 2) (γ : ex222QuotGroup) :
      adjCount ex222YH (ex222YHRep (ex222YHQuotVEquiv.symm i))
        (γ • ex222YHRep (ex222YHQuotVEquiv.symm j)) = if i = j then 0 else 1 := by
    rcases ex222ΓEquivFin2.surjective γ with ⟨a, rfl⟩
    let τa : ex11Group := ex222CosetRep a
    have hτa : (QuotientGroup.mk τa : ex222QuotGroup) = ex222ΓEquivFin2 a := by
      rw [ex222CosetRep_spec a, ex222QuotCosetEquivFin2_eq_Γ]
    have hsmul_eq : ex222ΓEquivFin2 a • ex222YHRep (ex222YHQuotVEquiv.symm j) =
        Quotient.mk (MulAction.orbitRel ex11Subgroup2 ex11Graph.V)
          ⟨j, QuotientGroup.mk τa⟩ := by
      rw [hrep_eq j, ← hτa]
      change Quotient.mk (MulAction.orbitRel ex11Subgroup2 ex11Graph.V)
        (⟨j, QuotientGroup.mk (τa * Multiplicative.ofAdd 0)⟩ : ex11Graph.V) = _
      rw [show (Multiplicative.ofAdd 0 : ex11Group) = 1 from rfl, mul_one]
    rw [adjCount_def, hrep_eq i, hsmul_eq]
    let cond : Fin 4 → Fin 2 → Prop := fun s b ↦
      (ex11BaseGraph.src s = j ∧ b = a) ∧
      (ex11BaseGraph.tgt s = i ∧
        ((if b = 0 then (0 : Fin 2) else 1) = if s = 1 ∨ s = 3 then 0 else 1))
    have hcard_eq : (Finset.univ.filter fun e : ex222YH.E ↦
          ex222YH.src e = Quotient.mk (MulAction.orbitRel ex11Subgroup2 ex11Graph.V)
            ⟨j, QuotientGroup.mk τa⟩ ∧
          ex222YH.tgt e = Quotient.mk (MulAction.orbitRel ex11Subgroup2 ex11Graph.V)
            ⟨i, QuotientGroup.mk (Multiplicative.ofAdd 0)⟩).card =
        ((Finset.univ : Finset (Fin 4 × Fin 2)).filter fun p ↦ cond p.1 p.2).card := by
      have hm_eq (s : Fin 4) (b : Fin 2) :
          (ex222ΓEquivFin2 b * QuotientGroup.mk' ex11Subgroup2 (ex11Voltage s) = 1) ↔
            ((if b = 0 then (0 : Fin 2) else 1) = if s = 1 ∨ s = 3 then 0 else 1) := by
        have hv0 : QuotientGroup.mk' ex11Subgroup2 (ex11Voltage 0) = ex222QuotElem := rfl
        have hv1 : QuotientGroup.mk' ex11Subgroup2 (ex11Voltage 1) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr ((mem_ex11Subgroup2_iff _).mpr (Or.inr rfl))
        have hv2 : QuotientGroup.mk' ex11Subgroup2 (ex11Voltage 2) = ex222QuotElem :=
          QuotientGroup.eq.mpr ((mem_ex11Subgroup2_iff _).mpr (Or.inr rfl))
        have hv3 : QuotientGroup.mk' ex11Subgroup2 (ex11Voltage 3) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr ((mem_ex11Subgroup2_iff _).mpr (Or.inr rfl))
        have hΓ0 : ex222ΓEquivFin2 0 = 1 := rfl
        have hΓ1 : ex222ΓEquivFin2 1 = ex222QuotElem := rfl
        fin_cases s <;> fin_cases b
        · change ex222ΓEquivFin2 0 * QuotientGroup.mk' ex11Subgroup2 (ex11Voltage 0) = 1 ↔ _
          rw [hΓ0, hv0, one_mul]; exact iff_of_false ex222_Γ_ne.symm (by decide)
        · change ex222ΓEquivFin2 1 * QuotientGroup.mk' ex11Subgroup2 (ex11Voltage 0) = 1 ↔ _
          rw [hΓ1, hv0, ex222_Γ_a_mul_a]; exact iff_of_true rfl (by decide)
        · change ex222ΓEquivFin2 0 * QuotientGroup.mk' ex11Subgroup2 (ex11Voltage 1) = 1 ↔ _
          rw [hΓ0, hv1, one_mul]; exact iff_of_true rfl (by decide)
        · change ex222ΓEquivFin2 1 * QuotientGroup.mk' ex11Subgroup2 (ex11Voltage 1) = 1 ↔ _
          rw [hΓ1, hv1, mul_one]; exact iff_of_false ex222_Γ_ne.symm (by decide)
        · change ex222ΓEquivFin2 0 * QuotientGroup.mk' ex11Subgroup2 (ex11Voltage 2) = 1 ↔ _
          rw [hΓ0, hv2, one_mul]; exact iff_of_false ex222_Γ_ne.symm (by decide)
        · change ex222ΓEquivFin2 1 * QuotientGroup.mk' ex11Subgroup2 (ex11Voltage 2) = 1 ↔ _
          rw [hΓ1, hv2, ex222_Γ_a_mul_a]; exact iff_of_true rfl (by decide)
        · change ex222ΓEquivFin2 0 * QuotientGroup.mk' ex11Subgroup2 (ex11Voltage 3) = 1 ↔ _
          rw [hΓ0, hv3, one_mul]; exact iff_of_true rfl (by decide)
        · change ex222ΓEquivFin2 1 * QuotientGroup.mk' ex11Subgroup2 (ex11Voltage 3) = 1 ↔ _
          rw [hΓ1, hv3, mul_one]; exact iff_of_false ex222_Γ_ne.symm (by decide)
      refine Finset.card_bij (fun e _ ↦ eProd e) ?_ (fun _ _ _ _ h ↦ eProd.injective h) ?_
      · intro e he
        obtain ⟨_, hs, ht⟩ := Finset.mem_filter.mp he
        rw [ex222YHEEquiv_src] at hs; rw [ex222YHEEquiv_tgt] at ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hs.1, ?_⟩, ht.1, ?_⟩
        · change ex222ΓEquivFin2.symm (ex222YHEEquiv e).2 = a
          rw [hs.2, hτa, ex222ΓEquivFin2.symm_apply_apply]
        · exact (hm_eq (eProd e).1 (eProd e).2).mp (by
            rw [heProd_snd]; exact ht.2)
      · rintro ⟨s, b⟩ hp
        obtain ⟨_, ⟨hs1, hs2⟩, ⟨ht1, ht2⟩⟩ := Finset.mem_filter.mp hp
        dsimp only [cond] at hs1 hs2 ht1 ht2; subst hs2
        refine ⟨eProd.symm (s, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          eProd.apply_symm_apply _⟩
        · rw [ex222YHEEquiv_src, heProd_symm, hτa]; exact ⟨hs1, rfl⟩
        · rw [ex222YHEEquiv_tgt, heProd_symm]; exact ⟨ht1, (hm_eq s b).mpr ht2⟩
    have hfin : ((Finset.univ : Finset (Fin 4 × Fin 2)).filter fun p ↦ cond p.1 p.2).card =
        if i = j then 0 else 1 := by
      dsimp only [cond]
      fin_cases i <;> fin_cases j <;> fin_cases a <;> decide
    convert hcard_eq.trans hfin
  have hA : (equivAdjMatrix K ex222QuotGroup ex222YH ex222YHRep).submatrix
      ex222YHQuotVEquiv.symm ex222YHQuotVEquiv.symm =
      !![0, subgroupNorm K (⊤ : Subgroup ex222QuotGroup);
         subgroupNorm K (⊤ : Subgroup ex222QuotGroup), 0] := by
    have hsum_top : (∑ γ : ex222QuotGroup, MonoidAlgebra.single γ⁻¹ (1 : K)) =
        subgroupNorm K (⊤ : Subgroup ex222QuotGroup) := by
      rw [Fintype.sum_equiv (Equiv.inv ex222QuotGroup) _ (fun γ ↦ MonoidAlgebra.single γ (1 : K))
        (fun _ ↦ by simp), ← Equiv.sum_comp ex222ΓEquivFin2, Fin.sum_univ_two,
        ex222_Γ_subgroupNorm_top]; rfl
    apply Matrix.ext; intro i j
    simp only [Matrix.submatrix_apply, equivAdjMatrix_apply, ellMap_permBasisVec, hstab_rep,
      Subgroup.card_bot, Nat.cast_one, inv_one, one_smul, hadj_rep]
    fin_cases i <;> fin_cases j <;> simp [hsum_top]
  have hQ : (equivQMatrix K ex222QuotGroup ex222YH ex222YHRep).submatrix
      ex222YHQuotVEquiv.symm ex222YHQuotVEquiv.symm = 1 := by
    apply Matrix.ext; intro i j
    by_cases hij : i = j
    · subst hij
      have hstab0 : orbitStabilizer ex222QuotGroup (ex222YHQuotVEquiv.symm i) = ⊥ := by
        rw [← ex222YHRep_spec (ex222YHQuotVEquiv.symm i), orbitStabilizer_mk, hstab_rep]
      have hbot : subgroupIdem K (⊥ : Subgroup ex222QuotGroup) = 1 := by
        let _ := Fintype.ofFinite (⊥ : Subgroup ex222QuotGroup)
        rw [subgroupIdem_def, subgroupNorm_eq_subgroupCharSum, TauCeti.subgroupCharSum_def]
        let uBot : Unique (⊥ : Subgroup ex222QuotGroup) :=
          ⟨⟨⟨1, Subgroup.one_mem _⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (Subgroup.mem_bot.mp hx)⟩
        rw [Subgroup.card_bot, Nat.cast_one, inv_one, one_smul, @Finset.univ_unique _ _ uBot,
          Finset.sum_singleton]
        simp only [MonoidHom.one_apply, one_smul, MonoidAlgebra.of_apply, MonoidAlgebra.one_def]
        rfl
      rw [Matrix.submatrix_apply, equivQMatrix_apply_eq, hval_rep, hstab0, hbot,
        Matrix.one_apply_eq]
      norm_num
    · have hne : ex222YHQuotVEquiv.symm i ≠ ex222YHQuotVEquiv.symm j :=
        fun h ↦ hij (ex222YHQuotVEquiv.symm.injective h)
      rw [Matrix.submatrix_apply, equivQMatrix_apply_ne K ex222QuotGroup ex222YH ex222YHRep hne,
        Matrix.one_apply_ne hij]
  have hsub :
      (1 - (equivAdjMatrix K ex222QuotGroup ex222YH ex222YHRep).map
          (fun r ↦ Polynomial.C r * Polynomial.X) +
        (equivQMatrix K ex222QuotGroup ex222YH ex222YHRep).map
          (fun r ↦ Polynomial.C r * Polynomial.X ^ 2)).submatrix
        ex222YHQuotVEquiv.symm ex222YHQuotVEquiv.symm =
      1 - ((equivAdjMatrix K ex222QuotGroup ex222YH ex222YHRep).submatrix
          ex222YHQuotVEquiv.symm ex222YHQuotVEquiv.symm).map
          (fun r ↦ Polynomial.C r * Polynomial.X) +
        ((equivQMatrix K ex222QuotGroup ex222YH ex222YHRep).submatrix
          ex222YHQuotVEquiv.symm ex222YHQuotVEquiv.symm).map
          (fun r ↦ Polynomial.C r * Polynomial.X ^ 2) := by
    apply Matrix.ext; intro i j; by_cases hij : i = j <;> simp [hij]
  rw [hsub, hA, hQ]
  set N := subgroupNorm K (⊤ : Subgroup ex222QuotGroup)
  have hmat : (1 - (!![0, N; N, 0]).map (fun r ↦ Polynomial.C r * Polynomial.X) +
        (1 : Matrix (Fin 2) (Fin 2) (MonoidAlgebra K ex222QuotGroup)).map
          (fun r ↦ Polynomial.C r * Polynomial.X ^ 2)) =
      !![1 + Polynomial.X ^ 2, -(Polynomial.C N * Polynomial.X);
         -(Polynomial.C N * Polynomial.X), 1 + Polynomial.X ^ 2] := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  rw [hmat, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsq : N * N = (2 : K) • N := by
    have hN : N = MonoidAlgebra.single (1 : ex222QuotGroup) 1 +
        MonoidAlgebra.single ex222QuotElem 1 := ex222_Γ_subgroupNorm_top K
    rw [hN, add_mul, mul_add, mul_add, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, mul_one, one_mul, mul_one, ex222_Γ_a_mul_a, two_smul]
    apply ex222_eq_by_Γ_coeff <;>
      simp [MonoidAlgebra.coeff_single, ex222_Γ_ne, ex222_Γ_ne.symm]
  have hprod : (-(Polynomial.C N * Polynomial.X)) * (-(Polynomial.C N * Polynomial.X)) =
      Polynomial.C ((2 : K) • N) * Polynomial.X ^ 2 := by
    rw [show -(Polynomial.C N * Polynomial.X) = (-Polynomial.C N) * Polynomial.X by ring,
      mul_mul_mul_comm, neg_mul_neg, ← Polynomial.C_mul, sq, hsq]
  have hdet_eq : (1 + Polynomial.X ^ 2) * (1 + Polynomial.X ^ 2) -
      (-(Polynomial.C N * Polynomial.X)) * (-(Polynomial.C N * Polynomial.X)) =
      1 + Polynomial.C (2 - (2 : K) • N) * Polynomial.X ^ 2 + Polynomial.X ^ 4 := by
    rw [hprod, map_sub, map_ofNat]; ring
  have hc2 : 2 - (2 : K) • N = -((2 : K) • MonoidAlgebra.single ex222QuotElem (1 : K)) := by
    change 2 - (2 : K) • subgroupNorm K (⊤ : Subgroup ex222QuotGroup) = _
    rw [ex222_Γ_subgroupNorm_top,
      show (2 : MonoidAlgebra K ex222QuotGroup) = (2 : K) • MonoidAlgebra.single 1 1 by
        rw [Algebra.smul_def, map_ofNat, ← MonoidAlgebra.one_def, mul_one]]
    module
  rw [hdet_eq, hc2, map_neg]; ring

/-- Source erratum witness (preceding `(4.15)` in `arXiv:2508.07373v1`): the displayed formula
`1 - 2 N_Γ u²` omitted the `+ Q u²` contribution (`1 + 2 u² + u⁴ - 2 N_Γ u² = 1 - 2 a u² + u⁴`). -/
theorem ex222_equivEta_quotient_ne_paper_display (K : Type*) [Field K] [CharZero K] :
    equivEta K ex222QuotGroup ex222YH ≠
      1 - Polynomial.C ((2 : K) • subgroupNorm K (⊤ : Subgroup ex222QuotGroup)) *
        Polynomial.X ^ 2 := by
  intro heq
  have h4 := congrArg (fun p : (MonoidAlgebra K ex222QuotGroup)[X] ↦ p.coeff 4) heq
  rw [ex222_equivEta_quotient] at h4
  simp at h4

/-- Computation of `π_H(η_{(Y, G)}(u)) = 1 - 4 a u² + 3 u⁴ ∈ K[Γ][u]` in `(4.15)`. -/
theorem ex222_quotProjPoly_equivEta (K : Type*) [Field K] [CharZero K] :
    quotProjPolyAlgHom K ex11Subgroup2 (equivEta K ex11Group ex11Graph) =
      1 - Polynomial.C ((4 : K) • MonoidAlgebra.single ex222QuotElem (1 : K)) * Polynomial.X ^ 2 +
        3 * Polynomial.X ^ 4 := by
  rw [ex11_equivEta]
  simp only [map_add, map_one, map_mul, map_pow, quotProjPolyAlgHom_C, quotProjPolyAlgHom_X]
  have h0 : QuotientGroup.mk' ex11Subgroup2 (Multiplicative.ofAdd 0) = 1 := rfl
  have h1 : QuotientGroup.mk' ex11Subgroup2 (Multiplicative.ofAdd 1) = ex222QuotElem := rfl
  have h2 : QuotientGroup.mk' ex11Subgroup2 (Multiplicative.ofAdd 2) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ((mem_ex11Subgroup2_iff _).mpr (Or.inr rfl))
  have h3 : QuotientGroup.mk' ex11Subgroup2 (Multiplicative.ofAdd 3) = ex222QuotElem :=
    QuotientGroup.eq.mpr ((mem_ex11Subgroup2_iff _).mpr (Or.inr rfl))
  have hc2 : quotProjAlgHom K ex11Subgroup2 ((2 : K)⁻¹ •
      (MonoidAlgebra.single (Multiplicative.ofAdd 0) (1 : K) -
        (4 : K) • MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : K) -
        MonoidAlgebra.single (Multiplicative.ofAdd 2) (1 : K) -
        (4 : K) • MonoidAlgebra.single (Multiplicative.ofAdd 3) (1 : K))) =
      -((4 : K) • MonoidAlgebra.single ex222QuotElem (1 : K)) := by
    simp only [map_smul, map_sub, quotProjAlgHom_single, h0, h1, h2, h3]
    apply ex222_eq_by_Γ_coeff <;> simp <;> ring
  have hc4 : quotProjAlgHom K ex11Subgroup2 (((3 : K) / 2) •
      (MonoidAlgebra.single (Multiplicative.ofAdd 0) (1 : K) +
        MonoidAlgebra.single (Multiplicative.ofAdd 2) (1 : K))) = 3 := by
    simp only [map_smul, map_add, quotProjAlgHom_single, h0, h2]
    have h3s : (3 : MonoidAlgebra K ex222QuotGroup) =
        MonoidAlgebra.single (1 : ex222QuotGroup) (3 : K) := by
      have h3sm : (3 : MonoidAlgebra K ex222QuotGroup) = (3 : K) • 1 := by
        rw [Algebra.smul_def, mul_one, map_ofNat]
      rw [h3sm, MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    apply ex222_eq_by_Γ_coeff
    · simp [h3s]
    · simp [h3s, ex222_Γ_ne]
  rw [hc2, hc4, map_neg, map_ofNat]; ring

/-- Equation `(4.15)`: equivariant inflation fails in general, i.e.,
`π_H(η_{(Y, G)}(u)) ≠ η_{(Y_H, Γ)}(u)`. -/
theorem failure_inf (K : Type*) [Field K] [CharZero K] :
    quotProjPolyAlgHom K ex11Subgroup2 (equivEta K ex11Group ex11Graph) ≠
      equivEta K (ex11Group ⧸ ex11Subgroup2) (quotientGraph ex11Subgroup2 ex11Graph) := by
  intro heq
  have h4 := congrArg (fun p : (MonoidAlgebra K ex222QuotGroup)[X] ↦ p.coeff 4) heq
  rw [ex222_quotProjPoly_equivEta, ex222_equivEta_quotient] at h4
  have hc := congrArg (fun x : MonoidAlgebra K ex222QuotGroup ↦ x.coeff (1 : ex222QuotGroup)) h4
  simp at hc

end FailureOfInflation

end
end Papers.arxiv_2508_07373
