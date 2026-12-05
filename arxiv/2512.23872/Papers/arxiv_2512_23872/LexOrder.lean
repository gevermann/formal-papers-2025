module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily McMillon, Kathryn Haymaker,
   "Hierarchical Quasi-cyclic Codes from Reed-Solomon and Polynomial Evaluation Codes",
   arXiv:2512.23872 (v1), https://arxiv.org/abs/2512.23872v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Base-$p$ Expansions and $p$-ary Lexicographic Orderings

This module formalizes Definition `def:pary` of `arXiv:2512.23872v1`, constructing:
1. The mixed-radix base-$B$ equivalence `tupleBaseEquiv B m : (Fin m → Fin B) ≃ Fin (B ^ m)`
   ordered with coordinate `0` least significant (`B ^ 0`) and coordinate `m - 1` most
   significant (`B ^ (m - 1)`), together with its recursive decomposition via `finProdFinEquiv`
   and lexicographic order characterization.
2. The $p$-ary basis `1, α, …, α^{r - 1}` of a finite field `F` of cardinality `p ^ r`
   (`p` prime) over `ZMod p` induced by a primitive element `α : Fˣ`, yielding the additive
   coordinate equivalence `pAryDigitsEquiv : F ≃+ (Fin r → ZMod p)`, the $p$-ary index
   equivalence `pAryIndexEquiv : F ≃ Fin (p ^ r)`, the linear order `pAryLexOrder`, and
   the induced $p$-ary lexicographic ordering on finite tuples `Fin n → F`.

## Main declarations

* `Papers.arxiv_2512_23872.tupleBaseEquiv`: mixed-radix equivalence
  `(Fin m → Fin B) ≃ Fin (B ^ m)` with `tupleBaseEquiv_apply_val` and
  `tupleBaseEquiv_lt_iff`.
* `Papers.arxiv_2512_23872.pAryDigitsEquiv`: additive equivalence
  `F ≃+ (Fin r → ZMod p)` expanding elements of `F` in the basis `1, α, …, α^{r - 1}`.
* `Papers.arxiv_2512_23872.pAryIndexEquiv`: $p$-ary lexicographic indexing
  `F ≃ Fin (p ^ r)` (`def:pary`).
* `Papers.arxiv_2512_23872.pAryLexOrder`: the $p$-ary lexicographic `LinearOrder` on `F`.
* `Papers.arxiv_2512_23872.tuplePAryIndexEquiv`: $p$-ary lexicographic indexing
  `(Fin n → F) ≃ Fin ((p ^ r) ^ n)` of $q$-ary tuples.

## Source correspondence

* `arxiv-journal-version.tex`: Definition `\label{def:pary}`
  (lines 142–144).

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2512_23872

/-! ### 1. Mixed-radix base-`B` tuple indexing and lexicographic order -/

section BaseTuple

private def snocSplit (B : ℕ) (m : ℕ) : (Fin (m + 1) → Fin B) ≃ Fin B × (Fin m → Fin B) where
  toFun d := (d (Fin.last m), fun i ↦ d i.castSucc)
  invFun p := Fin.snoc p.2 p.1
  left_inv d := by
    ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  right_inv p := by
    ext
    · simp
    · simp

/-- Mixed-radix base-`B` equivalence `(Fin m → Fin B) ≃ Fin (B ^ m)` where coordinate `0` has
weight `B ^ 0 = 1` (least significant) and coordinate `m - 1` has weight `B ^ (m - 1)` (most
significant). -/
def tupleBaseEquiv (B : ℕ) [NeZero B] : (m : ℕ) → (Fin m → Fin B) ≃ Fin (B ^ m)
  | 0 =>
    { toFun := fun _ ↦ ⟨0, by simp⟩
      invFun := fun _ i ↦ Fin.elim0 i
      left_inv := fun d ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun k ↦ Fin.ext (by
        have hk : (k : ℕ) < 1 := by simpa [pow_zero] using k.2
        change (0 : ℕ) = (k : ℕ)
        omega) }
  | m + 1 =>
    (snocSplit B m).trans
      ((Equiv.prodCongr (Equiv.refl (Fin B)) (tupleBaseEquiv B m)).trans
        (finProdFinEquiv.trans (finCongr (by rw [pow_succ']))))

/-- Recursive decomposition of `tupleBaseEquiv B (m + 1)` via `finProdFinEquiv`, separating the
most significant digit `d (Fin.last m)` from the lower `m` digits. -/
theorem tupleBaseEquiv_succ_val (B : ℕ) [NeZero B] (m : ℕ) (d : Fin (m + 1) → Fin B) :
    (tupleBaseEquiv B (m + 1) d : ℕ) =
      (d (Fin.last m) : ℕ) * B ^ m + (tupleBaseEquiv B m (fun i ↦ d i.castSucc) : ℕ) := by
  simp [tupleBaseEquiv, snocSplit]
  ring

/-- Exact base-`B` polynomial value formula for `tupleBaseEquiv B m`. -/
theorem tupleBaseEquiv_apply_val (B : ℕ) [NeZero B] (m : ℕ) (d : Fin m → Fin B) :
    (tupleBaseEquiv B m d : ℕ) = ∑ i : Fin m, (d i : ℕ) * B ^ (i : ℕ) := by
  induction m with
  | zero => simp [tupleBaseEquiv]
  | succ m ih =>
    rw [tupleBaseEquiv_succ_val, ih, Fin.sum_univ_castSucc, Fin.val_last, add_comm]
    rfl

/-- Inverse evaluation of `tupleBaseEquiv B m` at coordinate `i`: extracts the `i`-th base-`B`
digit `(k / B ^ i) % B`. -/
theorem tupleBaseEquiv_symm_apply_val (B : ℕ) [NeZero B] (m : ℕ) (k : Fin (B ^ m))
    (i : Fin m) :
    ((tupleBaseEquiv B m).symm k i : ℕ) = ((k : ℕ) / B ^ (i : ℕ)) % B := by
  have hB : 0 < B := NeZero.pos B
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    set d := (tupleBaseEquiv B (m + 1)).symm k
    set lo : Fin (B ^ m) := tupleBaseEquiv B m (fun j ↦ d j.castSucc)
    have hk : (k : ℕ) = (d (Fin.last m) : ℕ) * B ^ m + (lo : ℕ) := by
      have h := tupleBaseEquiv_succ_val B m d
      have h' : (tupleBaseEquiv B (m + 1) d : ℕ) = (k : ℕ) := by
        simp [d]
      omega
    have hlo_eq : (fun j ↦ d j.castSucc) = (tupleBaseEquiv B m).symm lo :=
      ((tupleBaseEquiv B m).symm_apply_apply _).symm
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.val_last, hk, add_comm, Nat.add_mul_div_right _ _ (pow_pos hB m),
        Nat.div_eq_of_lt lo.2, zero_add, Nat.mod_eq_of_lt (d (Fin.last m)).2]
    | cast j =>
      rw [Fin.val_castSucc]
      have hj_eq : d j.castSucc = (tupleBaseEquiv B m).symm lo j := congrFun hlo_eq j
      rw [hj_eq, ih lo j]
      have hpow : B ^ m = B ^ (j : ℕ) * B ^ (m - (j : ℕ)) := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt j.2)]
      have hpos_j : 0 < B ^ (j : ℕ) := pow_pos hB j
      obtain ⟨t, ht⟩ : ∃ t, m - (j : ℕ) = t + 1 := ⟨m - (j : ℕ) - 1, by omega⟩
      let loVal : ℕ := (lo : ℕ)
      have hdiv_mod : ((d (Fin.last m) : ℕ) * B ^ m + loVal) / B ^ (j : ℕ) % B =
          loVal / B ^ (j : ℕ) % B := by
        calc
          ((d (Fin.last m) : ℕ) * B ^ m + loVal) / B ^ (j : ℕ) % B
              = (loVal + B ^ (j : ℕ) * ((d (Fin.last m) : ℕ) * B ^ (m - (j : ℕ)))) /
                  B ^ (j : ℕ) % B := by
                rw [hpow]; ring_nf
          _ = (loVal / B ^ (j : ℕ) + (d (Fin.last m) : ℕ) * B ^ (m - (j : ℕ))) % B := by
                rw [mul_comm (B ^ (j : ℕ)), Nat.add_mul_div_right _ _ hpos_j]
          _ = loVal / B ^ (j : ℕ) % B := by
                rw [ht, pow_succ', mul_left_comm, Nat.add_mul_mod_self_left]
      exact (hk ▸ hdiv_mod).symm

/-- Lexicographic order characterization of `tupleBaseEquiv B m`: `d₁` precedes `d₂` iff at the
largest coordinate `i` where `d₁ i ≠ d₂ i`, we have `d₁ i < d₂ i`. -/
theorem tupleBaseEquiv_lt_iff (B : ℕ) [NeZero B] (m : ℕ) (d₁ d₂ : Fin m → Fin B) :
    (tupleBaseEquiv B m d₁ : ℕ) < (tupleBaseEquiv B m d₂ : ℕ) ↔
      ∃ i : Fin m, d₁ i < d₂ i ∧ ∀ j : Fin m, i < j → d₁ j = d₂ j := by
  induction m with
  | zero =>
    simp [tupleBaseEquiv]
  | succ m ih =>
    rw [tupleBaseEquiv_succ_val, tupleBaseEquiv_succ_val]
    set lo₁ := tupleBaseEquiv B m (fun j ↦ d₁ j.castSucc)
    set lo₂ := tupleBaseEquiv B m (fun j ↦ d₂ j.castSucc)
    have hlt_iff :
        (d₁ (Fin.last m) : ℕ) * B ^ m + (lo₁ : ℕ) <
          (d₂ (Fin.last m) : ℕ) * B ^ m + (lo₂ : ℕ) ↔
          d₁ (Fin.last m) < d₂ (Fin.last m) ∨
            (d₁ (Fin.last m) = d₂ (Fin.last m) ∧ (lo₁ : ℕ) < (lo₂ : ℕ)) := by
      constructor
      · intro h
        rcases lt_trichotomy (d₁ (Fin.last m) : ℕ) (d₂ (Fin.last m) : ℕ) with h1 | h1 | h1
        · exact Or.inl h1
        · refine Or.inr ⟨Fin.ext h1, ?_⟩
          rw [h1] at h
          omega
        · have hstep : (d₂ (Fin.last m) : ℕ) + 1 ≤ (d₁ (Fin.last m) : ℕ) := h1
          have hmul : ((d₂ (Fin.last m) : ℕ) + 1) * B ^ m ≤ (d₁ (Fin.last m) : ℕ) * B ^ m :=
            Nat.mul_le_mul_right _ hstep
          rw [add_mul, one_mul] at hmul
          have h2 := lo₂.2
          omega
      · rintro (h | ⟨h1, h2⟩)
        · have hstep : (d₁ (Fin.last m) : ℕ) + 1 ≤ (d₂ (Fin.last m) : ℕ) := h
          have hmul : ((d₁ (Fin.last m) : ℕ) + 1) * B ^ m ≤ (d₂ (Fin.last m) : ℕ) * B ^ m :=
            Nat.mul_le_mul_right _ hstep
          rw [add_mul, one_mul] at hmul
          have h1 := lo₁.2
          omega
        · rw [h1]
          omega
    rw [hlt_iff, ih]
    constructor
    · rintro (h | ⟨hlast, i, hi, hgt⟩)
      · exact ⟨Fin.last m, h, fun j hj ↦ False.elim (not_lt_of_ge (Fin.le_last j) hj)⟩
      · refine ⟨i.castSucc, hi, fun j hj ↦ ?_⟩
        induction j using Fin.lastCases with
        | last => exact hlast
        | cast j' => exact hgt j' (Fin.castSucc_lt_castSucc_iff.mp hj)
    · rintro ⟨i, hi, hgt⟩
      induction i using Fin.lastCases with
      | last => exact Or.inl hi
      | cast i' =>
        refine Or.inr ⟨hgt (Fin.last m) (Fin.castSucc_lt_last i'), i', hi, fun j hj ↦ ?_⟩
        exact hgt j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)

end BaseTuple

/-! ### 2. $p$-ary expansion and lexicographic ordering on $\mathbb{F}_{p^r}$ -/

section PAryField

private lemma adjoin_primitive_eq_top {F : Type*} [Field F] [Finite F]
    {p : ℕ} [Fact p.Prime] [CharP F p] {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) :
    let _ : Algebra (ZMod p) F := ZMod.algebra F p
    IntermediateField.adjoin (ZMod p) {(α : F)} = ⊤ := by
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  rw [eq_top_iff]
  intro x _
  by_cases hx0 : x = 0
  · rw [hx0]
    exact zero_mem _
  · let u : Fˣ := Units.mk0 x hx0
    have hu : u ∈ Subgroup.zpowers α := hα ▸ Subgroup.mem_top u
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hu
    have hpos_α : 0 < orderOf α := orderOf_pos α
    have hmod : (m % (orderOf α : ℤ) : ℤ) = ((m % (orderOf α : ℤ)).toNat : ℤ) :=
      (Int.toNat_of_nonneg (Int.emod_nonneg m (by positivity))).symm
    have hk : α ^ m = α ^ (m % (orderOf α : ℤ)).toNat := by
      rw [← zpow_natCast, ← hmod, zpow_mod_orderOf]
    have hx_eq : x = (α : F) ^ (m % (orderOf α : ℤ)).toNat := by
      have h1 : (u : F) = (α ^ m : Fˣ) := congrArg Units.val hm.symm
      rw [hk, Units.val_pow_eq_pow_val] at h1
      exact h1
    rw [hx_eq]
    exact Subalgebra.pow_mem (IntermediateField.adjoin (ZMod p) {(α : F)}).toSubalgebra
      (IntermediateField.mem_adjoin_simple_self (ZMod p) (α : F))
      ((m % (orderOf α : ℤ)).toNat)

private noncomputable def pAryPowerBasis {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) :
    let _ : Algebra (ZMod p) F := ZMod.algebra F p
    Module.Basis (Fin r) (ZMod p) F := by
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have : Algebra.IsIntegral (ZMod p) F := Algebra.IsIntegral.of_finite (ZMod p) F
  have hint : IsIntegral (ZMod p) (α : F) := Algebra.IsIntegral.isIntegral (α : F)
  let hadj : IntermediateField.adjoin (ZMod p) {(α : F)} = ⊤ := adjoin_primitive_eq_top hα
  let pb : PowerBasis (ZMod p) (IntermediateField.adjoin (ZMod p) {(α : F)}) :=
    IntermediateField.adjoin.powerBasis hint
  let e : IntermediateField.adjoin (ZMod p) {(α : F)} ≃ₐ[ZMod p] F :=
    (IntermediateField.equivOfEq hadj).trans IntermediateField.topEquiv
  have hdim : pb.dim = r := by
    let _ : Fintype (IntermediateField.adjoin (ZMod p) {(α : F)}) := Fintype.ofFinite _
    have hcard_eq : Fintype.card (IntermediateField.adjoin (ZMod p) {(α : F)}) = p ^ r := by
      rw [← hcard]
      exact Fintype.card_congr e.toEquiv
    have hpow : Fintype.card (IntermediateField.adjoin (ZMod p) {(α : F)}) =
        Fintype.card (ZMod p) ^
          Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) {(α : F)}) :=
      Module.card_eq_pow_finrank
    rw [ZMod.card p, pb.finrank] at hpow
    rw [hpow] at hcard_eq
    exact Nat.pow_right_injective (Fact.out : Nat.Prime p).one_lt hcard_eq
  exact (pb.basis.map e.toLinearEquiv).reindex (finCongr hdim)

private lemma pAryPowerBasis_apply {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (i : Fin r) :
    pAryPowerBasis hcard hα i = (α : F) ^ (i : ℕ) := by
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  dsimp only [pAryPowerBasis]
  rw [Module.Basis.reindex_apply, Module.Basis.map_apply, PowerBasis.basis_eq_pow]
  simp only [finCongr_symm, finCongr_apply, Fin.val_cast, AlgEquiv.toLinearEquiv_apply,
    AlgEquiv.trans_apply, map_pow]
  rfl

/-- Additive equivalence `F ≃+ (Fin r → ZMod p)` expanding each element of `F` in the $\F_p$-basis
`1, α, …, α^{r - 1}` where `α` is a primitive element of `F`. -/
noncomputable def pAryDigitsEquiv {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) :
    F ≃+ (Fin r → ZMod p) :=
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  (pAryPowerBasis hcard hα).equivFun.toAddEquiv

/-- Inverse of `pAryDigitsEquiv`: reconstructs the field element
`∑ i : Fin r, ZMod.cast (d i) * (α : F) ^ (i : ℕ)`. -/
theorem pAryDigitsEquiv_symm_apply {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (d : Fin r → ZMod p) :
    (pAryDigitsEquiv hcard hα).symm d =
      ∑ i : Fin r, (ZMod.cast (d i) : F) * (α : F) ^ (i : ℕ) := by
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  change (pAryPowerBasis hcard hα).equivFun.symm d = _
  rw [Module.Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pAryPowerBasis_apply, Algebra.smul_def]
  rfl

/-- Applying `pAryDigitsEquiv` to `∑ i : Fin r, (ZMod.cast (d i) : F) * (α : F) ^ (i : ℕ)`
recovers `d`. -/
theorem pAryDigitsEquiv_apply_sum {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (d : Fin r → ZMod p) :
    pAryDigitsEquiv hcard hα (∑ i : Fin r, (ZMod.cast (d i) : F) * (α : F) ^ (i : ℕ)) = d := by
  rw [← pAryDigitsEquiv_symm_apply hcard hα d]
  exact (pAryDigitsEquiv hcard hα).apply_symm_apply d

/-- Any primitive root `α : F` of order `p ^ r - 1` generates `Fˣ`. -/
theorem zpowers_eq_top_of_isPrimitiveRoot {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} (hcard : Fintype.card F = p ^ r) {α : Fˣ}
    (hprim : IsPrimitiveRoot (α : F) (p ^ r - 1)) :
    Subgroup.zpowers α = ⊤ := by
  classical
  rw [Subgroup.eq_top_iff']
  intro u
  have hord : orderOf α = p ^ r - 1 := by
    rw [← orderOf_units, hprim.eq_orderOf]
  have hcard_units : Nat.card Fˣ = p ^ r - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcard]
  have hsub : Subgroup.zpowers α = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord, hcard_units]
  exact hsub ▸ Subgroup.mem_top u

/-- The $p$-ary lexicographic indexing `F ≃ Fin (p ^ r)` (Definition `def:pary`), sending
`∑ i : Fin r, ((a i : ℕ) : F) * (α : F) ^ (i : ℕ)` (`a : Fin r → Fin p`) to
`∑ i : Fin r, (a i : ℕ) * p ^ (i : ℕ)`. -/
noncomputable def pAryIndexEquiv {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) :
    F ≃ Fin (p ^ r) :=
  let _ : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  (pAryDigitsEquiv hcard hα).toEquiv.trans
    ((Equiv.piCongrRight fun _ ↦ (ZMod.finEquiv p).symm.toEquiv).trans
      (tupleBaseEquiv p r))

/-- Explicit $p$-ary index value of a sum `∑ i : Fin r, ((a i : ℕ) : F) * (α : F) ^ (i : ℕ)`. -/
@[simp]
theorem pAryIndexEquiv_apply_sum {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (a : Fin r → Fin p) :
    (pAryIndexEquiv hcard hα (∑ i : Fin r, ((a i : ℕ) : F) * (α : F) ^ (i : ℕ)) : ℕ) =
      ∑ i : Fin r, (a i : ℕ) * p ^ (i : ℕ) := by
  let _ : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  have hcast : ∀ i : Fin r, ((a i : ℕ) : F) = (ZMod.cast (ZMod.finEquiv p (a i)) : F) := by
    intro i
    have hval : (ZMod.finEquiv p (a i)).val = (a i : ℕ) := by
      cases p with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ q => rfl
    have h1 : (ZMod.finEquiv p (a i)) = ((a i : ℕ) : ZMod p) := by
      rw [← hval, ZMod.natCast_zmod_val]
    rw [h1, ZMod.cast_natCast (dvd_refl p)]
  have hsum : (∑ i : Fin r, ((a i : ℕ) : F) * (α : F) ^ (i : ℕ)) =
      ∑ i : Fin r, (ZMod.cast (ZMod.finEquiv p (a i)) : F) * (α : F) ^ (i : ℕ) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hcast i]
  rw [hsum]
  change (tupleBaseEquiv p r (fun i ↦ (ZMod.finEquiv p).symm
    (pAryDigitsEquiv hcard hα
      (∑ i : Fin r, (ZMod.cast (ZMod.finEquiv p (a i)) : F) * (α : F) ^ (i : ℕ)) i)) : ℕ) = _
  rw [pAryDigitsEquiv_apply_sum]
  have hpi : (fun i ↦ (ZMod.finEquiv p).symm (ZMod.finEquiv p (a i))) = a :=
    funext fun i ↦ (ZMod.finEquiv p).symm_apply_apply (a i)
  rw [hpi, tupleBaseEquiv_apply_val]

/-- Inverse of `pAryIndexEquiv` at `k : Fin (p ^ r)`: gives the base-$p$ expansion
`∑ i : Fin r, (((k / p ^ i) % p : ℕ) : F) * (α : F) ^ (i : ℕ)`. -/
theorem pAryIndexEquiv_symm_apply {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (k : Fin (p ^ r)) :
    (pAryIndexEquiv hcard hα).symm k =
      ∑ i : Fin r, (((k : ℕ) / p ^ (i : ℕ) % p : ℕ) : F) * (α : F) ^ (i : ℕ) := by
  let _ : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  apply (pAryIndexEquiv hcard hα).injective
  rw [(pAryIndexEquiv hcard hα).apply_symm_apply]
  let a : Fin r → Fin p := fun i ↦ ⟨(k : ℕ) / p ^ (i : ℕ) % p, Nat.mod_lt _ (NeZero.pos p)⟩
  have hsum : (∑ i : Fin r, (((k : ℕ) / p ^ (i : ℕ) % p : ℕ) : F) * (α : F) ^ (i : ℕ)) =
      ∑ i : Fin r, ((a i : ℕ) : F) * (α : F) ^ (i : ℕ) := rfl
  ext
  rw [hsum, pAryIndexEquiv_apply_sum]
  calc
    (k : ℕ) = (tupleBaseEquiv p r ((tupleBaseEquiv p r).symm k) : ℕ) := by
      rw [(tupleBaseEquiv p r).apply_symm_apply]
    _ = ∑ i : Fin r, (((tupleBaseEquiv p r).symm k i : ℕ) * p ^ (i : ℕ)) :=
      tupleBaseEquiv_apply_val p r _
    _ = ∑ i : Fin r, (a i : ℕ) * p ^ (i : ℕ) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [tupleBaseEquiv_symm_apply_val]

/-- `pAryIndexEquiv` sends `0 : F` to `0 : Fin (p ^ r)`. -/
@[simp]
theorem pAryIndexEquiv_zero {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) :
    (pAryIndexEquiv hcard hα 0 : ℕ) = 0 := by
  have h := pAryIndexEquiv_apply_sum hcard hα (fun _ ↦ ⟨0, (Fact.out : Nat.Prime p).pos⟩)
  simpa using h

/-- The $p$-ary lexicographic `LinearOrder` on `F` induced by `pAryIndexEquiv`. -/
@[instance_reducible]
noncomputable def pAryLexOrder {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) :
    LinearOrder F :=
  LinearOrder.lift' (pAryIndexEquiv hcard hα) (pAryIndexEquiv hcard hα).injective

/-- Order isomorphism `(F, pAryLexOrder) ≃o Fin (p ^ r)`. -/
noncomputable def pAryOrderIso {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) :
    @OrderIso F (Fin (p ^ r)) (pAryLexOrder hcard hα).toLE inferInstance where
  toEquiv := pAryIndexEquiv hcard hα
  map_rel_iff' := Iff.rfl

/-- Adding a prime-field element `(c : F)` (`c : ℕ`) shifts the `0`-th base-`p` digit modulo `p`
while preserving all higher digits `1 ≤ i < r`. -/
theorem pAryDigitsEquiv_add_natCast {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (hr : 1 ≤ r) (x : F) (c : ℕ) :
    pAryDigitsEquiv hcard hα (x + (c : F)) =
      Function.update (pAryDigitsEquiv hcard hα x) ⟨0, hr⟩
        (pAryDigitsEquiv hcard hα x ⟨0, hr⟩ + (c : ZMod p)) := by
  rw [map_add]
  let d₀ : Fin r → ZMod p := Function.update 0 ⟨0, hr⟩ (c : ZMod p)
  have hc : pAryDigitsEquiv hcard hα (c : F) = d₀ := by
    apply (pAryDigitsEquiv hcard hα).symm.injective
    rw [(pAryDigitsEquiv hcard hα).symm_apply_apply, pAryDigitsEquiv_symm_apply]
    rw [Finset.sum_eq_single ⟨0, hr⟩]
    · simp [d₀, ZMod.cast_natCast (dvd_refl p)]
    · intro i _ hi
      simp [d₀, Function.update_of_ne hi]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hc]
  ext i
  by_cases hi : i = ⟨0, hr⟩
  · subst hi
    simp [d₀]
  · simp [d₀, Function.update_of_ne hi]

/-- The $p$-ary lexicographic indexing `(Fin n → F) ≃ Fin ((p ^ r) ^ n)` of $q$-ary words of
length `n`. -/
noncomputable def tuplePAryIndexEquiv {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (n : ℕ) :
    (Fin n → F) ≃ Fin ((p ^ r) ^ n) :=
  let _ : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : Nat.Prime p).ne_zero⟩
  (Equiv.piCongrRight fun _ ↦ pAryIndexEquiv hcard hα).trans (tupleBaseEquiv (p ^ r) n)

/-- Evaluating `tuplePAryIndexEquiv` on a word `v : Fin n → F` applies `tupleBaseEquiv (p ^ r) n`
to the coordinatewise `pAryIndexEquiv` indices. -/
@[simp]
theorem tuplePAryIndexEquiv_apply {F : Type*} [Field F] [Fintype F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (n : ℕ) (v : Fin n → F) :
    let _ : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : Nat.Prime p).ne_zero⟩
    tuplePAryIndexEquiv hcard hα n v =
      tupleBaseEquiv (p ^ r) n (fun i ↦ pAryIndexEquiv hcard hα (v i)) := by
  rfl

end PAryField

end Papers.arxiv_2512_23872
