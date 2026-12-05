module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongxing Qiu, Weijun Fang, "New
   constructions of MDS symbol-pair codes via simple-root cyclic codes", arXiv:2503.20137 (v1),
   https://arxiv.org/abs/2503.20137v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_20137/README.md.
-/

public import PaperLib.InformationTheory.Coding.BSymbolSingleton
public import PaperLib.InformationTheory.Coding.ConstacyclicBounds

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Extension
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.RootsOfUnity

/-!
# Preliminaries, Constacyclic Bounds, CRT Decomposition, and Quadratic Extension Factors

Foundational symbol-pair coding bounds, constacyclic root bounds, Chinese Remainder Theorem (CRT)
cyclic-code decompositions, and quadratic finite-field factor builders for `arXiv:2503.20137v1`
(`MDS_symbol-pair_codes.tex`, Sections 1–2): symbol-pair Singleton bounds (`singleton_type_bound_*`
on canonical `TauCeti.bSymbolRead 2 n`, `TauCeti.bSymbolWeight 2`, `TauCeti.bSymbolDist 2`,
`TauCeti.bSymbolMinDist 2`, `IsNonlinearBSymbolMDS 2`, `InformationTheory.IsBSymbolMDS 2`),
constacyclic primitive roots and BCH / Hartmann–Tzeng / Chen–Lin–Liu bounds, CRT cyclic-code
decompositions (`lem_decomposition`, `lem_decomposition_two`), and Frobenius / quadratic-extension
base-field factor builders (`linearFactorOverBase`, `quadConjFactorOverBase`,
`dvd_X_pow_sub_C_of_map_eq_prod`).

## Main declarations

* `Papers.arxiv_2503_20137.IsNonlinearBSymbolMDS`, `isNonlinearBSymbolMDS_def`,
  `isNonlinearBSymbolMDS_iff`, `isBSymbolMDS_two_iff_isNonlinearBSymbolMDS`,
  `bSymbolWeight_two_eq_of_sub_lt_hammingNorm`,
  `singleton_type_bound_card`, `singleton_type_bound_finrank`,
  `exists_constacyclic_primitiveRoot`, `lem_bch_bound`, `lem_ht_bound`, `lem_chen2017`.
* `Papers.arxiv_2503_20137.exists_rootsOfUnity_tuple`, `lem_decomposition`,
  `lem_decomposition_two`, `odd_card_of_mod_four_eq_one`, `odd_card_of_mod_four_eq_three`,
  `three_le_card_of_odd_card`, `two_ne_zero_of_odd_card`.
* `Papers.arxiv_2503_20137.mem_range_algebraMap_iff_pow_card`, `algebraMap_pow_card`,
  `algebraMap_ne_of_pow_card_ne`, `eq_zero_of_add_mul_eq_zero_of_pow_card_ne`,
  `exists_quadratic_primitiveRoot`, `add_pow_card_eq_self`, `mul_pow_card_eq_self`.
* `Papers.arxiv_2503_20137.linearFactorOverBase`, `quadConjFactorOverBase`,
  `dvd_X_pow_sub_C_of_map_eq_prod`, `dvd_X_pow_sub_one_of_map_eq_prod`,
  `dvd_X_pow_add_one_of_map_eq_prod`.

## Source correspondence

* `MDS_symbol-pair_codes.tex` (`arXiv:2503.20137v1`):
  * Section 1, `\label{singleton_type_bound}`: `IsNonlinearBSymbolMDS`, `singleton_type_bound_card`,
    `singleton_type_bound_finrank`.
  * Section 2.1, `\label{lem::Chen2017}`:
    `exists_constacyclic_primitiveRoot`, `lem_bch_bound`, `lem_ht_bound`, `lem_chen2017`.
  * Section 2.2, `\label{Lem:Decomposition}`: `exists_rootsOfUnity_tuple`, `lem_decomposition`,
    `lem_decomposition_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_20137

open Polynomial Finset

universe u

/-! ### 1. Symbol-pair Singleton-type bounds and MDS predicates -/

/-- A code `C : Set (Fin n → α)` over a finite alphabet `α` is a **$b$-symbol MDS code** if
`C` has at least two codewords (`C.Nontrivial`) and achieves equality in the $b$-symbol
Singleton bound `Nat.card C = Fintype.card α ^ (n - TauCeti.bSymbolMinDist b C + b)`. -/
@[expose] def IsNonlinearBSymbolMDS (b : ℕ) {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (C : Set (Fin n → α)) : Prop :=
  C.Nontrivial ∧ Nat.card C = Fintype.card α ^ (n - TauCeti.bSymbolMinDist b C + b)

/-- Definitional expansion of `IsNonlinearBSymbolMDS`. -/
theorem isNonlinearBSymbolMDS_def (b : ℕ) {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (C : Set (Fin n → α)) :
    IsNonlinearBSymbolMDS b C =
      (C.Nontrivial ∧ Nat.card C = Fintype.card α ^ (n - TauCeti.bSymbolMinDist b C + b)) :=
  rfl

/-- Characterization of `IsNonlinearBSymbolMDS`. -/
@[simp]
theorem isNonlinearBSymbolMDS_iff (b : ℕ) {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (C : Set (Fin n → α)) :
    IsNonlinearBSymbolMDS b C ↔
      C.Nontrivial ∧ Nat.card C = Fintype.card α ^ (n - TauCeti.bSymbolMinDist b C + b) :=
  Iff.rfl

/-- Over a finite field `F` (`2 ≤ n`), a linear code `C : TauCeti.LinearCode F (Fin n)` is linear
MDS symbol-pair (`InformationTheory.IsBSymbolMDS 2 C`) if and only if its carrier set is nonlinear
MDS symbol-pair (`IsNonlinearBSymbolMDS 2 (C : Set (Fin n → F))`). -/
theorem isBSymbolMDS_two_iff_isNonlinearBSymbolMDS {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (hn : 2 ≤ n) (C : TauCeti.LinearCode F (Fin n)) :
    InformationTheory.IsBSymbolMDS 2 C ↔
      IsNonlinearBSymbolMDS 2 (C : Set (Fin n → F)) := by
  by_cases hC : C = ⊥
  · subst hC
    simp [InformationTheory.not_isBSymbolMDS_bot, IsNonlinearBSymbolMDS]
  · have hnt : (C : Set (Fin n → F)).Nontrivial := by
      obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
      exact ⟨0, C.zero_mem, z, hz, hz0.symm⟩
    rw [InformationTheory.isBSymbolMDS_two_iff_natCard hn hC, IsNonlinearBSymbolMDS]
    exact ⟨fun h ↦ ⟨hnt, h⟩, fun h ↦ h.2⟩

/-- When `2 ≤ n` and `n - 1 < hammingNorm y`, every coordinate of `y : Fin n → α` is nonzero,
so `TauCeti.bSymbolWeight 2 y = n`. -/
theorem bSymbolWeight_two_eq_of_sub_lt_hammingNorm {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (hn : 2 ≤ n) {y : Fin n → α} (hy : n - 1 < hammingNorm y) :
    TauCeti.bSymbolWeight 2 y = n := by
  have hle : hammingNorm y ≤ n := by
    simpa only [Fintype.card_fin] using hammingNorm_le_card_fintype (x := y)
  have hfull : hammingNorm y = n := by omega
  have hall : ∀ i : Fin n, y i ≠ 0 := by
    have hcard : (Finset.univ.filter fun i : Fin n ↦ y i ≠ 0).card =
        (Finset.univ : Finset (Fin n)).card := by
      simpa [hammingNorm] using hfull
    have hfilt := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard.ge
    intro i
    exact (Finset.mem_filter.mp (hfilt.ge (Finset.mem_univ i))).2
  rw [TauCeti.bSymbolWeight_def, hammingNorm]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ TauCeti.bSymbolRead 2 n y i ≠ 0) =
      Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, iff_true]
    intro h0
    exact hall i (by simpa [TauCeti.bSymbolRead_apply] using congrFun h0 0)
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- For `2 ≤ n` and any nontrivial symbol-pair code `C : Set (Fin n → F)` over a finite alphabet
`F`, `Nat.card C ≤ Fintype.card F ^ (n - TauCeti.bSymbolMinDist 2 C + 2)`. -/
theorem singleton_type_bound_card {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ} (hn : 2 ≤ n)
    {C : Set (Fin n → F)} (hC : C.Nontrivial) :
    Nat.card C ≤ Fintype.card F ^ (n - TauCeti.bSymbolMinDist 2 C + 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  exact InformationTheory.natCard_le_pow_card_sub_bSymbolMinDist_add_of_nontrivial (by omega) hC

/-- For `2 ≤ n` and any nonzero linear code `C : TauCeti.LinearCode F (Fin n)` over a field `F`,
`Module.finrank F C + TauCeti.bSymbolMinDist 2 (C : Set (Fin n → F)) ≤ n + 2`. -/
theorem singleton_type_bound_finrank {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (hn : 2 ≤ n)
    {C : TauCeti.LinearCode F (Fin n)} (hC : C ≠ ⊥) :
    Module.finrank F C + TauCeti.bSymbolMinDist 2 (C : Set (Fin n → F)) ≤ n + 2 := by
  have h2 := InformationTheory.two_le_bSymbolMinDist_of_ne_bot hn hC
  have hle := InformationTheory.finrank_add_bSymbolMinDist_le_add (b := 2) (by omega) C
  omega

/-! ### 2. Constacyclic primitive roots and distance bounds -/

private lemma exists_extension_card_pow (F : Type u) [Field F] [Fintype F] (d : ℕ) [NeZero d] :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra F E) (_ : Fintype E),
      Fintype.card E = Fintype.card F ^ d ∧ Module.finrank F E = d := by
  obtain ⟨p, hchar, ⟨_, hp, _⟩⟩ := FiniteField.card' F
  have hp_fact : Fact p.Prime := ⟨hp⟩
  let P : F[X] := X ^ Nat.card F ^ d - X
  let E : Type u := P.SplittingField
  let e : FiniteField.Extension F p d ≃ₐ[F] E :=
    IsSplittingField.algEquiv (FiniteField.Extension F p d) P
  have hfin_ext : Fintype (FiniteField.Extension F p d) := Fintype.ofFinite _
  let fE : Fintype E := Fintype.ofEquiv (FiniteField.Extension F p d) e.toEquiv
  refine ⟨E, inferInstance, inferInstance, fE, ?_,
    e.symm.toLinearEquiv.finrank_eq.trans (FiniteField.finrank_extension F p d)⟩
  rw [← Fintype.card_congr e.toEquiv, ← Nat.card_eq_fintype_card,
    FiniteField.natCard_extension F p d, Nat.card_eq_fintype_card]

private lemma exists_modEq_and_coprime_mul {r n i : ℕ} (hr : r ≠ 0) (hn : n ≠ 0)
    (hi : Nat.Coprime i r) :
    ∃ k : ℕ, k ≡ i [MOD r] ∧ Nat.Coprime k (r * n) := by
  let S : Finset ℕ := n.primeFactors \ r.primeFactors
  let M : ℕ := ∏ p ∈ S, p
  have hcop_rM : Nat.Coprime r M := Nat.Coprime.prod_right fun p hp ↦ by
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
    have hndvd : ¬ p ∣ r := fun hpr ↦
      (Finset.mem_sdiff.mp hp).2 (Nat.mem_primeFactors.mpr ⟨hp_prime, hpr, hr⟩)
    exact (hp_prime.coprime_iff_not_dvd.mpr hndvd).symm
  let crt := Nat.chineseRemainder hcop_rM i 1
  refine ⟨crt.1, crt.2.1, Nat.coprime_mul_iff_right.mpr ⟨?_, ?_⟩⟩
  · rw [Nat.coprime_iff_gcd_eq_one, crt.2.1.gcd_eq]; exact hi.gcd_eq_one
  · refine Nat.coprime_of_dvd' fun p hp_prime hpk hpn ↦ ?_
    by_cases hpr : p ∣ r
    · have h1 : p ∣ Nat.gcd crt.1 r := Nat.dvd_gcd hpk hpr
      rwa [crt.2.1.gcd_eq, hi.gcd_eq_one] at h1
    · have hpS : p ∈ S := Finset.mem_sdiff.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hpn, hn⟩,
          fun hmem ↦ hpr (Nat.dvd_of_mem_primeFactors hmem)⟩
      have h1 : p ∣ Nat.gcd crt.1 M := Nat.dvd_gcd hpk (Finset.dvd_prod_of_mem _ hpS)
      rwa [crt.2.2.gcd_eq, Nat.gcd_one_left] at h1

/-- For a finite field `F`, nonzero length `n` coprime to `Fintype.card F`, and unit `c : Fˣ`,
there exist a finite extension field `K` of `F` and a primitive `(orderOf c * n)`-th root of unity
`α : K` satisfying `α ^ n = algebraMap F K (c : F)`. -/
theorem exists_constacyclic_primitiveRoot {F : Type u} [Field F] [Fintype F] {n : ℕ} [NeZero n]
    (hnq : Nat.Coprime n (Fintype.card F)) (c : Fˣ) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra F K) (_ : Fintype K) (α : K),
      IsPrimitiveRoot α (orderOf c * n) ∧ α ^ n = algebraMap F K (c : F) := by
  set q := Fintype.card F
  set r := orderOf c
  have hr_pos : 0 < r := orderOf_pos c
  have hr_ne : NeZero r := ⟨hr_pos.ne'⟩
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hr_dvd : r ∣ q - 1 := by
    simpa only [Nat.card_units, Nat.card_eq_fintype_card] using orderOf_dvd_natCard (x := c)
  have hrq : Nat.Coprime r q := Nat.coprime_iff_gcd_eq_one.mpr <| Nat.dvd_one.mp <| by
    have hd1 : Nat.gcd r q ∣ q - 1 := dvd_trans (Nat.gcd_dvd_left r q) hr_dvd
    simpa [show q - (q - 1) = 1 by omega] using Nat.dvd_sub (Nat.gcd_dvd_right r q) hd1
  have hcop : Nat.Coprime q (r * n) := (hrq.mul_left hnq).symm
  let d : ℕ := (r * n).totient
  have hd_pos : 0 < d := Nat.totient_pos.mpr (Nat.mul_pos hr_pos (NeZero.pos n))
  have hd_ne : NeZero d := ⟨hd_pos.ne'⟩
  have hdvd_pow : r * n ∣ q ^ d - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow d q (by omega))).mp (Nat.ModEq.pow_totient hcop).symm
  obtain ⟨K, fField, fAlg, fFin, hcardK, -⟩ := exists_extension_card_pow F d
  have hfinK : Finite K := Finite.of_fintype K
  have hdvdK : r * n ∣ Nat.card K - 1 := by rwa [Nat.card_eq_fintype_card, hcardK]
  obtain ⟨β, hβ⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one (F := K) hdvdK
  have hβn : IsPrimitiveRoot (β ^ n) r := by
    have h := hβ.pow_of_dvd (NeZero.ne n) (dvd_mul_left n r)
    rwa [Nat.mul_div_left r (NeZero.pos n)] at h
  have hc_prim : IsPrimitiveRoot (algebraMap F K (c : F)) r := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨?_, fun l hl ↦ ?_⟩
    · rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
    · rw [← map_pow, ← Units.val_pow_eq_pow_val, ← map_one (algebraMap F K),
        (algebraMap F K).injective.eq_iff] at hl
      exact orderOf_dvd_iff_pow_eq_one.mpr (Units.ext hl)
  obtain ⟨i, -, hi_cop, hi_pow⟩ := (hβn.isPrimitiveRoot_iff).mp hc_prim
  obtain ⟨k, hk_mod, hk_cop⟩ := exists_modEq_and_coprime_mul hr_pos.ne' (NeZero.ne n) hi_cop
  refine ⟨K, fField, fAlg, fFin, β ^ k, hβ.pow_of_coprime k hk_cop, ?_⟩
  have hpow_mod : ∀ m : ℕ, (β ^ n) ^ m = (β ^ n) ^ (m % r) := fun m ↦ by
    conv_lhs => rw [← Nat.div_add_mod m r]
    rw [pow_add, pow_mul, hβn.pow_eq_one, one_pow, one_mul]
  rw [← pow_mul, mul_comm, pow_mul, hpow_mod k, hk_mod, ← hpow_mod i, hi_pow]

/-- **BCH bound for constacyclic codes**: if `F` is a finite field, `c : Fˣ`, `α ∈ K` is a
primitive `(orderOf c * n)`-th root of unity (`n ≠ 0`), `2 ≤ δ`, `TauCeti.cyclicCodeOfGenPoly n g`
is nonzero, and `g` vanishes at `α ^ (1 + orderOf c * i)` for all `i ≤ δ - 2`, then the minimum
Hamming distance of `TauCeti.cyclicCodeOfGenPoly n g` is at least `δ`. -/
theorem lem_bch_bound {F K : Type*} [Field F] [Finite F] [DecidableEq F] [Field K] [Algebra F K]
    {n : ℕ} [NeZero n] {c : Fˣ} {α : K} (hα : IsPrimitiveRoot α (orderOf c * n)) {δ : ℕ}
    (hδ : 2 ≤ δ) {g : F[X]} (hne : TauCeti.cyclicCodeOfGenPoly n g ≠ ⊥)
    (hroots : ∀ i, i ≤ δ - 2 → aeval (α ^ (1 + orderOf c * i)) g = 0) :
    δ ≤ (TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist := by
  have hr : NeZero (orderOf c) := ⟨(orderOf_pos c).ne'⟩
  refine InformationTheory.constacyclic_bch_le_hammingMinDist (a := 1) hα hδ hne fun i hi ↦ ?_
  exact hroots i (by rw [Finset.mem_range] at hi; omega)

/-- **Hartmann–Tzeng bound for cyclic codes**: if `α ∈ K` is a primitive `n`-th root of unity
(`n ≠ 0`), `2 ≤ δ`, `Nat.gcd b n < δ`, `TauCeti.cyclicCodeOfGenPoly n g ≠ ⊥`, and `g` vanishes at
`α ^ (a + k + j * b)` for all `k < δ - 1` and `j ≤ s`, then the minimum Hamming distance of
`TauCeti.cyclicCodeOfGenPoly n g` is at least `δ + s`. -/
theorem lem_ht_bound {F K : Type*} [Field F] [DecidableEq F] [Field K] [Algebra F K]
    {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n) {a b δ s : ℕ} (hδ : 2 ≤ δ)
    (hb : Nat.gcd b n < δ) {g : F[X]} (hne : TauCeti.cyclicCodeOfGenPoly n g ≠ ⊥)
    (hroots : ∀ k, k < δ - 1 → ∀ j, j ≤ s → aeval (α ^ (a + k + j * b)) g = 0) :
    δ + s ≤ (TauCeti.cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist :=
  InformationTheory.hartmann_tzeng_le_hammingMinDist hα hδ hb hne fun k hk j hj ↦
    hroots k (Finset.mem_range.mp hk) j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-- **Chen–Lin–Liu symbol-pair distance criterion**: for any nonzero `c`-constacyclic linear code
`C` over a field `F` with minimum Hamming distance at least `2`,
`(C : Set (Fin n → F)).hammingMinDist + 2 ≤ TauCeti.bSymbolMinDist 2 C` holds if and only if
`¬ TauCeti.IsMDS C`. -/
theorem lem_chen2017 {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {c : Fˣ}
    {C : TauCeti.LinearCode F (Fin n)} (hconsta : TauCeti.IsConstacyclicCode c C) (hC : C ≠ ⊥)
    (hd : 2 ≤ (C : Set (Fin n → F)).hammingMinDist) :
    (C : Set (Fin n → F)).hammingMinDist + 2 ≤
      TauCeti.bSymbolMinDist 2 (C : Set (Fin n → F)) ↔ ¬ TauCeti.IsMDS C := by
  have : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hpos : 0 < Module.finrank F C := Module.finrank_pos
  have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hC
  rw [Fintype.card_fin] at hsing
  exact InformationTheory.hammingMinDist_add_two_le_bSymbolMinDist_iff hconsta hd (by omega)

/-! ### 3. CRT decomposition of cyclic codes -/

/-- Whenever `m ≠ 0` divides `Fintype.card F - 1` over a finite field `F`, `Fˣ` contains an
injective `m`-tuple `ζ : Fin m → Fˣ` of `m`-th roots of unity. -/
theorem exists_rootsOfUnity_tuple {F : Type*} [Field F] [Fintype F] {m : ℕ} [NeZero m]
    (hm : m ∣ Fintype.card F - 1) :
    ∃ ζ : Fin m → Fˣ, Function.Injective ζ ∧ ∀ i : Fin m, ζ i ^ m = 1 := by
  have hm_nat : m ∣ Nat.card F - 1 := by rwa [Nat.card_eq_fintype_card]
  obtain ⟨ω, hω⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one (F := F) hm_nat
  let ωu : Fˣ := Units.mk0 ω (hω.ne_zero (NeZero.ne m))
  refine ⟨fun i ↦ ωu ^ (i : ℕ), fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hval : ω ^ (i : ℕ) = ω ^ (j : ℕ) := by
      simpa only [ωu, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0] using hij
    exact Fin.ext (hω.pow_inj i.2 j.2 hval)
  · rw [← pow_mul, mul_comm, pow_mul, show ωu ^ m = 1 from Units.ext (by simp [ωu, hω.pow_eq_one]),
      one_pow]

/-- **CRT decomposition of cyclic code ideals**: given `m` pairwise distinct `m`-th roots of unity
`ζ : Fin m → Fˣ` (`m ≠ 0`), every ideal `I` of `F[X] ⧸ Ideal.span {X ^ (m * n) - 1}` corresponds
under `InformationTheory.cyclicCRTQuotEquiv` to a unique tuple `J` of constacyclic ideals of
`F[X] ⧸ Ideal.span {X ^ n - C (ζ i : F)}`. -/
theorem lem_decomposition {F : Type*} [Field F] {m : ℕ} [NeZero m] (n : ℕ)
    {ζ : Fin m → Fˣ} (hζ_inj : Function.Injective ζ) (hζ_pow : ∀ i : Fin m, ζ i ^ m = 1)
    (I : Ideal (F[X] ⧸ Ideal.span ({X ^ (m * n) - 1} : Set F[X]))) :
    ∃! J : ∀ i : Fin m, Ideal (F[X] ⧸ Ideal.span ({X ^ n - C (ζ i : F)} : Set F[X])),
      ∀ x : F[X] ⧸ Ideal.span ({X ^ (m * n) - 1} : Set F[X]),
        x ∈ I ↔ ∀ i : Fin m, InformationTheory.cyclicCRTQuotEquiv n hζ_inj hζ_pow x i ∈ J i := by
  let R : Fin m → Type _ := fun i ↦ F[X] ⧸ Ideal.span ({X ^ n - C (ζ i : F)} : Set F[X])
  let φ := InformationTheory.cyclicCRTQuotEquiv n hζ_inj hζ_pow
  let J : ∀ i : Fin m, Ideal (R i) := fun i ↦
    { carrier := {r : R i | φ.symm (Pi.single i r) ∈ I}
      zero_mem' := by simp [Pi.single_zero]
      add_mem' := fun {a b} ha hb ↦ by
        change φ.symm (Pi.single i (a + b)) ∈ I
        rw [Pi.single_add, map_add]; exact I.add_mem ha hb
      smul_mem' := fun c {a} ha ↦ by
        change φ.symm (Pi.single i (c * a)) ∈ I
        have hmul_s : Pi.single i (c * a) = Pi.single i c * Pi.single i a := by
          ext k; by_cases hk : k = i
          · subst hk; simp
          · simp [hk]
        rw [hmul_s, map_mul]; exact I.mul_mem_left _ ha }
  have hJ : ∀ x, x ∈ I ↔ ∀ i : Fin m, φ x i ∈ J i := fun x ↦ ⟨fun hx i ↦ by
      change φ.symm (Pi.single i (φ x i)) ∈ I
      have hmul : Pi.single i (φ x i) = Pi.single i (1 : R i) * φ x := by
        ext k; by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      rw [hmul, map_mul, φ.symm_apply_apply]; exact I.mul_mem_left _ hx, fun hx ↦ by
      have hsum : φ x = ∑ i : Fin m, Pi.single i (φ x i) := by ext k; simp [Finset.sum_apply]
      have hx_eq : x = ∑ i : Fin m, φ.symm (Pi.single i (φ x i)) :=
        (φ.symm_apply_apply x).symm.trans ((congrArg φ.symm hsum).trans (map_sum φ.symm _ _))
      rw [hx_eq]; exact I.sum_mem fun i _ ↦ hx i⟩
  refine ⟨J, hJ, fun J' hJ' ↦ funext fun i ↦ SetLike.ext fun r ↦ ?_⟩
  change r ∈ J' i ↔ φ.symm (Pi.single i r) ∈ I
  rw [hJ', φ.apply_symm_apply]
  refine ⟨fun h j ↦ ?_, fun h ↦ by simpa using h i⟩
  by_cases hj : j = i
  · subst hj; simpa using h
  · simp [hj, (J' j).zero_mem]

/-- **Binary CRT (`u + v | u - v`) decomposition of length-`2 * n` cyclic codes**: over any field
`F` with `(2 : F) ≠ 0`, if `g₁ ∣ X ^ n - 1` and `g₂ ∣ X ^ n + 1`, then
`TauCeti.cyclicCodeOfGenPoly (2 * n) (g₁ * g₂)` equals the Plotkin-difference join of
`TauCeti.cyclicCodeOfGenPoly n g₁` and `TauCeti.cyclicCodeOfGenPoly n g₂`. -/
theorem lem_decomposition_two {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {n : ℕ}
    {g₁ g₂ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1) (hg₂ : g₂ ∣ X ^ n + 1) :
    TauCeti.cyclicCodeOfGenPoly (2 * n) (g₁ * g₂) =
      InformationTheory.plotkinDiffJoin (TauCeti.cyclicCodeOfGenPoly n g₁)
        (TauCeti.cyclicCodeOfGenPoly n g₂) :=
  InformationTheory.cyclicCodeOfGenPoly_two_mul_eq_plotkinDiffJoin h2 hg₁ hg₂

/-! ### 4. Finite-field cardinality, Frobenius criteria, and base-field factor builders -/

/-- Any finite field `F` with `Fintype.card F % 4 = 1` has odd cardinality at least `5`. -/
theorem odd_card_of_mod_four_eq_one {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 1) :
    Odd (Fintype.card F) ∧ 5 ≤ Fintype.card F := by
  have hgt : 1 < Fintype.card F := Fintype.one_lt_card
  exact ⟨Nat.odd_iff.mpr (by omega), by omega⟩

/-- Any finite type `F` with `Fintype.card F % 4 = 3` has odd cardinality satisfying
`Fintype.card F = 3 ∨ 7 ≤ Fintype.card F`. -/
theorem odd_card_of_mod_four_eq_three {F : Type*} [Fintype F] (hq : Fintype.card F % 4 = 3) :
    Odd (Fintype.card F) ∧ (Fintype.card F = 3 ∨ 7 ≤ Fintype.card F) :=
  ⟨Nat.odd_iff.mpr (by omega), by omega⟩

/-- Any finite field `F` of odd cardinality satisfies `3 ≤ Fintype.card F`. -/
theorem three_le_card_of_odd_card {F : Type*} [Field F] [Fintype F] (hq : Odd (Fintype.card F)) :
    3 ≤ Fintype.card F := by
  have hgt : 1 < Fintype.card F := Fintype.one_lt_card
  have hmod : Fintype.card F % 2 = 1 := Nat.odd_iff.mp hq
  omega

/-- Over any finite field `F` of odd cardinality, `(2 : F) ≠ 0`. -/
theorem two_ne_zero_of_odd_card {F : Type*} [Field F] [Fintype F] (hq : Odd (Fintype.card F)) :
    (2 : F) ≠ 0 := by
  refine Ring.two_ne_zero fun h2 ↦ ?_
  have heven : Fintype.card F % 2 = 0 := FiniteField.even_card_of_char_two h2
  have hodd : Fintype.card F % 2 = 1 := Nat.odd_iff.mp hq
  omega

section FrobeniusCriteria

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

/-- **Frobenius base-field membership criterion**: `z ∈ Set.range (algebraMap F E)` holds if and
only if `z ^ Fintype.card F = z`. -/
theorem mem_range_algebraMap_iff_pow_card (z : E) :
    z ∈ Set.range (algebraMap F E) ↔ z ^ Fintype.card F = z :=
  (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap z).symm

/-- Every element in the image of `algebraMap F E` from a finite field `F` is fixed by the
`Fintype.card F`-th power map. -/
theorem algebraMap_pow_card (a : F) : (algebraMap F E a) ^ Fintype.card F = algebraMap F E a := by
  rw [← map_pow, FiniteField.pow_card]

/-- If `z ^ Fintype.card F ≠ z`, then `algebraMap F E a ≠ z` for every `a : F`. -/
theorem algebraMap_ne_of_pow_card_ne {z : E} (hz : z ^ Fintype.card F ≠ z) (a : F) :
    algebraMap F E a ≠ z := fun h ↦ hz (h ▸ algebraMap_pow_card a)

/-- Linear independence of `{1, z}` over `F` when `z ^ Fintype.card F ≠ z`: if
`algebraMap F E a + algebraMap F E b * z = 0`, then `a = 0` and `b = 0`. -/
theorem eq_zero_of_add_mul_eq_zero_of_pow_card_ne {z : E} (hz : z ^ Fintype.card F ≠ z) {a b : F}
    (h : algebraMap F E a + algebraMap F E b * z = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb0
    have hbz : algebraMap F E b ≠ 0 :=
      (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr hb0
    have hba : b * (-a * b⁻¹) = -a := by
      rw [← mul_assoc, mul_neg, mul_comm b a, neg_mul, mul_assoc, mul_inv_cancel₀ hb0, mul_one]
    have hz_mul : algebraMap F E b * algebraMap F E (-a * b⁻¹) = algebraMap F E b * z := by
      rw [← map_mul, hba, map_neg]; linear_combination -h
    exact algebraMap_ne_of_pow_card_ne hz (-a * b⁻¹) (mul_left_cancel₀ hbz hz_mul)
  subst hb
  simp only [map_zero, zero_mul, add_zero,
    map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective] at h
  exact ⟨h, rfl⟩

end FrobeniusCriteria

/-- **Existence of a quadratic extension primitive root**: for any finite field `F` and `0 < n`
with `n ∣ Fintype.card F ^ 2 - 1`, there exist a finite field extension `E` of `F` with
`Fintype.card E = Fintype.card F ^ 2` and `Module.finrank F E = 2`, and `ξ : E` satisfying
`IsPrimitiveRoot ξ n`. -/
theorem exists_quadratic_primitiveRoot {F : Type u} [Field F] [Fintype F] {n : ℕ} (hn : 0 < n)
    (hdvd : n ∣ Fintype.card F ^ 2 - 1) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra F E) (_ : Fintype E) (ξ : E),
      Fintype.card E = Fintype.card F ^ 2 ∧ Module.finrank F E = 2 ∧ IsPrimitiveRoot ξ n := by
  obtain ⟨E, fField, fAlg, fFin, hcardE, hfinrankE⟩ := exists_extension_card_pow F 2
  have hfinE : Finite E := Finite.of_fintype E
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  have hcard_units : Nat.card Eˣ = Fintype.card F ^ 2 - 1 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, hcardE]
  have hg_prim : IsPrimitiveRoot (g : E) (Fintype.card F ^ 2 - 1) := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨?_, fun l hl ↦ ?_⟩
    · rw [← Units.val_pow_eq_pow_val, ← hcard_units, ← hg, pow_orderOf_eq_one, Units.val_one]
    · rw [← Units.val_pow_eq_pow_val] at hl
      rw [← hcard_units, ← hg]; exact orderOf_dvd_iff_pow_eq_one.mpr (Units.ext hl)
  have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hk_pos : 0 < Fintype.card F ^ 2 - 1 := by
    have h4 : 4 ≤ Fintype.card F ^ 2 := by nlinarith
    omega
  let m : ℕ := (Fintype.card F ^ 2 - 1) / n
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hk_pos hdvd) hn
  have hm_eq : m * n = Fintype.card F ^ 2 - 1 := (mul_comm m n).trans (Nat.mul_div_cancel' hdvd)
  have hξ : IsPrimitiveRoot ((g : E) ^ m) n := by
    have h := hg_prim.pow_of_dvd hm_pos.ne' ⟨n, hm_eq.symm⟩
    rwa [← hm_eq, Nat.mul_div_right n hm_pos] at h
  exact ⟨E, fField, fAlg, fFin, (g : E) ^ m, hcardE, hfinrankE, hξ⟩

/-- If `β ^ (Fintype.card F ^ 2) = β`, then the Frobenius trace `β + β ^ Fintype.card F` is fixed
by the `Fintype.card F`-th power map. -/
theorem add_pow_card_eq_self {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {β : E} (hβ : β ^ (Fintype.card F ^ 2) = β) :
    (β + β ^ Fintype.card F) ^ Fintype.card F = β + β ^ Fintype.card F := by
  change FiniteField.frobeniusAlgHom F E (β + β ^ Fintype.card F) = _
  rw [map_add]
  change β ^ Fintype.card F + (β ^ Fintype.card F) ^ Fintype.card F = _
  rw [← pow_mul, ← sq, hβ, add_comm]

/-- If `β ^ (Fintype.card F ^ 2) = β`, then `β * β ^ Fintype.card F` is fixed by the
`Fintype.card F`-th power map. -/
theorem mul_pow_card_eq_self (F : Type*) [Fintype F] {E : Type*} [CommMonoid E]
    {β : E} (hβ : β ^ (Fintype.card F ^ 2) = β) :
    (β * β ^ Fintype.card F) ^ Fintype.card F = β * β ^ Fintype.card F := by
  rw [mul_pow, ← pow_mul, ← sq, hβ, mul_comm]

/-- Monic linear polynomial in `F[X]` lifting `X - C α` over a finite field `F` whenever `α : E`
satisfies `α ^ Fintype.card F = α`. -/
noncomputable def linearFactorOverBase (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {α : E} (hα : α ^ Fintype.card F = α) : F[X] :=
  X - C ((mem_range_algebraMap_iff_pow_card α).mpr hα).choose

/-- Monic quadratic polynomial in `F[X]` lifting `(X - C β) * (X - C (β ^ Fintype.card F))` over a
finite field `F` whenever `β : E` satisfies `β ^ (Fintype.card F ^ 2) = β`. -/
noncomputable def quadConjFactorOverBase (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {β : E} (hβ : β ^ (Fintype.card F ^ 2) = β) : F[X] :=
  X ^ 2 - C ((mem_range_algebraMap_iff_pow_card _).mpr (add_pow_card_eq_self hβ)).choose * X +
    C ((mem_range_algebraMap_iff_pow_card _).mpr (mul_pow_card_eq_self F hβ)).choose

section BaseFieldFactors

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

/-- Definitional expansion of `linearFactorOverBase`. -/
theorem linearFactorOverBase_def {α : E} (hα : α ^ Fintype.card F = α) :
    linearFactorOverBase F hα = X - C ((mem_range_algebraMap_iff_pow_card α).mpr hα).choose := by
  rfl

@[simp]
theorem map_linearFactorOverBase {α : E} (hα : α ^ Fintype.card F = α) :
    (linearFactorOverBase F hα).map (algebraMap F E) = X - C α := by
  rw [linearFactorOverBase_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    ((mem_range_algebraMap_iff_pow_card α).mpr hα).choose_spec]

@[simp]
theorem monic_linearFactorOverBase {α : E} (hα : α ^ Fintype.card F = α) :
    (linearFactorOverBase F hα).Monic := by rw [linearFactorOverBase_def]; exact monic_X_sub_C _

@[simp]
theorem natDegree_linearFactorOverBase {α : E} (hα : α ^ Fintype.card F = α) :
    (linearFactorOverBase F hα).natDegree = 1 := by
  rw [linearFactorOverBase_def]; exact natDegree_X_sub_C _

@[simp]
theorem aeval_linearFactorOverBase {α : E} (hα : α ^ Fintype.card F = α) (x : E) :
    aeval x (linearFactorOverBase F hα) = x - α := by
  rw [← eval_map_algebraMap, map_linearFactorOverBase, eval_sub, eval_X, eval_C]

/-- Definitional expansion of `quadConjFactorOverBase`. -/
theorem quadConjFactorOverBase_def {β : E} (hβ : β ^ (Fintype.card F ^ 2) = β) :
    quadConjFactorOverBase F hβ =
      X ^ 2 - C ((mem_range_algebraMap_iff_pow_card _).mpr (add_pow_card_eq_self hβ)).choose * X +
        C ((mem_range_algebraMap_iff_pow_card _).mpr (mul_pow_card_eq_self F hβ)).choose := by
  rfl

@[simp]
theorem map_quadConjFactorOverBase {β : E} (hβ : β ^ (Fintype.card F ^ 2) = β) :
    (quadConjFactorOverBase F hβ).map (algebraMap F E) =
      (X - C β) * (X - C (β ^ Fintype.card F)) := by
  rw [quadConjFactorOverBase_def, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C,
    ((mem_range_algebraMap_iff_pow_card _).mpr (add_pow_card_eq_self hβ)).choose_spec,
    ((mem_range_algebraMap_iff_pow_card _).mpr (mul_pow_card_eq_self F hβ)).choose_spec, C_add,
    C_mul]
  ring

@[simp]
theorem monic_quadConjFactorOverBase {β : E} (hβ : β ^ (Fintype.card F ^ 2) = β) :
    (quadConjFactorOverBase F hβ).Monic := by
  rw [← Polynomial.monic_map_iff (f := algebraMap F E), map_quadConjFactorOverBase]
  exact (monic_X_sub_C _).mul (monic_X_sub_C _)

@[simp]
theorem natDegree_quadConjFactorOverBase {β : E} (hβ : β ^ (Fintype.card F ^ 2) = β) :
    (quadConjFactorOverBase F hβ).natDegree = 2 := by
  rw [← Polynomial.natDegree_map (algebraMap F E), map_quadConjFactorOverBase,
    natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C, natDegree_X_sub_C]

@[simp]
theorem aeval_quadConjFactorOverBase {β : E} (hβ : β ^ (Fintype.card F ^ 2) = β) (x : E) :
    aeval x (quadConjFactorOverBase F hβ) = (x - β) * (x - β ^ Fintype.card F) := by
  rw [← eval_map_algebraMap, map_quadConjFactorOverBase, eval_mul, eval_sub, eval_sub, eval_X,
    eval_C, eval_C]

end BaseFieldFactors

section RootProductDivisibility

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {P : F[X]} {R : Finset E} {n : ℕ}

/-- **Base-field divisor criterion from distinct roots in an extension**: if `P : F[X]` maps in
`E[X]` to `∏ r ∈ R, (X - C r)` with `∀ r ∈ R, r ^ n = algebraMap F E a`, then `P ∣ X ^ n - C a`,
`P` is monic of degree `R.card`, and `∀ x : E, aeval x P = 0 ↔ x ∈ R`. -/
theorem dvd_X_pow_sub_C_of_map_eq_prod {a : F}
    (hmap : P.map (algebraMap F E) = ∏ r ∈ R, (X - C r))
    (hpow : ∀ r ∈ R, r ^ n = algebraMap F E a) :
    (P ∣ X ^ n - C a) ∧ P.Monic ∧ P.natDegree = R.card ∧ (∀ x : E, aeval x P = 0 ↔ x ∈ R) := by
  have hmonic : P.Monic := (Polynomial.monic_map_iff (f := algebraMap F E)).mp
    (hmap ▸ monic_prod_of_monic R _ fun r _ ↦ monic_X_sub_C r)
  have hdeg : P.natDegree = R.card := by
    rw [← Polynomial.natDegree_map (algebraMap F E), hmap,
      natDegree_prod_of_monic R _ fun r _ ↦ monic_X_sub_C r]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have haeval : ∀ x : E, aeval x P = 0 ↔ x ∈ R := fun x ↦ by
    rw [← eval_map_algebraMap, hmap, eval_prod, Finset.prod_eq_zero_iff]
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero]
    exact ⟨fun ⟨r, hr, hxr⟩ ↦ hxr ▸ hr, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hdvdE : P.map (algebraMap F E) ∣ (X ^ n - C a).map (algebraMap F E) := by
    rw [hmap, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    refine Finset.prod_dvd_of_coprime (fun r₁ _ r₂ _ hne ↦ ?_) fun r hr ↦ ?_
    · have hsub : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hne.symm
      refine ⟨C (r₂ - r₁)⁻¹, -C (r₂ - r₁)⁻¹, ?_⟩
      have hid : C (r₂ - r₁)⁻¹ * (X - C r₁) + -C (r₂ - r₁)⁻¹ * (X - C r₂) =
          C ((r₂ - r₁)⁻¹ * (r₂ - r₁)) := by rw [C_mul, C_sub]; ring
      rw [hid, inv_mul_cancel₀ hsub, C_1]
    · rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, hpow r hr, sub_self]
  exact ⟨(Polynomial.map_dvd_map' (algebraMap F E)).mp hdvdE, hmonic, hdeg, haeval⟩

/-- Specialization of `dvd_X_pow_sub_C_of_map_eq_prod` to `X ^ n - 1`. -/
theorem dvd_X_pow_sub_one_of_map_eq_prod (hmap : P.map (algebraMap F E) = ∏ r ∈ R, (X - C r))
    (hpow : ∀ r ∈ R, r ^ n = 1) :
    (P ∣ X ^ n - 1) ∧ P.Monic ∧ P.natDegree = R.card ∧ (∀ x : E, aeval x P = 0 ↔ x ∈ R) := by
  simpa only [map_one] using dvd_X_pow_sub_C_of_map_eq_prod (a := (1 : F)) hmap
    (fun r hr ↦ by rw [hpow r hr, map_one])

/-- Specialization of `dvd_X_pow_sub_C_of_map_eq_prod` to `X ^ n + 1`. -/
theorem dvd_X_pow_add_one_of_map_eq_prod (hmap : P.map (algebraMap F E) = ∏ r ∈ R, (X - C r))
    (hpow : ∀ r ∈ R, r ^ n = -1) :
    (P ∣ X ^ n + 1) ∧ P.Monic ∧ P.natDegree = R.card ∧ (∀ x : E, aeval x P = 0 ↔ x ∈ R) := by
  have h := dvd_X_pow_sub_C_of_map_eq_prod (a := (-1 : F)) hmap
    (fun r hr ↦ by rw [hpow r hr, map_neg, map_one])
  rwa [map_neg, map_one, sub_neg_eq_add] at h

end RootProductDivisibility

end Papers.arxiv_2503_20137
