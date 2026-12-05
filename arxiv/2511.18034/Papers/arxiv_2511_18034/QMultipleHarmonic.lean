module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roberto Tauraso, "A q-analogue of the Koecher-Leshchiner generating function of odd zeta values",
arXiv:2511.18034 (2025-11-22), https://arxiv.org/abs/2511.18034. Original paper copyright (c) 2025
Roberto Tauraso, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
public import PaperLib.RingTheory.HabiroRing.QAnalogue

import Mathlib.Data.Finset.Sort

/-!
# Multiple Harmonic $q$-Sums and Elementary $q$-Integer Identities

Foundational definitions and algebraic identities for the multiple harmonic $q$-sums
$H_{q,k}(\{2\}^s) = \sum_{1 \le j_1 < \dots < j_s \le k} \frac{q^{j_1 + \dots + j_s}}
{[j_1]_q^2 \cdots [j_s]_q^2}$ with $H_{q,k}(\{2\}^0) = 1$, their generating product identity,
their $q = 1$ identification with `MultipleZeta.multipleHarmonic`, and the $q$-integer and
$q$-binomial identities used in Section 2 of Roberto Tauraso's preprint
*A $q$-analogue of the Koecher-Leshchiner generating function of odd zeta values*
(`qKLgf.tex`, `arXiv:2511.18034`).

## Main declarations

- `Papers.arxiv_2511_18034.qHarmonicTwo`: multiple harmonic $q$-sum $H_{q,k}(\{2\}^s)$ over any
  field `K`.
- `Papers.arxiv_2511_18034.qHarmonicTwo_eq_sum_strictMono`: explicit ordered-tuple expansion over
  $1 \le j_1 < \dots < j_s \le k$.
- `Papers.arxiv_2511_18034.qHarmonicTwo_one_eq_multipleHarmonic`: $q = 1$ bridge to
  `MultipleZeta.multipleHarmonic`.
- `Papers.arxiv_2511_18034.qHarmonicTwo_succ_succ`: step recurrence in $(k, s)$.
- `Papers.arxiv_2511_18034.prod_one_sub_mul_qInt_sq`: generating product expansion
  $\prod_{m=1}^k (1 - t q^m / [m]_q^2) = \sum_{s=0}^k (-1)^s H_{q,k}(\{2\}^s) t^s$.
- `Papers.arxiv_2511_18034.qInt_two_mul`, `Papers.arxiv_2511_18034.qInt_sq_sub_mul_qInt`,
  `Papers.arxiv_2511_18034.one_add_pow_mul_qInt_eq_sub`,
  `Papers.arxiv_2511_18034.prod_Icc_qInt_div_qBinom_eq`: characteristic-free and field $q$-integer
  and $q$-binomial identities.
- `Papers.arxiv_2511_18034.qHarmonicTwo_half_two_one`,
  `Papers.arxiv_2511_18034.qHarmonicTwo_half_two_two`: exact rational evaluation benchmarks.

## Source correspondence

- `qKLgf.tex`, lines 79–80 ($H_k(\{2\}^s)$), lines 120–122
  ($H_{q,k}(\{2\}^s)$), line 147 (step recurrence), and lines 129–133, 149, 165, 218–221, 231
  (elementary $q$-integer and $q$-binomial identities).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_18034

open Finset QAnalogue

section QMultipleHarmonic

variable {K : Type*} [Field K]

/-- The multiple harmonic $q$-sum
$H_{q,k}(\{2\}^s) = \sum_{1 \le j_1 < \dots < j_s \le k} \frac{q^{j_1 + \dots + j_s}}
{[j_1]_q^2 \cdots [j_s]_q^2}$ with $H_{q,k}(\{2\}^0) = 1$, defined over any field `K` via
$s$-element subsets of $\{1, \dots, k\}$. -/
def qHarmonicTwo (q : K) (k s : ℕ) : K :=
  ∑ S ∈ (Icc 1 k).powersetCard s, ∏ j ∈ S, q ^ j / qInt q j ^ 2

/-- Explicit unfolding of `Papers.arxiv_2511_18034.qHarmonicTwo`. -/
theorem qHarmonicTwo_def (q : K) (k s : ℕ) :
    qHarmonicTwo q k s =
      ∑ S ∈ (Icc 1 k).powersetCard s, ∏ j ∈ S, q ^ j / qInt q j ^ 2 := rfl

/-- Base case $H_{q,k}(\{2\}^0) = 1$ in any field `K`. -/
@[simp, grind =]
theorem qHarmonicTwo_zero_right (q : K) (k : ℕ) : qHarmonicTwo q k 0 = 1 := by
  simp [qHarmonicTwo_def]

/-- Boundary vanishing $H_{q,0}(\{2\}^{s+1}) = 0$ in any field `K`. -/
theorem qHarmonicTwo_zero_left_succ (q : K) (s : ℕ) : qHarmonicTwo q 0 (s + 1) = 0 := by
  have hcard : (Icc 1 0).card < s + 1 := by simp
  rw [qHarmonicTwo_def, powersetCard_eq_empty.mpr hcard, sum_empty]

/-- Vanishing $H_{q,k}(\{2\}^s) = 0$ whenever $k < s$. -/
@[simp, grind =]
theorem qHarmonicTwo_eq_zero_of_lt (q : K) {k s : ℕ} (h : k < s) :
    qHarmonicTwo q k s = 0 := by
  have hcard : (Icc 1 k).card < s := by simpa using h
  rw [qHarmonicTwo_def, powersetCard_eq_empty.mpr hcard, sum_empty]

/-- At $q = 0$ and depth $s + 1 \ge 1$, `Papers.arxiv_2511_18034.qHarmonicTwo` vanishes. -/
@[simp, grind =]
theorem qHarmonicTwo_zero_arg_succ (k s : ℕ) : qHarmonicTwo (0 : K) k (s + 1) = 0 := by
  rw [qHarmonicTwo_def]
  refine sum_eq_zero fun S hS ↦ ?_
  have hmem := mem_powersetCard.mp hS
  have hne : S.Nonempty := card_pos.mp (by rw [hmem.2]; exact Nat.succ_pos s)
  obtain ⟨j, hj⟩ := hne
  have hj1 : 1 ≤ j := (mem_Icc.mp (hmem.1 hj)).1
  refine prod_eq_zero hj ?_
  rw [zero_pow (by omega : j ≠ 0), zero_div]

/-- Ring homomorphisms between fields commute with `Papers.arxiv_2511_18034.qHarmonicTwo`. -/
theorem map_qHarmonicTwo {L : Type*} [Field L] (f : K →+* L) (q : K) (k s : ℕ) :
    f (qHarmonicTwo q k s) = qHarmonicTwo (f q) k s := by
  simp only [qHarmonicTwo_def, map_sum, map_prod, map_div₀, map_pow, map_qInt]

/-- Step recurrence for `Papers.arxiv_2511_18034.qHarmonicTwo`:
$H_{q, k+1}(\{2\}^{s+1}) - H_{q, k}(\{2\}^{s+1}) =
\frac{q^{k+1}}{[k+1]_q^2} H_{q, k}(\{2\}^s)$. -/
theorem qHarmonicTwo_succ_succ (q : K) (k s : ℕ) :
    qHarmonicTwo q (k + 1) (s + 1) - qHarmonicTwo q k (s + 1) =
      q ^ (k + 1) / qInt q (k + 1) ^ 2 * qHarmonicTwo q k s := by
  have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  have hnot : k + 1 ∉ Icc 1 k := by simp
  have hdisj : Disjoint ((Icc 1 k).powersetCard (s + 1))
      (((Icc 1 k).powersetCard s).image (insert (k + 1))) := by
    rw [disjoint_left]
    intro S hS1 hS2
    rw [mem_image] at hS2
    rcases hS2 with ⟨T, _, rfl⟩
    exact hnot ((mem_powersetCard.mp hS1).1 (mem_insert_self (k + 1) T))
  have hinj : Set.InjOn (insert (k + 1)) (((Icc 1 k).powersetCard s : Finset (Finset ℕ)) :
      Set (Finset ℕ)) := by
    intro A hA B hB hAB
    have hAn : k + 1 ∉ A := fun h ↦ hnot ((mem_powersetCard.mp hA).1 h)
    have hBn : k + 1 ∉ B := fun h ↦ hnot ((mem_powersetCard.mp hB).1 h)
    have he := congrArg (fun S ↦ S.erase (k + 1)) hAB
    simpa [erase_insert hAn, erase_insert hBn] using he
  rw [qHarmonicTwo_def, hIcc, powersetCard_succ_insert hnot, sum_union hdisj,
    sum_image hinj, ← qHarmonicTwo_def, add_sub_cancel_left, qHarmonicTwo_def, mul_sum]
  refine sum_congr rfl fun T hT ↦ ?_
  have hTn : k + 1 ∉ T := fun h ↦ hnot ((mem_powersetCard.mp hT).1 h)
  rw [prod_insert hTn]

/-- Additive step form of `Papers.arxiv_2511_18034.qHarmonicTwo_succ_succ`. -/
theorem qHarmonicTwo_succ_succ_eq_add (q : K) (k s : ℕ) :
    qHarmonicTwo q (k + 1) (s + 1) =
      qHarmonicTwo q k (s + 1) + q ^ (k + 1) / qInt q (k + 1) ^ 2 * qHarmonicTwo q k s :=
  eq_add_of_sub_eq' (qHarmonicTwo_succ_succ q k s)

/-- Equivalence of `Papers.arxiv_2511_18034.qHarmonicTwo` with the strictly increasing index
sum $\sum_{1 \le j_1 < \dots < j_s \le k} \frac{q^{j_1 + \dots + j_s}}
{[j_1]_q^2 \cdots [j_s]_q^2}$. -/
theorem qHarmonicTwo_eq_sum_strictMono (q : K) (k s : ℕ) :
    qHarmonicTwo q k s =
      ∑ j : {j : Fin s → Icc 1 k // StrictMono j},
        q ^ (∑ i, (j.1 i : ℕ)) / ∏ i, qInt q (j.1 i : ℕ) ^ 2 := by
  classical
  rw [qHarmonicTwo_def]
  have hterm : ∀ S ∈ (Icc 1 k).powersetCard s,
      (∏ j ∈ S, q ^ j / qInt q j ^ 2) =
        (∏ j ∈ S, q ^ j) / ∏ j ∈ S, qInt q j ^ 2 := fun S _ ↦
    Finset.prod_div_distrib (f := fun j ↦ q ^ j) (g := fun j ↦ qInt q j ^ 2)
  rw [sum_congr rfl hterm]
  let e : {j : Fin s → Icc 1 k // StrictMono j} ≃
      {S : Finset ℕ // S ∈ (Icc 1 k).powersetCard s} :=
    { toFun := fun j ↦
        ⟨univ.image (fun i ↦ (j.1 i : ℕ)), mem_powersetCard.mpr ⟨fun x hx ↦ by
          rcases mem_image.mp hx with ⟨i, _, rfl⟩
          exact (j.1 i).2, by
          rw [card_image_of_injective univ fun a b h ↦
            j.2.injective (Subtype.ext h), card_univ, Fintype.card_fin]⟩⟩
      invFun := fun S ↦
        ⟨fun i ↦ ⟨(S.1.orderEmbOfFin (mem_powersetCard.mp S.2).2) i,
            (mem_powersetCard.mp S.2).1
              (orderEmbOfFin_mem S.1 (mem_powersetCard.mp S.2).2 i)⟩,
          fun a b hab ↦ Subtype.mk_lt_mk.mpr
            ((S.1.orderEmbOfFin (mem_powersetCard.mp S.2).2).strictMono hab)⟩
      left_inv := fun j ↦ by
        apply Subtype.ext
        funext i
        apply Subtype.ext
        have hcard : (univ.image fun r : Fin s ↦ (j.1 r : ℕ)).card = s := by
          rw [card_image_of_injective univ fun a b h ↦ j.2.injective (Subtype.ext h),
            card_univ, Fintype.card_fin]
        have huniq := orderEmbOfFin_unique hcard
          (f := fun r : Fin s ↦ (j.1 r : ℕ))
          (fun r ↦ mem_image_of_mem _ (mem_univ r))
          (fun a b hab ↦ Subtype.mk_lt_mk.mp (j.2 hab))
        exact congrFun huniq.symm i
      right_inv := fun S ↦ by
        apply Subtype.ext
        have hcard := (mem_powersetCard.mp S.2).2
        ext x
        simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          exact orderEmbOfFin_mem S.1 hcard i
        · intro hx
          have hr : x ∈ Set.range (S.1.orderEmbOfFin hcard) := by
            rw [range_orderEmbOfFin]; exact hx
          rcases hr with ⟨i, hi⟩
          exact ⟨i, hi⟩ }
  refine (sum_coe_sort ((Icc 1 k).powersetCard s)
      fun S ↦ (∏ j ∈ S, q ^ j) / ∏ j ∈ S, qInt q j ^ 2).symm.trans
    (Fintype.sum_equiv e
      (fun j ↦ q ^ (∑ i, (j.1 i : ℕ)) / ∏ i, qInt q (j.1 i : ℕ) ^ 2)
      (fun S ↦ (∏ j ∈ S.1, q ^ j) / ∏ j ∈ S.1, qInt q j ^ 2) fun j ↦ ?_).symm
  have hinj : Function.Injective fun i : Fin s ↦ (j.1 i : ℕ) :=
    fun a b h ↦ j.2.injective (Subtype.ext h)
  change (q ^ ∑ i, (j.1 i : ℕ)) / ∏ i, qInt q (j.1 i : ℕ) ^ 2 =
    (∏ x ∈ univ.image (fun i : Fin s ↦ (j.1 i : ℕ)), q ^ x) /
      ∏ x ∈ univ.image (fun i : Fin s ↦ (j.1 i : ℕ)), qInt q x ^ 2
  rw [prod_image (fun a _ b _ h ↦ hinj h), prod_image (fun a _ b _ h ↦ hinj h),
    prod_pow_eq_pow_sum]

private lemma multipleHarmonic_replicate (k s : ℕ) (x : MultipleZeta.SignedIndex) :
    MultipleZeta.multipleHarmonic k (List.replicate s x) =
      ∑ m : {m : Fin s → Fin k // StrictAnti m},
        ∏ i : Fin s, x.sgn ^ ((m.1 i : ℕ) + 1) / (((m.1 i : ℕ) + 1 : ℝ) ^ x.abs) := by
  rw [MultipleZeta.multipleHarmonic_def]
  have hlen : (List.replicate s x).length = s := List.length_replicate
  let fc : Fin (List.replicate s x).length ≃ Fin s := finCongr hlen
  let e : {m : Fin (List.replicate s x).length → Fin k // StrictAnti m} ≃
      {m : Fin s → Fin k // StrictAnti m} :=
    { toFun := fun m ↦
        ⟨fun i ↦ m.1 (fc.symm i), fun a b hab ↦ m.2 (show fc.symm a < fc.symm b from hab)⟩
      invFun := fun m ↦
        ⟨fun i ↦ m.1 (fc i), fun a b hab ↦ m.2 (show fc a < fc b from hab)⟩
      left_inv := fun m ↦ Subtype.ext (funext fun i ↦ by simp)
      right_inv := fun m ↦ Subtype.ext (funext fun i ↦ by simp) }
  refine Fintype.sum_equiv e _ _ fun m ↦ ?_
  dsimp only [e]
  refine Fintype.prod_equiv fc
    (fun i ↦ (List.replicate s x)[i].sgn ^ ((m.1 i : ℕ) + 1) /
      (((m.1 i : ℕ) + 1 : ℝ) ^ (List.replicate s x)[i].abs))
    (fun i ↦ x.sgn ^ ((m.1 (fc.symm i) : ℕ) + 1) /
      (((m.1 (fc.symm i) : ℕ) + 1 : ℝ) ^ x.abs))
    fun i ↦ ?_
  simp only [Equiv.symm_apply_apply, Fin.getElem_fin, List.getElem_replicate]

/-- At $q = 1$ over $\mathbb{R}$, `Papers.arxiv_2511_18034.qHarmonicTwo 1 k s` agrees with
`MultipleZeta.multipleHarmonic` on `List.replicate s (SignedIndex.ofPos 2)`. -/
theorem qHarmonicTwo_one_eq_multipleHarmonic (k s : ℕ) :
    qHarmonicTwo (1 : ℝ) k s =
      MultipleZeta.multipleHarmonic k
        (List.replicate s (MultipleZeta.SignedIndex.ofPos (by decide : 1 ≤ 2))) := by
  rw [qHarmonicTwo_eq_sum_strictMono, multipleHarmonic_replicate]
  let e : {j : Fin s → Icc 1 k // StrictMono j} ≃ {m : Fin s → Fin k // StrictAnti m} :=
    { toFun := fun j ↦
        ⟨fun i ↦ ⟨(j.1 (Fin.rev i) : ℕ) - 1, by
            have hb := mem_Icc.mp (j.1 (Fin.rev i)).2
            omega⟩,
          fun a b hab ↦ by
            have hrev : Fin.rev b < Fin.rev a := Fin.rev_lt_rev.mpr hab
            have hlt : (j.1 (Fin.rev b) : ℕ) < (j.1 (Fin.rev a) : ℕ) :=
              Subtype.mk_lt_mk.mp (j.2 hrev)
            have hb1 : 1 ≤ (j.1 (Fin.rev b) : ℕ) := (mem_Icc.mp (j.1 (Fin.rev b)).2).1
            exact Fin.mk_lt_mk.mpr (by omega)⟩
      invFun := fun m ↦
        ⟨fun i ↦ ⟨(m.1 (Fin.rev i) : ℕ) + 1, mem_Icc.mpr
            ⟨Nat.succ_pos _, (m.1 (Fin.rev i)).2⟩⟩,
          fun a b hab ↦ by
            have hrev : Fin.rev b < Fin.rev a := Fin.rev_lt_rev.mpr hab
            have hlt : (m.1 (Fin.rev a) : ℕ) < (m.1 (Fin.rev b) : ℕ) := m.2 hrev
            exact Subtype.mk_lt_mk.mpr (Nat.add_lt_add_right hlt 1)⟩
      left_inv := fun j ↦ Subtype.ext (funext fun i ↦ Subtype.ext (by
        simp only [Fin.rev_rev]
        exact Nat.sub_add_cancel (mem_Icc.mp (j.1 i).2).1))
      right_inv := fun m ↦ Subtype.ext (funext fun i ↦ Fin.ext (by
        simp only [Fin.rev_rev, Nat.add_sub_cancel])) }
  refine Fintype.sum_equiv e _ _ fun j ↦ ?_
  rw [one_pow, one_div]
  have hprod : (∏ i : Fin s, qInt (1 : ℝ) (j.1 i : ℕ) ^ 2)⁻¹ =
      ∏ i : Fin s, 1 / (((j.1 i : ℕ) : ℝ) ^ 2) := by
    rw [← prod_inv_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [qInt_one_left, one_div]
  rw [hprod]
  refine (Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ ?_).symm
  rw [MultipleZeta.SignedIndex.ofPos_sgn, MultipleZeta.SignedIndex.ofPos_abs, one_pow]
  have hb : 1 ≤ (j.1 (Fin.rev i) : ℕ) := (mem_Icc.mp (j.1 (Fin.rev i)).2).1
  have hcast : (((j.1 (Fin.rev i) : ℕ) - 1 : ℕ) + 1 : ℝ) = ((j.1 (Fin.rev i) : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hb
  change 1 / ((((j.1 (Fin.rev i) : ℕ) - 1 : ℕ) + 1 : ℝ) ^ 2) =
    1 / (((j.1 (Fin.rev i) : ℕ) : ℝ) ^ 2)
  rw [hcast]

/-- Generating polynomial identity for `Papers.arxiv_2511_18034.qHarmonicTwo`:
$\prod_{m = 1}^k \left(1 - t \frac{q^m}{[m]_q^2}\right) =
\sum_{s = 0}^k (-1)^s H_{q,k}(\{2\}^s) t^s$. -/
theorem prod_one_sub_mul_qInt_sq (q t : K) (k : ℕ) :
    ∏ m ∈ Icc 1 k, (1 - t * q ^ m / qInt q m ^ 2) =
      ∑ s ∈ range (k + 1), (-1 : K) ^ s * qHarmonicTwo q k s * t ^ s := by
  classical
  have hsub := Finset.prod_sub (fun _ ↦ (1 : K)) (fun m ↦ t * q ^ m / qInt q m ^ 2) (Icc 1 k)
  have hcongr : (∏ m ∈ Icc 1 k, (1 - t * q ^ m / qInt q m ^ 2)) =
      ∑ S ∈ (Icc 1 k).powerset, (-1 : K) ^ S.card * ∏ m ∈ S, (t * q ^ m / qInt q m ^ 2) := by
    refine hsub.trans (sum_congr rfl fun S _ ↦ ?_)
    simp [prod_const_one]
  have hcard : (Icc 1 k).card = k := by simp
  rw [hcongr, powerset_card_biUnion, sum_biUnion, hcard]
  · refine sum_congr rfl fun s _ ↦ ?_
    rw [qHarmonicTwo_def, mul_sum, sum_mul]
    refine sum_congr rfl fun S hS ↦ ?_
    have hScard : S.card = s := (mem_powersetCard.mp hS).2
    have hprod : (∏ m ∈ S, (t * q ^ m / qInt q m ^ 2)) =
        t ^ s * ∏ m ∈ S, (q ^ m / qInt q m ^ 2) := by
      calc ∏ m ∈ S, (t * q ^ m / qInt q m ^ 2)
          = ∏ m ∈ S, (t * (q ^ m / qInt q m ^ 2)) :=
            prod_congr rfl fun m _ ↦ mul_div_assoc t (q ^ m) (qInt q m ^ 2)
        _ = (∏ _m ∈ S, t) * ∏ m ∈ S, (q ^ m / qInt q m ^ 2) := prod_mul_distrib
        _ = t ^ s * ∏ m ∈ S, (q ^ m / qInt q m ^ 2) := by rw [prod_const, hScard]
    rw [hScard, hprod]
    ring
  · intro i _ j _ hij
    exact disjoint_powersetCard_of_ne hij (Icc 1 k) (Icc 1 k)

/-- Polynomial specialization at $t = x^2$ of
`Papers.arxiv_2511_18034.prod_one_sub_mul_qInt_sq`:
$\prod_{m = 1}^k \left(1 - \frac{x^2 q^m}{[m]_q^2}\right) =
\sum_{s = 0}^k (-1)^s H_{q,k}(\{2\}^s) x^{2s}$. -/
theorem prod_one_sub_sq_mul_qInt_sq (q x : K) (k : ℕ) :
    ∏ m ∈ Icc 1 k, (1 - x ^ 2 * q ^ m / qInt q m ^ 2) =
      ∑ s ∈ range (k + 1), (-1 : K) ^ s * qHarmonicTwo q k s * x ^ (2 * s) := by
  have h := prod_one_sub_mul_qInt_sq q (x ^ 2) k
  refine h.trans (sum_congr rfl fun s _ ↦ ?_)
  rw [← pow_mul, mul_comm 2 s]

end QMultipleHarmonic

section ElementaryQIdentities

open Polynomial

private lemma qInt_mul_pow_comm' {A : Type*} [Semiring A] (q : A) (m r : ℕ) :
    qInt q m * q ^ r = q ^ r * qInt q m := by
  induction m with
  | zero => simp
  | succ m ih => rw [qInt_succ, add_mul, mul_add, ih, ← pow_add, ← pow_add, add_comm m r]

/-- Doubling identity $[2n]_q = (1 + q^n) [n]_q$ in any semiring `A`. -/
theorem qInt_two_mul {A : Type*} [Semiring A] (q : A) (n : ℕ) :
    qInt q (2 * n) = (1 + q ^ n) * qInt q n := by
  rw [mul_comm 2 n, qInt_mul, qInt_succ, qInt_one_right, pow_one, mul_add, mul_one,
    qInt_mul_pow_comm', add_mul, one_mul]

/-- Core $q$-integer identity $q^{n - k} [k]_q^2 + [n + k]_q [n - k]_q = [n]_q^2$ for $k \le n$ in
any commutative ring `R`. -/
theorem qInt_sq_sub_mul_qInt {R : Type*} [CommRing R] (q : R) {n k : ℕ} (hkn : k ≤ n) :
    q ^ (n - k) * qInt q k ^ 2 + qInt q (n + k) * qInt q (n - k) = qInt q n ^ 2 := by
  have hpoly :
      (Polynomial.X : ℤ[X]) ^ (n - k) * qInt (Polynomial.X : ℤ[X]) k ^ 2 +
          qInt (Polynomial.X : ℤ[X]) (n + k) * qInt (Polynomial.X : ℤ[X]) (n - k) =
        qInt (Polynomial.X : ℤ[X]) n ^ 2 := by
    have h1x : (1 : ℤ[X]) - Polynomial.X ≠ 0 := by
      intro h
      have he := congrArg (eval 0) h
      simp at he
    have hreg : ((1 : ℤ[X]) - Polynomial.X) ^ 2 ≠ 0 := pow_ne_zero 2 h1x
    apply mul_left_cancel₀ hreg
    have hexp1 : (n - k) + k = n := Nat.sub_add_cancel hkn
    have hexp2 : (n - k) + 2 * k = n + k := by omega
    have hexp3 : (n + k) + (n - k) = 2 * n := by omega
    calc
      ((1 : ℤ[X]) - Polynomial.X) ^ 2 *
          (Polynomial.X ^ (n - k) * qInt (Polynomial.X : ℤ[X]) k ^ 2 +
            qInt (Polynomial.X : ℤ[X]) (n + k) * qInt (Polynomial.X : ℤ[X]) (n - k))
          = Polynomial.X ^ (n - k) * (((1 : ℤ[X]) - Polynomial.X) *
                qInt (Polynomial.X : ℤ[X]) k) ^ 2 +
              (((1 : ℤ[X]) - Polynomial.X) * qInt (Polynomial.X : ℤ[X]) (n + k)) *
                (((1 : ℤ[X]) - Polynomial.X) * qInt (Polynomial.X : ℤ[X]) (n - k)) := by ring
      _ = Polynomial.X ^ (n - k) * ((1 : ℤ[X]) - Polynomial.X ^ k) ^ 2 +
            ((1 : ℤ[X]) - Polynomial.X ^ (n + k)) * ((1 : ℤ[X]) - Polynomial.X ^ (n - k)) := by
          rw [one_sub_mul_qInt, one_sub_mul_qInt, one_sub_mul_qInt]
      _ = Polynomial.X ^ (n - k) - 2 * Polynomial.X ^ ((n - k) + k) +
            Polynomial.X ^ ((n - k) + 2 * k) + 1 - Polynomial.X ^ (n - k) -
            Polynomial.X ^ (n + k) + Polynomial.X ^ ((n + k) + (n - k)) := by
          rw [pow_add, pow_add, pow_add, show (2 : ℕ) * k = k + k by omega, pow_add]; ring
      _ = 1 - 2 * Polynomial.X ^ n + Polynomial.X ^ (n + n) := by
          rw [hexp1, hexp2, hexp3, two_mul]; ring
      _ = ((1 : ℤ[X]) - Polynomial.X ^ n) ^ 2 := by
          rw [pow_add]; ring
      _ = (((1 : ℤ[X]) - Polynomial.X) * qInt (Polynomial.X : ℤ[X]) n) ^ 2 := by
          rw [one_sub_mul_qInt]
      _ = ((1 : ℤ[X]) - Polynomial.X) ^ 2 * qInt (Polynomial.X : ℤ[X]) n ^ 2 := by ring
  have hev := congrArg (aeval q) hpoly
  simpa only [map_add, map_mul, map_pow, aeval_X, ← polyQInt_def, aeval_polyQInt] using hev

/-- Outer telescoping $q$-integer identity:
$(1 + q^n) q^{n k} [k]_q = q^{n k} [n + k]_q - q^{(n + 1) k} [n - k]_q$ for $k \le n$ in any
commutative ring `R`. -/
theorem one_add_pow_mul_qInt_eq_sub {R : Type*} [CommRing R] (q : R) {n k : ℕ} (hkn : k ≤ n) :
    (1 + q ^ n) * q ^ (n * k) * qInt q k =
      q ^ (n * k) * qInt q (n + k) - q ^ ((n + 1) * k) * qInt q (n - k) := by
  have hpoly :
      (1 + (Polynomial.X : ℤ[X]) ^ n) * Polynomial.X ^ (n * k) * qInt (Polynomial.X : ℤ[X]) k =
        Polynomial.X ^ (n * k) * qInt (Polynomial.X : ℤ[X]) (n + k) -
          Polynomial.X ^ ((n + 1) * k) * qInt (Polynomial.X : ℤ[X]) (n - k) := by
    have hreg : (1 : ℤ[X]) - Polynomial.X ≠ 0 := by
      intro h
      have he := congrArg (eval 0) h
      simp at he
    apply mul_left_cancel₀ hreg
    have hexp1 : (n + 1) * k = n * k + k := by ring
    have hexp2 : (n + 1) * k + (n - k) = n * k + n := by omega
    calc
      ((1 : ℤ[X]) - Polynomial.X) *
          ((1 + Polynomial.X ^ n) * Polynomial.X ^ (n * k) * qInt (Polynomial.X : ℤ[X]) k)
          = (1 + Polynomial.X ^ n) * Polynomial.X ^ (n * k) *
              (((1 : ℤ[X]) - Polynomial.X) * qInt (Polynomial.X : ℤ[X]) k) := by ring
      _ = (1 + Polynomial.X ^ n) * Polynomial.X ^ (n * k) * ((1 : ℤ[X]) - Polynomial.X ^ k) := by
          rw [one_sub_mul_qInt]
      _ = Polynomial.X ^ (n * k) + Polynomial.X ^ (n * k + n) -
            Polynomial.X ^ (n * k + k) - Polynomial.X ^ (n * k + (n + k)) := by
          rw [pow_add, pow_add, pow_add]; ring
      _ = Polynomial.X ^ (n * k) * ((1 : ℤ[X]) - Polynomial.X ^ (n + k)) -
            Polynomial.X ^ ((n + 1) * k) * ((1 : ℤ[X]) - Polynomial.X ^ (n - k)) := by
          rw [mul_sub, mul_one, mul_sub, mul_one, ← pow_add, ← pow_add, hexp2, hexp1]
          ring
      _ = Polynomial.X ^ (n * k) *
              (((1 : ℤ[X]) - Polynomial.X) * qInt (Polynomial.X : ℤ[X]) (n + k)) -
            Polynomial.X ^ ((n + 1) * k) *
              (((1 : ℤ[X]) - Polynomial.X) * qInt (Polynomial.X : ℤ[X]) (n - k)) := by
          rw [one_sub_mul_qInt, one_sub_mul_qInt]
      _ = ((1 : ℤ[X]) - Polynomial.X) *
            (Polynomial.X ^ (n * k) * qInt (Polynomial.X : ℤ[X]) (n + k) -
              Polynomial.X ^ ((n + 1) * k) * qInt (Polynomial.X : ℤ[X]) (n - k)) := by ring
  have hev := congrArg (aeval q) hpoly
  simpa only [map_sub, map_add, map_mul, map_pow, map_one, aeval_X, ← polyQInt_def,
    aeval_polyQInt] using hev

/-- Product identity for $[n]_q!$ over shifted interval $\prod_{j = a + 1}^b [j]_q$. -/
theorem prod_Icc_succ_qInt_mul_qFactorial {A : Type*} [CommSemiring A] (q : A) {a b : ℕ}
    (hab : a ≤ b) :
    qFactorial q a * ∏ j ∈ Icc (a + 1) b, qInt q j = qFactorial q b := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      rw [prod_Icc_succ_top (by omega : a + 1 ≤ b + 1), ← mul_assoc, ih hab', qFactorial_succ]

/-- Central $q$-binomial identity $\binom{2k}{k}_q ([k]_q!)^2 = [2k]_q!$ in any commutative
semiring `A`. -/
theorem qBinom_two_mul_self_mul_qFactorial_sq {A : Type*} [CommSemiring A] (q : A) (k : ℕ) :
    qBinom q (2 * k) k * qFactorial q k ^ 2 = qFactorial q (2 * k) := by
  simpa only [sq, two_mul, Nat.add_sub_cancel, mul_assoc] using
    qBinom_mul_qFactorial q (by omega : k ≤ 2 * k)

/-- Combined $q$-binomial product identity
$\binom{N}{k}_q \binom{N+k}{k}_q ([k]_q!)^2 = \prod_{j = N - k + 1}^{N + k} [j]_q$ for
$k \le N$ whenever $[N]_q! \ne 0$, over an integral domain `R`. -/
theorem qBinom_mul_qBinom_add_mul_qFactorial_sq {R : Type*} [CommRing R] [IsDomain R] (q : R)
    {N k : ℕ} (hkN : k ≤ N) (hN : qFactorial q N ≠ 0) :
    qBinom q N k * qBinom q (N + k) k * qFactorial q k ^ 2 =
      ∏ j ∈ Icc (N - k + 1) (N + k), qInt q j := by
  apply mul_right_cancel₀ hN
  calc
    qBinom q N k * qBinom q (N + k) k * qFactorial q k ^ 2 * qFactorial q N
        = qBinom q N k * qFactorial q k *
            (qBinom q (N + k) k * (qFactorial q k * qFactorial q ((N + k) - k))) := by
          rw [Nat.add_sub_cancel]; ring
    _ = qBinom q N k * qFactorial q k * qFactorial q (N + k) := by
          rw [qBinom_mul_qFactorial q (by omega : k ≤ N + k)]
    _ = qBinom q N k * qFactorial q k *
          (qFactorial q (N - k) * ∏ j ∈ Icc (N - k + 1) (N + k), qInt q j) := by
          rw [prod_Icc_succ_qInt_mul_qFactorial q (by omega : N - k ≤ N + k)]
    _ = (qBinom q N k * (qFactorial q k * qFactorial q (N - k))) *
          ∏ j ∈ Icc (N - k + 1) (N + k), qInt q j := by ring
    _ = (∏ j ∈ Icc (N - k + 1) (N + k), qInt q j) * qFactorial q N := by
          rw [qBinom_mul_qFactorial q hkN, mul_comm]

/-- Field quotient form of `Papers.arxiv_2511_18034.qBinom_mul_qBinom_add_mul_qFactorial_sq`. -/
theorem prod_Icc_qInt_div_qBinom_eq {K : Type*} [Field K] (q : K) {N k : ℕ} (hkN : k ≤ N)
    (hN : qFactorial q N ≠ 0) (hb1 : qBinom q N k ≠ 0) (hb2 : qBinom q (N + k) k ≠ 0) :
    qFactorial q (2 * k) / (qBinom q (2 * k) k * ∏ j ∈ Icc (N - k + 1) (N + k), qInt q j) =
      1 / (qBinom q N k * qBinom q (N + k) k) := by
  have h2k : qFactorial q (2 * k) = qBinom q (2 * k) k * qFactorial q k ^ 2 :=
    (qBinom_two_mul_self_mul_qFactorial_sq q k).symm
  have hprod : ∏ j ∈ Icc (N - k + 1) (N + k), qInt q j =
      qBinom q N k * qBinom q (N + k) k * qFactorial q k ^ 2 :=
    (qBinom_mul_qBinom_add_mul_qFactorial_sq q hkN hN).symm
  have hk0 : qFactorial q k ≠ 0 := by
    intro h0
    have := qBinom_mul_qFactorial q hkN
    rw [h0, zero_mul, mul_zero] at this
    exact hN this.symm
  have h2k_b : qBinom q (2 * k) k ≠ 0 := by
    intro h0
    have h1 := prod_Icc_succ_qInt_mul_qFactorial q (by omega : 2 * k ≤ N + k)
    have h2 : qFactorial q (2 * k) ≠ 0 := by
      have hk1 : qFactorial q (N - k) ≠ 0 := by
        intro h0'
        have := qBinom_mul_qFactorial q hkN
        rw [h0', mul_zero, mul_zero] at this
        exact hN this.symm
      have hprod_ne : (∏ j ∈ Icc (N - k + 1) (N + k), qInt q j) ≠ 0 := by
        rw [hprod]
        exact mul_ne_zero (mul_ne_zero hb1 hb2) (pow_ne_zero 2 hk0)
      have hfac_Nk_ne : qFactorial q (N + k) ≠ 0 := by
        rw [← prod_Icc_succ_qInt_mul_qFactorial q (by omega : N - k ≤ N + k)]
        exact mul_ne_zero hk1 hprod_ne
      intro h20
      rw [h20, zero_mul] at h1
      exact hfac_Nk_ne h1.symm
    rw [h0, zero_mul] at h2k
    exact h2 h2k
  rw [h2k, hprod]
  field_simp [hk0, hb1, hb2, h2k_b]

end ElementaryQIdentities

section Witnesses

/-- Concrete evaluation benchmark $H_{1/2, 2}(\{2\}^1) = 11 / 18$. -/
theorem qHarmonicTwo_half_two_one : qHarmonicTwo (1 / 2 : ℚ) 2 1 = 11 / 18 := by
  rw [qHarmonicTwo_def]
  have hpc : (Icc 1 2).powersetCard 1 = {{1}, {2}} := by decide
  rw [hpc, sum_pair (by decide)]
  simp only [prod_singleton, pow_one, qInt_one_right, one_pow, div_one]
  norm_num [qInt_succ]

/-- Concrete evaluation benchmark $H_{1/2, 2}(\{2\}^2) = 1 / 18$. -/
theorem qHarmonicTwo_half_two_two : qHarmonicTwo (1 / 2 : ℚ) 2 2 = 1 / 18 := by
  rw [qHarmonicTwo_def]
  have hpc : (Icc 1 2).powersetCard 2 = {{1, 2}} := by decide
  rw [hpc, sum_singleton, prod_pair (by decide)]
  norm_num [qInt_succ]

end Witnesses

end Papers.arxiv_2511_18034
