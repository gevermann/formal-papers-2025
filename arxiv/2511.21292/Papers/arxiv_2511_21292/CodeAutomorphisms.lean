module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xubin Hu, Liming Ma, "The automorphism
   groups of a maximal function field with the second largest genus and its algebraic geometry
   codes", arXiv:2511.21292 (v1), https://arxiv.org/abs/2511.21292. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2511_21292.CodeAutomorphismsLow
public import Papers.arxiv_2511_21292.CodeComparison
public import Papers.arxiv_2511_21292.CodeRigidity

import Mathlib.Data.Fintype.Perm
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Algebra.CharP.Lemmas

/-!
# Mid-Range Automorphism Groups and Complete Classification for Abdón–Torres Codes

Formalizes Theorem 5.8 and the complete parameter-range classification of
`Aut(C_m)` across all `m : ℕ` for one-point algebraic geometry codes `C_m = C(D, m P_∞)` on the
Abdón–Torres function field `Y_2 / 𝔽_{q^2}` (`q = 2^n ≥ 4`), unconditionally under standard Lean
axioms (using Wesemeyer's theorem in `abdonTorresCode_permutationAutEquiv_aut_easy` from
`CodeAutomorphismsLow`):

1. **Mid-range automorphism theorem (`abdonTorresCode_permutationAutEquiv_aut_mid`)**: for
   `2^n + 1 ≤ m ≤ ((2^n)^3 - 3 * 2^n - 2) / 2`, `TauCeti.permutationAut (C_m) ≃* (F ≃ₐ[k] F)`
   directly under standard Lean axioms via fiber principality (`Lemma 5.6`), rational Reed–Solomon
   code rigidity, Lagrange interpolation, and conformal rigidity (`Lemma 5.7`).
2. **Repaired combined automorphism range (`abdonTorresCode_permutationAutEquiv_aut`)**: by
   duality `C_m^⊥ = C_{M - m}`, `Aut(C_m) ≃* (F ≃ₐ[k] F)` holds across
   `2^n + 1 ≤ m ≤ ((2^n)^3 + (2^n)^2 - 4 * 2^n - 6) / 2` under standard Lean axioms.
3. **Disproof of the printed combined upper bound (`L1225`)**: at
   `m₀ = ((2^n)^3 + (2^n)^2 - 4 * 2^n - 2) / 2`, `Aut(C_{m₀})` is the block-affine wreath product
   `(k → Perm (Fin (2^(n-1)))) ⋊ AffinePerm1 k`, which strictly exceeds `|Aut(F / k)|`
   (`not_nonempty_abdonTorresCode_permutationAutEquiv_L1225` and the explicit `𝔽_{16}` witness
   `exists_abdonTorresCode_counterexample_L1225` with `|Aut(C_31)| = 15728640 > 160`).
4. **Complete classification (`abdonTorresCode_permutationAut_classification`)**: mutually exclusive
   and exhaustive trichotomy across all `m : ℕ`.

## Main declarations

- `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.abdonTorresCode_permutationAutEquiv_aut_mid`:
  Theorem `\label{thm:5.8}` (under standard Lean axioms).
- `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.abdonTorresCode_permutationAutEquiv_aut`:
  repaired combined `Aut(C_m) ≃* (F ≃ₐ[k] F)` theorem (under standard Lean axioms).
- `IsAbdonTorresCoordinates.not_nonempty_abdonTorresCode_permutationAutEquiv_L1225`,
  `Papers.arxiv_2511_21292.exists_abdonTorresCode_counterexample_L1225`: disproof and `𝔽_{16}`
  counterexample to the printed `L1225` upper bound `(q^3 + q^2 - 4q - 2) / 2`.
- `IsAbdonTorresCoordinates.abdonTorresCode_permutationAut_classification`: complete disjoint
  classification of `Aut(C_m)` across all `m : ℕ`.

## Source correspondence

- `Automorphism_group_of_Abdon-Torres_curve.tex`
  (`arXiv:2511.21292v1`): Section 5, Theorem `\label{thm:5.8}` (`L1119–1223`) and combined
  summary (`L1225`).

## Formalization Notes

- Proof of Theorem `\label{thm:5.8}` (`L1134, L1137`): swaps dummy indices `(i, j)` in `P'_{i,j}`
  and `y'_{i,j}`.
- Proof of Theorem `\label{thm:5.8}` (`L1159, L1184`): assumes `|I| = ⌊(m - q - 1)/(q/2)⌋ > 0`,
  which fails when `q + 1 ≤ m ≤ q + q/2`; the formalization uses a unified one-swap argument
  valid for all `|I| ≥ 0`.
- Proof of Theorem `\label{thm:5.8}` (`L1189`): writes `q^3 + 2q^2 - 8q - 8` instead of
  `q^3 - 5q - 4` (for `m ≤ (q^3 - 3q - 2)/2`), and `L1210` prints `y_j` for `y_{j,ℓ}`.
- Combined upper bound (`L1225`): prints `(q^3 + q^2 - 4q - 2) / 2` instead of
  `(q^3 + q^2 - 4q - 6) / 2`; at `m₀ = (q^3 + q^2 - 4q - 2) / 2`, `Aut(C_{m₀})` is the strictly
  larger wreath product `Aff₁(𝔽_{q^2}) ⋊ (S_{q/2})^{q^2}` (disproved in general and over `𝔽_{16}`
  where `m₀ = 31`, `15728640 ≠ 160`).
-/

public section

namespace Papers.arxiv_2511_21292

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField WithZero

section LocalHelpers

private lemma natDegree_sum_le_of_forall_le {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) {d : ℕ} (hf : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (natDegree_add_le _ _).trans (max_le (hf i (Finset.mem_insert_self i s))
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

private lemma sq_le_two_pow_of_four_le {k : ℕ} (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction r with
  | zero => norm_num
  | succ r ih =>
      have h4 : 4 ≤ r + 4 := by omega
      have ih' : (r + 4) ^ 2 ≤ 2 ^ (r + 4) := ih h4
      have h1 : 2 * (r + 4) + 1 ≤ (r + 4) ^ 2 := by nlinarith
      calc (r + 1 + 4) ^ 2 = (r + 4) ^ 2 + (2 * (r + 4) + 1) := by ring
        _ ≤ (r + 4) ^ 2 + (r + 4) ^ 2 := add_le_add_right h1 _
        _ ≤ 2 ^ (r + 4) + 2 ^ (r + 4) := add_le_add ih' ih'
        _ = 2 ^ (r + 1 + 4) := by rw [show r + 1 + 4 = (r + 4) + 1 by omega, pow_succ]; ring

private lemma coe_sum_integers {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    (Q : TauCeti.Place k F) (s : Finset ι) (f : ι → Q.integers) :
    ((∑ i ∈ s, f i : Q.integers) : F) = ∑ i ∈ s, (f i : F) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact congrArg (_ + ·) ih

end LocalHelpers

namespace IsAbdonTorresCoordinates

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {n : ℕ} {x y : F} (h : IsAbdonTorresCoordinates k n x y)
include h

section MidHelpers

private lemma aeval_mem_integers {Q : Place k F} (hQ : Q ≠ h.inftyPlace) (p : k[X]) :
    Polynomial.aeval x p ∈ Q.integers := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le le_rfl)]
  exact sum_mem fun i _ ↦ by
    rw [Algebra.smul_def]
    exact mul_mem (Q.algebraMap_mem_integers _) (pow_mem (h.x_mem_integers_of_ne_inftyPlace hQ) i)

private lemma aeval_mem_rr {D : ℕ} {p : k[X]} (hp : p.natDegree ≤ D) :
    Polynomial.aeval x p ∈
      riemannRochSpace (((D * 2 ^ (n - 1) : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  have hx0 : x ∈ riemannRochSpace
      (((2 ^ (n - 1) : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
    simpa using h.x_sub_C_mem_rr 0
  have hpow : ∀ j : ℕ, x ^ j ∈ riemannRochSpace
      (((j * 2 ^ (n - 1) : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := fun j ↦ by
    induction j with
    | zero => simp only [pow_zero, zero_mul, Nat.cast_zero, zero_smul]
              exact one_mem_riemannRochSpace_iff.mpr le_rfl
    | succ j ih => rw [pow_succ, Nat.succ_mul]; exact h.riemannRochSpace_mul_mem ih hx0
  exact Submodule.smul_mem _ (p.coeff i)
    (h.riemannRochSpace_zsmul_mono
      (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (hpow i))

private lemma evalAtRational_aeval_x [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2) {a b : k}
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)) (p : k[X])
    (hmem : Polynomial.aeval x p ∈ (h.affinePlace hb).integers) :
    (h.affinePlace hb).evalAtRational (h.degree_affinePlace hk hb)
        ⟨Polynomial.aeval x p, hmem⟩ = p.eval a := by
  set P := h.affinePlace hb
  have hxP := h.x_mem_integers_of_ne_inftyPlace (h.affinePlace_ne_inftyPlace hb)
  have hsub : (⟨Polynomial.aeval x p, hmem⟩ : P.integers) =
      Polynomial.aeval (⟨x, hxP⟩ : P.integers) p := by
    apply Subtype.ext; exact (P.coe_aeval_integers p ⟨x, hxP⟩).symm
  rw [hsub, ← Polynomial.aeval_algHom_apply (P.evalAtRational (h.degree_affinePlace hk hb)),
    h.evalAtRational_affinePlace_x hk hb, Polynomial.coe_aeval_eq_eval]

private lemma eq_zero_of_mem_rr_of_card_zeros_gt {m : ℕ} {w : F}
    (hw : w ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace))
    {S : Finset (Place k F)} (hcard : m < S.card)
    (hS : ∀ Q ∈ S, Q.degree = 1 ∧ Q ≠ h.inftyPlace ∧ Q.valuation w < 1) : w = 0 := by
  classical
  by_contra hw0
  set u : Fˣ := Units.mk0 w hw0
  set D : Divisor k F :=
    Divisor.principal h.isFunctionField u + (m : ℤ) • WeilDivisor.ofPoint h.inftyPlace
  have hle : ∑ Q ∈ S, WeilDivisor.ofPoint Q ≤ D := by
    rw [WeilDivisor.le_iff]; intro R
    change (∑ Q ∈ S, WeilDivisor.ofPoint Q) R ≤ D.coeff R
    rw [Finsupp.finsetSum_apply]
    change (∑ Q ∈ S, (WeilDivisor.ofPoint Q).coeff R) ≤ D.coeff R
    by_cases hRS : R ∈ S
    · rw [Finset.sum_eq_single R (fun Q _ hQR ↦ WeilDivisor.coeff_ofPoint_of_ne hQR.symm)
          (fun hn ↦ absurd hRS hn), WeilDivisor.coeff_ofPoint_self R]
      rw [WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne (hS R hRS).2.1, mul_zero, add_zero]
      exact (R.valuation_lt_one_iff_ord_pos hw0).mp (hS R hRS).2.2
    · rw [Finset.sum_eq_zero fun Q hQ ↦ show (WeilDivisor.ofPoint Q).coeff R = 0 from
        WeilDivisor.coeff_ofPoint_of_ne fun heq ↦ hRS (heq.symm ▸ hQ)]
      exact WeilDivisor.coeff_nonneg ((mem_riemannRochSpace_units_iff h.isFunctionField).mp hw) R
  have hdeg_nn : 0 ≤ Divisor.degree (D - ∑ Q ∈ S, WeilDivisor.ofPoint Q) :=
    Divisor.degree_nonneg (sub_nonneg.mpr hle)
  have hdeg_D : Divisor.degree D = (m : ℤ) := by
    rw [Divisor.degree_add, Divisor.degree_principal, zero_add, Divisor.degree_zsmul,
      Divisor.degree_ofPoint, h.degree_inftyPlace, Nat.cast_one, mul_one]
  have hdeg_S : Divisor.degree (∑ Q ∈ S, WeilDivisor.ofPoint Q) = (S.card : ℤ) := by
    rw [map_sum, Finset.sum_congr rfl fun Q hQ ↦ by
        rw [Divisor.degree_ofPoint, (hS Q hQ).1, Nat.cast_one],
      Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Divisor.degree_sub, hdeg_D, hdeg_S] at hdeg_nn; omega

private lemma two_mul_genus_add_two_lt_card [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2)
    {ι : Type*} [Fintype ι] {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q) :
    2 * genus k F + 2 < Fintype.card ι := by
  set A := 2 ^ (n - 1)
  have hA2 : 2 ≤ A := two_le_two_pow_pred h.two_le
  have h2n : 2 ^ n = 2 * A := h.two_pow_eq_two_mul
  have hcard : Fintype.card ι = 4 * A ^ 3 := by
    rw [h.card_enum_eq hk hPinj hP hPne hPsurj, h2n, show (2 * A) ^ 3 = 2 * (4 * A ^ 3) by ring,
      Nat.mul_div_right _ (by decide)]
  have hgen : genus k F = A * (A - 1) := by
    rw [h.genus_eq, h2n, show 2 * A * (2 * A - 2) = 4 * (A * (A - 1)) by
      zify [show 1 ≤ A by omega, show 2 ≤ 2 * A by omega]; ring,
      Nat.mul_div_right _ (by decide)]
  rw [hcard, hgen]
  have hle : 2 * (A * (A - 1)) ≤ 2 * A ^ 2 :=
    Nat.mul_le_mul_left 2 ((Nat.mul_le_mul_left A (Nat.sub_le A 1)).trans (by rw [sq]))
  have hA3 : 2 * A ^ 2 + 2 < 4 * A ^ 3 := by nlinarith
  omega

end MidHelpers

section MidCodeAutProof

variable [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2)
include hk

omit [Finite k] hk in
private lemma perm_code_eq_of_mem_codePermSubgroup {ι : Type*} {P : ι → Place k F}
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace) (m : ℕ)
    (hcoeff : ∀ i : ι, ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace).coeff (P i) = 0)
    {e : Equiv.Perm ι} (he : e ∈ LinearCode.codePermSubgroup (Divisor.goppaEvalCode hP hcoeff)) :
    h.onePointCode hP hPne (m : ℤ) =
      h.onePointCode (fun i ↦ hP (e i)) (fun i ↦ hPne (e i)) (m : ℤ) := by
  have heinv : (e.symm : Equiv.Perm ι) ∈
      LinearCode.codePermSubgroup (Divisor.goppaEvalCode hP hcoeff) := by
    simpa [Equiv.Perm.inv_def] using inv_mem he
  rw [LinearCode.mem_codePermSubgroup_iff, Equiv.symm_symm] at heinv
  rw [h.onePointCode_def, h.onePointCode_def]
  have hsymm := Divisor.goppaEvalCode_comp_symm hP hcoeff e.symm
  simp only [Equiv.symm_symm] at hsymm
  rw [hsymm, heinv]

private lemma exists_fiber_perm_of_mem_codePermSubgroup {ι : Type*} [Finite ι]
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q)
    {m : ℕ} (hm1 : 2 ^ n + 1 ≤ m) (hm2 : m ≤ ((2 ^ n) ^ 3 - 3 * 2 ^ n - 2) / 2)
    (hcoeff : ∀ i : ι, ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace).coeff (P i) = 0)
    {e : Equiv.Perm ι} (he : e ∈ LinearCode.codePermSubgroup (Divisor.goppaEvalCode hP hcoeff)) :
    ∃ φ : Equiv.Perm k, ∀ i : ι, h.placeX hk hP hPne (e i) = φ (h.placeX hk hP hPne i) := by
  have hcode_e := h.perm_code_eq_of_mem_codePermSubgroup hP hPne m hcoeff he
  have heinv : (e.symm : Equiv.Perm ι) ∈
      LinearCode.codePermSubgroup (Divisor.goppaEvalCode hP hcoeff) := by
    simpa [Equiv.Perm.inv_def] using inv_mem he
  have hcode_symm := h.perm_code_eq_of_mem_codePermSubgroup hP hPne m hcoeff heinv
  have hex_e := h.exists_perm_fiber_x_eq hk hPinj hP hPne hPsurj e hm1 hm2 hcode_e
  have hex_s := h.exists_perm_fiber_x_eq hk hPinj hP hPne hPsurj e.symm hm1 hm2 hcode_symm
  let f : k → k := fun a ↦ Classical.choose (hex_e a)
  let g : k → k := fun a ↦ Classical.choose (hex_s a)
  have hf_spec : ∀ i : ι, h.placeX hk hP hPne (e i) = f (h.placeX hk hP hPne i) := fun i ↦
    Classical.choose_spec (hex_e (h.placeX hk hP hPne i)) |>.1 i rfl
  have hg_spec : ∀ i : ι, h.placeX hk hP hPne (e.symm i) = g (h.placeX hk hP hPne i) := fun i ↦
    Classical.choose_spec (hex_s (h.placeX hk hP hPne i)) |>.1 i rfl
  have hsurj_x : ∀ a : k, ∃ i : ι, h.placeX hk hP hPne i = a := fun a ↦ by
    have := h.char_two
    obtain ⟨b, hb⟩ := Finset.card_pos.mp
      (by rw [card_abdonTorresFiber_pow h.one_le hk a]; exact Nat.two_pow_pos _ :
        0 < (abdonTorresFiber k n (a ^ (2 ^ n + 1))).card)
    have hba := mem_abdonTorresFiber.mp hb
    obtain ⟨i, hi⟩ := hPsurj _ (h.degree_affinePlace hk hba) (h.affinePlace_ne_inftyPlace hba)
    exact ⟨i, (h.placeX_eq_iff hk hP hPne i a).mpr ⟨b, hba, hi⟩⟩
  refine ⟨⟨f, g, fun a ↦ ?_, fun a ↦ ?_⟩, hf_spec⟩
  · obtain ⟨i, rfl⟩ := hsurj_x a; rw [← hf_spec i, ← hg_spec (e i), e.symm_apply_apply]
  · obtain ⟨i, rfl⟩ := hsurj_x a; rw [← hg_spec i, ← hf_spec (e.symm i), e.apply_symm_apply]

private lemma exists_affine_of_fiber_perm {ι : Type*} [Finite ι] {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q)
    {m : ℕ} (hm1 : 2 ^ n + 1 ≤ m) (hm2 : m ≤ ((2 ^ n) ^ 3 - 3 * 2 ^ n - 2) / 2)
    (hcoeff : ∀ i : ι, ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace).coeff (P i) = 0)
    {e : Equiv.Perm ι} (he : e ∈ LinearCode.codePermSubgroup (Divisor.goppaEvalCode hP hcoeff))
    {φ : Equiv.Perm k} (hφ : ∀ i : ι, h.placeX hk hP hPne (e i) = φ (h.placeX hk hP hPne i)) :
    ∃ (a : kˣ) (b : k), ∀ u : k, φ u = (a : k) * u + b := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  let _ : Fintype ι := Fintype.ofFinite ι
  set A := 2 ^ (n - 1)
  have hA2 : 2 ≤ A := two_le_two_pow_pred h.two_le
  have h2n : 2 ^ n = 2 * A := h.two_pow_eq_two_mul
  set r := m / A
  have hr1 : 1 ≤ r := by
    have : 2 * A ≤ m := by omega
    have h2 : 2 ≤ m / A := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using this)
    omega
  have hm_ub : m ≤ 4 * A ^ 3 - 3 * A - 1 := ub_div_two_eq h.two_le ▸ hm2
  have hcard_k : Fintype.card k = 4 * A ^ 2 := by
    rw [Fintype.card_eq_nat_card, hk, h2n]; ring
  have hr_ub : r ≤ Fintype.card k - 3 := by
    have hA_sq : 4 ≤ A ^ 2 := by rw [sq]; exact Nat.mul_le_mul hA2 hA2
    have hlt : m < (4 * A ^ 2 - 2) * A := by
      have hmul : (4 * A ^ 2 - 2) * A = 4 * A ^ 3 - 2 * A := by
        zify [show 2 ≤ 4 * A ^ 2 by omega, show 2 * A ≤ 4 * A ^ 3 by nlinarith]; ring
      rw [hmul]; omega
    have hrlt : r < 4 * A ^ 2 - 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
    rw [hcard_k]; omega
  have hJ_le : r + 1 ≤ (Finset.univ : Finset k).card := by
    rw [Finset.card_univ, hcard_k]; have h4 : 4 ≤ 4 * A ^ 2 := by nlinarith
    rw [hcard_k] at hr_ub; omega
  obtain ⟨J, -, hJcard⟩ := Finset.exists_subset_card_eq hJ_le
  have hm_lt_r1A : m < (r + 1) * A := by
    have := Nat.div_add_mod m A; have := Nat.mod_lt m (by omega : 0 < A)
    dsimp only [r]; nlinarith
  have hle_rs : Divisor.ratFuncReedSolomonCode (φ : k → k) r ≤
      Divisor.ratFuncReedSolomonCode (Equiv.refl k : k → k) r := by
    intro c hc
    obtain ⟨p, hpdeg, hpeq⟩ := (Divisor.mem_ratFuncReedSolomonCode_iff _ r).mp hc
    have hpnat : p.natDegree ≤ r := Polynomial.natDegree_le_of_degree_le hpdeg
    have hf_rr : Polynomial.aeval x p ∈
        riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace) :=
      h.riemannRochSpace_zsmul_mono ((Nat.le_div_iff_mul_le (by omega : 0 < A)).mp hpnat)
        (h.aeval_mem_rr le_rfl)
    have hcode_mem : (fun i : ι ↦ (P i).evalAtRational (hP i)
        ⟨Polynomial.aeval x p, Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff i) hf_rr⟩) ∈
        Divisor.goppaEvalCode hP hcoeff :=
      Divisor.mem_goppaEvalCode_iff.mpr ⟨⟨Polynomial.aeval x p, hf_rr⟩,
        funext fun i ↦ Divisor.goppaEvalLinearMap_apply hP hcoeff _ i⟩
    have heinv : (e.symm : Equiv.Perm ι) ∈
        LinearCode.codePermSubgroup (Divisor.goppaEvalCode hP hcoeff) := by
      simpa [Equiv.Perm.inv_def] using inv_mem he
    have hperm_mem : (fun i : ι ↦ (P (e i)).evalAtRational (hP (e i))
        ⟨Polynomial.aeval x p,
          Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff (e i)) hf_rr⟩) ∈
        Divisor.goppaEvalCode hP hcoeff :=
      ((LinearCode.mem_codePermSubgroup_iff_forall _ e.symm).mp heinv _).mpr hcode_mem
    obtain ⟨w, hw_eq⟩ := Divisor.mem_goppaEvalCode_iff.mp hperm_mem
    have hw_eval : ∀ i : ι, (P i).evalAtRational (hP i)
        ⟨w.1, Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff i) w.2⟩ =
        p.eval (φ (h.placeX hk hP hPne i)) := fun i ↦ by
      have hi := congrFun hw_eq i
      rw [Divisor.goppaEvalLinearMap_apply] at hi; rw [hi]
      obtain ⟨b, hb, hPei⟩ := h.placeX_spec hk hP hPne (e i)
      have hcong := Place.evalAtRational_congr hPei (hP (e i)) (h.degree_affinePlace hk hb)
        (Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff (e i)) hf_rr)
        (h.aeval_mem_integers (h.affinePlace_ne_inftyPlace hb) p)
      rw [hcong, h.evalAtRational_aeval_x hk hb, hφ i]
    set q : k[X] := Lagrange.interpolate J id fun u ↦ p.eval (φ u)
    have hq_deg : q.degree ≤ (r : WithBot ℕ) := by
      have hlt : q.degree < (J.card : WithBot ℕ) :=
        Lagrange.degree_interpolate_lt _ (Set.injOn_id _)
      rw [hJcard] at hlt
      rcases eq_or_ne q 0 with hq0 | hq0
      · rw [hq0]; simp
      · have hnat : q.natDegree < r + 1 := by
          rw [Polynomial.degree_eq_natDegree hq0] at hlt; exact_mod_cast hlt
        exact Polynomial.degree_le_of_natDegree_le (by omega)
    have hq_rr : Polynomial.aeval x q ∈
        riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace) :=
      h.riemannRochSpace_zsmul_mono
        ((Nat.le_div_iff_mul_le (by omega : 0 < A)).mp
          (Polynomial.natDegree_le_of_degree_le hq_deg))
        (h.aeval_mem_rr le_rfl)
    let idxS : Finset ι := Finset.univ.filter fun i : ι ↦ h.placeX hk hP hPne i ∈ J
    let S : Finset (Place k F) := idxS.image P
    have hS_card : S.card = (r + 1) * A := by
      rw [Finset.card_image_of_injective _ hPinj]
      have hmaps : ∀ i ∈ idxS, h.placeX hk hP hPne i ∈ J := fun i hi ↦
        (Finset.mem_filter.mp hi).2
      have hfib : ∀ u ∈ J, (idxS.filter fun i ↦ h.placeX hk hP hPne i = u).card = A :=
        fun u hu ↦ by
          rw [show idxS.filter (fun i ↦ h.placeX hk hP hPne i = u) =
              Finset.univ.filter (fun i ↦ h.placeX hk hP hPne i = u) from by
            ext i; simp only [idxS, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨And.right, fun heq ↦ ⟨heq ▸ hu, heq⟩⟩]
          exact h.card_filter_placeX_eq hk hPinj hP hPne hPsurj u
      rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
        Finset.sum_const, smul_eq_mul, hJcard]
    have hwq_zero : w.1 - Polynomial.aeval x q = 0 :=
      h.eq_zero_of_mem_rr_of_card_zeros_gt (sub_mem w.2 hq_rr) (by rw [hS_card]; exact hm_lt_r1A)
        fun Q hQ ↦ by
          obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hQ
          have hiJ : h.placeX hk hP hPne i ∈ J := (Finset.mem_filter.mp hiS).2
          obtain ⟨b, hb, hPi⟩ := h.placeX_spec hk hP hPne i
          refine ⟨hP i, hPne i, ?_⟩
          have hw_int := Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff i) w.2
          have hq_int := Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff i) hq_rr
          have hev_q : (P i).evalAtRational (hP i) ⟨Polynomial.aeval x q, hq_int⟩ =
              q.eval (h.placeX hk hP hPne i) := by
            have hcong := Place.evalAtRational_congr hPi (hP i) (h.degree_affinePlace hk hb)
              hq_int (h.aeval_mem_integers (h.affinePlace_ne_inftyPlace hb) q)
            exact hcong.trans (h.evalAtRational_aeval_x hk hb q _)
          have hev0 : (P i).evalAtRational (hP i) ⟨w.1 - Polynomial.aeval x q,
              sub_mem hw_int hq_int⟩ = 0 := by
            change (P i).evalAtRational (hP i) (⟨w.1, hw_int⟩ - ⟨Polynomial.aeval x q, hq_int⟩) = 0
            have hq_ev : q.eval (h.placeX hk hP hPne i) =
                p.eval (φ (h.placeX hk hP hPne i)) := by
              simpa [q] using Lagrange.eval_interpolate_at_node (r := fun u ↦ p.eval (φ u))
                (Set.injOn_id _) hiJ
            rw [map_sub, hw_eval i, hev_q, hq_ev, sub_self]
          exact ((P i).evalAtRational_eq_zero_iff_valuation_lt_one (hP i) _).mp hev0
    have hw_eq_q : w.1 = Polynomial.aeval x q := sub_eq_zero.mp hwq_zero
    refine (Divisor.mem_ratFuncReedSolomonCode_iff _ r).mpr ⟨q, hq_deg, funext fun u ↦ ?_⟩
    have := h.char_two
    obtain ⟨b, hb⟩ := Finset.card_pos.mp
      (by rw [card_abdonTorresFiber_pow h.one_le hk u]; exact Nat.two_pow_pos _ :
        0 < (abdonTorresFiber k n (u ^ (2 ^ n + 1))).card)
    have hba := mem_abdonTorresFiber.mp hb
    obtain ⟨i, hi⟩ := hPsurj _ (h.degree_affinePlace hk hba) (h.affinePlace_ne_inftyPlace hba)
    have hix : h.placeX hk hP hPne i = u := (h.placeX_eq_iff hk hP hPne i u).mpr ⟨b, hba, hi⟩
    have hev1 := hw_eval i
    have hq_int : Polynomial.aeval x q ∈ (P i).integers := by
      rw [← hw_eq_q]; exact Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff i) w.2
    have hev2 : (P i).evalAtRational (hP i) ⟨Polynomial.aeval x q, hq_int⟩ = q.eval u := by
      have hcong := Place.evalAtRational_congr hi (hP i) (h.degree_affinePlace hk hba)
        hq_int (h.aeval_mem_integers (h.affinePlace_ne_inftyPlace hba) q)
      exact hcong.trans (h.evalAtRational_aeval_x hk hba q _)
    have hev_eq : (P i).evalAtRational (hP i) ⟨w.1, Divisor.mem_integers_of_mem_riemannRochSpace
        (hcoeff i) w.2⟩ = (P i).evalAtRational (hP i) ⟨Polynomial.aeval x q, hq_int⟩ :=
      congrArg (fun z : (P i).integers ↦ (P i).evalAtRational (hP i) z) (Subtype.ext hw_eq_q)
    rw [hev1, hev2, hix] at hev_eq
    rw [← hpeq]; exact hev_eq.symm
  have hcode_eq : Divisor.ratFuncReedSolomonCode (Equiv.refl k : k → k) r =
      Divisor.ratFuncReedSolomonCode (φ : k → k) r :=
    (Submodule.eq_of_le_of_finrank_eq hle_rs (by
      rw [Divisor.finrank_ratFuncReedSolomonCode φ.injective (by omega),
        Divisor.finrank_ratFuncReedSolomonCode (Equiv.refl k).injective (by omega)])).symm
  exact Divisor.exists_affine_of_ratFuncReedSolomonCode_eq (ι := k) (x := Equiv.refl k) (x' := φ)
    hr1 (by omega) hcode_eq

private lemma exists_fiber_linear_coeff_of_subset {ι : Type*} [Finite ι]
    {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q)
    {m : ℕ} (hm1 : 2 ^ n + 1 ≤ m) (hm2 : m ≤ ((2 ^ n) ^ 3 - 3 * 2 ^ n - 2) / 2)
    (hcoeff : ∀ i : ι, ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace).coeff (P i) = 0)
    {e : Equiv.Perm ι} (he : e ∈ LinearCode.codePermSubgroup (Divisor.goppaEvalCode hP hcoeff))
    {φ : Equiv.Perm k} (hφ : ∀ i : ι, h.placeX hk hP hPne (e i) = φ (h.placeX hk hP hPne i))
    {a_lin : kˣ} {b_lin : k} (hlin : ∀ u : k, φ u = (a_lin : k) * u + b_lin)
    (I : Finset k) (hI : I.card = (m - (2 ^ n + 1)) / 2 ^ (n - 1)) :
    ∃ (a_I : k) (p_I : k[X]), a_I ≠ 0 ∧ p_I.natDegree ≤ 3 ∧
      ∀ (i : ι) (a₀ b₀ a₀' b₀' : k)
        (hb₀ : (abdonTorresPoly k n).eval b₀ = a₀ ^ (2 ^ n + 1))
        (hb₀' : (abdonTorresPoly k n).eval b₀' = a₀' ^ (2 ^ n + 1)),
        P i = h.affinePlace hb₀ → P (e i) = h.affinePlace hb₀' → a₀ ∉ I →
          b₀ = (a_lin : k) ^ I.card * (a_I * b₀' + p_I.eval a₀') := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  let _ : Fintype ι := Fintype.ofFinite ι
  have := h.char_two
  set A := 2 ^ (n - 1)
  set B := 2 ^ n + 1
  set s := (m - B) / A
  have hA2 : 2 ≤ A := two_le_two_pow_pred h.two_le
  have h2n : 2 ^ n = 2 * A := h.two_pow_eq_two_mul
  have hBeq : B = 2 * A + 1 := by dsimp [B]; rw [h2n]
  have hm1_B : B ≤ m := hm1
  have hm_ub : m ≤ 4 * A ^ 3 - 3 * A - 1 := ub_div_two_eq h.two_le ▸ hm2
  have hs_mul_le : s * A ≤ m - B := Nat.div_mul_le_self (m - B) A
  have hm_le_s3 : m ≤ (s + 3) * A := by
    have hdiv : A * s + (m - B) % A = m - B := Nat.div_add_mod (m - B) A
    have hmod : (m - B) % A < A := Nat.mod_lt (m - B) (by omega : 0 < A)
    have h1 : A * s + (m - B) % A = s * A + (m - B) % A := by rw [mul_comm]
    rw [h1] at hdiv
    have hmul : (s + 3) * A = s * A + A + 2 * A := by ring
    omega
  have hm_le_sB : m ≤ s * A + (A - 1) + B := by
    have hdiv : A * s + (m - B) % A = m - B := Nat.div_add_mod (m - B) A
    have hmod : (m - B) % A < A := Nat.mod_lt (m - B) (by omega : 0 < A)
    have h1 : A * s + (m - B) % A = s * A + (m - B) % A := by rw [mul_comm]
    rw [h1] at hdiv
    omega
  set z : F := y * ∏ u ∈ I, (x - algebraMap k F u)
  have hz_rr : z ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
    have hy0 : y ∈ riemannRochSpace ((B : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
      simpa [B] using h.y_sub_C_mem_rr 0
    have hprod : (∏ u ∈ I, (x - algebraMap k F u)) ∈
        riemannRochSpace (((I.card * A : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) :=
      h.riemannRochSpace_prod_mem I A (fun u ↦ x - algebraMap k F u) fun u _ ↦ h.x_sub_C_mem_rr u
    have hmul := h.riemannRochSpace_mul_mem hy0 hprod
    refine h.riemannRochSpace_zsmul_mono ?_ hmul
    rw [hI]; omega
  have hcode_mem : (fun i : ι ↦ (P i).evalAtRational (hP i)
      ⟨z, Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff i) hz_rr⟩) ∈
      Divisor.goppaEvalCode hP hcoeff :=
    Divisor.mem_goppaEvalCode_iff.mpr ⟨⟨z, hz_rr⟩,
      funext fun i ↦ Divisor.goppaEvalLinearMap_apply hP hcoeff _ i⟩
  have hperm_mem : (fun j : ι ↦ (P (e.symm j)).evalAtRational (hP (e.symm j))
      ⟨z, Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff (e.symm j)) hz_rr⟩) ∈
      Divisor.goppaEvalCode hP hcoeff :=
    ((LinearCode.mem_codePermSubgroup_iff_forall _ e).mp he _).mpr hcode_mem
  obtain ⟨w, hw_eq⟩ := Divisor.mem_goppaEvalCode_iff.mp hperm_mem
  have hw_eval : ∀ i : ι, (P (e i)).evalAtRational (hP (e i))
      ⟨w.1, Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff (e i)) w.2⟩ =
      (P i).evalAtRational (hP i)
        ⟨z, Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff i) hz_rr⟩ := fun i ↦ by
    have h := congrFun hw_eq (e i)
    rw [Divisor.goppaEvalLinearMap_apply] at h
    exact h.trans (Place.evalAtRational_congr (congrArg P (e.symm_apply_apply i))
      (hP (e.symm (e i))) (hP i) _ _)
  let Im := {p : ℕ × ℕ // p.2 < A ∧ p.1 * A + p.2 * B ≤ m}
  let toIdx : Im → Fin A × Fin (m / A + 1) := fun p ↦
    (⟨p.1.2, p.2.1⟩, ⟨p.1.1, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega : 0 < A)).mpr
      ((Nat.le_add_right _ _).trans p.2.2))⟩)
  have _ : Finite Im := Finite.of_injective toIdx fun _ _ heq ↦
    Subtype.ext (Prod.ext (congrArg Fin.val (congrArg Prod.snd heq))
      (congrArg Fin.val (congrArg Prod.fst heq)))
  let _ : Fintype Im := Fintype.ofFinite Im
  let bas := h.hasWeightedMonomialBasis_inftyPlace.basis m
  let c : Im → k := bas.repr w
  let wPoly (r : Fin A) : k[X] :=
    ∑ i ∈ Finset.range (m / A + 1),
      if hcond : i * A + r.1 * B ≤ m then C (c ⟨(i, r.1), r.2, hcond⟩) * X ^ i else 0
  have hw_decomp : w.1 = ∑ r : Fin A, Polynomial.aeval x (wPoly r) * y ^ r.1 := by
    have hrepr := bas.sum_repr w
    have hcoe : (w.1 : F) = ∑ p : Im, c p • (x ^ p.1.1 * y ^ p.1.2) := by
      have hc := congrArg Subtype.val hrepr
      rw [Submodule.coe_sum] at hc
      rw [← hc]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [SetLike.val_smul, Place.HasWeightedMonomialBasis.coe_basis_apply]
    rw [hcoe]
    have hr_eq : ∀ r : Fin A, Polynomial.aeval x (wPoly r) * y ^ r.1 =
        ∑ i ∈ Finset.range (m / A + 1),
          if hcond : i * A + r.1 * B ≤ m then
            c ⟨(i, r.1), r.2, hcond⟩ • (x ^ i * y ^ r.1) else 0 := fun r ↦ by
      simp only [wPoly, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hcond
      · simp only [map_mul, aeval_C, aeval_X, map_pow, Algebra.smul_def, mul_assoc]
      · simp
    simp_rw [hr_eq, ← Fin.sum_univ_eq_sum_range]
    rw [← Fintype.sum_prod_type']
    symm
    let S : Finset (Fin A × Fin (m / A + 1)) :=
      Finset.univ.filter fun q ↦ q.2.1 * A + q.1.1 * B ≤ m
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun q _ hq ↦ by
      have hnot : ¬ (q.2.1 * A + q.1.1 * B ≤ m) := by simpa [S] using hq
      exact dite_eq_right_iff.mpr fun hcond ↦ absurd hcond hnot)]
    refine Finset.sum_bij (fun q hq ↦ ⟨(q.2.1, q.1.1), q.1.2, (Finset.mem_filter.mp hq).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun q₁ _ q₂ _ heq ↦ Prod.ext
        (Fin.ext (congrArg (fun z : Im ↦ z.1.2) heq))
        (Fin.ext (congrArg (fun z : Im ↦ z.1.1) heq)))
      (fun p _ ↦ ⟨toIdx p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.2⟩, rfl⟩)
      (fun q hq ↦ by simp only [(Finset.mem_filter.mp hq).2, ↓reduceDIte])
  have hev_z : ∀ (i : ι) (a₀ b₀ : k) (hb₀ : (abdonTorresPoly k n).eval b₀ = a₀ ^ (2 ^ n + 1)),
      P i = h.affinePlace hb₀ →
      (P i).evalAtRational (hP i)
          ⟨z, Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff i) hz_rr⟩ =
        b₀ * ∏ u ∈ I, (a₀ - u) := fun i a₀ b₀ hb₀ hPi ↦ by
    have hz_int := h.y_mem_integers_of_ne_inftyPlace (h.affinePlace_ne_inftyPlace hb₀)
    have hx_int := h.x_mem_integers_of_ne_inftyPlace (h.affinePlace_ne_inftyPlace hb₀)
    set Pi := h.affinePlace hb₀
    have hprod_int : (∏ u ∈ I, (x - algebraMap k F u)) ∈ Pi.integers :=
      prod_mem fun u _ ↦ sub_mem hx_int (Pi.algebraMap_mem_integers u)
    have hcong := Place.evalAtRational_congr hPi (hP i) (h.degree_affinePlace hk hb₀)
      (Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff i) hz_rr) (mul_mem hz_int hprod_int)
    rw [hcong]
    have hsub : (⟨z, mul_mem hz_int hprod_int⟩ : Pi.integers) =
        ⟨y, hz_int⟩ * ∏ u ∈ I, (⟨x, hx_int⟩ - algebraMap k Pi.integers u) := by
      apply Subtype.ext; change z = y * ((∏ u ∈ I, (⟨x, hx_int⟩ - algebraMap k Pi.integers u) :
        Pi.integers) : F)
      rw [SubmonoidClass.coe_finsetProd]
      refine congrArg (y * ·) (Finset.prod_congr rfl fun u _ ↦ ?_)
      change _ = x - (algebraMap k Pi.integers u : F)
      rw [Pi.coe_algebraMap_constants]
    rw [hsub, map_mul, map_prod, h.evalAtRational_affinePlace_y hk hb₀]
    refine congrArg (b₀ * ·) (Finset.prod_congr rfl fun u _ ↦ ?_)
    rw [map_sub, Place.evalAtRational_algebraMap, h.evalAtRational_affinePlace_x hk hb₀]
  have hev_w : ∀ (j : ι) (a' b' : k) (hb' : (abdonTorresPoly k n).eval b' = a' ^ (2 ^ n + 1)),
      P j = h.affinePlace hb' →
      (P j).evalAtRational (hP j)
          ⟨w.1, Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff j) w.2⟩ =
        ∑ r : Fin A, (wPoly r).eval a' * b' ^ r.1 := fun j a' b' hb' hPj ↦ by
    set Pj := h.affinePlace hb'
    have hx_int := h.x_mem_integers_of_ne_inftyPlace (h.affinePlace_ne_inftyPlace hb')
    have hy_int := h.y_mem_integers_of_ne_inftyPlace (h.affinePlace_ne_inftyPlace hb')
    have hterm_int : ∀ r : Fin A,
        Polynomial.aeval x (wPoly r) * y ^ r.1 ∈ Pj.integers := fun r ↦
      mul_mem (h.aeval_mem_integers (h.affinePlace_ne_inftyPlace hb') (wPoly r))
        (pow_mem hy_int r.1)
    have hw_int : w.1 ∈ Pj.integers := by
      rw [hw_decomp]; exact sum_mem fun r _ ↦ hterm_int r
    have hcong := Place.evalAtRational_congr hPj (hP j) (h.degree_affinePlace hk hb')
      (Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff j) w.2) hw_int
    rw [hcong]
    have hsub : (⟨w.1, hw_int⟩ : Pj.integers) =
        ∑ r : Fin A, ⟨Polynomial.aeval x (wPoly r),
          h.aeval_mem_integers (h.affinePlace_ne_inftyPlace hb') (wPoly r)⟩ *
          ⟨y, hy_int⟩ ^ r.1 := by
      apply Subtype.ext; change w.1 = ((∑ r : Fin A, _ : Pj.integers) : F)
      rw [coe_sum_integers]; exact hw_decomp
    rw [hsub, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, map_pow, h.evalAtRational_aeval_x hk hb' (wPoly r),
      h.evalAtRational_affinePlace_y hk hb']
  have hroot : ∀ u ∈ I, ∀ r : Fin A, (wPoly r).eval (φ u) = 0 := fun u huI r ↦ by
    set Q : k[X] := ∑ t : Fin A, C ((wPoly t).eval (φ u)) * X ^ t.1
    have hQ_root : ∀ b' ∈ abdonTorresFiber k n ((φ u) ^ (2 ^ n + 1)), Q.eval b' = 0 :=
      fun b' hb' ↦ by
        have hba := mem_abdonTorresFiber.mp hb'
        obtain ⟨j, hj⟩ := hPsurj _ (h.degree_affinePlace hk hba) (h.affinePlace_ne_inftyPlace hba)
        set i := e.symm j
        have hPei : P (e i) = h.affinePlace hba := by simpa [i] using hj
        have hix : h.placeX hk hP hPne i = u := φ.injective <| by
          rw [← hφ i, (h.placeX_eq_iff hk hP hPne (e i) (φ u)).mpr ⟨b', hba, hPei⟩]
        obtain ⟨b₀, hb₀, hPi⟩ := h.placeX_spec hk hP hPne i
        have hPi' : P i = h.affinePlace (hix ▸ hb₀ :
            (abdonTorresPoly k n).eval b₀ = u ^ (2 ^ n + 1)) :=
          hPi.trans ((h.affinePlace_inj _ _).mpr ⟨hix, rfl⟩)
        have heq_i := hw_eval i
        rw [hev_w (e i) (φ u) b' hba hPei, hev_z i u b₀ (hix ▸ hb₀) hPi',
          Finset.prod_eq_zero huI (sub_self u), mul_zero] at heq_i
        dsimp only [Q]
        simp only [eval_finsetSum, eval_mul, eval_pow, eval_C, eval_X]
        exact heq_i
    have hQ_zero : Q = 0 := by
      by_contra hQ0
      have hsub : (abdonTorresFiber k n ((φ u) ^ (2 ^ n + 1))).val ≤ Q.roots :=
        (Multiset.le_iff_subset (abdonTorresFiber k n _).nodup).mpr fun b' hb' ↦
          (mem_roots hQ0).mpr (hQ_root b' hb')
      have hcard_le : A ≤ Q.natDegree := by
        dsimp only [A]
        rw [← card_abdonTorresFiber_pow h.one_le hk (φ u)]
        exact (Multiset.card_le_card hsub).trans (card_roots' Q)
      have hdeg_lt : Q.natDegree < A := by
        by_cases hA_pos : 0 < A
        · have hle : Q.natDegree ≤ A - 1 := natDegree_sum_le_of_forall_le Finset.univ _
            fun t _ ↦ (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt t.2)
          omega
        · omega
      omega
    have hcoeff_r := congrArg (fun P : k[X] ↦ P.coeff r.1) hQ_zero
    simp only [Q, coeff_zero] at hcoeff_r
    rw [finsetSum_coeff] at hcoeff_r
    simp_rw [coeff_C_mul_X_pow] at hcoeff_r
    rw [Finset.sum_eq_single r (fun t _ ht ↦ ite_eq_right (Fin.val_ne_of_ne ht.symm))
      (fun hnot ↦ absurd (Finset.mem_univ r) hnot), ite_eq_left rfl] at hcoeff_r
    exact hcoeff_r
  have hwPoly_zero : ∀ r : Fin A, 2 ≤ r.1 → wPoly r = 0 := fun r hr2 ↦ by
    rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
    · have himp : ∀ i ∈ Finset.range (m / A + 1), ¬ (i * A + r.1 * B ≤ m) := fun i _ hle ↦ by
        have hrB : 2 * B ≤ r.1 * B := Nat.mul_le_mul_right B hr2
        rw [hs0, zero_mul, zero_add] at hm_le_sB
        omega
      exact Finset.sum_eq_zero fun i hi ↦ dite_eq_right_iff.mpr fun hc ↦ absurd hc (himp i hi)
    · have hdeg_lt : (wPoly r).natDegree ≤ s - 1 :=
        natDegree_sum_le_of_forall_le _ _ fun i _ ↦ by
          split_ifs with hcond
          · refine (natDegree_C_mul_X_pow_le _ _).trans ?_
            have hrB : 2 * B ≤ r.1 * B := Nat.mul_le_mul_right B hr2
            have hlt : i * A + A ≤ s * A := by omega
            have hlt' : (i + 1) * A ≤ s * A := by linarith
            have : i + 1 ≤ s := Nat.le_of_mul_le_mul_right hlt' (by omega)
            omega
          · simp
      by_contra hr0
      have hsub : (I.image φ).val ≤ (wPoly r).roots :=
        (Multiset.le_iff_subset (I.image φ).nodup).mpr fun u' hu' ↦ by
          obtain ⟨u, huI, rfl⟩ := Finset.mem_image.mp hu'
          exact (mem_roots hr0).mpr (hroot u huI r)
      have hle := (Multiset.card_le_card hsub).trans (card_roots' (wPoly r))
      rw [Finset.card_val, Finset.card_image_of_injective _ φ.injective, hI] at hle
      change s ≤ (wPoly r).natDegree at hle; omega
  set PI : k[X] := ∏ u' ∈ I.image φ, (X - C u')
  have hPI_monic : PI.Monic := monic_prod_X_sub_C _ _
  have hPI_ne : PI ≠ 0 := hPI_monic.ne_zero
  have hPI_deg : PI.natDegree = s := by
    rw [natDegree_prod_of_monic _ _ fun u' _ ↦ monic_X_sub_C u']
    simp [Finset.card_image_of_injective _ φ.injective, hI, s]
  have hdvd : ∀ r : Fin A, PI ∣ wPoly r := fun r ↦
    Finset.prod_dvd_of_coprime
      (fun _ _ _ _ hne ↦ Polynomial.pairwise_coprime_X_sub_C (fun _ _ h ↦ h) hne)
      fun u' hu' ↦ dvd_iff_isRoot.mpr <| by
        obtain ⟨u, huI, rfl⟩ := Finset.mem_image.mp hu'
        exact hroot u huI r
  obtain ⟨p_I, hp_eq⟩ := hdvd ⟨0, by omega⟩
  obtain ⟨q₁, hq₁_eq⟩ := hdvd ⟨1, by omega⟩
  have hdeg0 : (wPoly ⟨0, by omega⟩).natDegree ≤ s + 3 :=
    natDegree_sum_le_of_forall_le _ _ fun i _ ↦ by
      split_ifs with hcond
      · refine (natDegree_C_mul_X_pow_le _ _).trans ?_
        have hle : i * A ≤ (s + 3) * A := le_trans (by omega) hm_le_s3
        exact Nat.le_of_mul_le_mul_right hle (by omega)
      · simp
  have hdeg1 : (wPoly ⟨1, by omega⟩).natDegree ≤ s :=
    natDegree_sum_le_of_forall_le _ _ fun i _ ↦ by
      split_ifs with hcond
      · refine (natDegree_C_mul_X_pow_le _ _).trans ?_
        have hle : i * A + B ≤ s * A + (A - 1) + B := by simpa using hcond.trans hm_le_sB
        have hlt : i * A < (s + 1) * A := by linarith
        exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)
      · simp
  have hp_deg : p_I.natDegree ≤ 3 := by
    rcases eq_or_ne p_I 0 with rfl | hp0
    · simp
    · have hmul := hPI_monic.natDegree_mul' hp0
      rw [← hp_eq, hPI_deg] at hmul; omega
  have hq₁_deg : q₁.natDegree = 0 := by
    rcases eq_or_ne q₁ 0 with rfl | hq0
    · simp
    · have hmul := hPI_monic.natDegree_mul' hq0
      rw [← hq₁_eq, hPI_deg] at hmul; omega
  set a_I : k := q₁.coeff 0
  have hq₁_C : q₁ = C a_I := eq_C_of_natDegree_eq_zero hq₁_deg
  have hrel : ∀ (i : ι) (a₀ b₀ a₀' b₀' : k)
      (hb₀ : (abdonTorresPoly k n).eval b₀ = a₀ ^ (2 ^ n + 1))
      (hb₀' : (abdonTorresPoly k n).eval b₀' = a₀' ^ (2 ^ n + 1)),
      P i = h.affinePlace hb₀ → P (e i) = h.affinePlace hb₀' → a₀ ∉ I →
        b₀ = (a_lin : k) ^ I.card * (a_I * b₀' + p_I.eval a₀') := by
    intro i a₀ b₀ a₀' b₀' hb₀ hb₀' hPi hPei ha₀
    have ha₀'_eq : a₀' = φ a₀ := by
      have hx1 : h.placeX hk hP hPne i = a₀ := (h.placeX_eq_iff hk hP hPne i a₀).mpr ⟨b₀, hb₀, hPi⟩
      have hx2 : h.placeX hk hP hPne (e i) = a₀' :=
        (h.placeX_eq_iff hk hP hPne (e i) a₀').mpr ⟨b₀', hb₀', hPei⟩
      rw [← hx2, hφ i, hx1]
    have hPI_ev : PI.eval a₀' = (a_lin : k) ^ I.card * ∏ u ∈ I, (a₀ - u) := by
      rw [eval_prod, Finset.prod_image (fun x _ y _ hxy ↦ φ.injective hxy)]
      simp_rw [eval_sub, eval_X, eval_C, ha₀'_eq, hlin,
        show ∀ u : k, (a_lin : k) * a₀ + b_lin - ((a_lin : k) * u + b_lin) =
          (a_lin : k) * (a₀ - u) from fun u ↦ by ring,
        Finset.prod_mul_distrib, Finset.prod_const]
    have hprod_ne : (∏ u ∈ I, (a₀ - u)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u hu ↦ sub_ne_zero.mpr fun h0 ↦ ha₀ (h0 ▸ hu)
    have hsum_w : (∑ r : Fin A, (wPoly r).eval a₀' * b₀' ^ r.1) =
        ((wPoly ⟨0, by omega⟩).eval a₀' + (wPoly ⟨1, by omega⟩).eval a₀' * b₀') := by
      have h01 : ∀ r ∈ (Finset.univ : Finset (Fin A)),
          r ∉ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin A)) →
          (wPoly r).eval a₀' * b₀' ^ r.1 = 0 := fun r _ hr ↦ by
        have hr2 : 2 ≤ r.1 := by
          by_contra! hlt
          have : r.1 = 0 ∨ r.1 = 1 := by omega
          rcases this with h0 | h1
          · exact hr (Finset.mem_insert.mpr (Or.inl (Fin.ext h0)))
          · exact hr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h1))))
        rw [hwPoly_zero r hr2, eval_zero, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ _) h01,
        Finset.sum_pair (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)),
        pow_zero, mul_one, pow_one]
    have heq_i := hw_eval i
    rw [hev_w (e i) a₀' b₀' hb₀' hPei, hev_z i a₀ b₀ hb₀ hPi, hsum_w, hp_eq, hq₁_eq, hq₁_C,
      eval_mul, eval_mul, eval_C, hPI_ev] at heq_i
    have hfac : b₀ * ∏ u ∈ I, (a₀ - u) =
        ((a_lin : k) ^ I.card * (a_I * b₀' + p_I.eval a₀')) * ∏ u ∈ I, (a₀ - u) := by
      rw [← heq_i]; ring
    exact mul_right_cancel₀ hprod_ne hfac
  have ha_ne : a_I ≠ 0 := by
    have hcard_lt : I.card < (Finset.univ : Finset k).card := by
      rw [Finset.card_univ, Fintype.card_eq_nat_card, hk, h2n, hI]
      have hs_lt : s < 4 * A ^ 2 := by
        have hlt : m - B < (4 * A ^ 2) * A := by
          have h1 : 4 * A ^ 3 - 3 * A - 1 - (2 * A + 1) < 4 * A ^ 3 := by omega
          have h2 : (4 * A ^ 2) * A = 4 * A ^ 3 := by ring
          dsimp [B]; rw [h2, h2n]; omega
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
      change s < (2 * A) ^ 2
      nlinarith
    obtain ⟨a₀, -, ha₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    have hfib_card : 2 ≤ (abdonTorresFiber k n (a₀ ^ (2 ^ n + 1))).card := by
      rw [card_abdonTorresFiber_pow h.one_le hk a₀]; exact hA2
    obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ :=
      Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) hfib_card)
    have hba₁ := mem_abdonTorresFiber.mp hb₁; have hba₂ := mem_abdonTorresFiber.mp hb₂
    obtain ⟨i₁, hi₁⟩ := hPsurj _ (h.degree_affinePlace hk hba₁) (h.affinePlace_ne_inftyPlace hba₁)
    obtain ⟨i₂, hi₂⟩ := hPsurj _ (h.degree_affinePlace hk hba₂) (h.affinePlace_ne_inftyPlace hba₂)
    obtain ⟨b₁', hb₁', hPei₁⟩ := h.placeX_spec hk hP hPne (e i₁)
    obtain ⟨b₂', hb₂', hPei₂⟩ := h.placeX_spec hk hP hPne (e i₂)
    have hr₁ := hrel i₁ a₀ b₁ _ b₁' hba₁ hb₁' hi₁ hPei₁ ha₀
    have hr₂ := hrel i₂ a₀ b₂ _ b₂' hba₂ hb₂' hi₂ hPei₂ ha₀
    have hx₁ : h.placeX hk hP hPne (e i₁) = φ a₀ := by
      rw [hφ i₁, (h.placeX_eq_iff hk hP hPne i₁ a₀).mpr ⟨b₁, hba₁, hi₁⟩]
    have hx₂ : h.placeX hk hP hPne (e i₂) = φ a₀ := by
      rw [hφ i₂, (h.placeX_eq_iff hk hP hPne i₂ a₀).mpr ⟨b₂, hba₂, hi₂⟩]
    rw [hx₁] at hr₁; rw [hx₂] at hr₂
    intro ha0
    rw [ha0, zero_mul, zero_add] at hr₁ hr₂
    exact hb12 (hr₁.trans hr₂.symm)
  exact ⟨a_I, p_I, ha_ne, hp_deg, hrel⟩

theorem abdonTorresCode_permutationAutEquiv_aut_mid_aux {ι : Type*} [Fintype ι]
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q)
    {m : ℕ} (hm1 : 2 ^ n + 1 ≤ m) (hm2 : m ≤ ((2 ^ n) ^ 3 - 3 * 2 ^ n - 2) / 2)
    (hcoeff : ∀ i : ι, ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace).coeff (P i) = 0) :
    Function.Bijective (Divisor.goppaCodeAutHom hPinj hP hcoeff) := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  have := h.char_two
  refine ⟨Divisor.goppaCodeAutHom_injective h.isFunctionField h.isIntegrallyClosedIn hPinj hP
    hcoeff (h.two_mul_genus_add_two_lt_card hk hPinj hP hPne hPsurj), fun g ↦ ?_⟩
  set e : Equiv.Perm ι := (LinearCode.permutationAutEquivPerm _ g : Equiv.Perm ι)
  have he : e ∈ LinearCode.codePermSubgroup (Divisor.goppaEvalCode hP hcoeff) :=
    (LinearCode.permutationAutEquivPerm (Divisor.goppaEvalCode hP hcoeff) g).2
  obtain ⟨φ, hφ⟩ := h.exists_fiber_perm_of_mem_codePermSubgroup hk hPinj hP hPne hPsurj hm1 hm2
    hcoeff he
  obtain ⟨a, b, hlin⟩ := h.exists_affine_of_fiber_perm hk hPinj hP hPne hPsurj hm1 hm2 hcoeff he hφ
  set A := 2 ^ (n - 1)
  set s := (m - (2 ^ n + 1)) / A
  have hA2 : 2 ≤ A := two_le_two_pow_pred h.two_le
  have h2n : 2 ^ n = 2 * A := h.two_pow_eq_two_mul
  have hm_ub : m ≤ 4 * A ^ 3 - 3 * A - 1 := ub_div_two_eq h.two_le ▸ hm2
  have hcard_k : Fintype.card k = 4 * A ^ 2 := by rw [Fintype.card_eq_nat_card, hk, h2n]; ring
  have hs_le : s ≤ 4 * A ^ 2 - 6 := by
    have hA_sq : 4 ≤ A ^ 2 := by rw [sq]; exact Nat.mul_le_mul hA2 hA2
    have hlt : m - (2 ^ n + 1) < (4 * A ^ 2 - 5) * A := by
      have hmul : (4 * A ^ 2 - 5) * A = 4 * A ^ 3 - 5 * A := by
        zify [show 5 ≤ 4 * A ^ 2 by omega, show 5 * A ≤ 4 * A ^ 3 by nlinarith]; ring
      rw [hmul, h2n]; omega
    have hlt' : s < 4 * A ^ 2 - 5 := (Nat.div_lt_iff_lt_mul (by omega : 0 < A)).mpr hlt
    omega
  have hs_le_univ : s ≤ (Finset.univ : Finset k).card := by rw [Finset.card_univ, hcard_k]; omega
  obtain ⟨I₀, -, hI₀⟩ := Finset.exists_subset_card_eq hs_le_univ
  obtain ⟨a₀_coef, p₀, ha₀_ne, hp₀_deg, hrel₀⟩ :=
    h.exists_fiber_linear_coeff_of_subset hk hP hPne hPsurj hm1 hm2 hcoeff he hφ hlin I₀ hI₀
  have hswap : ∀ (I₁ I₂ : Finset k), I₁.card = s → I₂.card = s → (I₁ ∪ I₂).card ≤ s + 1 →
      ∀ (a₁ a₂ : k) (p₁ p₂ : k[X]), p₁.natDegree ≤ 3 → p₂.natDegree ≤ 3 →
      (∀ (i : ι) (x₀ y₀ x₀' y₀' : k) (hy₀ : (abdonTorresPoly k n).eval y₀ = x₀ ^ (2 ^ n + 1))
          (hy₀' : (abdonTorresPoly k n).eval y₀' = x₀' ^ (2 ^ n + 1)),
          P i = h.affinePlace hy₀ → P (e i) = h.affinePlace hy₀' → x₀ ∉ I₁ →
            y₀ = (a : k) ^ s * (a₁ * y₀' + p₁.eval x₀')) →
      (∀ (i : ι) (x₀ y₀ x₀' y₀' : k) (hy₀ : (abdonTorresPoly k n).eval y₀ = x₀ ^ (2 ^ n + 1))
          (hy₀' : (abdonTorresPoly k n).eval y₀' = x₀' ^ (2 ^ n + 1)),
          P i = h.affinePlace hy₀ → P (e i) = h.affinePlace hy₀' → x₀ ∉ I₂ →
            y₀ = (a : k) ^ s * (a₂ * y₀' + p₂.eval x₀')) →
      a₁ = a₂ ∧ p₁ = p₂ := by
    intro I₁ I₂ _ _ hU a₁ a₂ p₁ p₂ hp₁ hp₂ hr₁ hr₂
    set J := (Finset.univ \ (I₁ ∪ I₂)).image φ
    have hJ_card : 4 ≤ J.card := by
      rw [Finset.card_image_of_injective _ φ.injective, Finset.card_sdiff, Finset.inter_univ]
      have : (Finset.univ : Finset k).card = 4 * A ^ 2 := by rw [Finset.card_univ, hcard_k]
      have hA_sq : 4 ≤ A ^ 2 := by rw [sq]; exact Nat.mul_le_mul hA2 hA2
      omega
    have hq₁_deg : ((a : k) ^ s • p₁).natDegree ≤ 3 :=
      (Polynomial.natDegree_smul_le _ _).trans hp₁
    have hq₂_deg : ((a : k) ^ s • p₂).natDegree ≤ 3 :=
      (Polynomial.natDegree_smul_le _ _).trans hp₂
    have heval : ∀ x₀' ∈ J, ∀ y₀' : k,
        (abdonTorresPoly k n).eval y₀' = x₀' ^ (2 ^ n + 1) →
        ((a : k) ^ s * a₁) * y₀' + ((a : k) ^ s • p₁).eval x₀' =
          ((a : k) ^ s * a₂) * y₀' + ((a : k) ^ s • p₂).eval x₀' := fun x₀' hx₀' y₀' hy₀' ↦ by
      obtain ⟨x₀, hx₀_sdiff, rfl⟩ := Finset.mem_image.mp hx₀'
      have hx₀_not : x₀ ∉ I₁ ∪ I₂ := (Finset.mem_sdiff.mp hx₀_sdiff).2
      have hx₁ : x₀ ∉ I₁ := fun h1 ↦ hx₀_not (Finset.mem_union_left _ h1)
      have hx₂ : x₀ ∉ I₂ := fun h2 ↦ hx₀_not (Finset.mem_union_right _ h2)
      obtain ⟨j, hj⟩ := hPsurj _ (h.degree_affinePlace hk hy₀') (h.affinePlace_ne_inftyPlace hy₀')
      set i := e.symm j
      have hPei : P (e i) = h.affinePlace hy₀' := by simpa [i] using hj
      have hix : h.placeX hk hP hPne i = x₀ := φ.injective <| by
        rw [← hφ i, (h.placeX_eq_iff hk hP hPne (e i) (φ x₀)).mpr ⟨y₀', hy₀', hPei⟩]
      obtain ⟨y₀, hy₀, hPi⟩ := h.placeX_spec hk hP hPne i
      have hPi' : P i = h.affinePlace (hix ▸ hy₀ :
          (abdonTorresPoly k n).eval y₀ = x₀ ^ (2 ^ n + 1)) :=
        hPi.trans ((h.affinePlace_inj _ _).mpr ⟨hix, rfl⟩)
      have h1 := hr₁ i x₀ y₀ (φ x₀) y₀' (hix ▸ hy₀) hy₀' hPi' hPei hx₁
      have h2 := hr₂ i x₀ y₀ (φ x₀) y₀' (hix ▸ hy₀) hy₀' hPi' hPei hx₂
      have heq := h1.symm.trans h2
      simpa [Polynomial.eval_smul, smul_eq_mul, mul_add, mul_assoc] using heq
    obtain ⟨ha_mul, hp_smul⟩ :=
      h.eq_of_eval_add_eq_on_fibers hk hq₁_deg hq₂_deg hJ_card heval
    have has0 : (a : k) ^ s ≠ 0 := pow_ne_zero s a.ne_zero
    exact ⟨mul_left_cancel₀ has0 ha_mul, smul_right_injective k[X] has0 hp_smul⟩
  have hrel_all : ∀ (i : ι) (x₀ y₀ x₀' y₀' : k)
      (hy₀ : (abdonTorresPoly k n).eval y₀ = x₀ ^ (2 ^ n + 1))
      (hy₀' : (abdonTorresPoly k n).eval y₀' = x₀' ^ (2 ^ n + 1)),
      P i = h.affinePlace hy₀ → P (e i) = h.affinePlace hy₀' →
        y₀ = (a : k) ^ s * (a₀_coef * y₀' + p₀.eval x₀') := by
    intro i x₀ y₀ x₀' y₀' hy₀ hy₀' hPi hPei
    by_cases hx₀ : x₀ ∈ I₀
    · have hlt_card : I₀.card < (Finset.univ : Finset k).card := by
        rw [Finset.card_univ, hcard_k, hI₀]; have hA_sq : 4 ≤ A ^ 2 := by nlinarith
        omega
      obtain ⟨x_free, -, hx_free⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
      set I₁ : Finset k := insert x_free (I₀.erase x₀)
      have hI₁ : I₁.card = s := by
        have hnot : x_free ∉ I₀.erase x₀ := fun hn ↦ hx_free (Finset.mem_of_mem_erase hn)
        rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hx₀, hI₀]
        have hs1 : 1 ≤ s := Nat.pos_of_ne_zero fun hs0 ↦ by
          rw [hs0] at hI₀
          exact absurd (Finset.card_eq_zero.mp hI₀ ▸ hx₀) (Finset.notMem_empty _)
        omega
      have hU : (I₀ ∪ I₁).card ≤ s + 1 := by
        have hsub : I₀ ∪ I₁ ⊆ insert x_free I₀ := fun z hz ↦ by
          rcases Finset.mem_union.mp hz with hz0 | hz1
          · exact Finset.mem_insert_of_mem hz0
          · rcases Finset.mem_insert.mp hz1 with rfl | hz2
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hz2)
        exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by rw [hI₀]))
      have hx₀_not : x₀ ∉ I₁ := fun hm ↦ by
        rcases Finset.mem_insert.mp hm with hxf | hxer
        · exact hx_free (hxf ▸ hx₀)
        · exact Finset.notMem_erase x₀ I₀ hxer
      obtain ⟨a₁, p₁, _, hp₁_deg, hrel₁⟩ :=
        h.exists_fiber_linear_coeff_of_subset hk hP hPne hPsurj hm1 hm2 hcoeff he hφ hlin
          I₁ hI₁
      obtain ⟨ha_eq, hp_eq⟩ :=
        hswap I₀ I₁ hI₀ hI₁ hU a₀_coef a₁ p₀ p₁ hp₀_deg hp₁_deg
          (fun j u v u' v' hv hv' hPj hPej hu ↦ hI₀ ▸ hrel₀ j u v u' v' hv hv' hPj hPej hu)
          (fun j u v u' v' hv hv' hPj hPej hu ↦ hI₁ ▸ hrel₁ j u v u' v' hv hv' hPj hPej hu)
      rw [ha_eq, hp_eq]
      exact hI₁ ▸ hrel₁ i x₀ y₀ x₀' y₀' hy₀ hy₀' hPi hPei hx₀_not
    · exact hI₀ ▸ hrel₀ i x₀ y₀ x₀' y₀' hy₀ hy₀' hPi hPei hx₀
  set c₀ : k := a₀_coef⁻¹ * ((a : k)⁻¹) ^ s
  have hc₀ : c₀ ≠ 0 := mul_ne_zero (inv_ne_zero ha₀_ne) (pow_ne_zero s (inv_ne_zero a.ne_zero))
  set sPoly : k[X] := C a₀_coef⁻¹ * p₀.comp (C (a : k) * X + C b)
  have hsPoly_deg : sPoly.natDegree ≤ 3 := by
    refine natDegree_C_mul_le _ _ |>.trans (natDegree_comp_le.trans ?_)
    have hlin_deg : (C (a : k) * X + C b).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
        (by simp))
    exact (Nat.mul_le_mul_left _ hlin_deg).trans (by simpa using hp₀_deg)
  have heval_conf : ∀ u v : k,
      (abdonTorresPoly k n).eval v = u ^ (2 ^ n + 1) →
      (abdonTorresPoly k n).eval (c₀ * v + sPoly.eval u) = ((a : k) * u + b) ^ (2 ^ n + 1) := by
    intro u v huv
    obtain ⟨i, hi⟩ := hPsurj _ (h.degree_affinePlace hk huv) (h.affinePlace_ne_inftyPlace huv)
    obtain ⟨u', v', hv', hPei⟩ := (h.eq_inftyPlace_or_exists_affinePlace hk (hP (e i))).resolve_left
      (hPne (e i))
    have hu'_eq : u' = (a : k) * u + b := by
      rw [← hlin u, ← (h.placeX_eq_iff hk hP hPne i u).mpr ⟨v, huv, hi⟩, ← hφ i,
        (h.placeX_eq_iff hk hP hPne (e i) u').mpr ⟨v', hv', hPei⟩]
    have hv_rel := hrel_all i u v u' v' huv hv' hi hPei
    rw [hu'_eq] at hv_rel hv'
    have hinv_eq : c₀ * v + sPoly.eval u = v' := by
      have ha_ne : (a : k) ^ s ≠ 0 := pow_ne_zero s a.ne_zero
      have hev_s : sPoly.eval u = a₀_coef⁻¹ * p₀.eval ((a : k) * u + b) := by
        simp [sPoly, eval_mul, eval_comp, eval_add, eval_C, eval_X]
      rw [hev_s, hv_rel]
      dsimp only [c₀]
      calc a₀_coef⁻¹ * ((a : k)⁻¹) ^ s *
              ((a : k) ^ s * (a₀_coef * v' + p₀.eval ((a : k) * u + b))) +
            a₀_coef⁻¹ * p₀.eval ((a : k) * u + b)
          = ((a₀_coef⁻¹ * a₀_coef) * (((a : k)⁻¹) ^ s * (a : k) ^ s)) * v' +
              ((a₀_coef⁻¹ * p₀.eval ((a : k) * u + b)) * (((a : k)⁻¹) ^ s * (a : k) ^ s) +
                a₀_coef⁻¹ * p₀.eval ((a : k) * u + b)) := by ring
        _ = v' + (a₀_coef⁻¹ * p₀.eval ((a : k) * u + b) +
              a₀_coef⁻¹ * p₀.eval ((a : k) * u + b)) := by
            rw [inv_mul_cancel₀ ha₀_ne, ← mul_pow, inv_mul_cancel₀ a.ne_zero, one_pow, one_mul,
              mul_one, one_mul]
        _ = v' := by rw [CharTwo.add_self_eq_zero, add_zero]
    rw [hinv_eq, hv']
  obtain ⟨hc₀_one, ha_pow, e₀, he₀, hsPoly_eq⟩ :=
    h.conform_rigidity_of_eval_abdonTorresPoly hk hc₀ (a : k) b hsPoly_deg heval_conf
  set σ₀ : F ≃ₐ[k] F := h.autOfTriple hk ha_pow he₀
  set σ : F ≃ₐ[k] F := σ₀⁻¹
  have hσ_mem : σ ∈ Divisor.autStabilizer (Divisor.goppaEvalDivisor P)
      ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
    rw [h.autStabilizer_abdonTorresCode_eq_top hk hPinj hP hPne hPsurj]; trivial
  refine ⟨⟨σ, hσ_mem⟩, ?_⟩
  apply (LinearCode.permutationAutEquivPerm (Divisor.goppaEvalCode hP hcoeff)).injective
  apply Subtype.ext; ext i
  apply hPinj
  change P ((LinearCode.permutationAutEquivPerm (Divisor.goppaEvalCode hP hcoeff)
      (Divisor.goppaCodeAutHom hPinj hP hcoeff ⟨σ, hσ_mem⟩) : Equiv.Perm ι) i) = P (e i)
  rw [Divisor.goppaCodeAutHom_apply_place hPinj hP hcoeff ⟨σ, hσ_mem⟩ i]
  obtain ⟨u, v, huv, hPi⟩ := (h.eq_inftyPlace_or_exists_affinePlace hk (hP i)).resolve_left (hPne i)
  obtain ⟨u', v', hv', hPei⟩ := (h.eq_inftyPlace_or_exists_affinePlace hk (hP (e i))).resolve_left
    (hPne (e i))
  have hu'_eq : u' = (a : k) * u + b := by
    rw [← hlin u, ← (h.placeX_eq_iff hk hP hPne i u).mpr ⟨v, huv, hPi⟩, ← hφ i,
      (h.placeX_eq_iff hk hP hPne (e i) u').mpr ⟨v', hv', hPei⟩]
  have hv_rel := hrel_all i u v u' v' huv hv' hPi hPei
  rw [hu'_eq] at hv_rel
  have hv'_eq : v' = c₀ * v + sPoly.eval u := by
    have hev_s : sPoly.eval u = a₀_coef⁻¹ * p₀.eval ((a : k) * u + b) := by
      simp [sPoly, eval_mul, eval_comp, eval_add, eval_C, eval_X]
    rw [hev_s, hv_rel]
    dsimp only [c₀]
    symm
    calc a₀_coef⁻¹ * ((a : k)⁻¹) ^ s *
            ((a : k) ^ s * (a₀_coef * v' + p₀.eval ((a : k) * u + b))) +
          a₀_coef⁻¹ * p₀.eval ((a : k) * u + b)
        = ((a₀_coef⁻¹ * a₀_coef) * (((a : k)⁻¹) ^ s * (a : k) ^ s)) * v' +
            ((a₀_coef⁻¹ * p₀.eval ((a : k) * u + b)) * (((a : k)⁻¹) ^ s * (a : k) ^ s) +
              a₀_coef⁻¹ * p₀.eval ((a : k) * u + b)) := by ring
      _ = v' := by
          rw [inv_mul_cancel₀ ha₀_ne, ← mul_pow, inv_mul_cancel₀ a.ne_zero, one_pow, one_mul,
            mul_one, one_mul, CharTwo.add_self_eq_zero, add_zero]
  have hv'_simpl : v' = v + ((((a : k)⁻¹ * b) ^ (2 ^ n) * u) ^ 2 +
      ((a : k)⁻¹ * b) ^ (2 ^ n) * u + (e₀ ^ (2 ^ n)) ^ (2 ^ n)) := by
    rw [hv'_eq, hc₀_one, one_mul, hsPoly_eq]
    have ha_inv_pow : ((a : k)⁻¹) ^ (2 ^ n) = (a : k) := by
      rw [inv_pow]
      exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ, ha_pow])
    have he₀_pow : (e₀ ^ (2 ^ n)) ^ (2 ^ n) = e₀ := by
      rw [← pow_mul, ← sq]; exact pow_card_sq_local hk e₀
    simp only [eval_add, eval_C, eval_mul, eval_X, eval_pow, mul_pow, ha_inv_pow, he₀_pow]
    ring
  have hσ_eq : σ = h.autOfTriple hk (autTripleInv_fst_pow ha_pow)
      (@eval_abdonTorresPoly_autTripleInv k _ _ h.char_two n hk _ _ _ ha_pow he₀) :=
    h.autOfTriple_inv hk ha_pow he₀
  dsimp only; rw [hPi, hPei, hσ_eq, h.autOfTriple_smul_affinePlace, h.affinePlace_inj]
  refine ⟨?_, ?_⟩
  · simp [mul_add, hu'_eq]
  · rw [hv'_simpl]; ring

/-- **Theorem 5.8**: For `2^n + 1 ≤ m ≤ ((2^n)^3 - 3 * 2^n - 2) / 2`, the
permutation automorphism group `TauCeti.permutationAut (h.abdonTorresCode hP hPne m)` is
isomorphic to `F ≃ₐ[k] F` (`Aut(Y_2 / 𝔽_{q^2})`), proved directly under standard Lean axioms
(without Wesemeyer's theorem). -/
noncomputable def abdonTorresCode_permutationAutEquiv_aut_mid {ι : Type*} [Fintype ι]
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q)
    {m : ℕ} (hm1 : 2 ^ n + 1 ≤ m) (hm2 : m ≤ ((2 ^ n) ^ 3 - 3 * 2 ^ n - 2) / 2) :
    TauCeti.permutationAut (h.abdonTorresCode hP hPne m) ≃* (F ≃ₐ[k] F) :=
  have hcoeff : ∀ i : ι, ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace).coeff (P i) = 0 :=
    fun i ↦ by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne i), mul_zero]
  (MulEquiv.subgroupCongr (congrArg TauCeti.permutationAut (by
    rw [h.abdonTorresCode_def, h.onePointCode_def]))).trans
    ((MulEquiv.ofBijective (Divisor.goppaCodeAutHom hPinj hP hcoeff)
      (h.abdonTorresCode_permutationAutEquiv_aut_mid_aux hk hPinj hP hPne hPsurj hm1 hm2
        hcoeff)).symm.trans
      (h.autStabilizer_abdonTorresCode_equiv hk hPinj hP hPne hPsurj m))

/-- **Repaired combined automorphism group theorem (`L1225`)**: for
`2^n + 1 ≤ m ≤ ((2^n)^3 + (2^n)^2 - 4 * 2^n - 6) / 2`,
`TauCeti.permutationAut (h.abdonTorresCode hP hPne m) ≃* (F ≃ₐ[k] F)`, under standard Lean
axioms. -/
noncomputable def abdonTorresCode_permutationAutEquiv_aut {ι : Type*} [Fintype ι]
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q)
    {m : ℕ} (hm1 : 2 ^ n + 1 ≤ m)
    (hm2 : m ≤ ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 4 * 2 ^ n - 6) / 2) :
    TauCeti.permutationAut (h.abdonTorresCode hP hPne m) ≃* (F ≃ₐ[k] F) := by
  by_cases hm_mid : m ≤ ((2 ^ n) ^ 3 - 3 * 2 ^ n - 2) / 2
  · exact h.abdonTorresCode_permutationAutEquiv_aut_mid hk hPinj hP hPne hPsurj hm1 hm_mid
  · set A := 2 ^ (n - 1)
    have hA2 : 2 ≤ A := two_le_two_pow_pred h.two_le
    have h2n : 2 ^ n = 2 * A := h.two_pow_eq_two_mul
    have hM : dualParam n = 4 * A ^ 3 + 2 * A ^ 2 - 2 * A - 2 :=
      dualParam_eq_of_two_le h.two_le
    have hub_mid : ((2 ^ n) ^ 3 - 3 * 2 ^ n - 2) / 2 = 4 * A ^ 3 - 3 * A - 1 :=
      ub_div_two_eq h.two_le
    have hub_all : ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 4 * 2 ^ n - 6) / 2 =
        4 * A ^ 3 + 2 * A ^ 2 - 4 * A - 3 := by
      rw [h2n, Nat.sub_sub, Nat.sub_sub]
      have hA_sq : 4 ≤ A ^ 2 := by rw [sq]; exact Nat.mul_le_mul hA2 hA2
      have hA_cu : 4 * A ≤ A ^ 3 := by
        rw [show A ^ 3 = A ^ 2 * A by ring]; exact Nat.mul_le_mul_right A hA_sq
      have h1 : 4 * (2 * A) + 6 ≤ (2 * A) ^ 3 + (2 * A) ^ 2 := by
        have : (2 * A) ^ 3 = 8 * A ^ 3 := by ring
        have : (2 * A) ^ 2 = 4 * A ^ 2 := by ring
        omega
      have h2 : 4 * A + 3 ≤ 4 * A ^ 3 + 2 * A ^ 2 := by omega
      have hmul : (2 * A) ^ 3 + (2 * A) ^ 2 - (4 * (2 * A) + 6) =
          2 * (4 * A ^ 3 + 2 * A ^ 2 - (4 * A + 3)) := by
        zify [h1, h2]; ring
      rw [hmul, Nat.mul_div_right _ (by decide)]
    have hA_sq : 4 ≤ A ^ 2 := by rw [sq]; exact Nat.mul_le_mul hA2 hA2
    have hA_cu : 4 * A ≤ A ^ 3 := by
      rw [show A ^ 3 = A ^ 2 * A by ring]; exact Nat.mul_le_mul_right A hA_sq
    have h2A2_A3 : 2 * A ^ 2 ≤ A ^ 3 := by
      rw [show A ^ 3 = A * A ^ 2 by ring]; exact Nat.mul_le_mul_right _ hA2
    have hm_le_M : m ≤ dualParam n := by rw [hub_all] at hm2; rw [hM]; omega
    set m' := dualParam n - m
    have hm'1 : 2 ^ n + 1 ≤ m' := by dsimp only [m']; rw [hub_all] at hm2; rw [hM, h2n]; omega
    have hm'2 : m' ≤ ((2 ^ n) ^ 3 - 3 * 2 ^ n - 2) / 2 := by
      rw [hub_mid] at hm_mid ⊢
      have h3A_pos : 3 * A + 1 ≤ 4 * A ^ 3 := by omega
      have h_m_lb : 4 * A ^ 3 - 3 * A ≤ m := by omega
      dsimp only [m']; rw [hM]; omega
    have hdual_eq : TauCeti.permutationAut (h.abdonTorresCode hP hPne m) =
        TauCeti.permutationAut (h.abdonTorresCode hP hPne m') := by
      rw [h.abdonTorresCode_def, h.abdonTorresCode_def,
        show (m' : ℤ) = (dualParam n : ℤ) - (m : ℤ) from Nat.cast_sub hm_le_M]
      exact h.permutationAut_onePointCode_dual hk hPinj hP hPne hPsurj (m : ℤ)
    exact (MulEquiv.subgroupCongr hdual_eq).trans
      (h.abdonTorresCode_permutationAutEquiv_aut_mid hk hPinj hP hPne hPsurj hm'1 hm'2)

end MidCodeAutProof

section ErrataAndClassification

variable [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2)
include hk

omit [Field F] [Algebra k F] h in
private lemma blockAffine_natCard_eq :
    Nat.card ((k → Equiv.Perm (Fin (2 ^ (n - 1)))) ⋊[blockAffineAction k (Fin (2 ^ (n - 1)))]
        AffinePerm1 k) =
      ((2 ^ (n - 1)).factorial) ^ ((2 ^ n) ^ 2) * ((2 ^ n) ^ 2 * ((2 ^ n) ^ 2 - 1)) := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  rw [SemidirectProduct.card, natCard_affinePerm1 k, hk, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_eq_nat_card, hk]

private lemma aut_natCard_lt_blockAffine :
    Nat.card (F ≃ₐ[k] F) <
      Nat.card ((k → Equiv.Perm (Fin (2 ^ (n - 1)))) ⋊[blockAffineAction k (Fin (2 ^ (n - 1)))]
        AffinePerm1 k) := by
  set A := 2 ^ (n - 1)
  have hA2 : 2 ≤ A := two_le_two_pow_pred h.two_le
  have h2n : 2 ^ n = 2 * A := h.two_pow_eq_two_mul
  have hAut : Nat.card (F ≃ₐ[k] F) = (2 * A + 1) * (4 * A ^ 3) := by
    rw [h.natCard_aut hk, h2n,
      show (2 * A + 1) * (2 * A) ^ 3 = 2 * ((2 * A + 1) * (4 * A ^ 3)) by ring,
      Nat.mul_div_right _ (by decide)]
  have hM : 4 ≤ (2 ^ n) ^ 2 := by rw [h2n]; nlinarith
  have hfac : 2 ≤ A.factorial := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hA2
    rw [hr]
    calc 2 = Nat.factorial 2 := rfl
      _ ≤ Nat.factorial (r + 2) := Nat.factorial_le (by omega)
  have hpow1 : ((2 ^ n) ^ 2) ^ 2 ≤ 2 ^ ((2 ^ n) ^ 2) := sq_le_two_pow_of_four_le hM
  have hpow2 : 2 ^ ((2 ^ n) ^ 2) ≤ (A.factorial) ^ ((2 ^ n) ^ 2) :=
    Nat.pow_le_pow_left hfac _
  have hsq : ((2 ^ n) ^ 2) ^ 2 = 16 * A ^ 4 := by rw [h2n]; ring
  have haff_pos : 1 ≤ (2 ^ n) ^ 2 * ((2 ^ n) ^ 2 - 1) := by
    have hsub1 : 1 ≤ (2 ^ n) ^ 2 - 1 := by omega
    exact Nat.mul_pos (by omega) hsub1
  have hlt_main : (2 * A + 1) * (4 * A ^ 3) < 16 * A ^ 4 := by nlinarith
  rw [hAut, blockAffine_natCard_eq (k := k) hk]
  calc (2 * A + 1) * (4 * A ^ 3) < 16 * A ^ 4 := hlt_main
    _ = ((2 ^ n) ^ 2) ^ 2 := hsq.symm
    _ ≤ 2 ^ ((2 ^ n) ^ 2) := hpow1
    _ ≤ (A.factorial) ^ ((2 ^ n) ^ 2) := hpow2
    _ = (A.factorial) ^ ((2 ^ n) ^ 2) * 1 := (mul_one _).symm
    _ ≤ (A.factorial) ^ ((2 ^ n) ^ 2) * ((2 ^ n) ^ 2 * ((2 ^ n) ^ 2 - 1)) :=
      Nat.mul_le_mul_left _ haff_pos

/-- **Disproof of the printed combined upper bound (`L1225`)**: at
`m₀ = ((2^n)^3 + (2^n)^2 - 4 * 2^n - 2) / 2`, `m₀` satisfies `2^n + 1 ≤ m₀`, yet
`|Aut(F / k)| < |Aut(C_{m₀})|` and `TauCeti.permutationAut (C_{m₀})` is not isomorphic to
`F ≃ₐ[k] F`. -/
theorem not_nonempty_abdonTorresCode_permutationAutEquiv_L1225 {ι : Type*} [Finite ι]
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q) :
    let m₀ := ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 4 * 2 ^ n - 2) / 2
    2 ^ n + 1 ≤ m₀ ∧
      Nat.card (F ≃ₐ[k] F) < Nat.card (TauCeti.permutationAut (h.abdonTorresCode hP hPne m₀)) ∧
      IsEmpty (TauCeti.permutationAut (h.abdonTorresCode hP hPne m₀) ≃* (F ≃ₐ[k] F)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  set m₀ := ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 4 * 2 ^ n - 2) / 2
  set A := 2 ^ (n - 1)
  have hA2 : 2 ≤ A := two_le_two_pow_pred h.two_le
  have h2n : 2 ^ n = 2 * A := h.two_pow_eq_two_mul
  have hA_sq : 4 ≤ A ^ 2 := by rw [sq]; exact Nat.mul_le_mul hA2 hA2
  have hA_cu : 4 * A ≤ A ^ 3 := by
    rw [show A ^ 3 = A ^ 2 * A by ring]; exact Nat.mul_le_mul_right A hA_sq
  have hm₀_eq : m₀ = 4 * A ^ 3 + 2 * A ^ 2 - 4 * A - 1 := by
    dsimp only [m₀]; rw [h2n, Nat.sub_sub, Nat.sub_sub]
    have h1 : 4 * (2 * A) + 2 ≤ (2 * A) ^ 3 + (2 * A) ^ 2 := by
      have : (2 * A) ^ 3 = 8 * A ^ 3 := by ring
      have : (2 * A) ^ 2 = 4 * A ^ 2 := by ring
      omega
    have h2 : 4 * A + 1 ≤ 4 * A ^ 3 + 2 * A ^ 2 := by omega
    have hmul : (2 * A) ^ 3 + (2 * A) ^ 2 - (4 * (2 * A) + 2) =
        2 * (4 * A ^ 3 + 2 * A ^ 2 - (4 * A + 1)) := by
      zify [h1, h2]; ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  have hlb_eq : ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 4 * 2 ^ n - 4) / 2 =
      4 * A ^ 3 + 2 * A ^ 2 - 4 * A - 2 := by
    rw [h2n, Nat.sub_sub, Nat.sub_sub]
    have h1 : 4 * (2 * A) + 4 ≤ (2 * A) ^ 3 + (2 * A) ^ 2 := by
      have : (2 * A) ^ 3 = 8 * A ^ 3 := by ring
      have : (2 * A) ^ 2 = 4 * A ^ 2 := by ring
      omega
    have h2 : 4 * A + 2 ≤ 4 * A ^ 3 + 2 * A ^ 2 := by omega
    have hmul : (2 * A) ^ 3 + (2 * A) ^ 2 - (4 * (2 * A) + 4) =
        2 * (4 * A ^ 3 + 2 * A ^ 2 - (4 * A + 2)) := by
      zify [h1, h2]; ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  have hub_eq : ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 3 * 2 ^ n - 4) / 2 =
      4 * A ^ 3 + 2 * A ^ 2 - 3 * A - 2 := by
    rw [h2n, Nat.sub_sub, Nat.sub_sub]
    have h1 : 3 * (2 * A) + 4 ≤ (2 * A) ^ 3 + (2 * A) ^ 2 := by
      have : (2 * A) ^ 3 = 8 * A ^ 3 := by ring
      have : (2 * A) ^ 2 = 4 * A ^ 2 := by ring
      omega
    have h2 : 3 * A + 2 ≤ 4 * A ^ 3 + 2 * A ^ 2 := by omega
    have hmul : (2 * A) ^ 3 + (2 * A) ^ 2 - (3 * (2 * A) + 4) =
        2 * (4 * A ^ 3 + 2 * A ^ 2 - (3 * A + 2)) := by
      zify [h1, h2]; ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  have hm_ge : 2 ^ n + 1 ≤ m₀ := by rw [hm₀_eq, h2n]; omega
  have hm_block : ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 4 * 2 ^ n - 4) / 2 ≤ m₀ ∧
      m₀ ≤ ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 3 * 2 ^ n - 4) / 2 := by
    rw [hlb_eq, hub_eq, hm₀_eq]; omega
  have heq := h.abdonTorresCode_permutationAutEquiv_blockAffine hk hPinj hP hPne hPsurj
    (Or.inr hm_block)
  have hcard_lt : Nat.card (F ≃ₐ[k] F) <
      Nat.card (TauCeti.permutationAut (h.abdonTorresCode hP hPne m₀)) := by
    rw [Nat.card_congr heq.toEquiv]; exact h.aut_natCard_lt_blockAffine hk
  exact ⟨hm_ge, hcard_lt, ⟨fun e ↦ hcard_lt.ne' (Nat.card_congr e.toEquiv)⟩⟩

/-- **Complete classification of `Aut(C_m)` across all `m : ℕ`**: every `m : ℕ` lies in one of
three disjoint regimes—full symmetric group, block-affine wreath product, or curve automorphism
group—with the corresponding `MulEquiv` on `TauCeti.permutationAut (h.abdonTorresCode hP hPne m)`.
-/
theorem abdonTorresCode_permutationAut_classification {ι : Type*} [Finite ι]
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q) (m : ℕ) :
    ((m ≤ 2 ^ (n - 1) - 1 ∨ ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 3 * 2 ^ n - 2) / 2 ≤ m) ∧
        Nonempty (TauCeti.permutationAut (h.abdonTorresCode hP hPne m) ≃* Equiv.Perm ι)) ∨
      (((2 ^ (n - 1) ≤ m ∧ m ≤ 2 ^ n) ∨
          (((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 4 * 2 ^ n - 4) / 2 ≤ m ∧
            m ≤ ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 3 * 2 ^ n - 4) / 2)) ∧
        Nonempty (TauCeti.permutationAut (h.abdonTorresCode hP hPne m) ≃*
          ((k → Equiv.Perm (Fin (2 ^ (n - 1)))) ⋊[blockAffineAction k (Fin (2 ^ (n - 1)))]
            AffinePerm1 k))) ∨
      ((2 ^ n + 1 ≤ m ∧ m ≤ ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 4 * 2 ^ n - 6) / 2) ∧
        Nonempty (TauCeti.permutationAut (h.abdonTorresCode hP hPne m) ≃* (F ≃ₐ[k] F))) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  set A := 2 ^ (n - 1)
  have hA2 : 2 ≤ A := two_le_two_pow_pred h.two_le
  have h2n : 2 ^ n = 2 * A := h.two_pow_eq_two_mul
  have hA_sq : 4 ≤ A ^ 2 := by rw [sq]; exact Nat.mul_le_mul hA2 hA2
  have hA_cu : 4 * A ≤ A ^ 3 := by
    rw [show A ^ 3 = A ^ 2 * A by ring]; exact Nat.mul_le_mul_right A hA_sq
  have hhi1 : ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 3 * 2 ^ n - 2) / 2 =
      4 * A ^ 3 + 2 * A ^ 2 - 3 * A - 1 := by
    rw [h2n, Nat.sub_sub, Nat.sub_sub]
    have h1 : 3 * (2 * A) + 2 ≤ (2 * A) ^ 3 + (2 * A) ^ 2 := by
      have : (2 * A) ^ 3 = 8 * A ^ 3 := by ring
      have : (2 * A) ^ 2 = 4 * A ^ 2 := by ring
      omega
    have h2 : 3 * A + 1 ≤ 4 * A ^ 3 + 2 * A ^ 2 := by omega
    have hmul : (2 * A) ^ 3 + (2 * A) ^ 2 - (3 * (2 * A) + 2) =
        2 * (4 * A ^ 3 + 2 * A ^ 2 - (3 * A + 1)) := by
      zify [h1, h2]; ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  have hhi2_lo : ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 4 * 2 ^ n - 4) / 2 =
      4 * A ^ 3 + 2 * A ^ 2 - 4 * A - 2 := by
    rw [h2n, Nat.sub_sub, Nat.sub_sub]
    have h1 : 4 * (2 * A) + 4 ≤ (2 * A) ^ 3 + (2 * A) ^ 2 := by
      have : (2 * A) ^ 3 = 8 * A ^ 3 := by ring
      have : (2 * A) ^ 2 = 4 * A ^ 2 := by ring
      omega
    have h2 : 4 * A + 2 ≤ 4 * A ^ 3 + 2 * A ^ 2 := by omega
    have hmul : (2 * A) ^ 3 + (2 * A) ^ 2 - (4 * (2 * A) + 4) =
        2 * (4 * A ^ 3 + 2 * A ^ 2 - (4 * A + 2)) := by
      zify [h1, h2]; ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  have hhi2_hi : ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 3 * 2 ^ n - 4) / 2 =
      4 * A ^ 3 + 2 * A ^ 2 - 3 * A - 2 := by
    rw [h2n, Nat.sub_sub, Nat.sub_sub]
    have h1 : 3 * (2 * A) + 4 ≤ (2 * A) ^ 3 + (2 * A) ^ 2 := by
      have : (2 * A) ^ 3 = 8 * A ^ 3 := by ring
      have : (2 * A) ^ 2 = 4 * A ^ 2 := by ring
      omega
    have h2 : 3 * A + 2 ≤ 4 * A ^ 3 + 2 * A ^ 2 := by omega
    have hmul : (2 * A) ^ 3 + (2 * A) ^ 2 - (3 * (2 * A) + 4) =
        2 * (4 * A ^ 3 + 2 * A ^ 2 - (3 * A + 2)) := by
      zify [h1, h2]; ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  have hhi3 : ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 4 * 2 ^ n - 6) / 2 =
      4 * A ^ 3 + 2 * A ^ 2 - 4 * A - 3 := by
    rw [h2n, Nat.sub_sub, Nat.sub_sub]
    have h1 : 4 * (2 * A) + 6 ≤ (2 * A) ^ 3 + (2 * A) ^ 2 := by
      have : (2 * A) ^ 3 = 8 * A ^ 3 := by ring
      have : (2 * A) ^ 2 = 4 * A ^ 2 := by ring
      omega
    have h2 : 4 * A + 3 ≤ 4 * A ^ 3 + 2 * A ^ 2 := by omega
    have hmul : (2 * A) ^ 3 + (2 * A) ^ 2 - (4 * (2 * A) + 6) =
        2 * (4 * A ^ 3 + 2 * A ^ 2 - (4 * A + 3)) := by
      zify [h1, h2]; ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  by_cases h1 : m ≤ 2 ^ (n - 1) - 1 ∨ ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 3 * 2 ^ n - 2) / 2 ≤ m
  · exact Or.inl ⟨h1, ⟨h.abdonTorresCode_permutationAutEquiv_perm hk hPinj hP hPne hPsurj h1⟩⟩
  · by_cases h2 : (2 ^ (n - 1) ≤ m ∧ m ≤ 2 ^ n) ∨
        (((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 4 * 2 ^ n - 4) / 2 ≤ m ∧
          m ≤ ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 3 * 2 ^ n - 4) / 2)
    · exact Or.inr (Or.inl ⟨h2, ⟨h.abdonTorresCode_permutationAutEquiv_blockAffine hk hPinj hP hPne
        hPsurj h2⟩⟩)
    · have h3 : 2 ^ n + 1 ≤ m ∧ m ≤ ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 4 * 2 ^ n - 6) / 2 := by
        rw [hhi1] at h1; rw [hhi2_lo, hhi2_hi] at h2; rw [hhi3]; rw [h2n] at h2 ⊢; omega
      exact Or.inr (Or.inr ⟨h3, ⟨h.abdonTorresCode_permutationAutEquiv_aut hk hPinj hP hPne
        hPsurj h3.1 h3.2⟩⟩)

end ErrataAndClassification

end IsAbdonTorresCoordinates

/-- **Concrete `𝔽_{16}` (`GaloisField 2 4`, `n = 2`, `q = 4`) counterexample to `L1225`**:
there exists an Abdón–Torres function field over `𝔽_{16}` for which `m₀ = 31` satisfies
`q + 1 ≤ m₀ ≤ (q^3 + q^2 - 4q - 2)/2`, yet `|Aut(F / 𝔽_{16})| = 160 < 15728640 = |Aut(C_31)|`,
so `Aut(C_31)` is not isomorphic to `Aut(F / 𝔽_{16})`. -/
theorem exists_abdonTorresCode_counterexample_L1225 :
    ∃ (F : Type) (_ : Field F) (_ : Algebra (GaloisField 2 4) F) (x y : F)
      (h : IsAbdonTorresCoordinates (GaloisField 2 4) 2 x y)
      (hk : Nat.card (GaloisField 2 4) = (2 ^ 2) ^ 2),
      let m₀ := ((2 ^ 2) ^ 3 + (2 ^ 2) ^ 2 - 4 * 2 ^ 2 - 2) / 2
      m₀ = 31 ∧ 2 ^ 2 + 1 ≤ m₀ ∧
        Nat.card (F ≃ₐ[GaloisField 2 4] F) = 160 ∧
        Nat.card (TauCeti.permutationAut
          (h.abdonTorresCode (h.degree_canonicalPlaceEnum hk)
            h.canonicalPlaceEnum_ne_inftyPlace m₀)) = 15728640 ∧
        IsEmpty (TauCeti.permutationAut
          (h.abdonTorresCode (h.degree_canonicalPlaceEnum hk)
            h.canonicalPlaceEnum_ne_inftyPlace m₀) ≃* (F ≃ₐ[GaloisField 2 4] F)) := by
  classical
  have hk : Nat.card (GaloisField 2 4) = (2 ^ 2) ^ 2 := by
    rw [GaloisField.card 2 4 (by omega)]; norm_num
  obtain ⟨F, hF, halg, x, y, h⟩ := exists_isAbdonTorresCoordinates (GaloisField 2 4) (le_refl 2)
  let _ := hF; let _ := halg
  let _ : Finite h.FiniteRationalIdx := Subtype.finite
  let _ : Fintype h.FiniteRationalIdx := Fintype.ofFinite _
  set m₀ := ((2 ^ 2) ^ 3 + (2 ^ 2) ^ 2 - 4 * 2 ^ 2 - 2) / 2
  have hm₀ : m₀ = 31 := by norm_num [m₀]
  have hm_block : ((2 ^ 2) ^ 3 + (2 ^ 2) ^ 2 - 4 * 2 ^ 2 - 4) / 2 ≤ m₀ ∧
      m₀ ≤ ((2 ^ 2) ^ 3 + (2 ^ 2) ^ 2 - 3 * 2 ^ 2 - 4) / 2 := by
    rw [hm₀]; constructor <;> decide
  have heq := h.abdonTorresCode_permutationAutEquiv_blockAffine hk h.canonicalPlaceEnum_injective
    (h.degree_canonicalPlaceEnum hk) h.canonicalPlaceEnum_ne_inftyPlace
    (fun _ hQ hne ↦ h.canonicalPlaceEnum_surjective hk hQ hne) (Or.inr hm_block)
  have hcard_code : Nat.card (TauCeti.permutationAut
      (h.abdonTorresCode (h.degree_canonicalPlaceEnum hk)
        h.canonicalPlaceEnum_ne_inftyPlace m₀)) = 15728640 := by
    rw [Nat.card_congr heq.toEquiv,
      IsAbdonTorresCoordinates.blockAffine_natCard_eq (k := GaloisField 2 4) hk]; norm_num
  have hcard_aut : Nat.card (F ≃ₐ[GaloisField 2 4] F) = 160 := by
    rw [h.natCard_aut hk]; norm_num
  obtain ⟨hm_ge, _, his_empty⟩ :=
    h.not_nonempty_abdonTorresCode_permutationAutEquiv_L1225 hk h.canonicalPlaceEnum_injective
      (h.degree_canonicalPlaceEnum hk) h.canonicalPlaceEnum_ne_inftyPlace
      (fun _ hQ hne ↦ h.canonicalPlaceEnum_surjective hk hQ hne)
  exact ⟨F, hF, halg, x, y, h, hk, hm₀, hm_ge, hcard_aut, hcard_code, his_empty⟩

end Papers.arxiv_2511_21292
