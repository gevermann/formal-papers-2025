module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaofeng Guan, Gaojun Luo, Lan Luo,
   Yangyang Fei, Hong Wang, "Generalized Repetition Codes and Their Application to HARQ",
   arXiv:2511.15207 (v1), https://arxiv.org/abs/2511.15207. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15207.TypeIIQuasiCyclic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Type-II Quasi-Cyclic Code Examples (Examples 5 and 8)

1-generator Type-II quasi-cyclic equivalence for Example 5 (`[(15, 2), 6, 11]_2`) and exact
sub-block and sub-Hamming distance hierarchies (`(d_1, d_2, d_3) = (5, 8, 9)` and
`(5, 12, 20)`) for Example 8 (`[30, 6, 20]_{11}` and `[15, 4]_2`) (`arXiv:2511.15207v1`,
Examples 5 and 8).
-/

public section

open scoped Matrix
open Finset Matrix Polynomial

namespace Papers.arxiv_2511_15207

local instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-! ### 1. Polynomial Modular Reduction Helpers and Example 5 Equivalence -/

section Example5Equivalence

private lemma poly_mod_eq_of_dvd_sub {F : Type*} [Field F] {p r M : F[X]} (hM : M ≠ 0)
    (hdvd : M ∣ p - r) (hdeg : r.degree < M.degree) : p % M = r :=
  eq_of_sub_eq_zero <| Polynomial.eq_zero_of_dvd_of_degree_lt (p := M)
    (by
      have h1 : M ∣ p - p % M := ⟨p / M, (eq_sub_of_add_eq (EuclideanDomain.div_add_mod p M)).symm⟩
      rw [show p % M - r = (p - r) - (p - p % M) by ring]; exact dvd_sub hdvd h1)
    ((Polynomial.degree_sub_le _ _).trans_lt (max_lt (Polynomial.degree_mod_lt _ hM) hdeg))

private lemma poly_mod_eq_mod_of_dvd_sub {F : Type*} [Field F] {p q M : F[X]} (hM : M ≠ 0)
    (hdvd : M ∣ p - q) : p % M = q % M :=
  poly_mod_eq_of_dvd_sub hM (by
    have h2 : M ∣ q - q % M :=
      ⟨q / M, (eq_sub_of_add_eq (EuclideanDomain.div_add_mod q M)).symm⟩
    simpa only [sub_add_sub_cancel] using dvd_add hdvd h2) (Polynomial.degree_mod_lt _ hM)

private lemma natDegree_mod_lt_of_eq {F : Type*} [Field F] {a h : F[X]} {k : ℕ}
    (hk : 0 < k) (hh : h.natDegree = k) : (a % h).natDegree < k := by
  have hh0 : h ≠ 0 := fun h0 ↦ by simp [h0] at hh; omega
  rw [← hh]; by_cases ha0 : a % h = 0
  · rw [ha0, Polynomial.natDegree_zero, hh]; exact hk
  · exact (Polynomial.natDegree_lt_iff_degree_lt ha0).mpr
      ((Polynomial.degree_mod_lt _ hh0).trans_eq (Polynomial.degree_eq_natDegree hh0))

private lemma degree_sum_C_mul_X_pow_lt {F : Type*} [Field F] {ι : Type*} (S : Finset ι)
    (c : ι → F) (e : ι → ℕ) {n : ℕ} (hn : 0 < n) (he : ∀ x ∈ S, e x < n) :
    (∑ x ∈ S, C (c x) * X ^ e x).degree < (X ^ n - 1 : F[X]).degree := by
  rw [show (X ^ n - 1 : F[X]).degree = ((n : ℕ) : WithBot ℕ) by
    simpa only [C_1] using Polynomial.degree_X_pow_sub_C hn (1 : F)]
  exact (Polynomial.degree_sum_le S _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr
    fun x hx ↦ ((Polynomial.degree_mul_le _ _).trans
      (add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le _))).trans_lt
      (by rw [zero_add]; exact WithBot.coe_lt_coe.mpr (he x hx)))

private lemma X_pow_sub_X_pow_mod_dvd {F : Type*} [CommRing F] {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (X ^ n - 1 : F[X]) ∣ (X ^ k - X ^ (k % n)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases lt_or_ge k n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt, sub_self]; exact dvd_zero _
    · rw [Nat.mod_eq_sub_mod hge, show (X ^ k - X ^ ((k - n) % n) : F[X]) =
        X ^ (k - n) * (X ^ n - 1) + (X ^ (k - n) - X ^ ((k - n) % n)) by
          rw [mul_sub, ← pow_add, Nat.sub_add_cancel hge, mul_one]; ring]
      exact dvd_add (dvd_mul_left _ _) (ih (k - n) (by omega))

private lemma poly_eq_sum_fin_of_natDegree_lt {F : Type*} [Semiring F] {n : ℕ} {p : F[X]}
    (hp : p.natDegree < n) : p = ∑ k : Fin n, C (p.coeff k.1) * X ^ k.1 := by
  ext m; rw [finsetSum_coeff]; simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rcases lt_or_ge m n with hmn | hmn
  · rw [eq_comm, Finset.sum_eq_single (⟨m, hmn⟩ : Fin n)]
    · simp
    · intro b _ hb; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hb
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hp hmn), Finset.sum_eq_zero]
    exact fun b _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega

private lemma polyToCodeword_X_pow_mul_sum_C {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (i : ℕ) (c : Fin n → F) (j : Fin n) :
    TauCeti.polyToCodeword n ((X ^ i * ∑ k : Fin n, C (c k) * X ^ k.1) % (X ^ n - 1)) j =
      c ⟨(j.1 + n - i % n) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  have hn : 0 < n := NeZero.pos n
  let M : F[X] := X ^ n - 1
  have hM0 : M ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one dvd_rfl
  let r : F[X] := ∑ k : Fin n, C (c k) * X ^ ((k.1 + i) % n)
  have hr_deg : r.degree < M.degree :=
    degree_sum_C_mul_X_pow_lt Finset.univ c (fun k ↦ (k.1 + i) % n) hn fun _ _ ↦ Nat.mod_lt _ hn
  have hdvd : M ∣ (X ^ i * ∑ k : Fin n, C (c k) * X ^ k.1) - r := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.dvd_sum fun k _ ↦ ?_
    rw [show X ^ i * (C (c k) * X ^ k.1) - C (c k) * X ^ ((k.1 + i) % n) =
        C (c k) * (X ^ (k.1 + i) - X ^ ((k.1 + i) % n)) by
      rw [← mul_assoc, mul_comm (X ^ i) (C (c k)), mul_assoc, ← pow_add, add_comm i k.1]; ring]
    exact dvd_mul_of_dvd_right (X_pow_sub_X_pow_mod_dvd hn _) _
  rw [poly_mod_eq_of_dvd_sub hM0 hdvd hr_deg, TauCeti.polyToCodeword_apply, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  let k₀ : Fin n := ⟨(j.1 + n - i % n) % n, Nat.mod_lt _ hn⟩
  have hi_lt : i % n < n := Nat.mod_lt i hn
  have hk0_mod : (k₀.1 + i) % n = j.1 := by
    have h1 : (k₀.1 + i) % n = (j.1 + n - i % n + i) % n := by dsimp [k₀]; rw [Nat.mod_add_mod]
    have hdiv := Nat.div_add_mod i n
    have hsub : j.1 + n - i % n + i % n = j.1 + n := Nat.sub_add_cancel (by omega)
    have h2 : j.1 + n - i % n + i = j.1 + n * (1 + i / n) := by
      calc j.1 + n - i % n + i = j.1 + n - i % n + (n * (i / n) + i % n) := by rw [hdiv]
        _ = (j.1 + n - i % n + i % n) + n * (i / n) := by ring
        _ = j.1 + n * (1 + i / n) := by rw [hsub]; ring
    rw [h1, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
  rw [Finset.sum_eq_single k₀]
  · exact ite_eq_left_iff.mpr fun h ↦ absurd hk0_mod.symm h
  · intro k _ hk; refine ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext ?_) hk
    have h3 : (k.1 + i % n) % n = j.1 := by rw [Nat.add_mod_mod, ← h]
    calc k.1 = (k.1 + n) % n := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
      _ = ((k.1 + i % n) % n + (n - i % n)) % n := by
          rw [Nat.mod_add_mod, show k.1 + i % n + (n - i % n) = k.1 + n by omega]
      _ = k₀.1 := by rw [h3, ← Nat.add_sub_assoc hi_lt.le]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma ex5_G_apply (i : Fin 6) (j : Fin 15) :
    example5_G i j =
      if i.1 ≤ j.1 ∧ (j.1 - i.1 = 0 ∨ j.1 - i.1 = 2 ∨ j.1 - i.1 = 3 ∨
          j.1 - i.1 = 6 ∨ j.1 - i.1 = 7 ∨ j.1 - i.1 = 9) then 1 else 0 :=
  example5_G_apply i j

private lemma ex5_BG_apply (i : Fin 6) (j : Fin 15) :
    (example5_B₁ * example5_G) i j =
      if (match i.1 with
        | 0 => 8081 | 1 => 16162 | 2 => 32324
        | 3 => 31881 | 4 => 30995 | _ => 29223).testBit j.1 then 1 else 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_six]
  simp_rw [example5_B₁_apply, example5_G_apply]
  fin_cases i <;> fin_cases j <;> decide

private lemma polyToCodeword15_X_pow_mul_sum_exponents (S : Finset ℕ) (i : ℕ) (j : Fin 15) :
    TauCeti.polyToCodeword 15 ((X ^ i * ∑ d ∈ S, (X ^ d : (ZMod 2)[X])) % (X ^ 15 - 1)) j =
      ∑ d ∈ S, if (i + d) % 15 = j.1 then (1 : ZMod 2) else 0 := by
  let M : (ZMod 2)[X] := X ^ 15 - 1
  have hM0 : M ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one dvd_rfl
  let r : (ZMod 2)[X] := ∑ d ∈ S, X ^ ((i + d) % 15)
  have hr_deg : r.degree < M.degree := by
    simpa only [C_1, one_mul] using degree_sum_C_mul_X_pow_lt S (fun _ ↦ (1 : ZMod 2))
      (fun d ↦ (i + d) % 15) (by decide) fun _ _ ↦ Nat.mod_lt _ (by decide)
  have hdvd : M ∣ (X ^ i * ∑ d ∈ S, (X ^ d : (ZMod 2)[X])) - r := by
    rw [Finset.mul_sum]; simp_rw [← pow_add]; rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun d _ ↦ X_pow_sub_X_pow_mod_dvd (by decide) (i + d)
  rw [poly_mod_eq_of_dvd_sub hM0 hdvd hr_deg, TauCeti.polyToCodeword_apply, finsetSum_coeff]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [coeff_X_pow]; simp only [@eq_comm _ j.1]

/-- **Example 5 quasi-cyclic equivalence**: the `[(15, 2), 6, 11]_2` Type-II GRC
`C₅ := typeIIGRCCode example5_G example5_B` equals `oneGenTypeIIQuasiCyclicCode 2 15 g f` with
`g = X^9 + X^7 + X^6 + X^3 + X^2 + 1` and `f = (1, X^3 + X^2 + 1)` (lines 1480–1489). -/
theorem example5_typeIIGRCCode_eq_oneGen :
    let g : (ZMod 2)[X] := X ^ 9 + X ^ 7 + X ^ 6 + X ^ 3 + X ^ 2 + 1
    let f : Fin 2 → (ZMod 2)[X] := fun s ↦ if s.1 = 0 then 1 else X ^ 3 + X ^ 2 + 1
    let C₅ := typeIIGRCCode example5_G example5_B
    C₅ = oneGenTypeIIQuasiCyclicCode 2 15 g f := by
  intro g f C₅
  let h : (ZMod 2)[X] := X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + 1
  obtain ⟨hgh, hf1_cop, _, _, _, _, hdim_C₅, _⟩ := example5_typeII_tradeoff_check
  have hcop : ∀ s : Fin 2, IsCoprime (f s) h := fun s ↦ by
    rcases (by fin_cases s <;> decide : s = 0 ∨ s = 1) with rfl | rfl
    · exact isCoprime_one_left
    · exact hf1_cop
  have hh_deg : h.natDegree = 6 := by dsimp [h]; compute_degree!
  have hdim_qc : Module.finrank (ZMod 2) (oneGenTypeIIQuasiCyclicCode 2 15 g f) = 6 :=
    (finrank_oneGenTypeIIQuasiCyclicCode (by decide : 1 ≤ 2) hgh hcop).1.trans hh_deg
  refine Submodule.eq_of_le_of_finrank_eq ?_ (hdim_C₅.trans hdim_qc.symm)
  intro w hw; obtain ⟨u, rfl⟩ := mem_typeIIGRCCode.mp hw
  rw [show u ᵥ* typeIIGRCGenMatrix example5_G example5_B =
      ∑ i : Fin 6, u i • (typeIIGRCGenMatrix example5_G example5_B).row i by
    ext idx; simp [Matrix.vecMul_apply, dotProduct, Matrix.row_apply]]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (mem_oneGenTypeIIQuasiCyclicCode.mpr ⟨X ^ i.1, ?_⟩)
  have htwo : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  have hg_sum : g = ∑ d ∈ ({0, 2, 3, 6, 7, 9} : Finset ℕ), (X ^ d : (ZMod 2)[X]) := by
    simp [g, Finset.sum_insert, Finset.sum_singleton]; ring
  have hf1g_sum : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) * g =
      ∑ d ∈ ({0, 4, 7, 8, 9, 10, 11, 12} : Finset ℕ), (X ^ d : (ZMod 2)[X]) := by
    simp [g, Finset.sum_insert, Finset.sum_singleton]
    linear_combination (X ^ 9 + X ^ 6 + X ^ 5 + X ^ 3 + X ^ 2) * htwo
  ext idx; rcases hpi : finProdFinEquiv.symm idx with ⟨s, j⟩
  rw [(finProdFinEquiv.apply_symm_apply idx).symm.trans (congrArg finProdFinEquiv hpi),
    oneGenTypeIIQuasiCyclicMap_apply, Matrix.row_apply, typeIIGRCGenMatrix_apply]
  rcases (by fin_cases s <;> decide : s = 0 ∨ s = 1) with rfl | rfl
  · rw [show f 0 = 1 by rfl, mul_one, hg_sum, polyToCodeword15_X_pow_mul_sum_exponents,
      show example5_B 0 = 1 from example5_B_apply 0, Matrix.one_mul, ex5_G_apply]
    fin_cases i <;> fin_cases j <;> decide
  · rw [show f 1 = X ^ 3 + X ^ 2 + 1 by rfl, mul_assoc, hf1g_sum,
      polyToCodeword15_X_pow_mul_sum_exponents,
      show example5_B 1 = example5_B₁ from example5_B_apply 1, ex5_BG_apply]
    fin_cases i <;> fin_cases j <;> decide

end Example5Equivalence

/-! ### 2. Example 8 Definitions, RS Base Distance, and Binary MDS Witness -/

section Example8Setup

private lemma forall_fin4_ne_zero_zmod2_e {P : (Fin 4 → ZMod 2) → Prop}
    (h : ∀ b₀ b₁ b₂ b₃ : Bool, (b₀ || b₁ || b₂ || b₃) = true → P (fun i ↦ match i.1 with
      | 0 => if b₀ then 1 else 0 | 1 => if b₁ then 1 else 0
      | 2 => if b₂ then 1 else 0 | _ => if b₃ then 1 else 0)) :
    ∀ u : Fin 4 → ZMod 2, u ≠ 0 → P u := fun u hu ↦ by
  have hz : ∀ x : ZMod 2, x = if x == 1 then 1 else 0 := fun x ↦ by fin_cases x <;> rfl
  have hzf : ∀ x : ZMod 2, (x == 1) = false ↔ x = 0 := by decide
  rw [show u = fun i ↦ match i.1 with
      | 0 => if u 0 == 1 then 1 else 0 | 1 => if u 1 == 1 then 1 else 0
      | 2 => if u 2 == 1 then 1 else 0 | _ => if u 3 == 1 then 1 else 0 by
    ext i; fin_cases i <;> exact hz _]
  refine h (u 0 == 1) (u 1 == 1) (u 2 == 1) (u 3 == 1) (by
    by_contra hf; simp only [Bool.not_eq_true, Bool.or_eq_false_iff, hzf] at hf
    exact hu (by ext i; fin_cases i <;> simp [hf.1.1.1, hf.1.1.2, hf.1.2, hf.2]))

private lemma isCoprime_X_sub_C_of_eval_ne_zero {F : Type*} [Field F] {p : F[X]} {a : F}
    (h : p.eval a ≠ 0) : IsCoprime p (X - C a) := by
  set c := p.eval a
  obtain ⟨q, hq⟩ : X - C a ∣ p - C c := Polynomial.dvd_iff_isRoot.mpr (by simp [c])
  refine ⟨C c⁻¹, -(C c⁻¹ * q), ?_⟩; rw [eq_add_of_sub_eq hq]
  calc C c⁻¹ * ((X - C a) * q + C c) + -(C c⁻¹ * q) * (X - C a)
      = C (c⁻¹ * c) := by rw [C_mul]; ring
    _ = 1 := by rw [inv_mul_cancel₀ h, C_1]

/-- Generator polynomial `g(x) = x^4 + 3x^3 + 5x^2 + 8x + 1` of the `[10, 6, 5]_{11}` Reed–Solomon
base cyclic code in Example 8 (line 1801). -/
noncomputable def example8_g : (ZMod 11)[X] := X ^ 4 + 3 * X ^ 3 + 5 * X ^ 2 + 8 * X + 1

/-- Multiplier polynomial tuple `(f_0, f_1, f_2)` over `ZMod 11` in Example 8 (lines 1801–1802). -/
noncomputable def example8_f : Fin 3 → (ZMod 11)[X] := fun s ↦ match s.1 with
  | 0 => 3 * X ^ 6 + 8 * X ^ 5 + 4 * X ^ 4 + X ^ 2 + 7 * X + 5
  | 1 => 10 * X ^ 6 + 5 * X ^ 5 + 7 * X ^ 4 + 7 * X ^ 2 + 9 * X + 2
  | _ => 9 * X ^ 6 + 4 * X ^ 5 + 7 * X ^ 4 + 6 * X ^ 2 + 6

private lemma example8_rs_minDist :
    (TauCeti.cyclicCodeOfGenPoly 10 example8_g : Set (Fin 10 → ZMod 11)).hammingMinDist = 5 := by
  set C_rs := TauCeti.cyclicCodeOfGenPoly 10 example8_g
  have hg_deg : example8_g.degree < (10 : WithBot ℕ) := Polynomial.degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (by dsimp [example8_g]; compute_degree!))
  let c₀ := TauCeti.polyToCodeword 10 example8_g
  have hc₀_mem : c₀ ∈ C_rs :=
    TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hg_deg dvd_rfl
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ (one_ne_zero (α := ZMod 11))
    (by simpa [c₀, example8_g, TauCeti.polyToCodeword_apply] using congrFun h0 0)
  have hc₀_wt : hammingNorm c₀ = 5 := by
    have hexp : example8_g = C 1 * X ^ 4 + C 3 * X ^ 3 + C 5 * X ^ 2 + C 8 * X ^ 1 + C 1 * X ^ 0 :=
      by dsimp only [example8_g]; simp only [map_one, map_ofNat]; ring
    have hs : (Finset.univ.filter fun j : Fin 10 ↦ c₀ j ≠ 0) = {0, 1, 2, 3, 4} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, c₀,
        TauCeti.polyToCodeword_apply, hexp, coeff_add, coeff_C_mul, coeff_X_pow]
      fin_cases j <;> decide
    rw [hammingNorm, hs]; decide
  have hCrs_add : C_rs.toAddSubgroup ≠ ⊥ := fun hb ↦ hc₀_ne <| by
    have hm : c₀ ∈ C_rs.toAddSubgroup := hc₀_mem; rwa [hb, AddSubgroup.mem_bot] at hm
  refine le_antisymm ((Set.hammingMinDist_le_hammingNorm C_rs.zero_mem hc₀_mem hc₀_ne).trans_eq
    hc₀_wt) ((Set.le_hammingMinDist_iff_hammingNorm hCrs_add).mpr fun v hv hv0 ↦ ?_)
  by_contra hlt5; rw [hammingNorm] at hlt5
  let S : Finset (Fin 10) := Finset.univ.filter fun i : Fin 10 ↦ v i ≠ 0
  obtain ⟨i₀, hi₀v⟩ := Function.ne_iff.mp hv0
  let S' := S.erase i₀
  have hS'_card : S'.card ≤ 3 := by
    have h1 : S.card ≤ 4 := Nat.lt_succ_iff.mp (Nat.not_le.mp hlt5)
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀v⟩)]; omega
  let W : (ZMod 11)[X] := X * ∏ j ∈ S', (X - C ((2 : ZMod 11) ^ j.1))
  have hW_deg : W.natDegree ≤ 4 := Polynomial.natDegree_mul_le.trans <| by
    have hp : (∏ j ∈ S', (X - C ((2 : ZMod 11) ^ j.1))).natDegree ≤ 3 :=
      (Polynomial.natDegree_prod_le S' _).trans
        ((Finset.sum_le_card_nsmul _ _ 1 fun _ _ ↦ by compute_degree!).trans
          (by simpa using hS'_card))
    rw [Polynomial.natDegree_X]; omega
  obtain ⟨q_v, hq_v⟩ := TauCeti.mem_cyclicCodeOfGenPoly.mp (hv : v ∈ C_rs)
  have hv_roots : ∀ b ∈ ({1, 2, 3, 4} : Finset ℕ),
      ∑ i : Fin 10, v i * ((2 : ZMod 11) ^ i.1) ^ b = 0 := fun b hb ↦ by
    have hg_r : example8_g.eval ((2 : ZMod 11) ^ b) = 0 := by
      rcases (by simpa using hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl | rfl <;>
        (simp only [example8_g, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]; decide)
    have hev : (TauCeti.codewordToPoly v).eval ((2 : ZMod 11) ^ b) = 0 := by
      rw [hq_v, Polynomial.eval_mul, hg_r, zero_mul]
    rw [TauCeti.eval_codewordToPoly] at hev
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm i.1 b, pow_mul]).trans hev
  have hW_expand : ∀ x : ZMod 11, W.eval x =
      ∑ b ∈ ({1, 2, 3, 4} : Finset ℕ), W.coeff b * x ^ b := fun x ↦ by
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hW_deg (by decide : 4 < 5)),
      show Finset.range 5 = insert 0 ({1, 2, 3, 4} : Finset ℕ) by decide,
      Finset.sum_insert (by decide), show W.coeff 0 = 0 by simp [W], zero_mul, zero_add]
  have hsum_zero : ∑ i : Fin 10, v i * W.eval ((2 : ZMod 11) ^ i.1) = 0 := by
    simp_rw [hW_expand, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [show (∑ i : Fin 10, v i * (W.coeff b * ((2 : ZMod 11) ^ i.1) ^ b)) =
      W.coeff b * ∑ i : Fin 10, v i * ((2 : ZMod 11) ^ i.1) ^ b by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hv_roots b hb, mul_zero]
  have hsingle : (∑ i : Fin 10, v i * W.eval ((2 : ZMod 11) ^ i.1)) =
      v i₀ * W.eval ((2 : ZMod 11) ^ i₀.1) := by
    refine Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)
    by_cases hvi : v i = 0
    · rw [hvi, zero_mul]
    · have hiS' : i ∈ S' :=
        Finset.mem_erase.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩⟩
      rw [show W.eval ((2 : ZMod 11) ^ i.1) = 0 by
        dsimp only [W]; rw [Polynomial.eval_mul, Polynomial.eval_prod]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hiS' (by simp)), mul_zero]
  have hpow_inj : ∀ i j : Fin 10, (2 : ZMod 11) ^ i.1 = (2 : ZMod 11) ^ j.1 → i = j := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  have hW_ne : W.eval ((2 : ZMod 11) ^ i₀.1) ≠ 0 := by
    dsimp only [W]; rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod]
    refine mul_ne_zero (pow_ne_zero i₀.1 (by decide)) (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    exact fun heq ↦ (Finset.mem_erase.mp hj).1.symm (hpow_inj i₀ j heq)
  exact mul_ne_zero hi₀v hW_ne (hsingle ▸ hsum_zero)

private lemma example8_binary_witness :
    ∃ f₂ : Fin 3 → (ZMod 2)[X],
      let C₂ := oneGenTypeIIQuasiCyclicCode 3 5 (X + 1) f₂
      Module.finrank (ZMod 2) C₂ = 4 ∧ 5 - 4 + 2 < subBlockMinDist C₂ 2 ∧
        (∀ T : Finset (Fin 3), T.card = 2 → IsBlockMDS (subBlockCodeFinset C₂ T)) ∧
        IsFractionalBlockMDS C₂ := by
  let f₂ : Fin 3 → (ZMod 2)[X] := fun s ↦
    if s = 0 then 1 else if s = 1 then X ^ 2 + X ^ 3 else 1 + X ^ 2 + X ^ 3
  let h₂ : (ZMod 2)[X] := X ^ 4 + X ^ 3 + X ^ 2 + X + 1
  have htwo : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  have hgh₂ : (X + 1 : (ZMod 2)[X]) * h₂ = X ^ 5 - 1 := by
    dsimp only [h₂]; linear_combination (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * htwo
  have hcop₂ : ∀ s : Fin 3, IsCoprime (f₂ s) h₂ := fun s ↦ by
    rcases (by fin_cases s <;> decide : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
    · rw [show f₂ 0 = 1 by rfl]; exact isCoprime_one_left
    · rw [show f₂ 1 = X ^ 2 + X ^ 3 by rfl]; refine ⟨X ^ 3 + X ^ 2 + 1, X ^ 2 + X + 1, ?_⟩
      dsimp only [h₂]
      linear_combination (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + X) * htwo
    · rw [show f₂ 2 = 1 + X ^ 2 + X ^ 3 by rfl]; refine ⟨X ^ 3 + X ^ 2, X ^ 2 + X + 1, ?_⟩
      dsimp only [h₂]
      linear_combination (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + X) * htwo
  let C₂ := oneGenTypeIIQuasiCyclicCode 3 5 (X + 1) f₂
  have hh₂_deg : h₂.natDegree = 4 := by dsimp [h₂]; compute_degree!
  have hC₂_dim : Module.finrank (ZMod 2) C₂ = 4 :=
    (finrank_oneGenTypeIIQuasiCyclicCode (by decide : 1 ≤ 3) hgh₂ hcop₂).1.trans hh₂_deg
  let fg2 : Fin 3 → Fin 5 → ZMod 2 := fun s j ↦
    if s = 0 then (if j.1 = 0 ∨ j.1 = 1 then 1 else 0)
    else if s = 1 then (if j.1 = 2 ∨ j.1 = 4 then 1 else 0)
    else (if j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 4 then 1 else 0)
  have hfg2 : ∀ s : Fin 3, (f₂ s * (X + 1)) % (X ^ 5 - 1) =
      ∑ k : Fin 5, C (fg2 s k) * X ^ k.1 := fun s ↦ by
    refine poly_mod_eq_of_dvd_sub (TauCeti.ne_zero_of_dvd_X_pow_sub_one dvd_rfl) ?_ ?_
    · rcases (by fin_cases s <;> decide : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
      · refine ⟨0, ?_⟩; simp [f₂, fg2, Fin.sum_univ_five]; ring
      · refine ⟨0, ?_⟩; rw [show f₂ 1 = X ^ 2 + X ^ 3 by rfl]
        simp [fg2, Fin.sum_univ_five]; linear_combination X ^ 3 * htwo
      · refine ⟨0, ?_⟩; rw [show f₂ 2 = 1 + X ^ 2 + X ^ 3 by rfl]
        simp [fg2, Fin.sum_univ_five]; linear_combination X ^ 3 * htwo
    · exact degree_sum_C_mul_X_pow_lt Finset.univ (fg2 s) Fin.val (by decide) fun k _ ↦ k.2
  let c2Vec : (Fin 4 → ZMod 2) → Fin 3 → Fin 5 → ZMod 2 := fun u s j ↦
    ∑ i : Fin 4, u i * fg2 s ⟨(j.1 + 5 - i.1) % 5, Nat.mod_lt _ (by decide)⟩
  have hc2_mem : ∀ w ∈ C₂, ∃ u : Fin 4 → ZMod 2,
      ∀ s j, w (finProdFinEquiv (s, j)) = c2Vec u s j := fun w hw ↦ by
    obtain ⟨a, rfl⟩ := mem_oneGenTypeIIQuasiCyclicCode.mp hw
    let a' := a % h₂
    have ha'_deg : a'.natDegree < 4 := natDegree_mod_lt_of_eq (by decide) hh₂_deg
    have ha'_eq : a' = ∑ i : Fin 4, a'.coeff i.1 • (X ^ i.1 : (ZMod 2)[X]) := by
      simpa [smul_eq_C_mul] using poly_eq_sum_fin_of_natDegree_lt ha'_deg
    have hbasis : ∀ (i : Fin 4) (s : Fin 3) (j : Fin 5),
        oneGenTypeIIQuasiCyclicMap (ZMod 2) 3 5 (X + 1) f₂ (X ^ i.1) (finProdFinEquiv (s, j)) =
          fg2 s ⟨(j.1 + 5 - i.1) % 5, Nat.mod_lt _ (by decide)⟩ := fun i s j ↦ by
      rw [oneGenTypeIIQuasiCyclicMap_apply]
      have hmod : (X ^ i.1 * f₂ s * (X + 1)) % (X ^ 5 - 1) =
          (X ^ i.1 * ∑ k : Fin 5, C (fg2 s k) * X ^ k.1) % (X ^ 5 - 1) := by
        refine poly_mod_eq_mod_of_dvd_sub (TauCeti.ne_zero_of_dvd_X_pow_sub_one dvd_rfl) ?_
        rw [mul_assoc, ← mul_sub, ← hfg2 s]
        exact dvd_mul_of_dvd_right ⟨(f₂ s * (X + 1)) / (X ^ 5 - 1),
          (eq_sub_of_add_eq (EuclideanDomain.div_add_mod _ (X ^ 5 - 1))).symm⟩ _
      refine (congrFun (congrArg (TauCeti.polyToCodeword 5) hmod) j).trans ?_
      rw [polyToCodeword_X_pow_mul_sum_C (i := i.1)]
      congr 1; apply Fin.ext; dsimp only; omega
    refine ⟨fun i ↦ a'.coeff i.1, fun s j ↦ ?_⟩
    have hmod_a : (a * f₂ s * (X + 1)) % (X ^ 5 - 1) = (a' * f₂ s * (X + 1)) % (X ^ 5 - 1) := by
      refine poly_mod_eq_mod_of_dvd_sub (TauCeti.ne_zero_of_dvd_X_pow_sub_one dvd_rfl) ?_
      obtain ⟨q, hq⟩ : h₂ ∣ a - a' :=
        ⟨a / h₂, (eq_sub_of_add_eq (EuclideanDomain.div_add_mod a h₂)).symm⟩
      exact ⟨q * f₂ s, by
        calc a * f₂ s * (X + 1) - a' * f₂ s * (X + 1) = (a - a') * f₂ s * (X + 1) := by ring
          _ = (X ^ 5 - 1) * (q * f₂ s) := by rw [hq, ← hgh₂]; ring⟩
    have hmap_a : oneGenTypeIIQuasiCyclicMap (ZMod 2) 3 5 (X + 1) f₂ a (finProdFinEquiv (s, j)) =
        oneGenTypeIIQuasiCyclicMap (ZMod 2) 3 5 (X + 1) f₂ a' (finProdFinEquiv (s, j)) := by
      simp only [oneGenTypeIIQuasiCyclicMap_apply]; exact congrFun (congrArg _ hmod_a) j
    rw [hmap_a]; conv_lhs => rw [ha'_eq]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbasis]; rfl
  have hT2_dist : ∀ T : Finset (Fin 3), T.card = 2 →
      blockMinDist T.card 5 (subBlockCodeFinset C₂ T : Set (Fin (T.card * 5) → ZMod 2)) = 4 := by
    intro T hT2
    have hdimT : Module.finrank (ZMod 2) (subBlockCodeFinset C₂ T) = 4 :=
      (finrank_subBlockCodeFinset_oneGenTypeIIQuasiCyclicCode hgh₂ hcop₂ (by omega)).trans hh₂_deg
    have hneT : subBlockCodeFinset C₂ T ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hdimT; omega
    have hle4 : blockMinDist T.card 5
        (subBlockCodeFinset C₂ T : Set (Fin (T.card * 5) → ZMod 2)) ≤ 4 := by
      have hs := (blockSingletonBound (by omega : 1 ≤ T.card) hneT).1
      generalize blockMinDist T.card 5 (subBlockCodeFinset C₂ T : Set (Fin (T.card * 5) → ZMod 2))
        = dT at hs ⊢
      rw [hdimT, hT2] at hs; omega
    refine le_antisymm hle4 ((le_blockMinDist_iff_blockWeight hneT).mpr fun y hy hy0 ↦ ?_)
    obtain ⟨w, hwC, hwy⟩ := mem_subBlockCodeFinset.mp hy
    obtain ⟨u, huw⟩ := hc2_mem w hwC
    have hu0 : u ≠ 0 := fun h0 ↦ hy0 <| by
      ext idx; rcases hpi : finProdFinEquiv.symm idx with ⟨s, j⟩
      rw [(finProdFinEquiv.apply_symm_apply idx).symm.trans (congrArg finProdFinEquiv hpi),
        ← hwy s j, huw, h0]; simp [c2Vec]
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin,
        hT2] : (Finset.univ \ T).card = 1)
    have hmem_T : ∀ r : Fin 3, r ≠ r₀ → r ∈ T := fun r hr ↦ by
      by_contra hnT
      exact hr (Finset.mem_singleton.mp (hr₀ ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hnT⟩))
    have hge_r₀ : 4 ≤ (Finset.univ.filter fun j : Fin 5 ↦
        ∃ r : Fin 3, r ≠ r₀ ∧ c2Vec u r j ≠ 0).card :=
      forall_fin4_ne_zero_zmod2_e
        (P := fun u ↦ 4 ≤ (Finset.univ.filter fun j : Fin 5 ↦
          ∃ r : Fin 3, r ≠ r₀ ∧ c2Vec u r j ≠ 0).card)
        (fun b₀ b₁ b₂ b₃ _ ↦ by
          fin_cases r₀ <;> cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
            first | contradiction | decide) u hu0
    refine hge_r₀.trans ?_; rw [blockWeight_def]; refine Finset.card_le_card fun j hj ↦ ?_
    obtain ⟨r, hr_ne, _⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨s, hs⟩ : r ∈ Set.range (T.orderEmbOfFin rfl) :=
      (Finset.range_orderEmbOfFin T rfl).symm ▸ hmem_T r hr_ne
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, s, by rwa [← hwy s j, huw, hs]⟩
  have hd2_C₂ : subBlockMinDist C₂ 2 = 4 := le_antisymm
    ((subBlockMinDist_le C₂ (T := {0, 1}) (by decide)).trans_eq (hT2_dist {0, 1} (by decide)))
    ((le_subBlockMinDist_iff (by decide : 2 ≤ 3) C₂).mpr fun T hT ↦ (hT2_dist T hT).ge)
  have hC₂_ne : C₂ ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hC₂_dim; omega
  have hd3_C₂ : blockMinDist 3 5 (C₂ : Set (Fin (3 * 5) → ZMod 2)) = 4 := by
    have hle4 : blockMinDist 3 5 (C₂ : Set (Fin (3 * 5) → ZMod 2)) ≤ 4 := by
      have hs := (blockSingletonBound (by decide : 1 ≤ 3) hC₂_ne).1; rw [hC₂_dim] at hs; omega
    have hge4 : 4 ≤ blockMinDist 3 5 (C₂ : Set (Fin (3 * 5) → ZMod 2)) :=
      (le_blockMinDist_iff_blockWeight hC₂_ne).mpr fun w hw hw0 ↦ by
        obtain ⟨u, huw⟩ := hc2_mem w hw
        have hu0 : u ≠ 0 := fun h0 ↦ hw0 <| by
          ext idx; rcases hpi : finProdFinEquiv.symm idx with ⟨s, j⟩
          rw [(finProdFinEquiv.apply_symm_apply idx).symm.trans (congrArg finProdFinEquiv hpi),
            huw, h0]; simp [c2Vec]
        rw [blockWeight_def]
        simpa only [huw] using forall_fin4_ne_zero_zmod2_e
          (P := fun u ↦ 4 ≤ (Finset.univ.filter fun j : Fin 5 ↦ ∃ s : Fin 3, c2Vec u s j ≠ 0).card)
          (fun b₀ b₁ b₂ b₃ _ ↦ by cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
            first | contradiction | decide) u hu0
    exact le_antisymm hle4 hge4
  refine ⟨f₂, hC₂_dim, by rw [hd2_C₂]; decide, fun T hT2 ↦ ?_,
    (isFractionalBlockMDS_def C₂).mpr ⟨by decide, hC₂_ne, by rw [hd3_C₂, hC₂_dim]⟩⟩
  have hdimT : Module.finrank (ZMod 2) (subBlockCodeFinset C₂ T) = 4 :=
    (finrank_subBlockCodeFinset_oneGenTypeIIQuasiCyclicCode hgh₂ hcop₂ (by omega)).trans hh₂_deg
  have hneT : subBlockCodeFinset C₂ T ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hdimT; omega
  exact (isBlockMDS_def _).mpr ⟨by omega, hneT, by rw [hT2_dist T hT2, hdimT, hT2]⟩

end Example8Setup

/-! ### 3. Finite-Field RREF Engine and Cyclic-Orbit Reduction for Example 8 -/

section Example8ExactEngine

private def z11 (x : Fin 11) : ZMod 11 := x
private def f11 (x : ZMod 11) : Fin 11 := x
private lemma z11_f11 (x : ZMod 11) : z11 (f11 x) = x := rfl
private lemma z11_inj : Function.Injective z11 := fun _ _ h ↦ h
private lemma z11_zero : z11 0 = 0 := rfl
private lemma z11_one : z11 1 = 1 := rfl
private lemma z11_ne_zero_iff (a : Fin 11) : z11 a ≠ 0 ↔ a ≠ 0 := Iff.rfl
private lemma z11_add (a b : Fin 11) : z11 (a + b) = z11 a + z11 b := rfl
private lemma z11_mul (a b : Fin 11) : z11 (a * b) = z11 a * z11 b := rfl
private lemma z11_sub (a b : Fin 11) : z11 (a - b) = z11 a - z11 b := by revert a b; decide
private lemma z11_neg (a : Fin 11) : z11 (-a) = -z11 a := by revert a; decide

private structure Vec6 where (v0 v1 v2 v3 v4 v5 : Fin 11) deriving DecidableEq
private def vecGet (r : Vec6) (i : Fin 6) : Fin 11 :=
  match i.1 with | 0 => r.v0 | 1 => r.v1 | 2 => r.v2 | 3 => r.v3 | 4 => r.v4 | _ => r.v5
private def vecOf (f : Fin 6 → Fin 11) : Vec6 := ⟨f 0, f 1, f 2, f 3, f 4, f 5⟩
private def vecZero : Vec6 := ⟨0, 0, 0, 0, 0, 0⟩
private def vecAdd (a b : Vec6) : Vec6 :=
  ⟨a.v0 + b.v0, a.v1 + b.v1, a.v2 + b.v2, a.v3 + b.v3, a.v4 + b.v4, a.v5 + b.v5⟩
private def vecSmul (c : Fin 11) (a : Vec6) : Vec6 :=
  ⟨c * a.v0, c * a.v1, c * a.v2, c * a.v3, c * a.v4, c * a.v5⟩
private def vecSub (a b : Vec6) : Vec6 :=
  ⟨a.v0 - b.v0, a.v1 - b.v1, a.v2 - b.v2, a.v3 - b.v3, a.v4 - b.v4, a.v5 - b.v5⟩
private def vecDot (a b : Vec6) : Fin 11 :=
  a.v0 * b.v0 + a.v1 * b.v1 + a.v2 * b.v2 + a.v3 * b.v3 + a.v4 * b.v4 + a.v5 * b.v5
private def inv11 (x : Fin 11) : Fin 11 := match x.1 with
  | 1 => 1 | 2 => 6 | 3 => 4 | 4 => 3 | 5 => 9
  | 6 => 2 | 7 => 8 | 8 => 7 | 9 => 5 | 10 => 10 | _ => 0

private lemma mul_inv11 {x : Fin 11} (hx : x ≠ 0) : x * inv11 x = 1 := by
  fin_cases x <;> first | exact absurd rfl hx | decide
private lemma inv11_ne_zero {x : Fin 11} (hx : x ≠ 0) : inv11 x ≠ 0 := by
  fin_cases x <;> first | exact absurd rfl hx | decide
private lemma vecGet_vecOf (f : Fin 6 → Fin 11) (i : Fin 6) : vecGet (vecOf f) i = f i := by
  fin_cases i <;> rfl
private lemma vecGet_vecZero (i : Fin 6) : vecGet vecZero i = 0 := by fin_cases i <;> rfl
private lemma vecGet_vecAdd (a b : Vec6) (i : Fin 6) :
    vecGet (vecAdd a b) i = vecGet a i + vecGet b i := by fin_cases i <;> rfl
private lemma vecGet_vecSmul (c : Fin 11) (a : Vec6) (i : Fin 6) :
    vecGet (vecSmul c a) i = c * vecGet a i := by fin_cases i <;> rfl
private lemma vecExt {a b : Vec6} (h : ∀ i : Fin 6, vecGet a i = vecGet b i) : a = b := by
  cases a; cases b
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
  simp only [vecGet] at h0 h1 h2 h3 h4 h5; congr
private lemma vecSmul_vecSmul (c d : Fin 11) (a : Vec6) :
    vecSmul c (vecSmul d a) = vecSmul (c * d) a :=
  vecExt fun i ↦ z11_inj <| by simp only [vecGet_vecSmul, z11_mul]; ring
private lemma vecSmul_one (a : Vec6) : vecSmul 1 a = a :=
  vecExt fun i ↦ by simp only [vecGet_vecSmul, one_mul]
private lemma vecSmul_zero (a : Vec6) : vecSmul 0 a = vecZero :=
  vecExt fun i ↦ by simp only [vecGet_vecSmul, zero_mul, vecGet_vecZero]
private lemma vecAdd_zero_left (a : Vec6) : vecAdd vecZero a = a :=
  vecExt fun i ↦ by simp only [vecGet_vecAdd, vecGet_vecZero, zero_add]
private lemma vecSmul_vecAdd (c : Fin 11) (a b : Vec6) :
    vecSmul c (vecAdd a b) = vecAdd (vecSmul c a) (vecSmul c b) :=
  vecExt fun i ↦ z11_inj <| by simp only [vecGet_vecSmul, vecGet_vecAdd, z11_mul, z11_add]; ring
private lemma vecDot_eq_sum (a b : Vec6) :
    z11 (vecDot a b) = ∑ i : Fin 6, z11 (vecGet a i) * z11 (vecGet b i) := by
  rw [Fin.sum_univ_six]; simp only [vecDot, vecGet, z11_add, z11_mul]; rfl
private lemma vecDot_comm (a b : Vec6) : vecDot a b = vecDot b a :=
  z11_inj <| by simp only [vecDot_eq_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma vecDot_vecSmul_left (c : Fin 11) (a b : Vec6) :
    vecDot (vecSmul c a) b = c * vecDot a b := z11_inj <| by
  simp only [z11_mul, vecDot_eq_sum, vecGet_vecSmul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
private lemma vecDot_vecSub_left (a b u : Vec6) :
    vecDot (vecSub a b) u = vecDot a u - vecDot b u := z11_inj <| by
  dsimp only [vecSub]; simp only [vecDot, z11_sub, z11_add, z11_mul]; ring

private def Sol (rows : List Vec6) (u : Vec6) : Prop := ∀ r ∈ rows, vecDot r u = 0

private def extractPivot (c : Fin 6) : List Vec6 → Option (Vec6 × List Vec6)
  | [] => none
  | r :: rs =>
    if vecGet r c ≠ 0 then some (r, rs)
    else match extractPivot c rs with | none => none | some (p, rs') => some (p, r :: rs')

private lemma extractPivot_mem {c : Fin 6} {rows : List Vec6} {p : Vec6} {rem : List Vec6}
    (h : extractPivot c rows = some (p, rem)) : p ∈ rows ∧ ∀ q ∈ rem, q ∈ rows := by
  induction rows generalizing rem with
  | nil => simp [extractPivot] at h
  | cons r rs ih =>
    simp only [extractPivot] at h; split_ifs at h with hrc
    · cases h; exact ⟨List.mem_cons_self, fun q hq ↦ List.mem_cons_of_mem _ hq⟩
    · cases hex : extractPivot c rs with
      | none => simp [hex] at h
      | some val =>
        rcases val with ⟨p', rs'⟩; simp only [hex, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; obtain ⟨hp, hrs⟩ := ih hex
        refine ⟨List.mem_cons_of_mem r hp, fun q hq ↦ ?_⟩
        rcases List.mem_cons.mp hq with rfl | hqs
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem r (hrs q hqs)

private def elimCol (c : Fin 6) (p' : Vec6) (L : List Vec6) : List Vec6 :=
  L.map fun q ↦ vecSub q (vecSmul (vecGet q c) p')

private def rrefStep (st : List Vec6 × List (Fin 6) × List Vec6) (c : Fin 6) :
    List Vec6 × List (Fin 6) × List Vec6 :=
  match extractPivot c st.2.2 with
  | none => st
  | some (p, rem') =>
    let p' := vecSmul (inv11 (vecGet p c)) p
    (elimCol c p' st.1 ++ [p'], st.2.1 ++ [c], elimCol c p' rem')

private def rrefRun (rows : List Vec6) : List Vec6 × List (Fin 6) :=
  let res := (List.finRange 6).foldl rrefStep ([], [], rows); (res.1, res.2.1)

private lemma sol_rrefRun {rows : List Vec6} {u : Vec6} (hsol : Sol rows u) :
    Sol (rrefRun rows).1 u := by
  have helim : ∀ {c : Fin 6} {p' : Vec6} {L : List Vec6},
      vecDot p' u = 0 → Sol L u → Sol (elimCol c p' L) u := fun hp hL r hr ↦ by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    rw [vecDot_vecSub_left, vecDot_vecSmul_left, hL q hq, hp, mul_zero, sub_zero]
  have hstep : ∀ (st : List Vec6 × List (Fin 6) × List Vec6) (c : Fin 6),
      Sol st.1 u → Sol st.2.2 u → Sol (rrefStep st c).1 u ∧ Sol (rrefStep st c).2.2 u := by
    intro st c h1 h2; simp only [rrefStep]
    cases hex : extractPivot c st.2.2 with
    | none => exact ⟨h1, h2⟩
    | some val =>
      rcases val with ⟨p, rem'⟩; obtain ⟨hp_mem, hrem_mem⟩ := extractPivot_mem hex
      have hp'0 : vecDot (vecSmul (inv11 (vecGet p c)) p) u = 0 := by
        rw [vecDot_vecSmul_left, h2 p hp_mem, mul_zero]
      refine ⟨fun r hr ↦ ?_, helim hp'0 fun q hq ↦ h2 q (hrem_mem q hq)⟩
      rcases List.mem_append.mp hr with hr1 | hr2
      · exact helim hp'0 h1 r hr1
      · rw [List.mem_singleton.mp hr2]; exact hp'0
  have hfold : ∀ (cs : List (Fin 6)) (st : List Vec6 × List (Fin 6) × List Vec6),
      Sol st.1 u → Sol st.2.2 u →
      Sol (cs.foldl rrefStep st).1 u ∧ Sol (cs.foldl rrefStep st).2.2 u := by
    intro cs; induction cs with
    | nil => intro st h1 h2; exact ⟨h1, h2⟩
    | cons c cs ih => intro st h1 h2; exact ih _ (hstep st c h1 h2).1 (hstep st c h1 h2).2
  exact (hfold (List.finRange 6) ([], [], rows) (fun _ h ↦ by simp at h) hsol).1

private def allDiff : List (Fin 6) → Bool | [] => true | x :: xs => !xs.contains x && allDiff xs
private def freeCols (piv : List (Fin 6)) : List (Fin 6) :=
  (List.finRange 6).filter fun c ↦ !piv.contains c
private def basisEntryAux : List (Vec6 × Fin 6) → Fin 6 → Fin 6 → Fin 11
  | [], c, k => if k == c then 1 else 0
  | (r, pc) :: rest, c, k => if k == pc then -vecGet r c else basisEntryAux rest c k
private def basisVec (M : List Vec6) (piv : List (Fin 6)) (c : Fin 6) : Vec6 :=
  vecOf fun k ↦ basisEntryAux (M.zip piv) c k
private def isBasisRow (piv : List (Fin 6)) (r : Vec6) (pc : Fin 6) : Bool :=
  piv.all fun pc' ↦ vecGet r pc' == if pc' == pc then 1 else 0
private def isBasisRows (M : List Vec6) (piv : List (Fin 6)) : Bool :=
  M.length == piv.length && allDiff piv && (M.zip piv).all fun (r, pc) ↦ isBasisRow piv r pc

private lemma basisEntryAux_of_not_mem {zip : List (Vec6 × Fin 6)} {c k : Fin 6}
    (hk : k ∉ zip.map Prod.snd) : basisEntryAux zip c k = if k == c then 1 else 0 := by
  induction zip with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨r, pc⟩; simp only [List.map_cons, List.mem_cons, not_or] at hk
    rw [basisEntryAux, ite_eq_right_iff.mpr fun h ↦ absurd (by simpa using h) hk.1]
    exact ih hk.2

private lemma basisEntryAux_of_mem {zip : List (Vec6 × Fin 6)} {r : Vec6} {pc c : Fin 6}
    (hd : allDiff (zip.map Prod.snd) = true) (hmem : (r, pc) ∈ zip) :
    basisEntryAux zip c pc = -vecGet r c := by
  induction zip with
  | nil => simp at hmem
  | cons p rest ih =>
    rcases p with ⟨r', pc'⟩
    simp only [List.map_cons, allDiff, Bool.and_eq_true, Bool.not_eq_true'] at hd
    rcases List.mem_cons.mp hmem with h_eq | hrest
    · cases h_eq; simp [basisEntryAux]
    · have hmem_snd : pc ∈ rest.map Prod.snd := List.mem_map.mpr ⟨(r, pc), hrest, rfl⟩
      have hne : pc ≠ pc' := fun h ↦ by
        subst h; have h1 := List.contains_iff_mem.mpr hmem_snd
        rw [hd.1] at h1; exact Bool.false_ne_true h1
      rw [basisEntryAux, ite_eq_right_iff.mpr fun h ↦ absurd (by simpa using h) hne]
      exact ih hd.2 hrest

private lemma mem_zip_snd_of_mem {α β : Type*} :
    ∀ {l1 : List α} {l2 : List β}, l1.length = l2.length → ∀ {b : β}, b ∈ l2 →
      ∃ a : α, (a, b) ∈ l1.zip l2
  | [], [], _, _, hb => by simp at hb
  | a :: l1, b' :: l2, hlen, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb2
    · exact ⟨a, List.mem_cons_self⟩
    · obtain ⟨a', ha'⟩ := mem_zip_snd_of_mem (Nat.succ.inj hlen) hb2
      exact ⟨a', List.mem_cons_of_mem _ ha'⟩

private lemma eq_sum_freeCols {M : List Vec6} {piv : List (Fin 6)}
    (hb : isBasisRows M piv = true) {u : Vec6} (hsol : Sol M u) (k : Fin 6) :
    z11 (vecGet u k) = ∑ c : Fin 6,
      if piv.contains c then 0 else z11 (vecGet u c) * z11 (vecGet (basisVec M piv c) k) := by
  simp only [isBasisRows, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hb
  rcases hb with ⟨⟨hlen, hdiff⟩, hrows⟩
  have hzip_snd : (M.zip piv).map Prod.snd = piv := List.map_snd_zip hlen.symm.le
  have hdiff_zip : allDiff ((M.zip piv).map Prod.snd) = true := by rw [hzip_snd]; exact hdiff
  by_cases hkpiv : piv.contains k = true
  · have hk_mem : k ∈ piv := List.contains_iff_mem.mp hkpiv
    obtain ⟨r, hr_zip⟩ := mem_zip_snd_of_mem hlen hk_mem
    have hdot : z11 (vecDot r u) = 0 := congrArg z11 (hsol r (List.of_mem_zip hr_zip).1)
    rw [vecDot_eq_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin 6 ↦ piv.contains x = true)] at hdot
    have hbrow := hrows (r, k) hr_zip
    simp only [isBasisRow, List.all_eq_true, beq_iff_eq] at hbrow
    have hpiv_sum : (∑ x ∈ Finset.univ.filter (fun x : Fin 6 ↦ piv.contains x = true),
        z11 (vecGet r x) * z11 (vecGet u x)) = z11 (vecGet u k) := by
      rw [Finset.sum_eq_single k]
      · have hk1 := hbrow k hk_mem; simp only [ite_true] at hk1; rw [hk1, z11_one, one_mul]
      · intro x hx hxk
        have hxk' := hbrow x (List.contains_iff_mem.mp (Finset.mem_filter.mp hx).2)
        simp only [hxk, ite_false] at hxk'; rw [hxk', z11_zero, zero_mul]
      · intro hk_not; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkpiv⟩) hk_not
    rw [hpiv_sum] at hdot; rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    have hsum_eq : (∑ c ∈ Finset.univ.filter (fun c : Fin 6 ↦ ¬piv.contains c = true),
        z11 (vecGet u c) * z11 (vecGet (basisVec M piv c) k)) =
        -∑ x ∈ Finset.univ.filter (fun x : Fin 6 ↦ ¬piv.contains x = true),
          z11 (vecGet r x) * z11 (vecGet u x) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [basisVec, vecGet_vecOf, basisEntryAux_of_mem hdiff_zip hr_zip, z11_neg]; ring
    rw [hsum_eq]; exact eq_neg_of_add_eq_zero_left hdot
  · have hk_not : k ∉ (M.zip piv).map Prod.snd := fun hm ↦
      hkpiv (List.contains_iff_mem.mpr (hzip_snd ▸ hm))
    symm; rw [Finset.sum_eq_single k]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkpiv), basisVec, vecGet_vecOf,
        basisEntryAux_of_not_mem hk_not]; simp [z11_one]
    · intro c _ hck; split_ifs
      · rfl
      · simp [basisVec, vecGet_vecOf, basisEntryAux_of_not_mem hk_not, Ne.symm hck, z11_zero]
    · intro hm; exact absurd (Finset.mem_univ k) hm

private lemma mem_freeCols {piv : List (Fin 6)} {c : Fin 6} :
    c ∈ freeCols piv ↔ ¬piv.contains c = true := by simp [freeCols]

private lemma freeCols_nil {M : List Vec6} {piv : List (Fin 6)} {u : Vec6}
    (hb : isBasisRows M piv = true) (hfc : freeCols piv = []) (hsol : Sol M u) :
    u = vecZero := by
  refine vecExt fun k ↦ z11_inj ?_; rw [eq_sum_freeCols hb hsol k, vecGet_vecZero, z11_zero]
  exact Finset.sum_eq_zero fun c _ ↦ ite_eq_left_iff.mpr fun h ↦ by
    have hm := mem_freeCols.mpr h; rw [hfc] at hm; simp at hm

private lemma freeCols_singleton {M : List Vec6} {piv : List (Fin 6)} {u : Vec6} {c₀ : Fin 6}
    (hb : isBasisRows M piv = true) (hfc : freeCols piv = [c₀]) (hsol : Sol M u) :
    u = vecSmul (vecGet u c₀) (basisVec M piv c₀) := by
  refine vecExt fun k ↦ z11_inj ?_
  rw [eq_sum_freeCols hb hsol k, vecGet_vecSmul, z11_mul, Finset.sum_eq_single c₀]
  · have hc0 : ¬piv.contains c₀ = true := mem_freeCols.mp (by simp [hfc])
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hc0
  · intro c _ hne; refine ite_eq_left_iff.mpr fun h ↦ absurd ?_ hne
    have hm := mem_freeCols.mpr h; rw [hfc] at hm; simpa using hm
  · intro hm; exact absurd (Finset.mem_univ c₀) hm

private lemma freeCols_pair {M : List Vec6} {piv : List (Fin 6)} {u : Vec6} {c₁ c₂ : Fin 6}
    (hb : isBasisRows M piv = true) (hfc : freeCols piv = [c₁, c₂]) (hsol : Sol M u) :
    u = vecAdd (vecSmul (vecGet u c₁) (basisVec M piv c₁))
      (vecSmul (vecGet u c₂) (basisVec M piv c₂)) := by
  have hnd : ([c₁, c₂] : List (Fin 6)).Nodup := hfc ▸ (List.nodup_finRange 6).filter _
  have hc12 : c₁ ≠ c₂ := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
  have hc1 : ¬piv.contains c₁ = true := mem_freeCols.mp (by simp [hfc])
  have hc2 : ¬piv.contains c₂ = true := mem_freeCols.mp (by simp [hfc])
  refine vecExt fun k ↦ z11_inj ?_
  rw [eq_sum_freeCols hb hsol k, vecGet_vecAdd, vecGet_vecSmul, vecGet_vecSmul, z11_add, z11_mul,
    z11_mul, ← Finset.sum_subset (Finset.subset_univ {c₁, c₂})]
  · rw [Finset.sum_pair hc12, ite_eq_right_iff.mpr fun h ↦ absurd h hc1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hc2]
  · intro c _ hc_not; refine ite_eq_left_iff.mpr fun h ↦ absurd ?_ hc_not
    have hm := mem_freeCols.mpr h; rw [hfc] at hm; simpa using hm

private def fg11 (s : Fin 3) (j : Fin 10) : Fin 11 :=
  match s.1, j.1 with
  | 0, 0 => 8 | 0, 1 => 3 | 0, 2 => 5 | 0, 3 => 3 | 0, 4 => 2
  | 0, 5 => 6 | 0, 6 => 0 | 0, 7 => 10 | 0, 8 => 10 | 0, 9 => 6
  | 1, 0 => 1 | 1, 1 => 3 | 1, 2 => 1 | 1, 3 => 8 | 1, 4 => 5
  | 1, 5 => 3 | 1, 6 => 4 | 1, 7 => 5 | 1, 8 => 6 | 1, 9 => 2
  | 2, 0 => 4 | 2, 1 => 4 | 2, 2 => 3 | 2, 3 => 0 | 2, 4 => 10
  | 2, 5 => 1 | 2, 6 => 5 | 2, 7 => 3 | 2, 8 => 9 | 2, 9 => 9
  | _, _ => 0

private def rowOf (s : Fin 3) (j : Fin 10) : Vec6 :=
  vecOf fun i ↦ fg11 s ⟨(j.1 + 10 - i.1) % 10, Nat.mod_lt _ (by decide)⟩
private def wtBlockVec (u : Vec6) (s : Fin 3) : ℕ :=
  (List.finRange 10).countP fun j : Fin 10 ↦ vecDot (rowOf s j) u != 0
private def totalWtVec (u : Vec6) : ℕ := wtBlockVec u 0 + wtBlockVec u 1 + wtBlockVec u 2

private lemma wtBlockVec_eq_card (u : Vec6) (s : Fin 3) :
    wtBlockVec u s = (Finset.univ.filter fun j : Fin 10 ↦ vecDot (rowOf s j) u ≠ 0).card := by
  rw [wtBlockVec, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange 10).filter _)]
  congr 1; ext j
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne, ne_eq,
    Finset.mem_filter, Finset.mem_univ]

private lemma wtBlockVec_vecSmul {c : Fin 11} (hc : c ≠ 0) (u : Vec6) (s : Fin 3) :
    wtBlockVec (vecSmul c u) s = wtBlockVec u s := by
  simp only [wtBlockVec_eq_card]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hc' : z11 c ≠ 0 := (z11_ne_zero_iff c).mpr hc
  rw [vecDot_comm, vecDot_vecSmul_left, vecDot_comm (rowOf s j) u]
  conv_lhs => rw [← z11_ne_zero_iff, z11_mul, mul_ne_zero_iff, and_iff_right hc', z11_ne_zero_iff]

private noncomputable def fgPoly11 (s : Fin 3) : (ZMod 11)[X] :=
  ∑ k : Fin 10, C (z11 (fg11 s k)) * X ^ k.1

private lemma example8_fg_mod (s : Fin 3) :
    (example8_f s * example8_g) % (X ^ 10 - 1) = fgPoly11 s := by
  have hdeg : (fgPoly11 s).degree < (X ^ 10 - 1 : (ZMod 11)[X]).degree :=
    degree_sum_C_mul_X_pow_lt Finset.univ (fun k ↦ z11 (fg11 s k)) Fin.val (by decide)
      fun k _ ↦ k.2
  have h11 : (11 : (ZMod 11)[X]) = 0 := CharP.cast_eq_zero (ZMod 11)[X] 11
  have hCz : ∀ n : Fin 11, C (z11 n) = (n.1 : (ZMod 11)[X]) := fun n ↦ by
    rw [← map_natCast (C : ZMod 11 →+* (ZMod 11)[X]) n.1]; congr 1; fin_cases n <;> decide
  refine poly_mod_eq_of_dvd_sub (TauCeti.ne_zero_of_dvd_X_pow_sub_one dvd_rfl) ?_ hdeg
  rcases (by fin_cases s <;> decide : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
  · refine ⟨3, ?_⟩
    simp only [example8_f, example8_g, fgPoly11, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.val_zero, Fin.val_succ, zero_add, add_zero, hCz, fg11]
    norm_num; linear_combination (X ^ 9 + 3 * X ^ 8 + 6 * X ^ 7 + 8 * X ^ 6 + 4 * X ^ 5 +
      3 * X ^ 4 + 5 * X ^ 3 + 7 * X ^ 2 + 4 * X) * h11
  · refine ⟨10, ?_⟩
    simp only [example8_f, example8_g, fgPoly11, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.val_zero, Fin.val_succ, zero_add, add_zero, hCz, fg11]
    norm_num; linear_combination (3 * X ^ 9 + 6 * X ^ 8 + 11 * X ^ 7 + 8 * X ^ 6 + 8 * X ^ 5 +
      6 * X ^ 4 + 9 * X ^ 3 + 8 * X ^ 2 + 2 * X + 1) * h11
  · refine ⟨9, ?_⟩
    simp only [example8_f, example8_g, fgPoly11, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.val_zero, Fin.val_succ, zero_add, add_zero, hCz, fg11]
    norm_num; linear_combination (2 * X ^ 9 + 5 * X ^ 8 + 10 * X ^ 7 + 7 * X ^ 6 + 7 * X ^ 5 +
      3 * X ^ 4 + 6 * X ^ 3 + 3 * X ^ 2 + 4 * X + 1) * h11

private lemma polyToCodeword10_shift_mul (p : (ZMod 11)[X]) (t j : Fin 10) :
    TauCeti.polyToCodeword 10 ((X ^ (10 - t.1) * p) % (X ^ 10 - 1)) j =
      TauCeti.polyToCodeword 10 (p % (X ^ 10 - 1))
        ⟨(j.1 + t.1) % 10, Nat.mod_lt _ (by decide)⟩ := by
  let M : (ZMod 11)[X] := X ^ 10 - 1
  have hM0 : M ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one dvd_rfl
  let r := p % M
  have hr_deg : r.natDegree < 10 :=
    natDegree_mod_lt_of_eq (by decide) (by dsimp [M]; compute_degree!)
  have hmod : (X ^ (10 - t.1) * p) % M =
      (X ^ (10 - t.1) * ∑ k : Fin 10, C (r.coeff k.1) * X ^ k.1) % M := by
    refine poly_mod_eq_mod_of_dvd_sub hM0 ?_
    rw [← poly_eq_sum_fin_of_natDegree_lt hr_deg, ← mul_sub]
    exact dvd_mul_of_dvd_right ⟨p / M, (eq_sub_of_add_eq (EuclideanDomain.div_add_mod p M)).symm⟩ _
  rw [hmod, polyToCodeword_X_pow_mul_sum_C (n := 10), TauCeti.polyToCodeword_apply]
  congr 1; dsimp only; omega

private noncomputable def polyOfVec6 (u : Vec6) : (ZMod 11)[X] :=
  ∑ i : Fin 6, C (z11 (vecGet u i)) * X ^ i.1

private lemma qcMap11_polyOfVec6 (u : Vec6) (s : Fin 3) (j : Fin 10) :
    oneGenTypeIIQuasiCyclicMap (ZMod 11) 3 10 example8_g example8_f (polyOfVec6 u)
        (finProdFinEquiv (s, j)) = z11 (vecDot (rowOf s j) u) := by
  rw [polyOfVec6, map_sum, Finset.sum_apply]
  have hterm : ∀ i : Fin 6,
      oneGenTypeIIQuasiCyclicMap (ZMod 11) 3 10 example8_g example8_f
          (C (z11 (vecGet u i)) * X ^ i.1) (finProdFinEquiv (s, j)) =
        z11 (vecGet (rowOf s j) i) * z11 (vecGet u i) := fun i ↦ by
    rw [← smul_eq_C_mul, map_smul, Pi.smul_apply, smul_eq_mul, oneGenTypeIIQuasiCyclicMap_apply]
    let M : (ZMod 11)[X] := X ^ 10 - 1
    have hM0 : M ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one dvd_rfl
    have hmod : (X ^ i.1 * example8_f s * example8_g) % M = (X ^ i.1 * fgPoly11 s) % M := by
      refine poly_mod_eq_mod_of_dvd_sub hM0 ?_
      rw [mul_assoc, ← mul_sub, ← example8_fg_mod s]
      exact dvd_mul_of_dvd_right ⟨(example8_f s * example8_g) / M,
        (eq_sub_of_add_eq (EuclideanDomain.div_add_mod _ M)).symm⟩ _
    have hpc := congrFun (congrArg (TauCeti.polyToCodeword 10) hmod) j
    have hij : (⟨(j.1 + 10 - i.1 % 10) % 10, Nat.mod_lt _ (NeZero.pos 10)⟩ : Fin 10) =
        ⟨(j.1 + 10 - i.1) % 10, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by dsimp only; omega)
    rw [show TauCeti.polyToCodeword 10 (X ^ i.1 * example8_f s * example8_g % (X ^ 10 - 1)) j =
      TauCeti.polyToCodeword 10 ((X ^ i.1 * fgPoly11 s) % M) j from hpc,
      fgPoly11, polyToCodeword_X_pow_mul_sum_C (n := 10), hij, rowOf, vecGet_vecOf, mul_comm]
  simp_rw [hterm, vecDot_eq_sum]

private def shiftFin10 (t : Fin 10) : Fin 10 ≃ Fin 10 where
  toFun j := ⟨(j.1 + t.1) % 10, Nat.mod_lt _ (by decide)⟩
  invFun k := ⟨(k.1 + 10 - t.1) % 10, Nat.mod_lt _ (by decide)⟩
  left_inv j := Fin.ext (by dsimp only; omega)
  right_inv k := Fin.ext (by dsimp only; omega)

private lemma exists_vec6_of_shift_mem_C11
    {h₁₁ : (ZMod 11)[X]} (hh_deg : h₁₁.natDegree = 6) (hgh : example8_g * h₁₁ = X ^ 10 - 1)
    {w : Fin (3 * 10) → ZMod 11}
    (hw : w ∈ oneGenTypeIIQuasiCyclicCode 3 10 example8_g example8_f) (hw0 : w ≠ 0) (t : Fin 10) :
    ∃ u : Vec6, u ≠ vecZero ∧
      (∀ (s : Fin 3) (j : Fin 10),
        w (finProdFinEquiv (s, shiftFin10 t j)) = z11 (vecDot (rowOf s j) u)) ∧
      (∀ s : Fin 3,
        (Finset.univ.filter fun j : Fin 10 ↦ w (finProdFinEquiv (s, j)) ≠ 0).card =
          wtBlockVec u s) := by
  obtain ⟨a, rfl⟩ := mem_oneGenTypeIIQuasiCyclicCode.mp hw
  let a' := (X ^ (10 - t.1) * a) % h₁₁
  have ha'_deg : a'.natDegree < 6 := natDegree_mod_lt_of_eq (by decide) hh_deg
  let u : Vec6 := vecOf fun i ↦ f11 (a'.coeff i.1)
  have ha'_eq : polyOfVec6 u = a' := by
    rw [poly_eq_sum_fin_of_natDegree_lt ha'_deg]; dsimp [polyOfVec6, u]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [vecGet_vecOf, z11_f11]
  have hw_eq : ∀ (s : Fin 3) (j : Fin 10),
      oneGenTypeIIQuasiCyclicMap (ZMod 11) 3 10 example8_g example8_f a
          (finProdFinEquiv (s, shiftFin10 t j)) = z11 (vecDot (rowOf s j) u) := fun s j ↦ by
    rw [← qcMap11_polyOfVec6 u s j, ha'_eq, oneGenTypeIIQuasiCyclicMap_apply,
      oneGenTypeIIQuasiCyclicMap_apply, shiftFin10]
    dsimp only [Equiv.coe_fn_mk]
    rw [← polyToCodeword10_shift_mul (a * example8_f s * example8_g) t j]
    refine congrFun (congrArg (TauCeti.polyToCodeword 10) ?_) _
    refine poly_mod_eq_mod_of_dvd_sub (TauCeti.ne_zero_of_dvd_X_pow_sub_one dvd_rfl) ?_
    obtain ⟨q, hq⟩ : h₁₁ ∣ X ^ (10 - t.1) * a - a' :=
      ⟨(X ^ (10 - t.1) * a) / h₁₁, (eq_sub_of_add_eq (EuclideanDomain.div_add_mod _ h₁₁)).symm⟩
    exact ⟨q * example8_f s, by
      calc X ^ (10 - t.1) * (a * example8_f s * example8_g) - a' * example8_f s * example8_g
          = (X ^ (10 - t.1) * a - a') * example8_f s * example8_g := by ring
        _ = (X ^ 10 - 1) * (q * example8_f s) := by rw [hq, ← hgh]; ring⟩
  have hu0 : u ≠ vecZero := fun h0 ↦ hw0 <| by
    ext idx; rcases hpi : finProdFinEquiv.symm idx with ⟨s, k⟩
    rw [(finProdFinEquiv.apply_symm_apply idx).symm.trans (congrArg finProdFinEquiv hpi),
      ← (shiftFin10 t).apply_symm_apply k, hw_eq s ((shiftFin10 t).symm k), h0]
    simp [vecDot, vecZero, z11_zero]
  refine ⟨u, hu0, hw_eq, fun s ↦ ?_⟩
  rw [wtBlockVec_eq_card]
  refine Finset.card_bij (fun j _ ↦ (shiftFin10 t).symm j)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    (fun _ _ _ _ h ↦ (shiftFin10 t).symm.injective h)
    (fun k hk ↦ ⟨shiftFin10 t k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      (shiftFin10 t).symm_apply_apply k⟩)
  · have hmem := (Finset.mem_filter.mp hj).2
    rw [← (shiftFin10 t).apply_symm_apply j, hw_eq] at hmem; exact z11_inj.ne_iff.mp hmem
  · have hmem := (Finset.mem_filter.mp hk).2
    rw [hw_eq]; exact z11_inj.ne_iff.mpr hmem

private def orbs3 : List (List (Fin 10)) :=
  [[0,1,2],[0,1,3],[0,1,4],[0,1,5],[0,1,6],[0,1,7],[0,1,8],[0,2,4],[0,2,5],[0,2,6],[0,2,7],[0,3,6]]

private def orbs4 : List (List (Fin 10)) :=
  [[0,1,2,3],[0,1,2,4],[0,1,2,5],[0,1,2,6],[0,1,2,7],[0,1,2,8],[0,1,3,4],[0,1,3,5],[0,1,3,6],
   [0,1,3,7],[0,1,3,8],[0,1,4,5],[0,1,4,6],[0,1,4,7],[0,1,4,8],[0,1,5,6],[0,1,5,7],[0,1,5,8],
   [0,1,6,8],[0,2,4,6],[0,2,4,7],[0,2,5,7]]

private def orbs5 : List (List (Fin 10)) :=
  [[0,1,2,3,4],[0,1,2,3,5],[0,1,2,3,6],[0,1,2,3,7],[0,1,2,3,8],[0,1,2,4,5],[0,1,2,4,6],
   [0,1,2,4,7],[0,1,2,4,8],[0,1,2,5,6],[0,1,2,5,7],[0,1,2,5,8],[0,1,2,6,7],[0,1,2,6,8],
   [0,1,2,7,8],[0,1,3,4,6],[0,1,3,4,7],[0,1,3,4,8],[0,1,3,5,6],[0,1,3,5,7],[0,1,3,5,8],
   [0,1,3,6,7],[0,1,3,6,8],[0,1,4,5,8],[0,1,4,6,8],[0,2,4,6,8]]

private def pop10 (m : ℕ) : ℕ := (List.finRange 10).countP fun j : Fin 10 ↦ m.testBit j.1
private def maskCoveredBy (orbs : List (List (Fin 10))) (k m : ℕ) : Bool :=
  pop10 m < k || (List.finRange 10).any fun t : Fin 10 ↦
    orbs.any fun rep ↦ rep.all fun j ↦ m.testBit ((j.1 + t.1) % 10)
private def allLtPow2 : ℕ → (ℕ → Bool) → ℕ → Bool
  | 0, p, base => p base
  | d + 1, p, base => allLtPow2 d p base && allLtPow2 d p (base + 2 ^ d)

private lemma allLtPow2_true {d : ℕ} {p : ℕ → Bool} {base : ℕ}
    (h : allLtPow2 d p base = true) {m : ℕ} (hm1 : base ≤ m) (hm2 : m < base + 2 ^ d) :
    p m = true := by
  induction d generalizing base with
  | zero => exact (show m = base by omega) ▸ h
  | succ d ih =>
    simp only [allLtPow2, Bool.and_eq_true] at h
    rcases lt_or_ge m (base + 2 ^ d) with hlt | hge
    · exact ih h.1 hm1 hlt
    · exact ih h.2 hge (by rw [pow_succ'] at hm2; omega)

private def packBits (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (if p 0 then 1 else 0) + 2 * packBits (fun i ↦ p (i + 1)) k

private lemma orb_cover_of_finset {orbs : List (List (Fin 10))} {k : ℕ}
    (hall : allLtPow2 10 (maskCoveredBy orbs k) 0 = true)
    {q : Fin 10 → Bool} (hcard : k ≤ (Finset.univ.filter fun j : Fin 10 ↦ q j = true).card) :
    ∃ t : Fin 10, ∃ rep ∈ orbs, ∀ j ∈ rep, q (shiftFin10 t j) = true := by
  have hlt : ∀ (p : ℕ → Bool) (n : ℕ), packBits p n < 2 ^ n := fun p n ↦ by
    induction n generalizing p with
    | zero => simp [packBits]
    | succ n ih =>
      have := ih (fun i ↦ p (i + 1)); simp only [packBits, pow_succ']; split_ifs <;> omega
  have htb : ∀ (p : ℕ → Bool) (n j : ℕ), j < n → (packBits p n).testBit j = p j :=
    fun p n j hj ↦ by
      induction n generalizing p j with
      | zero => omega
      | succ n ih =>
        cases j with
        | zero => simp only [packBits, Nat.testBit_zero]; cases p 0 <;> simp
        | succ j =>
          simp only [packBits, Nat.testBit_succ]
          have hdiv : ((if p 0 then 1 else 0) + 2 * packBits (fun i ↦ p (i + 1)) n) / 2 =
              packBits (fun i ↦ p (i + 1)) n := by split_ifs <;> omega
          rw [hdiv]; exact ih (fun i ↦ p (i + 1)) j (by omega)
  let p : ℕ → Bool := fun i ↦ if h : i < 10 then q ⟨i, h⟩ else false
  let m := packBits p 10
  have hbit : ∀ j : Fin 10, m.testBit j.1 = q j := fun j ↦ by
    rw [htb p 10 j.1 j.2]; simp [p, j.2]
  have hpop : pop10 m = (Finset.univ.filter fun j : Fin 10 ↦ q j = true).card := by
    rw [pop10, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange 10).filter _)]
    congr 1; ext j; simp [hbit j]
  have hcov := allLtPow2_true hall (Nat.zero_le m) (by simpa using hlt p 10)
  simp only [maskCoveredBy, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_finRange, true_and] at hcov
  rcases hcov with hbad | ⟨t, rep, hrep, hmatch⟩
  · omega
  · simp only [List.all_eq_true] at hmatch
    exact ⟨t, rep, hrep, fun j hj ↦ by rw [← hbit (shiftFin10 t j)]; exact hmatch j hj⟩

private def rowsK2 (d : ℕ) : List Vec6 :=
  let d' : Fin 10 := ⟨d % 10, Nat.mod_lt _ (by decide)⟩
  [rowOf 0 0, rowOf 1 0, rowOf 2 0, rowOf 0 d', rowOf 1 d', rowOf 2 d']
private def rowsExcl (s₀ : Fin 3) (rep : List (Fin 10)) : List Vec6 :=
  rep.flatMap fun j ↦ ((List.finRange 3).filter (· != s₀)).map fun s ↦ rowOf s j
private def rowsBlock (s : Fin 3) (rep : List (Fin 10)) : List Vec6 := rep.map fun j ↦ rowOf s j
private def checkRank6 (rows : List Vec6) : Bool :=
  let res := rrefRun rows; isBasisRows res.1 res.2 && (freeCols res.2).isEmpty
private def checkK5 (s : Fin 3) (rep : List (Fin 10)) : Bool :=
  let res := rrefRun (rowsBlock s rep)
  isBasisRows res.1 res.2 && match freeCols res.2 with
    | [c₀] =>
      let b := basisVec res.1 res.2 c₀
      20 ≤ totalWtVec b &&
        (List.finRange 3).all fun s' ↦ s' == s || 12 ≤ wtBlockVec b s + wtBlockVec b s'
    | _ => false
private def checkK4 (s : Fin 3) (rep : List (Fin 10)) : Bool :=
  let res := rrefRun (rowsBlock s rep)
  isBasisRows res.1 res.2 && match freeCols res.2 with
    | [c₁, c₂] =>
      let b₁ := basisVec res.1 res.2 c₁; let b₂ := basisVec res.1 res.2 c₂
      20 ≤ totalWtVec b₂ &&
        (List.finRange 11).all fun lam ↦ 20 ≤ totalWtVec (vecAdd b₁ (vecSmul lam b₂))
    | _ => false

private lemma ex8_k2_check : [1, 2, 3, 4, 5].all (fun d ↦ checkRank6 (rowsK2 d)) = true := by
  decide
private lemma ex8_orbs3_cover : allLtPow2 10 (maskCoveredBy orbs3 3) 0 = true := by decide
private lemma ex8_orbs4_cover : allLtPow2 10 (maskCoveredBy orbs4 4) 0 = true := by decide
private lemma ex8_orbs5_cover : allLtPow2 10 (maskCoveredBy orbs5 5) 0 = true := by decide
private lemma ex8_k3_check :
    (List.finRange 3).all (fun s₀ ↦ orbs3.all fun rep ↦ checkRank6 (rowsExcl s₀ rep)) = true := by
  decide
private lemma ex8_k5_check :
    (List.finRange 3).all (fun s ↦ orbs5.all fun rep ↦ checkK5 s rep) = true := by decide
private lemma ex8_k4_check :
    ([0, 1] : List (Fin 3)).all (fun s ↦ orbs4.all fun rep ↦ checkK4 s rep) = true := by decide

private lemma ex8_k5_bounds {s : Fin 3} {rep : List (Fin 10)} (hrep : rep ∈ orbs5) {u : Vec6}
    (hu0 : u ≠ vecZero) (hsol : Sol (rowsBlock s rep) u) :
    20 ≤ totalWtVec u ∧ ∀ s' : Fin 3, s' ≠ s → 12 ≤ wtBlockVec u s + wtBlockVec u s' := by
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp ex8_k5_check s (List.mem_finRange s))
    rep hrep
  dsimp only [checkK5] at hchk; simp only [Bool.and_eq_true] at hchk
  obtain ⟨hbas, hmatch⟩ := hchk; revert hmatch; have hsolR := sol_rrefRun hsol
  generalize (rrefRun (rowsBlock s rep)).1 = M at hbas hsolR ⊢
  generalize (rrefRun (rowsBlock s rep)).2 = piv at hbas hsolR ⊢; intro hmatch
  match hfc : freeCols piv with
  | [c₀] =>
    simp only [hfc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
      true_implies, Bool.or_eq_true, beq_iff_eq] at hmatch
    have hu_smul := freeCols_singleton hbas hfc hsolR
    have hc_ne : vecGet u c₀ ≠ 0 := fun hz ↦ hu0 (by rw [hu_smul, hz, vecSmul_zero])
    have hwt : totalWtVec u = totalWtVec (basisVec M piv c₀) := by
      (conv_lhs => rw [hu_smul]); simp only [totalWtVec, wtBlockVec_vecSmul hc_ne]
    have hwt_s : ∀ s' : Fin 3, wtBlockVec u s' = wtBlockVec (basisVec M piv c₀) s' := fun s' ↦ by
      (conv_lhs => rw [hu_smul]); exact wtBlockVec_vecSmul hc_ne _ _
    refine ⟨hwt ▸ hmatch.1, fun s' hs' ↦ ?_⟩; rw [hwt_s s, hwt_s s']
    rcases hmatch.2 s' with rfl | h12
    · exact absurd rfl hs'
    · exact h12
  | [] | _ :: _ :: _ => simp [hfc] at hmatch

private lemma ex8_k4_bound {s : Fin 3} (hs : s ∈ ([0, 1] : List (Fin 3))) {rep : List (Fin 10)}
    (hrep : rep ∈ orbs4) {u : Vec6} (hu0 : u ≠ vecZero) (hsol : Sol (rowsBlock s rep) u) :
    20 ≤ totalWtVec u := by
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp ex8_k4_check s hs) rep hrep
  dsimp only [checkK4] at hchk; simp only [Bool.and_eq_true] at hchk
  obtain ⟨hbas, hmatch⟩ := hchk; revert hmatch; have hsolR := sol_rrefRun hsol
  generalize (rrefRun (rowsBlock s rep)).1 = M at hbas hsolR ⊢
  generalize (rrefRun (rowsBlock s rep)).2 = piv at hbas hsolR ⊢; intro hmatch
  match hfc : freeCols piv with
  | [c₁, c₂] =>
    simp only [hfc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
      true_implies] at hmatch
    have hu_comb := freeCols_pair hbas hfc hsolR
    by_cases hc1 : vecGet u c₁ = 0
    · have hu_smul : u = vecSmul (vecGet u c₂) (basisVec M piv c₂) := by
        conv_lhs => rw [hu_comb]; rw [hc1, vecSmul_zero, vecAdd_zero_left]
      have hc2 : vecGet u c₂ ≠ 0 := fun hz ↦ hu0 (by rw [hu_smul, hz, vecSmul_zero])
      rw [hu_smul]; simp only [totalWtVec, wtBlockVec_vecSmul hc2]; exact hmatch.1
    · let inv := inv11 (vecGet u c₁)
      have hinv : inv ≠ 0 := inv11_ne_zero hc1
      have hinv_mul : inv * vecGet u c₁ = 1 := by rw [mul_comm]; exact mul_inv11 hc1
      have hscaled : vecSmul inv u = vecAdd (basisVec M piv c₁)
          (vecSmul (inv * vecGet u c₂) (basisVec M piv c₂)) := by
        conv_lhs => rw [hu_comb]
        rw [vecSmul_vecAdd, vecSmul_vecSmul, vecSmul_vecSmul, hinv_mul, vecSmul_one]
      have htot : totalWtVec u = totalWtVec (vecSmul inv u) := by
        simp only [totalWtVec, wtBlockVec_vecSmul hinv]
      rw [htot, hscaled]; exact hmatch.2 (inv * vecGet u c₂)
  | [] | [_] | _ :: _ :: _ :: _ => simp [hfc] at hmatch

end Example8ExactEngine

/-! ### 4. Main Strengthened Example 8 Theorem -/

section Example8MainHelpers

private noncomputable def ex8Wit (u : Vec6) : Fin (3 * 10) → ZMod 11 :=
  oneGenTypeIIQuasiCyclicMap (ZMod 11) 3 10 example8_g example8_f (polyOfVec6 u)

private lemma ex8Wit_eval (u : Vec6) (s : Fin 3) (j : Fin 10) :
    ex8Wit u (finProdFinEquiv (s, j)) = z11 (vecDot (rowOf s j) u) :=
  qcMap11_polyOfVec6 u s j

private lemma orderEmb_pair {T : Finset (Fin 3)} {a b : Fin 3} (hab : a < b) (hT : T = {a, b}) :
    T.orderEmbOfFin rfl ⟨0, by rw [hT, Finset.card_pair hab.ne]; decide⟩ = a ∧
      T.orderEmbOfFin rfl ⟨1, by rw [hT, Finset.card_pair hab.ne]; decide⟩ = b := by
  have hcard : T.card = 2 := by rw [hT]; exact Finset.card_pair hab.ne
  let e := T.orderEmbOfFin rfl
  have hlt : e ⟨0, by omega⟩ < e ⟨1, by omega⟩ :=
    e.strictMono (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
  have hm0 : e ⟨0, by omega⟩ ∈ ({a, b} : Finset (Fin 3)) :=
    Eq.mp (congrArg (fun S : Finset (Fin 3) ↦ e ⟨0, by omega⟩ ∈ S) hT)
      (T.orderEmbOfFin_mem rfl ⟨0, by omega⟩)
  have hm1 : e ⟨1, by omega⟩ ∈ ({a, b} : Finset (Fin 3)) :=
    Eq.mp (congrArg (fun S : Finset (Fin 3) ↦ e ⟨1, by omega⟩ ∈ S) hT)
      (T.orderEmbOfFin_mem rfl ⟨1, by omega⟩)
  have h0 : e ⟨0, by omega⟩ = a ∨ e ⟨0, by omega⟩ = b := by simpa using hm0
  have h1 : e ⟨1, by omega⟩ = a ∨ e ⟨1, by omega⟩ = b := by simpa using hm1
  rcases h0 with h0a | h0b <;> rcases h1 with h1a | h1b
  · exact absurd (h0a ▸ h1a ▸ hlt) (lt_irrefl _)
  · exact ⟨h0a, h1b⟩
  · exact absurd (lt_trans hab (h0b ▸ h1a ▸ hlt)) (lt_irrefl _)
  · exact absurd (h0b ▸ h1b ▸ hlt) (lt_irrefl _)

private lemma ex8_k5_shift_bound {h₁₁ : (ZMod 11)[X]} (hh_deg : h₁₁.natDegree = 6)
    (hgh : example8_g * h₁₁ = X ^ 10 - 1) {w : Fin (3 * 10) → ZMod 11}
    (hwC : w ∈ oneGenTypeIIQuasiCyclicCode 3 10 example8_g example8_f) (hw0 : w ≠ 0) (s : Fin 3)
    (hZ : 5 ≤ (Finset.univ.filter fun j : Fin 10 ↦ w (finProdFinEquiv (s, j)) = 0).card) :
    ∃ u : Vec6, (20 ≤ totalWtVec u ∧ ∀ s' : Fin 3, s' ≠ s → 12 ≤ wtBlockVec u s + wtBlockVec u s') ∧
      ∀ s' : Fin 3,
        (Finset.univ.filter fun j : Fin 10 ↦ w (finProdFinEquiv (s', j)) ≠ 0).card =
          wtBlockVec u s' := by
  let q : Fin 10 → Bool := fun j ↦ decide (w (finProdFinEquiv (s, j)) = 0)
  have hZ' : 5 ≤ (Finset.univ.filter fun j : Fin 10 ↦ q j = true).card := by
    simpa only [q, decide_eq_true_eq] using hZ
  obtain ⟨t, rep, hrep, hzeros⟩ := orb_cover_of_finset ex8_orbs5_cover hZ'
  obtain ⟨u, hu0, hu_eq, hwt_eq⟩ := exists_vec6_of_shift_mem_C11 hh_deg hgh hwC hw0 t
  have hsol : Sol (rowsBlock s rep) u := fun r hr ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    exact z11_inj ((hu_eq s j).symm.trans (of_decide_eq_true (hzeros j hj)))
  exact ⟨u, ex8_k5_bounds hrep hu0 hsol, hwt_eq⟩

private lemma ex8_block_compl_card (w : Fin (3 * 10) → ZMod 11) (s : Fin 3) :
    (Finset.univ.filter fun j : Fin 10 ↦ w (finProdFinEquiv (s, j)) = 0).card +
      (Finset.univ.filter fun j : Fin 10 ↦ w (finProdFinEquiv (s, j)) ≠ 0).card = 10 :=
  (Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun j : Fin 10 ↦ w (finProdFinEquiv (s, j)) = 0)).trans
    (by rw [Finset.card_univ, Fintype.card_fin])

end Example8MainHelpers

/-- **Example 8 — $1$-generator Type-II quasi-cyclic codes surpassing the Type-I MDS bound and
attaining the Singleton / fractional MDS bounds** (lines 1800–1811), including exact verification
of `(d_1, d_2, d_3) = (5, 8, 9)` and `(\underline{d}_1, \underline{d}_2, \underline{d}_3) =
(5, 12, 20)` on `C₁₁`. -/
theorem example8_typeII_beats_typeI_mds_bound :
    let C₁₁ := oneGenTypeIIQuasiCyclicCode 3 10 example8_g example8_f
    example8_g ∣ X ^ 10 - 1 ∧
      (∀ s : Fin 3, IsCoprime (example8_f s) (X ^ 10 - 1)) ∧
      Module.finrank (ZMod 11) C₁₁ = 6 ∧
      (TauCeti.cyclicCodeOfGenPoly 10 example8_g : Set (Fin 10 → ZMod 11)).hammingMinDist = 5 ∧
      subBlockMinDist C₁₁ 1 = 5 ∧
      subBlockMinDist C₁₁ 2 = 8 ∧
      subBlockMinDist C₁₁ 3 = 9 ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ 3 → 5 * r ≤ subHammingMinDist C₁₁ r) ∧
      subHammingMinDist C₁₁ 2 = 12 ∧
      subHammingMinDist C₁₁ 3 = 20 ∧
      (∀ T : Finset (Fin 3), T.card = 2 → IsBlockMDS (subBlockCodeFinset C₁₁ T)) ∧
      IsFractionalBlockMDS C₁₁ ∧
      10 - 6 + 2 < subBlockMinDist C₁₁ 2 ∧
      10 - 6 + 3 < subBlockMinDist C₁₁ 3 ∧
      (∀ D₂ : TauCeti.LinearCode (ZMod 11) (Fin (2 * 10)),
        Module.finrank (ZMod 11) D₂ = 6 →
        blockMinDist 2 10 (D₂ : Set (Fin (2 * 10) → ZMod 11)) = 8 →
        IsBlockMDS D₂ ∧ 10 - 6 + 2 < blockMinDist 2 10 (D₂ : Set (Fin (2 * 10) → ZMod 11))) ∧
      (∀ D₃ : TauCeti.LinearCode (ZMod 11) (Fin (3 * 10)),
        Module.finrank (ZMod 11) D₃ = 6 →
        blockMinDist 3 10 (D₃ : Set (Fin (3 * 10) → ZMod 11)) = 9 →
        IsFractionalBlockMDS D₃ ∧
          10 - 6 + 3 < blockMinDist 3 10 (D₃ : Set (Fin (3 * 10) → ZMod 11))) ∧
      ∃ f₂ : Fin 3 → (ZMod 2)[X],
        let C₂ := oneGenTypeIIQuasiCyclicCode 3 5 (X + 1) f₂
        Module.finrank (ZMod 2) C₂ = 4 ∧
          5 - 4 + 2 < subBlockMinDist C₂ 2 ∧
          (∀ T : Finset (Fin 3), T.card = 2 → IsBlockMDS (subBlockCodeFinset C₂ T)) ∧
          IsFractionalBlockMDS C₂ := by
  intro C₁₁
  have h11 : (11 : (ZMod 11)[X]) = 0 := CharP.cast_eq_zero (ZMod 11)[X] 11
  let h₁₁ : (ZMod 11)[X] := X ^ 6 + 8 * X ^ 5 + 4 * X ^ 4 + 6 * X ^ 3 + 7 * X ^ 2 + 8 * X + 10
  have hgh₁₁ : example8_g * h₁₁ = X ^ 10 - 1 := by
    dsimp only [example8_g, h₁₁]
    linear_combination (X ^ 9 + 3 * X ^ 8 + 6 * X ^ 7 + 10 * X ^ 6 + 9 * X ^ 5 +
      11 * X ^ 4 + 12 * X ^ 3 + 11 * X ^ 2 + 8 * X + 1) * h11
  have hX10_fac : (X ^ 10 - 1 : (ZMod 11)[X]) =
      ∏ a ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset (ZMod 11)), (X - C a) := by
    let S₁₀ : Finset (ZMod 11) := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10}
    have hp : (∏ a ∈ S₁₀, (X - C a : (ZMod 11)[X])) = ((X - 1) * (X - 10)) *
        ((X - 2) * (X - 9)) * ((X - 3) * (X - 8)) * ((X - 4) * (X - 7)) * ((X - 5) * (X - 6)) := by
      dsimp only [S₁₀]; repeat rw [Finset.prod_insert (by decide)]
      rw [Finset.prod_singleton]; simp only [map_one, map_ofNat]; ring
    have h1 : (X - 1) * (X - 10) = (X ^ 2 - 1 : (ZMod 11)[X]) := by
      linear_combination (-X + 1) * h11
    have h2 : (X - 2) * (X - 9) = (X ^ 2 - 4 : (ZMod 11)[X]) := by linear_combination (-X + 2) * h11
    have h3 : (X - 3) * (X - 8) = (X ^ 2 - 9 : (ZMod 11)[X]) := by linear_combination (-X + 3) * h11
    have h4 : (X - 4) * (X - 7) = (X ^ 2 - 5 : (ZMod 11)[X]) := by linear_combination (-X + 3) * h11
    have h5 : (X - 5) * (X - 6) = (X ^ 2 - 3 : (ZMod 11)[X]) := by linear_combination (-X + 3) * h11
    change X ^ 10 - 1 = ∏ a ∈ S₁₀, (X - C a); rw [hp, h1, h2, h3, h4, h5]
    linear_combination (2 * X ^ 8 - 16 * X ^ 6 + 58 * X ^ 4 - 93 * X ^ 2 + 49) * h11
  have hcop_X10 : ∀ s : Fin 3, IsCoprime (example8_f s) (X ^ 10 - 1) := fun s ↦ by
    rw [hX10_fac]; refine IsCoprime.prod_right fun a ha ↦ isCoprime_X_sub_C_of_eval_ne_zero ?_
    have ha0 : a ≠ 0 := fun h0 ↦ by subst h0; exact absurd ha (by decide)
    fin_cases s <;>
      simp only [example8_f, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat] <;>
      (fin_cases a <;> first | exact absurd rfl ha0 | decide)
  have hcop_h₁₁ : ∀ s : Fin 3, IsCoprime (example8_f s) h₁₁ := fun s ↦
    (IsCoprime.mul_right_iff.mp (by rw [mul_comm, hgh₁₁]; exact hcop_X10 s)).1
  have hh₁₁_deg : h₁₁.natDegree = 6 := by dsimp [h₁₁]; compute_degree!
  have hdim₁₁ : Module.finrank (ZMod 11) C₁₁ = 6 :=
    (finrank_oneGenTypeIIQuasiCyclicCode (by decide : 1 ≤ 3) hgh₁₁ hcop_h₁₁).1.trans hh₁₁_deg
  have hC11_ne : C₁₁ ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hdim₁₁; omega
  have hd_rs := example8_rs_minDist
  have hd1_C₁₁ : subBlockMinDist C₁₁ 1 = 5 := by
    rw [subBlockMinDist_one (by decide : 1 ≤ 3) C₁₁]
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq ?_)
      (Finset.le_inf' Finset.univ_nonempty _ fun s _ ↦ ?_) <;>
      rw [map_blockProj_oneGenTypeIIQuasiCyclicCode hgh₁₁ hcop_h₁₁, hd_rs]
  have hshdh_C₁₁ : ∀ r : ℕ, 1 ≤ r → r ≤ 3 → 5 * r ≤ subHammingMinDist C₁₁ r := fun r hr1 hr3 ↦ by
    have h := subHammingMinDist_oneGenTypeIIQuasiCyclic_ge hgh₁₁ hcop_h₁₁ hr1 hr3
    rwa [hd_rs, mul_comm] at h
  have hd2_ge : 8 ≤ subBlockMinDist C₁₁ 2 := by
    rw [le_subBlockMinDist_iff (by decide : 2 ≤ 3)]; intro T hT2
    have hdimT := (finrank_subBlockCodeFinset_oneGenTypeIIQuasiCyclicCode hgh₁₁ hcop_h₁₁
      (by omega : 1 ≤ T.card)).trans hh₁₁_deg
    have hneT : subBlockCodeFinset C₁₁ T ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hdimT; omega
    rw [le_blockMinDist_iff_blockWeight hneT]; intro y hy hy0
    obtain ⟨w, hwC, hwy⟩ := mem_subBlockCodeFinset.mp hy
    have hw0 : w ≠ 0 := fun h0 ↦ hy0 <| by
      ext idx; rcases hpi : finProdFinEquiv.symm idx with ⟨s, j⟩
      rw [(finProdFinEquiv.apply_symm_apply idx).symm.trans (congrArg finProdFinEquiv hpi),
        ← hwy s j, h0, Pi.zero_apply, Pi.zero_apply]
    obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin,
        hT2] : (Finset.univ \ T).card = 1)
    have hmem_T : ∀ s : Fin 3, s ≠ s₀ → s ∈ T := fun s hs ↦ by
      by_contra hnT
      exact hs (Finset.mem_singleton.mp (hs₀ ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hnT⟩))
    by_contra hlt8
    let q : Fin 10 → Bool := fun j ↦ decide (∀ s : Fin 3, s ≠ s₀ → w (finProdFinEquiv (s, j)) = 0)
    have hZ_card : 3 ≤ (Finset.univ.filter fun j : Fin 10 ↦ q j = true).card := by
      have hcompl := (Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun j : Fin 10 ↦ q j = true)).trans (by rw [Finset.card_univ, Fintype.card_fin])
      have hle_wt : (Finset.univ.filter fun j : Fin 10 ↦ ¬q j = true).card ≤
          blockWeight T.card 10 y := by
        rw [blockWeight_def]; refine Finset.card_le_card fun j hj ↦ ?_
        have hq := (Finset.mem_filter.mp hj).2
        simp only [q, decide_eq_true_eq, not_forall] at hq
        obtain ⟨s, hs_ne, _⟩ := hq
        obtain ⟨r, hr⟩ : s ∈ Set.range (T.orderEmbOfFin rfl) :=
          (Finset.range_orderEmbOfFin T rfl).symm ▸ hmem_T s hs_ne
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, r, by rwa [← hwy r j, hr]⟩
      omega
    obtain ⟨t, rep, hrep, hzeros⟩ := orb_cover_of_finset ex8_orbs3_cover hZ_card
    obtain ⟨u, hu0, hu_eq, _⟩ := exists_vec6_of_shift_mem_C11 hh₁₁_deg hgh₁₁ hwC hw0 t
    have hsol : Sol (rowsExcl s₀ rep) u := fun r hr ↦ by
      simp only [rowsExcl, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, bne_iff_ne, ne_eq] at hr
      obtain ⟨j, hj, s, hs, rfl⟩ := hr
      exact z11_inj ((hu_eq s j).symm.trans (of_decide_eq_true (hzeros j hj) s hs))
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp ex8_k3_check s₀ (List.mem_finRange s₀))
      rep hrep
    simp only [checkRank6, Bool.and_eq_true, List.isEmpty_iff] at hchk
    exact hu0 (freeCols_nil hchk.1 hchk.2 (sol_rrefRun hsol))
  have hd3_ge : 9 ≤ subBlockMinDist C₁₁ 3 := by
    rw [subBlockMinDist_self, le_blockMinDist_iff_blockWeight hC11_ne]; intro w hwC hw0
    by_contra hlt9
    let Z : Finset (Fin 10) :=
      Finset.univ.filter fun j : Fin 10 ↦ ∀ s : Fin 3, w (finProdFinEquiv (s, j)) = 0
    have hZ_card : 2 ≤ Z.card := by
      have hc := (Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun j : Fin 10 ↦ ∀ s : Fin 3, w (finProdFinEquiv (s, j)) = 0)).trans
        (by rw [Finset.card_univ, Fintype.card_fin])
      have hbw_eq : (Finset.univ.filter fun j : Fin 10 ↦
          ¬∀ s : Fin 3, w (finProdFinEquiv (s, j)) = 0).card = blockWeight 3 10 w := by
        rw [blockWeight_def]; congr 2; ext j; simp [not_forall]
      change Z.card + _ = 10 at hc; rw [hbw_eq] at hc; omega
    obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp hZ_card
    have hz1 := (Finset.mem_filter.mp hj₁).2; have hz2 := (Finset.mem_filter.mp hj₂).2
    let a : Fin 10 := if j₁.1 < j₂.1 then j₁ else j₂
    let b : Fin 10 := if j₁.1 < j₂.1 then j₂ else j₁
    have hab : a.1 < b.1 := by
      have hjne : j₁.1 ≠ j₂.1 := Fin.val_ne_of_ne hj12; dsimp only [a, b]; split_ifs <;> omega
    have hza : ∀ s : Fin 3, w (finProdFinEquiv (s, a)) = 0 := fun s ↦ by
      dsimp only [a]; split_ifs <;> [exact hz1 s; exact hz2 s]
    have hzb : ∀ s : Fin 3, w (finProdFinEquiv (s, b)) = 0 := fun s ↦ by
      dsimp only [b]; split_ifs <;> [exact hz2 s; exact hz1 s]
    let d1 := b.1 - a.1
    let t : Fin 10 := if d1 ≤ 5 then a else b
    let d : ℕ := if d1 ≤ 5 then d1 else 10 - d1
    have hd_mem : d ∈ ([1, 2, 3, 4, 5] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; dsimp only [d, d1]; split_ifs <;> omega
    have hdt2 : ((d % 10) + t.1) % 10 = if d1 ≤ 5 then b.1 else a.1 := by
      rw [Nat.mod_add_mod]; dsimp only [d, t, d1]; split_ifs with h5
      · rw [show b.1 - a.1 + a.1 = b.1 by omega, Nat.mod_eq_of_lt b.2]
      · rw [show 10 - (b.1 - a.1) + b.1 = a.1 + 10 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt a.2]
    obtain ⟨u, hu0, hu_eq, _⟩ := exists_vec6_of_shift_mem_C11 hh₁₁_deg hgh₁₁ hwC hw0 t
    have hsol : Sol (rowsK2 d) u := fun r hr ↦ by
      have hz_shift : ∀ s : Fin 3, (j : Fin 10) →
          (j.1 = 0 ∨ j.1 = d % 10) → w (finProdFinEquiv (s, shiftFin10 t j)) = 0 := fun s j hj ↦ by
        rcases hj with hj0 | hjd
        · rw [show shiftFin10 t j = t from Fin.ext (by simp [shiftFin10, hj0])]
          dsimp only [t]; split_ifs <;> [exact hza s; exact hzb s]
        · rw [show shiftFin10 t j = if d1 ≤ 5 then b else a from
            Fin.ext (by change (j.1 + t.1) % 10 = _; rw [hjd, hdt2]; split_ifs <;> rfl)]
          split_ifs <;> [exact hzb s; exact hza s]
      simp only [rowsK2, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact z11_inj ((hu_eq 0 0).symm.trans (hz_shift 0 0 (Or.inl rfl)))
      · exact z11_inj ((hu_eq 1 0).symm.trans (hz_shift 1 0 (Or.inl rfl)))
      · exact z11_inj ((hu_eq 2 0).symm.trans (hz_shift 2 0 (Or.inl rfl)))
      · exact z11_inj ((hu_eq 0 _).symm.trans (hz_shift 0 _ (Or.inr rfl)))
      · exact z11_inj ((hu_eq 1 _).symm.trans (hz_shift 1 _ (Or.inr rfl)))
      · exact z11_inj ((hu_eq 2 _).symm.trans (hz_shift 2 _ (Or.inr rfl)))
    have hchk := List.all_eq_true.mp ex8_k2_check d hd_mem
    simp only [checkRank6, Bool.and_eq_true, List.isEmpty_iff] at hchk
    exact hu0 (freeCols_nil hchk.1 hchk.2 (sol_rrefRun hsol))
  have hd2_sham_ge : 12 ≤ subHammingMinDist C₁₁ 2 := by
    rw [le_subHammingMinDist_iff (by decide : 2 ≤ 3)]; intro T hT2
    have hdimT := (finrank_subBlockCodeFinset_oneGenTypeIIQuasiCyclicCode hgh₁₁ hcop_h₁₁
      (by omega : 1 ≤ T.card)).trans hh₁₁_deg
    have hsub_ne : (subBlockCodeFinset C₁₁ T).toAddSubgroup ≠ ⊥ := fun hb ↦ by
      rw [Submodule.toAddSubgroup_injective (hb.trans Submodule.bot_toAddSubgroup.symm),
        finrank_bot] at hdimT; omega
    refine (Set.le_hammingMinDist_iff_hammingNorm hsub_ne).mpr fun y hy hy0 ↦ ?_
    obtain ⟨w, hwC, hwy⟩ := mem_subBlockCodeFinset.mp (hy : y ∈ subBlockCodeFinset C₁₁ T)
    have hw0 : w ≠ 0 := fun h0 ↦ hy0 <| by
      ext idx; rcases hpi : finProdFinEquiv.symm idx with ⟨r, j⟩
      rw [(finProdFinEquiv.apply_symm_apply idx).symm.trans (congrArg finProdFinEquiv hpi),
        ← hwy r j, h0, Pi.zero_apply, Pi.zero_apply]
    let e0 := T.orderEmbOfFin rfl ⟨0, by omega⟩; let e1 := T.orderEmbOfFin rfl ⟨1, by omega⟩
    have he_ne : e0 ≠ e1 := fun h ↦ by have := (T.orderEmbOfFin rfl).injective h; simp at this
    have hy_norm : hammingNorm y =
        (Finset.univ.filter fun j : Fin 10 ↦ w (finProdFinEquiv (e0, j)) ≠ 0).card +
        (Finset.univ.filter fun j : Fin 10 ↦ w (finProdFinEquiv (e1, j)) ≠ 0).card := by
      rw [hammingNorm, Finset.card_filter, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      rw [show (Finset.univ : Finset (Fin T.card)) = {⟨0, by omega⟩, ⟨1, by omega⟩} by
        ext ⟨rv, hr⟩; rcases (by omega : rv = 0 ∨ rv = 1) with rfl | rfl <;> simp]
      rw [Finset.sum_pair (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)),
        Finset.card_filter, Finset.card_filter]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
        (Finset.sum_congr rfl fun j _ ↦ ?_) <;> simp [e0, e1, hwy]
    by_cases h5 : 6 ≤ (Finset.univ.filter fun j : Fin 10 ↦ w (finProdFinEquiv (e0, j)) ≠ 0).card ∧
        6 ≤ (Finset.univ.filter fun j : Fin 10 ↦ w (finProdFinEquiv (e1, j)) ≠ 0).card
    · omega
    · rw [not_and_or, not_le, not_le] at h5
      have hk5 : ∃ s ∈ ({e0, e1} : Finset (Fin 3)),
          5 ≤ (Finset.univ.filter fun j : Fin 10 ↦ w (finProdFinEquiv (s, j)) = 0).card := by
        rcases h5 with h0 | h1
        · exact ⟨e0, by simp, by have := ex8_block_compl_card w e0; omega⟩
        · exact ⟨e1, by simp, by have := ex8_block_compl_card w e1; omega⟩
      obtain ⟨s, hs, hZ⟩ := hk5
      obtain ⟨u, ⟨_, hbnd⟩, hwt_eq⟩ := ex8_k5_shift_bound hh₁₁_deg hgh₁₁ hwC hw0 s hZ
      rw [hy_norm, hwt_eq e0, hwt_eq e1]
      rcases (by simpa using hs : s = e0 ∨ s = e1) with rfl | rfl
      · exact hbnd e1 he_ne.symm
      · rw [add_comm]; exact hbnd e0 he_ne
  have hd3_sham_ge : 20 ≤ subHammingMinDist C₁₁ 3 := by
    rw [subHammingMinDist_self]
    have hadd_ne : C₁₁.toAddSubgroup ≠ ⊥ := fun hb ↦
      hC11_ne (Submodule.toAddSubgroup_injective (hb.trans Submodule.bot_toAddSubgroup.symm))
    refine (Set.le_hammingMinDist_iff_hammingNorm hadd_ne).mpr fun w hwC hw0 ↦ ?_
    by_contra hlt20
    have hnorm : hammingNorm w =
        (Finset.univ.filter fun j : Fin 10 ↦ w (finProdFinEquiv (0, j)) ≠ 0).card +
        (Finset.univ.filter fun j : Fin 10 ↦ w (finProdFinEquiv (1, j)) ≠ 0).card +
        (Finset.univ.filter fun j : Fin 10 ↦ w (finProdFinEquiv (2, j)) ≠ 0).card := by
      rw [hammingNorm, Finset.card_filter, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
        Fin.sum_univ_three, Finset.card_filter, Finset.card_filter, Finset.card_filter, add_assoc]
    by_cases hk5 :
        (Finset.univ.filter fun j : Fin 10 ↦ w (finProdFinEquiv (0, j)) ≠ 0).card ≤ 5 ∨
        (Finset.univ.filter fun j : Fin 10 ↦ w (finProdFinEquiv (1, j)) ≠ 0).card ≤ 5 ∨
        (Finset.univ.filter fun j : Fin 10 ↦ w (finProdFinEquiv (2, j)) ≠ 0).card ≤ 5
    · have hk5' : ∃ s : Fin 3,
          5 ≤ (Finset.univ.filter fun j : Fin 10 ↦ w (finProdFinEquiv (s, j)) = 0).card := by
        rcases hk5 with h | h | h
        · exact ⟨0, by have := ex8_block_compl_card w 0; omega⟩
        · exact ⟨1, by have := ex8_block_compl_card w 1; omega⟩
        · exact ⟨2, by have := ex8_block_compl_card w 2; omega⟩
      obtain ⟨s, hZ⟩ := hk5'
      obtain ⟨u, ⟨hbnd, _⟩, hwt_eq⟩ := ex8_k5_shift_bound hh₁₁_deg hgh₁₁ hwC hw0 s hZ
      rw [hnorm, hwt_eq 0, hwt_eq 1, hwt_eq 2] at hlt20; dsimp only [totalWtVec] at hbnd; omega
    · rw [not_or, not_or, not_le, not_le, not_le] at hk5
      have hk4 : ∃ s ∈ ([0, 1] : List (Fin 3)),
          4 ≤ (Finset.univ.filter fun j : Fin 10 ↦ w (finProdFinEquiv (s, j)) = 0).card := by
        rcases (by omega :
          (Finset.univ.filter fun j : Fin 10 ↦ w (finProdFinEquiv (0, j)) ≠ 0).card ≤ 6 ∨
          (Finset.univ.filter fun j : Fin 10 ↦ w (finProdFinEquiv (1, j)) ≠ 0).card ≤ 6) with h | h
        · exact ⟨0, by simp, by have := ex8_block_compl_card w 0; omega⟩
        · exact ⟨1, by simp, by have := ex8_block_compl_card w 1; omega⟩
      obtain ⟨s, hs, hZ⟩ := hk4
      let q : Fin 10 → Bool := fun j ↦ decide (w (finProdFinEquiv (s, j)) = 0)
      have hZ' : 4 ≤ (Finset.univ.filter fun j : Fin 10 ↦ q j = true).card := by
        simpa only [q, decide_eq_true_eq] using hZ
      obtain ⟨t, rep, hrep, hzeros⟩ := orb_cover_of_finset ex8_orbs4_cover hZ'
      obtain ⟨u, hu0, hu_eq, hwt_eq⟩ := exists_vec6_of_shift_mem_C11 hh₁₁_deg hgh₁₁ hwC hw0 t
      have hsol : Sol (rowsBlock s rep) u := fun r hr ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
        exact z11_inj ((hu_eq s j).symm.trans (of_decide_eq_true (hzeros j hj)))
      have hbnd := ex8_k4_bound hs hrep hu0 hsol
      rw [hnorm, hwt_eq 0, hwt_eq 1, hwt_eq 2] at hlt20; dsimp only [totalWtVec] at hbnd; omega
  have hwit_mem : ∀ u, ex8Wit u ∈ C₁₁ := fun u ↦ mem_oneGenTypeIIQuasiCyclicCode.mpr ⟨_, rfl⟩
  have hd2_le : subBlockMinDist C₁₁ 2 ≤ 8 := by
    let u2 : Vec6 := ⟨7, 2, 1, 5, 8, 1⟩; let T2 : Finset (Fin 3) := {0, 1}
    obtain ⟨h0, h1⟩ := orderEmb_pair (by decide : (0 : Fin 3) < 1) (rfl : T2 = {0, 1})
    let y2 : Fin (T2.card * 10) → ZMod 11 := fun idx ↦
      let p := finProdFinEquiv.symm idx; ex8Wit u2 (finProdFinEquiv (T2.orderEmbOfFin rfl p.1, p.2))
    have hy2 : y2 ∈ subBlockCodeFinset C₁₁ T2 :=
      mem_subBlockCodeFinset.mpr
        ⟨ex8Wit u2, hwit_mem u2, fun r j ↦ by simp only [y2, Equiv.symm_apply_apply]⟩
    have hbw : blockWeight T2.card 10 y2 = 8 := by
      rw [blockWeight_def]
      have hset : (Finset.univ.filter fun j : Fin 10 ↦
          ∃ r : Fin T2.card, y2 (finProdFinEquiv (r, j)) ≠ 0) =
          Finset.univ.filter fun j : Fin 10 ↦
            vecDot (rowOf 0 j) u2 ≠ 0 ∨ vecDot (rowOf 1 j) u2 ≠ 0 := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, y2, Equiv.symm_apply_apply]
        constructor
        · rintro ⟨⟨rv, hrv⟩, hj⟩; have : T2.card = 2 := by decide
          rcases (by omega : rv = 0 ∨ rv = 1) with rfl | rfl
          · left; rwa [h0, ex8Wit_eval, z11_ne_zero_iff] at hj
          · right; rwa [h1, ex8Wit_eval, z11_ne_zero_iff] at hj
        · rintro (hj | hj)
          · exact ⟨⟨0, by decide⟩, by rwa [h0, ex8Wit_eval, z11_ne_zero_iff]⟩
          · exact ⟨⟨1, by decide⟩, by rwa [h1, ex8Wit_eval, z11_ne_zero_iff]⟩
      rw [hset]; decide
    have hy2_ne : y2 ≠ 0 := fun h0z ↦ by simp [h0z, blockWeight_def] at hbw
    exact (subBlockMinDist_le C₁₁ (T := T2) (by decide)).trans
      ((blockMinDist_le_blockWeight hy2 hy2_ne).trans_eq hbw)
  have hd3_le : subBlockMinDist C₁₁ 3 ≤ 9 := by
    let u3 : Vec6 := ⟨4, 0, 4, 1, 2, 1⟩
    have hbw : blockWeight 3 10 (ex8Wit u3) = 9 := by
      rw [blockWeight_def]
      have hset : (Finset.univ.filter fun j : Fin 10 ↦
          ∃ s : Fin 3, ex8Wit u3 (finProdFinEquiv (s, j)) ≠ 0) =
          Finset.univ.filter fun j : Fin 10 ↦ ∃ s : Fin 3, vecDot (rowOf s j) u3 ≠ 0 := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ex8Wit_eval, z11_ne_zero_iff]
      rw [hset]; decide
    have hu3_ne : ex8Wit u3 ≠ 0 := fun h0z ↦ by simp [h0z, blockWeight_def] at hbw
    rw [subBlockMinDist_self]; exact (blockMinDist_le_blockWeight (hwit_mem u3) hu3_ne).trans_eq hbw
  have hd2_sham_le : subHammingMinDist C₁₁ 2 ≤ 12 := by
    let u2h : Vec6 := ⟨6, 3, 1, 5, 10, 1⟩; let T2 : Finset (Fin 3) := {0, 2}
    obtain ⟨h0, h1⟩ := orderEmb_pair (by decide : (0 : Fin 3) < 2) (rfl : T2 = {0, 2})
    let y2 : Fin (T2.card * 10) → ZMod 11 := fun idx ↦
      let p := finProdFinEquiv.symm idx
      ex8Wit u2h (finProdFinEquiv (T2.orderEmbOfFin rfl p.1, p.2))
    have hy2 : y2 ∈ subBlockCodeFinset C₁₁ T2 :=
      mem_subBlockCodeFinset.mpr
        ⟨ex8Wit u2h, hwit_mem u2h, fun r j ↦ by simp only [y2, Equiv.symm_apply_apply]⟩
    have hhn : hammingNorm y2 = 12 := by
      rw [hammingNorm, Finset.card_filter, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      have huniv : (Finset.univ : Finset (Fin T2.card)) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
        ext ⟨rv, hr⟩; have : T2.card = 2 := by decide
        rcases (by omega : rv = 0 ∨ rv = 1) with rfl | rfl <;> simp
      rw [huniv, Finset.sum_pair (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1))]
      simp only [y2, Equiv.symm_apply_apply, h0, h1, ex8Wit_eval, z11_ne_zero_iff]; decide
    have hy2_ne : y2 ≠ 0 := fun h0z ↦ by simp [h0z, hammingNorm] at hhn
    exact (subHammingMinDist_le C₁₁ (T := T2) (by decide)).trans
      ((Set.hammingMinDist_le_hammingNorm (subBlockCodeFinset C₁₁ T2).zero_mem hy2 hy2_ne).trans_eq
        hhn)
  have hd3_sham_le : subHammingMinDist C₁₁ 3 ≤ 20 := by
    let u3h : Vec6 := ⟨0, 7, 9, 3, 6, 1⟩
    have hhn : hammingNorm (ex8Wit u3h) = 20 := by
      rw [hammingNorm, Finset.card_filter, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [ex8Wit_eval, z11_ne_zero_iff]; decide
    have hu3_ne : ex8Wit u3h ≠ 0 := fun h0z ↦ by simp [h0z, hammingNorm] at hhn
    rw [subHammingMinDist_self]
    exact (Set.hammingMinDist_le_hammingNorm C₁₁.zero_mem (hwit_mem u3h) hu3_ne).trans_eq hhn
  have hd2_eq : subBlockMinDist C₁₁ 2 = 8 := le_antisymm hd2_le hd2_ge
  have hd3_eq : subBlockMinDist C₁₁ 3 = 9 := le_antisymm hd3_le hd3_ge
  have hd2_sham_eq : subHammingMinDist C₁₁ 2 = 12 := le_antisymm hd2_sham_le hd2_sham_ge
  have hd3_sham_eq : subHammingMinDist C₁₁ 3 = 20 := le_antisymm hd3_sham_le hd3_sham_ge
  refine ⟨⟨h₁₁, hgh₁₁.symm⟩, hcop_X10, hdim₁₁, hd_rs, hd1_C₁₁, hd2_eq, hd3_eq, hshdh_C₁₁,
    hd2_sham_eq, hd3_sham_eq, ?_, ?_, by rw [hd2_eq]; decide, by rw [hd3_eq]; decide,
    ?_, ?_, example8_binary_witness⟩
  · intro T hT2
    have hdimT := (finrank_subBlockCodeFinset_oneGenTypeIIQuasiCyclicCode hgh₁₁ hcop_h₁₁
      (by omega : 1 ≤ T.card)).trans hh₁₁_deg
    have hneT : subBlockCodeFinset C₁₁ T ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hdimT; omega
    have hle8 : blockMinDist T.card 10
        (subBlockCodeFinset C₁₁ T : Set (Fin (T.card * 10) → ZMod 11)) ≤ 8 := by
      have hs := (blockSingletonBound (by omega : 1 ≤ T.card) hneT).1
      generalize blockMinDist T.card 10
        (subBlockCodeFinset C₁₁ T : Set (Fin (T.card * 10) → ZMod 11)) = dT at hs ⊢
      rw [hdimT, hT2] at hs; omega
    have hge8 : 8 ≤ blockMinDist T.card 10
        (subBlockCodeFinset C₁₁ T : Set (Fin (T.card * 10) → ZMod 11)) :=
      hd2_eq ▸ subBlockMinDist_le C₁₁ hT2
    exact (isBlockMDS_def _).mpr ⟨by omega, hneT, by rw [le_antisymm hle8 hge8, hdimT, hT2]⟩
  · refine (isFractionalBlockMDS_def C₁₁).mpr ⟨by decide, hC11_ne, ?_⟩
    rw [← subBlockMinDist_self, hd3_eq, hdim₁₁]
  · intro D₂ hD₂_dim hD₂_dist
    have hne : D₂ ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hD₂_dim; omega
    exact ⟨(isBlockMDS_def D₂).mpr ⟨by decide, hne, by rw [hD₂_dist, hD₂_dim]⟩,
      by rw [hD₂_dist]; decide⟩
  · intro D₃ hD₃_dim hD₃_dist
    have hne : D₃ ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hD₃_dim; omega
    exact ⟨(isFractionalBlockMDS_def D₃).mpr ⟨by decide, hne, by rw [hD₃_dist, hD₃_dim]⟩,
      by rw [hD₃_dist]; decide⟩

end Papers.arxiv_2511_15207
