module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tarek Emmrich and Stefan Kunis, "Real and
   finite field versions of Chebotarev's theorem", arXiv:2506.02947 (version dated 2025-09-30),
   https://arxiv.org/abs/2506.02947. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02947.FiniteFieldChebotarev
public import Papers.arxiv_2506_02947.FiniteFieldNonprimitive
public import Papers.arxiv_2506_02947.RealChebotarev
public import Papers.arxiv_2506_02947.TableOneBounds
public import TauCeti.InformationTheory.Hamming

import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum.Prime

/-!
# Finite-Field Examples, Uncertainty Principle, and Source Discrepancies (`arXiv:2506.02947`)

This module formalizes the uncertainty principle on canonical `Function.support.ncard` and
`hammingNorm` carriers, Example `\label{ex:F5}`, and all standalone source-errata verifications
from Tarek Emmrich and Stefan Kunis, *Real and finite field versions of Chebotarev's theorem*
(`arXiv:2506.02947`, version dated `2025-09-30`, Sections 1, 3, and 4), proved entirely under
standard Lean axioms:

1. **Uncertainty principle and integer minor lift** (`lines 273, 804–809`):
   `uncertainty_of_all_minors_ne_zero` stated directly on `(Function.support g).ncard` (without
   `[DecidableEq F]`), `uncertainty_of_all_minors_ne_zero_hammingNorm` on Mathlib/TauCeti
   `hammingNorm`, and `det_submatrix_real_ne_zero_of_zmod`.
2. **Example `\label{ex:F5}` (`p = 5, q = 11`, `lines 779–810`)**: `orderOf_eleven_zmod_five`,
   `isPrimitiveRoot_three_zmod_eleven`, the explicit `5 × 5` integer matrix `fourierFiveInt`, its
   reduction `fourierFiveInt_map_zmod_eleven` to `fourierMatrix 5 (3 : ZMod 11)`, nonvanishing of
   all square minors in `ZMod 11` and `ℝ`, the repaired nonzero-vector uncertainty principle
   `uncertainty_fourierFiveReal` (plus `hammingNorm` corollary), and
   `erratum_ex_F5_zero_vector_disproof` at `g = 0`.
3. **Source discrepancy counterexamples and verifications** (`README.md#formalization-notes`):
   `erratum_evaluationCosineMinPoly_p_eq_two`, `erratum_table_one_p_eq_three_q_eq_two` (with
   `det_submatrix_fourierThree_f4_ne_zero`), `erratum_table_one_p_eq_thirteen_q_eq_1619`,
   `erratum_sec4_1_trace_sign_disproof`, `erratum_example_seven_eleven_x_pow_four`,
   `erratum_example_cosVandermonde_seven_t2_sq`, and `erratum_ex_F5_zero_vector_disproof`.
-/

public section

namespace Papers.arxiv_2506_02947

open Polynomial
open scoped Matrix

/-! ### 1. General uncertainty principle on `Function.support.ncard` and integer minor lift -/

section UncertaintyAndLift

/-- **General uncertainty principle from nonvanishing minors** (`main.tex` lines 273, 804–809):
for any field `F`, any `n : ℕ`, and any `M : Matrix (Fin n) (Fin n) F` all of whose square minors
are nonzero, every nonzero vector `g : Fin n → F` satisfies
`n + 1 ≤ (Function.support g).ncard + (Function.support (M.mulVec g)).ncard`. -/
theorem uncertainty_of_all_minors_ne_zero {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F)
    (hmin : ∀ {k : ℕ} {a b : Fin k → Fin n},
      Function.Injective a → Function.Injective b → (M.submatrix a b).det ≠ 0)
    {g : Fin n → F} (hg : g ≠ 0) :
    n + 1 ≤ (Function.support g).ncard + (Function.support (M.mulVec g)).ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  by_contra hlt
  let S : Finset (Fin n) := (Function.support g).toFinset
  let T : Finset (Fin n) := (Function.support (M.mulVec g)).toFinset
  let Tc : Finset (Fin n) := Tᶜ
  have hST : S.card + T.card ≤ n := by
    change ¬ (n + 1 ≤ S.card + T.card) at hlt; omega
  have hcompl : T.card + Tc.card = n := by simp [Tc]
  have hle : S.card ≤ Tc.card := by omega
  let k : ℕ := S.card
  let eS : Fin k ≃ S := S.equivFin.symm
  let b : Fin k → Fin n := fun j ↦ (eS j).1
  have hb : Function.Injective b := Subtype.val_injective.comp eS.injective
  let eTc : Fin Tc.card ≃ Tc := Tc.equivFin.symm
  let a : Fin k → Fin n := fun i ↦ (eTc (Fin.castLE hle i)).1
  have ha : Function.Injective a :=
    Subtype.val_injective.comp (eTc.injective.comp (Fin.castLE_injective hle))
  let v : Fin k → F := fun j ↦ g (b j)
  have hMv : (M.submatrix a b).mulVec v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply, v]
    have hsumS : ∑ j : Fin k, M (a i) (b j) * g (b j) = ∑ x ∈ S, M (a i) x * g x := by
      rw [← Finset.sum_coe_sort S]; exact Fintype.sum_equiv eS _ _ fun _ ↦ rfl
    have hsumAll : ∑ x ∈ S, M (a i) x * g x = ∑ x : Fin n, M (a i) x * g x :=
      Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ by
        have hgx : g x = 0 := by simpa [S] using hx
        simp [hgx]
    have hai0 : M.mulVec g (a i) = 0 := by
      have hmem : a i ∈ Tc := (eTc (Fin.castLE hle i)).2
      simpa [Tc, T, Matrix.mulVec, dotProduct] using hmem
    rw [hsumS, hsumAll]; exact hai0
  have hv0 : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero (hmin ha hb) hMv
  apply hg; funext x
  by_cases hx : g x = 0
  · exact hx
  · have hxS : x ∈ S := by simpa [S] using hx
    simpa [v, b] using congrFun hv0 (eS.symm ⟨x, hxS⟩)

/-- Equivalent `hammingNorm` form of `uncertainty_of_all_minors_ne_zero` using Mathlib's
`hammingNorm` (`TauCeti.hammingNorm_eq_ncard_support`). -/
theorem uncertainty_of_all_minors_ne_zero_hammingNorm {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) F)
    (hmin : ∀ {k : ℕ} {a b : Fin k → Fin n},
      Function.Injective a → Function.Injective b → (M.submatrix a b).det ≠ 0)
    {g : Fin n → F} (hg : g ≠ 0) :
    n + 1 ≤ hammingNorm g + hammingNorm (M.mulVec g) := by
  rw [TauCeti.hammingNorm_eq_ncard_support, TauCeti.hammingNorm_eq_ncard_support]
  exact uncertainty_of_all_minors_ne_zero M hmin hg

/-- **Integer matrix minor lift** (`main.tex` line 804): if a square minor of `A : Matrix (Fin n)
(Fin n) ℤ` is nonzero modulo `q`, then the same minor of `A` over `ℝ` is nonzero. -/
theorem det_submatrix_real_ne_zero_of_zmod {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (q : ℕ)
    (a b : Fin k → Fin n)
    (hdet : ((A.map (Int.castRingHom (ZMod q))).submatrix a b).det ≠ 0) :
    ((A.map (Int.castRingHom ℝ)).submatrix a b).det ≠ 0 := by
  rw [← RingHom.map_det_submatrix (Int.castRingHom (ZMod q)) A a b] at hdet
  rw [← RingHom.map_det_submatrix (Int.castRingHom ℝ) A a b]
  have hint : (A.submatrix a b).det ≠ 0 := fun h0 ↦ hdet (by rw [h0, map_zero])
  exact fun h0 ↦ hint ((Int.castRingHom ℝ).injective_int (h0.trans (map_zero _).symm))

end UncertaintyAndLift

/-! ### 2. Example `\label{ex:F5}` (`p = 5, q = 11`, `main.tex` lines 779–810) -/

section ExampleFiveEleven

/-- Multiplicative order witness (`main.tex` line 780): `orderOf (11 : ZMod 5) = 1`. -/
theorem orderOf_eleven_zmod_five : orderOf (11 : ZMod 5) = 1 := by
  rw [show (11 : ZMod 5) = 1 by decide, orderOf_one]

/-- Primitive root witness (`main.tex` line 780): `IsPrimitiveRoot (3 : ZMod 11) 5`. -/
theorem isPrimitiveRoot_three_zmod_eleven : IsPrimitiveRoot (3 : ZMod 11) 5 := by
  have h1 : (3 : ZMod 11) ^ 5 = 1 := by decide
  have h2 : (3 : ZMod 11) ≠ 1 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (orderOf_eq_prime h1 h2) ▸ IsPrimitiveRoot.orderOf (3 : ZMod 11)

/-- Integer lift of the `5 × 5` Fourier matrix `F_5` at `ω_5 = 3` (`main.tex` lines 783–792). -/
def fourierFiveInt : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of ![![1, 1, 1, 1, 1], ![1, 3, 9, 5, 4], ![1, 9, 4, 3, 5],
    ![1, 5, 3, 4, 9], ![1, 4, 5, 9, 3]]

/-- Definitional expansion of `Papers.arxiv_2506_02947.fourierFiveInt`. -/
theorem fourierFiveInt_def :
    fourierFiveInt = Matrix.of ![![1, 1, 1, 1, 1], ![1, 3, 9, 5, 4], ![1, 9, 4, 3, 5],
      ![1, 5, 3, 4, 9], ![1, 4, 5, 9, 3]] :=
  (rfl)

/-- Reducing `fourierFiveInt` modulo `11` yields `fourierMatrix 5 (3 : ZMod 11)` (`line 792`). -/
theorem fourierFiveInt_map_zmod_eleven :
    fourierFiveInt.map (Int.castRingHom (ZMod 11)) = fourierMatrix 5 (3 : ZMod 11) := by
  ext i j
  simp only [fourierFiveInt_def, fourierMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    eq_intCast]
  fin_cases i <;> fin_cases j <;> decide

private def checkMinorsMod (p Q w k : ℕ) : Bool :=
  (sublistsFrom k 0 p).all fun A ↦
    (sublistsFrom k 0 p).all fun B ↦
      natDetMod Q (fun i j : Fin k ↦ (w ^ (A.getD i 0 * B.getD j 0)) % Q) != 0

private lemma fourierFive_minors_k1 : checkMinorsMod 5 11 3 1 = true := by decide
private lemma fourierFive_minors_k2 : checkMinorsMod 5 11 3 2 = true := by decide
private lemma fourierFive_minors_k3 : checkMinorsMod 5 11 3 3 = true := by decide
private lemma fourierFive_minors_k4 : checkMinorsMod 5 11 3 4 = true := by decide

private lemma det_submatrix_orderEmb_ne_zero_of_checkMinorsMod {p Q w k : ℕ} [Fact Q.Prime]
    (hchk : checkMinorsMod p Q w k = true) (a b : Fin k ↪o Fin p) :
    ((fourierMatrix p (w : ZMod Q)).submatrix a b).det ≠ 0 := by
  have hQ : Q.Prime := Fact.out
  have hall := bne_iff_ne.mp (List.all_eq_true.mp
    (List.all_eq_true.mp hchk _ (ofFn_mem_sublistsFrom_zero a)) _ (ofFn_mem_sublistsFrom_zero b))
  have hget : (fun i j : Fin k ↦
      (w ^ ((List.ofFn fun r : Fin k ↦ (a r : ℕ)).getD i 0 *
        (List.ofFn fun c : Fin k ↦ (b c : ℕ)).getD j 0)) % Q) =
      fun i j : Fin k ↦ (w ^ ((a i : ℕ) * (b j : ℕ))) % Q := by ext i j; simp
  rw [hget] at hall; intro hdet0
  have hcast :
      (natDetMod Q (fun i j : Fin k ↦ (w ^ ((a i : ℕ) * (b j : ℕ))) % Q) : ZMod Q) = 0 := by
    rw [natDetMod_cast_eq_det, ← hdet0]; congr 1; ext i j; simp [ZMod.natCast_mod]
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (natDetMod_lt hQ.pos _), ZMod.val_zero] at hval
  exact hall hval

/-- Every square minor of `fourierMatrix 5 (3 : ZMod 11)` is nonzero (`main.tex` line 804). -/
theorem det_submatrix_fourierFive_zmod_eleven_ne_zero {k : ℕ} {a b : Fin k → Fin 5}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ((fourierMatrix 5 (3 : ZMod 11)).submatrix a b).det ≠ 0 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hk : k ≤ 5 := by simpa using Fintype.card_le_of_injective a ha
  let a' := tupleSortOrderEmb ha; let b' := tupleSortOrderEmb hb
  have hperm : ((fourierMatrix 5 (3 : ZMod 11)).submatrix a b).det =
      ((Equiv.Perm.sign (Tuple.sort a).symm : ℤ) : ZMod 11) *
        (((Equiv.Perm.sign (Tuple.sort b).symm : ℤ) : ZMod 11) *
          ((fourierMatrix 5 (3 : ZMod 11)).submatrix a' b').det) := by
    have h1 : (fourierMatrix 5 (3 : ZMod 11)).submatrix a b =
        ((fourierMatrix 5 (3 : ZMod 11)).submatrix a' b).submatrix (Tuple.sort a).symm id := by
      ext; simp [a']
    have h2 : (fourierMatrix 5 (3 : ZMod 11)).submatrix a' b =
        (((fourierMatrix 5 (3 : ZMod 11)).submatrix a' b')ᵀ.submatrix
          (Tuple.sort b).symm id)ᵀ := by ext; simp [b']
    rw [h1, Matrix.det_permute, h2, Matrix.det_transpose, Matrix.det_permute,
      Matrix.det_transpose]
  have hsign (σ : Equiv.Perm (Fin k)) : ((Equiv.Perm.sign σ : ℤ) : ZMod 11) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hperm]; refine mul_ne_zero (hsign _) (mul_ne_zero (hsign _) ?_)
  interval_cases k
  · simp
  · exact det_submatrix_orderEmb_ne_zero_of_checkMinorsMod fourierFive_minors_k1 a' b'
  · exact det_submatrix_orderEmb_ne_zero_of_checkMinorsMod fourierFive_minors_k2 a' b'
  · exact det_submatrix_orderEmb_ne_zero_of_checkMinorsMod fourierFive_minors_k3 a' b'
  · exact det_submatrix_orderEmb_ne_zero_of_checkMinorsMod fourierFive_minors_k4 a' b'
  · have hmat : (fourierMatrix 5 (3 : ZMod 11)).submatrix a' b' =
        (Matrix.vandermonde fun j : Fin 5 ↦ (3 : ZMod 11) ^ (b' j : ℕ))ᵀ := by
      ext i j
      simp only [Matrix.submatrix_apply, fourierMatrix_apply, Matrix.transpose_apply,
        Matrix.vandermonde, Matrix.of_apply, orderEmb_fin_self_eq a' i]
      rw [Nat.mul_comm, pow_mul]
    rw [hmat, Matrix.det_transpose, Matrix.det_vandermonde]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr fun heq ↦ (Finset.mem_Ioi.mp hj).ne
        (b'.injective (Fin.ext (isPrimitiveRoot_three_zmod_eleven.pow_inj
          (b' j).isLt (b' i).isLt heq))).symm

/-- Every square minor of `fourierFiveInt` over `ℝ` is nonzero (`main.tex` line 804). -/
theorem det_submatrix_fourierFiveReal_ne_zero {k : ℕ} {a b : Fin k → Fin 5}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ((fourierFiveInt.map (Int.castRingHom ℝ)).submatrix a b).det ≠ 0 := by
  refine det_submatrix_real_ne_zero_of_zmod fourierFiveInt 11 a b ?_
  rw [fourierFiveInt_map_zmod_eleven]
  exact det_submatrix_fourierFive_zmod_eleven_ne_zero ha hb

/-- Uncertainty principle for `fourierMatrix 5 (3 : ZMod 11)` over `ZMod 11` (`g ≠ 0`). -/
theorem uncertainty_fourierFive_zmod_eleven {g : Fin 5 → ZMod 11} (hg : g ≠ 0) :
    6 ≤ (Function.support g).ncard +
      (Function.support ((fourierMatrix 5 (3 : ZMod 11)).mulVec g)).ncard := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact uncertainty_of_all_minors_ne_zero _ (fun ha hb ↦
    det_submatrix_fourierFive_zmod_eleven_ne_zero ha hb) hg

/-- `hammingNorm` specialization of `uncertainty_fourierFive_zmod_eleven`. -/
theorem uncertainty_fourierFive_zmod_eleven_hammingNorm {g : Fin 5 → ZMod 11} (hg : g ≠ 0) :
    6 ≤ hammingNorm g + hammingNorm ((fourierMatrix 5 (3 : ZMod 11)).mulVec g) := by
  rw [TauCeti.hammingNorm_eq_ncard_support, TauCeti.hammingNorm_eq_ncard_support]
  exact uncertainty_fourierFive_zmod_eleven hg

/-- **Repaired Example `\label{ex:F5}` uncertainty principle** (`main.tex` lines 806–808): for
every nonzero `g : Fin 5 → ℝ`, `6 ≤ (Function.support g).ncard + (Function.support (F_5 g)).ncard`.
-/
theorem uncertainty_fourierFiveReal {g : Fin 5 → ℝ} (hg : g ≠ 0) :
    6 ≤ (Function.support g).ncard +
      (Function.support ((fourierFiveInt.map (Int.castRingHom ℝ)).mulVec g)).ncard :=
  uncertainty_of_all_minors_ne_zero _ (fun ha hb ↦
    det_submatrix_fourierFiveReal_ne_zero ha hb) hg

/-- `hammingNorm` specialization of `uncertainty_fourierFiveReal`. -/
theorem uncertainty_fourierFiveReal_hammingNorm {g : Fin 5 → ℝ} (hg : g ≠ 0) :
    6 ≤ hammingNorm g +
      hammingNorm ((fourierFiveInt.map (Int.castRingHom ℝ)).mulVec g) := by
  rw [TauCeti.hammingNorm_eq_ncard_support, TauCeti.hammingNorm_eq_ncard_support]
  exact uncertainty_fourierFiveReal hg

/-- **Erratum 5 disproof** (`main.tex` line 808): at `g = 0 : Fin 5 → ℝ`,
`‖g‖₀ + ‖F_5 g‖₀ = 0 < 6`, refuting the unrestricted `∀ g ∈ ℝ^5` phrasing when `g = 0`. -/
theorem erratum_ex_F5_zero_vector_disproof :
    let g : Fin 5 → ℝ := 0
    (Function.support g).ncard +
      (Function.support ((fourierFiveInt.map (Int.castRingHom ℝ)).mulVec g)).ncard = 0 ∧
    ¬ (6 ≤ (Function.support g).ncard +
      (Function.support ((fourierFiveInt.map (Int.castRingHom ℝ)).mulVec g)).ncard) := by
  simp

end ExampleFiveEleven

/-! ### 3. Dedicated source discrepancies verifications and counterexamples -/

section SourceErrata

/-- **Erratum 1 (`\label{evaluationCosineMinPoly}` at `p = 2`, `main.tex` lines 414–416)**:
`2` is prime, yet `(minpoly ℚ (2 * Real.cos (2 * Real.pi / 2))).eval 2 = 4 ≠ 2`. -/
theorem erratum_evaluationCosineMinPoly_p_eq_two :
    Nat.Prime 2 ∧
      (minpoly ℚ (2 * Real.cos (2 * Real.pi / 2))).eval 2 = 4 ∧
      (4 : ℚ) ≠ 2 := by
  obtain ⟨hev, _⟩ := eval_two_minpoly_two_ne_two
  exact ⟨by decide, by simpa using hev, by norm_num⟩

/-- Over `𝔽_4 = AdjoinRoot (cyclotomic 3 (ZMod 2))`, every square minor of
`finiteFieldFourierMatrix 3 (cyclotomic 3 (ZMod 2))` is nonzero, even though `q = 2` violates the
strict inequality `q > 2` in `\label{FourierfiniteGreater}` and Zhang. -/
theorem det_submatrix_fourierThree_f4_ne_zero {k : ℕ} {a b : Fin k → Fin 3}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ((finiteFieldFourierMatrix 3 (cyclotomic 3 (ZMod 2))).submatrix a b).det ≠ 0 := by
  have hord : orderOf ((2 : ℕ) : ZMod 3) = 2 :=
    (orderOf_zmod_eq_iff_isOrderNatMod (by decide) (by decide)).mpr (by decide)
  let Pbar : (ZMod 2)[X] := cyclotomic 3 (ZMod 2)
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hIrr : Irreducible Pbar :=
    (irreducible_cyclotomic_zmod_iff (by decide) (by decide) (by decide)).mpr hord
  have : Fact (Irreducible Pbar) := ⟨hIrr⟩
  let ω : AdjoinRoot Pbar := AdjoinRoot.root Pbar
  have hω : IsPrimitiveRoot ω 3 :=
    isPrimitiveRoot_adjoinRoot_cyclotomicFactor (by decide) (by decide) (by decide) dvd_rfl hIrr
  have hω_nz : ω ≠ 0 := hω.ne_zero (by decide)
  rw [finiteFieldFourierMatrix_def]
  have hk : k ≤ 3 := by simpa using Fintype.card_le_of_injective a ha
  let a' := tupleSortOrderEmb ha
  have hperm : ((fourierMatrix 3 ω).submatrix a b).det =
      ((Equiv.Perm.sign (Tuple.sort a).symm : ℤ) : AdjoinRoot Pbar) *
        ((fourierMatrix 3 ω).submatrix a' b).det := by
    rw [show (fourierMatrix 3 ω).submatrix a b =
      ((fourierMatrix 3 ω).submatrix a' b).submatrix (Tuple.sort a).symm id by ext; simp [a'],
      Matrix.det_permute]
  have hsign : ((Equiv.Perm.sign (Tuple.sort a).symm : ℤ) : AdjoinRoot Pbar) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Tuple.sort a).symm) with h | h <;> simp [h]
  rw [hperm]; refine mul_ne_zero hsign ?_
  have hdiff_nz (ζ : AdjoinRoot Pbar) (hζ : IsPrimitiveRoot ζ 3) :
      ∀ {i j : Fin k}, i ≠ j → ζ ^ (b j : ℕ) - ζ ^ (b i : ℕ) ≠ 0 := fun hij heq ↦
    hij (hb (Fin.ext (hζ.pow_inj (b _).isLt (b _).isLt (sub_eq_zero.mp heq)))).symm
  interval_cases k
  · simp
  · rw [Matrix.det_fin_one]; simp [fourierMatrix_apply, pow_ne_zero _ hω_nz]
  · rw [Matrix.det_fin_two]
    have hlt : (a' 0 : ℕ) < (a' 1 : ℕ) := a'.strictMono (by decide)
    have h1lt : (a' 1 : ℕ) < 3 := (a' 1).isLt
    have ha_cases : ((a' 0 : ℕ) = 0 ∧ (a' 1 : ℕ) = 1) ∨
        ((a' 0 : ℕ) = 0 ∧ (a' 1 : ℕ) = 2) ∨ ((a' 0 : ℕ) = 1 ∧ (a' 1 : ℕ) = 2) := by omega
    rcases ha_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp only [Matrix.submatrix_apply, fourierMatrix_apply, h0, h1, zero_mul, one_mul, pow_zero]
      exact hdiff_nz ω hω (by decide)
    · simp only [Matrix.submatrix_apply, fourierMatrix_apply, h0, h1, zero_mul, pow_zero, one_mul]
      rw [pow_mul, pow_mul]
      exact hdiff_nz (ω ^ 2) (hω.pow_of_coprime 2 (by decide)) (by decide)
    · simp only [Matrix.submatrix_apply, fourierMatrix_apply, h0, h1, one_mul]
      have hfac : ω ^ (b 0 : ℕ) * ω ^ (2 * (b 1 : ℕ)) - ω ^ (b 1 : ℕ) * ω ^ (2 * (b 0 : ℕ)) =
          ω ^ (b 0 : ℕ) * ω ^ (b 1 : ℕ) * (ω ^ (b 1 : ℕ) - ω ^ (b 0 : ℕ)) := by ring
      rw [hfac]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hω_nz) (pow_ne_zero _ hω_nz))
        (hdiff_nz ω hω (by decide))
  · have hmat : (fourierMatrix 3 ω).submatrix a' b =
        (Matrix.vandermonde fun j : Fin 3 ↦ ω ^ (b j : ℕ))ᵀ := by
      ext i j
      simp only [Matrix.submatrix_apply, fourierMatrix_apply, Matrix.transpose_apply,
        Matrix.vandermonde, Matrix.of_apply, orderEmb_fin_self_eq a' i]
      rw [Nat.mul_comm, pow_mul]
    rw [hmat, Matrix.det_transpose, Matrix.det_vandermonde]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      hdiff_nz ω hω (Finset.mem_Ioi.mp hj).ne

/-- **Erratum 2 (Table 1 at `p = 3`, `main.tex` lines 764–770)**: at `p = 3, q = 2`, although
`orderOf (2 : ZMod 3) = 2`, the prime `q = 2` violates `maxSchurModDiff 3 < q` (Corollary
`\label{FourierfiniteGreater}`), violates `zhangGamma 3 < q` (Zhang's Theorem A), and violates
`¬ (2 : ℤ) ∣ (m_{A, B} * 3 - s_A(1))` at `A = {0, 2}, B = {1, 2}` (Theorem
`\label{FourierFiniteFixedSets}`), while `5` is the least prime satisfying those criteria. -/
theorem erratum_table_one_p_eq_three_q_eq_two :
    let a : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono ![0, 2] (by decide)
    let b : Fin 2 → Fin 3 := ![1, 2]
    Nat.Prime 3 ∧ Nat.Prime 2 ∧ orderOf (2 : ZMod 3) = 2 ∧
      ¬ maxSchurModDiff 3 < 2 ∧ ¬ zhangGamma 3 < 2 ∧
      schurZeroModCount 3 a b = 0 ∧ MvPolynomial.eval 1 (schurOfOrderEmb ℤ a) = 2 ∧
      (2 : ℤ) ∣ ((schurZeroModCount 3 a b : ℤ) * 3 - MvPolynomial.eval 1 (schurOfOrderEmb ℤ a)) ∧
      IsLeast {q : ℕ | q.Prime ∧ 3 ≠ q ∧ orderOf (q : ZMod 3) = 2 ∧ maxSchurModDiff 3 < q} 5 ∧
      IsLeast {q : ℕ | q.Prime ∧ 3 ≠ q ∧ orderOf (q : ZMod 3) = 2 ∧ zhangGamma 3 < q} 5 := by
  have hord2 : orderOf (2 : ZMod 3) = 2 := by
    simpa using (orderOf_zmod_eq_iff_isOrderNatMod (p := 3) (r := 2) (q := 2)
      (by decide) (by decide)).mpr (by decide)
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro a b
  have hb_inj : Function.Injective b := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [b]
  have ha_eq : (fun i : Fin 2 ↦ (a i : ℕ)) = fun i : Fin 2 ↦ [0, 2].getD i 0 := by
    ext i; fin_cases i <;> rfl
  have hb_eq : (fun j : Fin 2 ↦ (b j : ℕ)) = fun j : Fin 2 ↦ [1, 2].getD j 0 := by
    ext j; fin_cases j <;> rfl
  have hm : schurZeroModCount 3 a b = 0 := by
    rw [← natSchurZeroModCount_eq (by decide) (by decide) (by rw [zhangGamma_three]; decide)
      isPrimitiveRoot_two_zmod_seven a hb_inj, ha_eq, hb_eq]
    decide
  have hs : MvPolynomial.eval 1 (schurOfOrderEmb ℤ a) = 2 := by
    rw [eval_one_schurOfOrderEmb_int_eq_natCast, ← natSchurEvalOne_eq a, ha_eq]
    exact congrArg Nat.cast (by decide : natSchurEvalOne (fun i : Fin 2 ↦ [0, 2].getD i 0) = 2)
  refine ⟨by decide, by decide, hord2,
    by rw [maxSchurModDiff_three]; decide, by rw [zhangGamma_three]; decide, hm, hs,
    by rw [hm, hs]; decide, isLeast_chebotarev_prime_three, isLeast_zhang_prime_three⟩

/-- **Table 1 discrepancy at `p = 13` (`\label{tab:my_label}`, `main.tex` lines 764–768)**:
although `1619` is prime with `orderOf (1619 : ZMod 13) = 12`, the witness
`A = {0, 2, 4, 6, 8, 10}`, `B = {4, 5, 6, 7, 8, 9}` attains `|m_{A, B} * 13 - s_A(1)| = 1672`
(`> 1619`), so `¬ maxSchurModDiff 13 < 1619`; the least prime exceeding `1672` with
`ord_13(q) = 12` is `1697`. -/
theorem erratum_table_one_p_eq_thirteen_q_eq_1619 :
    Nat.Prime 1619 ∧ orderOf (1619 : ZMod 13) = 12 ∧
      1672 ≤ maxSchurModDiff 13 ∧ ¬ maxSchurModDiff 13 < 1619 ∧
      IsLeast {q : ℕ | q.Prime ∧ 13 ≠ q ∧ orderOf (q : ZMod 13) = 12 ∧ 1672 < q} 1697 := by
  obtain ⟨_, _, _, h1672⟩ := maxSchurModDiff_thirteen_witness
  have hord : orderOf (1619 : ZMod 13) = 12 :=
    (orderOf_zmod_eq_iff_isOrderNatMod (by decide) (by decide)).mpr (by decide)
  exact ⟨by norm_num, hord, h1672, by omega, isLeast_chebotarev_prime_thirteen_above_1672⟩

/-- **Erratum 3 (Section 4.1 trace vs. `nextCoeff` sign, `main.tex` lines 844, 867, 896)**:
at `p = 7, q = 11`, `Pbar = X^3 + 7 X^2 + 6 X + 10`, `A = {1}, B = {1}`, `nonprimTraceCoeff = 7`
differs from `Algebra.trace = 4` in `ZMod 11`, and replacing `nonprimTraceCoeff` with
`Algebra.trace` in the `- ∑_c m^{(c)} L_{(X^c)}` formula of `\label{lemmanonprim}` fails. -/
theorem erratum_sec4_1_trace_sign_disproof :
    let Pbar : (ZMod 11)[X] := Polynomial.X ^ 3 + 7 * Polynomial.X ^ 2 + 6 * Polynomial.X + 10
    let a : Fin 1 ↪o Fin 7 := OrderEmbedding.ofStrictMono ![1] (by decide)
    let b : Fin 1 → Fin 7 := ![1]
    let hcop : Nat.Coprime 11 7 := by decide
    nonprimTraceCoeff Pbar 1 = 7 ∧
      Algebra.trace (ZMod 11) (AdjoinRoot Pbar) (AdjoinRoot.root Pbar) = 4 ∧
      (7 : ZMod 11) ≠ 4 ∧
      (∑ l ∈ Finset.range (orderOf (11 : ZMod 7)),
        AdjoinRoot.mk Pbar (substPowAlgHom (ZMod 11)
          (fun j ↦ (scaleFin 7 (11 ^ l) b j : ℕ)) (schurOfOrderEmb (ZMod 11) a))) ≠
        (orderOf (11 : ZMod 7) * schurZeroModCount 7 a b : AdjoinRoot Pbar) -
          ∑ c : (ZMod 7)ˣ ⧸ frobeniusSubgroup 7 11 hcop,
            (schurCosetCount 7 11 hcop a b c : AdjoinRoot Pbar) *
              algebraMap (ZMod 11) (AdjoinRoot Pbar)
                (Algebra.trace (ZMod 11) (AdjoinRoot Pbar)
                  ((AdjoinRoot.root Pbar) ^ (c.out : ZMod 7).val)) := by
  have h7ne4 : (7 : ZMod 11) ≠ 4 := by decide
  intro Pbar a b hcop
  obtain ⟨_, hL1, _, htr1, hm0, _, hLHS4, _, _, hne4⟩ := sign_convention_witness_seven_eleven
  obtain ⟨hprod, hirr1, _⟩ := cyclotomic_seven_zmod_eleven_factorization
  have hP : Pbar ∣ Polynomial.cyclotomic 7 (ZMod 11) := ⟨_, hprod.symm⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : Fact (Irreducible Pbar) := ⟨hirr1⟩
  refine ⟨hL1, htr1, h7ne4, fun hbad ↦ ?_⟩
  have hgood := sum_substPowAlgHom_adjoinRoot_nonprimitive_trace (p := 7) (q := 11)
    (by decide) (by decide) hP a b
  dsimp only at hgood
  have hLHS4' : ∑ l ∈ Finset.range (orderOf ((11 : ℕ) : ZMod 7)),
      AdjoinRoot.mk Pbar (substPowAlgHom (ZMod 11)
        (fun j ↦ (scaleFin 7 (11 ^ l) b j : ℕ)) (schurOfOrderEmb (ZMod 11) a)) = 4 := hLHS4
  have hm0' : schurZeroModCount 7 a b = 0 := hm0
  rw [hLHS4', hm0', Nat.cast_zero, mul_zero, zero_add] at hgood
  change (4 : AdjoinRoot Pbar) ≠ _ at hne4
  have hbad' : (4 : AdjoinRoot Pbar) = (0 : AdjoinRoot Pbar) - 1 * 4 := by
    have h1 := hbad
    change ∑ l ∈ Finset.range (orderOf ((11 : ℕ) : ZMod 7)),
      AdjoinRoot.mk Pbar (substPowAlgHom (ZMod 11)
        (fun j ↦ (scaleFin 7 (11 ^ l) b j : ℕ)) (schurOfOrderEmb (ZMod 11) a)) = _ at h1
    rw [hLHS4', hm0', Nat.cast_zero, mul_zero, ← hgood] at h1
    linear_combination h1
  exact hne4 hbad'

/-- **Erratum 4 (`p = 7, q = 11` power & modulus typos, `main.tex` line 548)**: in
`AdjoinRoot (X^3 + 7 X^2 + 6 X + 10 : (ZMod 11)[X])`, `x^4 = -x^2 - x + 4 ≠ -x^2 - x - 4`, and in
`(ZMod 11)[X]`, `X^3 + 7 X^2 - 6 X + 10` does not divide `cyclotomic 7 (ZMod 11)`. -/
theorem erratum_example_seven_eleven_x_pow_four :
    let f₁ : (ZMod 11)[X] := Polynomial.X ^ 3 + 7 * Polynomial.X ^ 2 + 6 * Polynomial.X + 10
    let x : AdjoinRoot f₁ := AdjoinRoot.root f₁
    x ^ 4 = -x ^ 2 - x + 4 ∧
      x ^ 4 ≠ -x ^ 2 - x - 4 ∧
      ¬ ((Polynomial.X ^ 3 + 7 * Polynomial.X ^ 2 - 6 * Polynomial.X + 10 : (ZMod 11)[X]) ∣
          Polynomial.cyclotomic 7 (ZMod 11)) := by
  have h8nz : (8 : ZMod 11) ≠ 0 := by decide
  have hev1 : (10 : ZMod 11) ^ 3 + 7 * (10 : ZMod 11) ^ 2 - 6 * (10 : ZMod 11) + 10 = 0 := by
    decide
  have hev2 : (1 : ZMod 11) + 10 + 10 ^ 2 + 10 ^ 3 + 10 ^ 4 + 10 ^ 5 + 10 ^ 6 = 1 := by decide
  intro f₁ x
  obtain ⟨_, hirr1, _⟩ := cyclotomic_seven_zmod_eleven_factorization
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : Fact (Irreducible f₁) := ⟨hirr1⟩
  obtain ⟨_, _, hx4, _, _⟩ := adjoinRoot_seven_eleven_powers
  refine ⟨hx4, fun heq ↦ ?_, fun hdvd ↦ ?_⟩
  · have h8 : ((8 : ℕ) : AdjoinRoot f₁) = 0 := by
      change (8 : AdjoinRoot f₁) = 0; linear_combination hx4.symm.trans heq
    rw [← map_natCast (AdjoinRoot.of f₁), ← map_zero (AdjoinRoot.of f₁)] at h8
    exact h8nz ((AdjoinRoot.of f₁).injective h8)
  · have hev_dvd := map_dvd (Polynomial.evalRingHom (10 : ZMod 11)) hdvd
    have hev_lhs : (Polynomial.evalRingHom (10 : ZMod 11))
        (Polynomial.X ^ 3 + 7 * Polynomial.X ^ 2 - 6 * Polynomial.X + 10) = 0 := by
      simpa using hev1
    have hev_rhs : (Polynomial.evalRingHom (10 : ZMod 11))
        (Polynomial.cyclotomic 7 (ZMod 11)) = 1 := by
      rw [cyclotomic_eq_sum_range (ZMod 11) (by decide)]
      simp only [coe_evalRingHom, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, eval_add, eval_pow, eval_X, eval_one, pow_zero, pow_one]
      exact hev2
    rw [hev_lhs, hev_rhs, zero_dvd_iff] at hev_dvd
    exact one_ne_zero hev_dvd

/-- **Erratum 4b (Example 8 top-right `t_2^2` typo, `main.tex` line 471)**: the literally
printed `3 × 3` matrix with `(0, 2)` entry `t₂ ^ 2` (instead of `t₁ ^ 2`) has a vanishing `2 × 2`
minor on rows `{0, 1}` and columns `{0, 2}`. -/
theorem erratum_example_cosVandermonde_seven_t2_sq :
    let t₁ : ℝ := Real.cos (2 * Real.pi / 7)
    let t₂ : ℝ := Real.cos (4 * Real.pi / 7)
    let t₃ : ℝ := Real.cos (6 * Real.pi / 7)
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, t₁, t₂ ^ 2], ![1, t₂, t₂ ^ 2], ![1, t₃, t₃ ^ 2]]
    let J : Fin 2 → Fin 3 := ![0, 1]
    let K : Fin 2 → Fin 3 := ![0, 2]
    Function.Injective J ∧ Function.Injective K ∧ (M.submatrix J K).det = 0 := by
  intro t₁ t₂ t₃ M J K
  refine ⟨by decide, by decide, ?_⟩
  rw [Matrix.det_fin_two]
  simp [M, J, K]

end SourceErrata

end Papers.arxiv_2506_02947

