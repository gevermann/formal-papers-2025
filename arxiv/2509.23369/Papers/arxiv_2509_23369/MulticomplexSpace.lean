module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Courchesne, Sébastien Tremblay,
   "Binary Representation in Multicomplex and Clifford Algebras", arXiv:2509.23369 (v1),
   https://arxiv.org/abs/2509.23369. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Multicomplex.Perplex
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2509_23369.DiagonalBasis
public import Papers.arxiv_2509_23369.HypercomplexXOR

/-!
# Pre-Multicomplex Spaces and Algebra Equivalences (Section 5)

Formalization of Definitions 17 and 19 and Theorem 18 (`main.tex:579-624`) of Derek
Courchesne and Sébastien Tremblay, *Binary Representation in Multicomplex and Clifford Algebras*,
`arXiv:2509.23369v1`.

## Main declarations

- `preMulticomplexSign`, `PreMulticomplex`: commutative hypercomplex algebras `𝕄_{a,b}(K)` with
  `λ = 1` and signature `(a, b)` (Definition 17).
- `sum_even_choose_eq_two_pow`, `sum_odd_choose_eq_two_pow`, `odd_choose_paper_bound_ne`,
  `odd_choose_three_counterexample`, `card_preMulticomplex_sq_neg_one`,
  `card_preMulticomplex_sq_one`, `preMulticomplex_complex_equiv_real`,
  `preMulticomplex_real_equiv_imag`, `preMulticomplex_imag_equiv_complex`,
  `preMulticomplex_complex_equiv_imag`: binomial parity identities, basis square-sign counts, and
  the equivalence chain `𝕄_{a,b}(ℂ) ≃ₐ[ℝ] 𝕄_{a,b+1}(ℝ) ≃ₐ[ℝ] 𝕄_{0,a+b+1}(ℝ) ≃ₐ[ℝ] 𝕄_{0,a+b}(ℂ)`
  and `𝕄_{a,b}(ℂ) ≃ₐ[ℂ] 𝕄_{0,a+b}(ℂ)` (Theorem 18).
- `MultiperplexSpace`, `MulticomplexSpace`, `multiperplexSpaceEquivMultiperplex`,
  `multicomplexSpaceEquivMulticomplex`: multiperplex (`𝔻_n := 𝕄_{n,0}(ℝ)`) and multicomplex
  (`𝕄_n := 𝕄_{n,0}(ℂ)`) spaces and their canonical algebra isomorphisms with
  `Multicomplex.multiperplex ℝ (n + 1)` and `Multicomplex ℝ (n + 1)` (Definition 19).

## Source correspondence

- `main.tex:579-583` (Definition 17):
  `preMulticomplexSign`, `PreMulticomplex`.
- `main.tex:584-615` (Theorem 18):
  `sum_even_choose_eq_two_pow`, `sum_odd_choose_eq_two_pow`, `odd_choose_paper_bound_ne`,
  `odd_choose_three_counterexample`, `card_preMulticomplex_sq_neg_one`,
  `card_preMulticomplex_sq_one`, `preMulticomplex_complex_equiv_real`,
  `preMulticomplex_real_equiv_imag`, `preMulticomplex_imag_equiv_complex`,
  `preMulticomplex_complex_equiv_imag`.
- `main.tex:618-624` (Definition 19): `MultiperplexSpace`, `MulticomplexSpace`,
  `multiperplexSpaceEquivMultiperplex`, `multicomplexSpaceEquivMulticomplex`.

## Formalization Notes

In Equation (16) (`main.tex:597`) inside the proof of Theorem 18, the upper summation index of the
odd-binomial sum is written `⌊m / 2⌋ - 1`; for odd `m = 2k + 1` (e.g. `m = 3`), this omits the
final term `l = k` (`\binom{2k+1}{2k+1} = 1`), giving `2^{m-1} - 1` instead of `2^{m-1}`
(`odd_choose_paper_bound_ne`, `odd_choose_three_counterexample`). Replacing `⌊m / 2⌋ - 1` by
`⌊(m - 1) / 2⌋` (`Finset.range ((m + 1) / 2)`) restores the identity for all `m ≥ 1`
(`sum_odd_choose_eq_two_pow`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2509_23369

section PreMulticomplexDefs

/-- Signature `(a, b)` sign vector on `Fin (a + b) → K`, taking `+1` on the first `a` coordinates
and `-1` on the last `b` coordinates. -/
def preMulticomplexSign (K : Type*) [CommRing K] (a b : ℕ) : Fin (a + b) → K :=
  Fin.addCases (fun _ : Fin a ↦ (1 : K)) (fun _ : Fin b ↦ (-1 : K))

@[simp]
theorem preMulticomplexSign_castAdd (K : Type*) [CommRing K] (a b : ℕ) (i : Fin a) :
    preMulticomplexSign K a b (Fin.castAdd b i) = 1 :=
  Fin.addCases_left i

@[simp]
theorem preMulticomplexSign_natAdd (K : Type*) [CommRing K] (a b : ℕ) (j : Fin b) :
    preMulticomplexSign K a b (Fin.natAdd a j) = -1 :=
  Fin.addCases_right j

@[simp]
theorem preMulticomplexSign_zero_left (K : Type*) [CommRing K] (m : ℕ) (k : Fin (0 + m)) :
    preMulticomplexSign K 0 m k = -1 := by
  have hk : k = Fin.natAdd 0 ⟨k.1, by omega⟩ := by ext; simp
  rw [hk, preMulticomplexSign_natAdd]

theorem preMulticomplexSign_mem_negOne_zero_one {K : Type*} [CommRing K] (a b : ℕ)
    (k : Fin (a + b)) :
    preMulticomplexSign K a b k ∈ ({-1, 0, 1} : Set K) := by
  refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp

/-- Commutative hypercomplex algebra `𝕄_{a,b}(K)` (`λ = 1`) with `a` principal units squaring to
`+1` and `b` principal units squaring to `-1`. -/
abbrev PreMulticomplex (K : Type*) [CommRing K] (a b : ℕ) :=
  ModelHypercomplex K (a + b) 1 (one_pow 2) (preMulticomplexSign K a b)

/-- The `n`-th multiperplex space `𝔻_n := 𝕄_{n,0}(ℝ)`. -/
abbrev MultiperplexSpace (n : ℕ) := PreMulticomplex ℝ n 0

/-- The `n`-th multicomplex space `𝕄_n := 𝕄_{n,0}(ℂ)`. -/
abbrev MulticomplexSpace (n : ℕ) := PreMulticomplex ℂ n 0

/-- Canonical `ℝ`-algebra structure on `ModelHypercomplex ℂ n lam hlam sqSign` via `ℝ →+* ℂ`. -/
noncomputable instance instAlgebraRealModelHypercomplexComplex (n : ℕ) (lam : ℂ)
    (hlam : lam ^ 2 = 1) (sqSign : Fin n → ℂ) :
    Algebra ℝ (ModelHypercomplex ℂ n lam hlam sqSign) :=
  Algebra.compHom (ModelHypercomplex ℂ n lam hlam sqSign) (algebraMap ℝ ℂ)

theorem modelHypercomplex_mul_comm {K : Type*} [CommRing K] {n : ℕ} {hlam : (1 : K) ^ 2 = 1}
    {sqSign : Fin n → K} (x y : ModelHypercomplex K n 1 hlam sqSign) : x * y = y * x := by
  ext r; change ModelHypercomplex.mulCoeff x y r = ModelHypercomplex.mulCoeff y x r
  rw [ModelHypercomplex.mulCoeff_def, ModelHypercomplex.mulCoeff_def]
  refine Finset.sum_nbij' (M := K) (fun p ↦ bitXor n p r) (fun q ↦ bitXor n q r)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun p _ ↦ bitXor_cancel_right n p r) (fun q _ ↦ bitXor_cancel_right n q r) fun p _ ↦ ?_
  have hsymm : hypercomplexMult (1 : K) sqSign p (bitXor n p r) =
      hypercomplexMult (1 : K) sqSign (bitXor n p r) p := by
    rw [hypercomplexMult_def, hypercomplexMult_def, one_pow, one_pow, mul_one, mul_one]
    exact Finset.prod_congr rfl fun k _ ↦ by simp [and_comm]
  rw [hsymm, bitXor_cancel_right, mul_comm (x.coeff p)]

private lemma neg_one_pow_eq_of_mod_two_eq {K : Type*} [CommRing K] {x y : ℕ}
    (h : x % 2 = y % 2) : (-1 : K) ^ x = (-1 : K) ^ y := by
  have hpow : ∀ m : ℕ, (-1 : K) ^ m = (-1 : K) ^ (m % 2) := fun m ↦ by
    conv_lhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul]; norm_num
  rw [hpow x, hpow y, h]

private lemma bitInner_bitXor_mod_two (n : ℕ) (α p q : Fin (2 ^ n)) :
    bitInner n α (bitXor n p q) % 2 = (bitInner n α p + bitInner n α q) % 2 := by
  rw [bitInner_def, bitInner_def, bitInner_def, ← Finset.sum_add_distrib]
  have hmod : ∀ s : Finset (Fin n), ∀ f g : Fin n → ℕ,
      (∀ x ∈ s, f x % 2 = g x % 2) → (∑ x ∈ s, f x) % 2 = (∑ x ∈ s, g x) % 2 := by
    intro s f g; classical
    refine Finset.induction_on s (fun _ ↦ rfl) fun a s' ha ih hfg ↦ ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod,
      hfg a (Finset.mem_insert_self a s'),
      ih (fun x hx ↦ hfg x (Finset.mem_insert_of_mem hx)), ← Nat.add_mod]
  refine hmod Finset.univ _ _ fun j _ ↦ ?_
  simp only [bin_bitXor]; generalize bin n α j = aj, bin n p j = pj, bin n q j = qj
  fin_cases aj <;> fin_cases pj <;> fin_cases qj <;> decide

private lemma sum_walsh_char {K : Type*} [CommRing K] :
    ∀ (n : ℕ) (r : Fin (2 ^ n)),
      (∑ α : Fin (2 ^ n), (-1 : K) ^ bitInner n α r) = if r = 0 then (2 : K) ^ n else 0
  | 0, r => by
    have hr : r = 0 := Fin.ext (by have := r.2; norm_num at this; omega); subst hr; simp
  | n + 1, r => by
    let r' : Fin (2 ^ n) := val n fun j ↦ bin (n + 1) r j.castSucc
    have hr_split :
        (∑ α : Fin (2 ^ (n + 1)), (-1 : K) ^ bitInner (n + 1) α r) =
          (∑ α : Fin (2 ^ n), (-1 : K) ^ bitInner (n + 1) (lowHalf n α) r) +
            ∑ α : Fin (2 ^ n), (-1 : K) ^ bitInner (n + 1) (highHalf n α) r := by
      have hcard : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      rw [← Fin.sum_congr' (fun x : Fin (2 ^ (n + 1)) ↦ (-1 : K) ^ bitInner (n + 1) x r)
        hcard.symm, Fin.sum_univ_add]
      congr 1
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hhe : Fin.cast hcard.symm (Fin.natAdd (2 ^ n) α) = highHalf n α := by
        ext; simp [highHalf_val]
      rw [hhe]
    have hlow : ∀ α : Fin (2 ^ n), bitInner (n + 1) (lowHalf n α) r = bitInner n α r' := fun α ↦ by
      rw [bitInner_def, Fin.sum_univ_castSucc, bitInner_def]; simp [r', bin_val]
    have hhigh : ∀ α : Fin (2 ^ n), bitInner (n + 1) (highHalf n α) r =
        bitInner n α r' + (bin (n + 1) r (Fin.last n)).1 := fun α ↦ by
      rw [bitInner_def, Fin.sum_univ_castSucc, bitInner_def]; simp [r', bin_val]
    rw [hr_split]; simp_rw [hlow, hhigh, pow_add]
    have hlast := (bin (n + 1) r (Fin.last n)).2
    by_cases hb : (bin (n + 1) r (Fin.last n)).1 = 0
    · have hr0 : r = 0 ↔ r' = 0 := ⟨fun h ↦ by subst h; ext; simp [r'], fun h ↦ by
        apply (binEquiv (n + 1)).injective; ext k
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · rw [binEquiv_apply, binEquiv_apply, bin_zero, Pi.zero_apply, Fin.val_zero]; exact hb
        · have hj := congr_arg (fun x ↦ (bin n x j).1) h
          simp only [r', bin_val, bin_zero, Pi.zero_apply, Fin.val_zero] at hj
          simpa [binEquiv_apply] using hj⟩
      simp only [hb, pow_zero, mul_one, ← two_mul, sum_walsh_char n r', hr0]; split_ifs <;> ring
    · have hb1 : (bin (n + 1) r (Fin.last n)).1 = 1 := by omega
      have hr_ne : r ≠ 0 := fun h ↦ by subst h; simp at hb1
      simp only [hb1, pow_one, mul_neg_one, ite_eq_right_iff.mpr (fun h ↦ absurd h hr_ne),
        Finset.sum_neg_distrib, add_neg_cancel]

/-- Canonical `K`-algebra isomorphism `PreMulticomplex K n 0 ≃ₐ[K] (Fin (2 ^ n) → K)` via the
Walsh–Hadamard transform whenever `2` is invertible in `K`. -/
noncomputable def preMulticomplexZeroEquivPi (K : Type*) [CommRing K] [Invertible (2 : K)]
    (n : ℕ) : PreMulticomplex K n 0 ≃ₐ[K] (Fin (2 ^ n) → K) where
  toFun x α := ∑ p : Fin (2 ^ n), x.coeff p * (-1 : K) ^ bitInner n α p
  invFun f := ⟨fun p ↦ (⅟(2 : K)) ^ n * ∑ α : Fin (2 ^ n), f α * (-1 : K) ^ bitInner n α p⟩
  left_inv x := by
    ext p; dsimp only
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner_sum : ∀ q : Fin (2 ^ n),
        (∑ α : Fin (2 ^ n),
          (⅟(2 : K)) ^ n * (x.coeff q * (-1 : K) ^ bitInner n α q *
            (-1 : K) ^ bitInner n α p)) =
          if q = p then x.coeff p else 0 := fun q ↦ by
      by_cases hqp : q = p
      · subst hqp
        simp only [↓reduceIte]
        have hinner : ∀ α : Fin (2 ^ n),
            (-1 : K) ^ bitInner n α q * (-1 : K) ^ bitInner n α q = 1 := fun α ↦ by
          rw [← pow_add, neg_one_pow_eq_of_mod_two_eq (x := bitInner n α q + bitInner n α q)
            (y := 0) (by omega), pow_zero]
        have hterm : ∀ α : Fin (2 ^ n),
            (⅟(2 : K)) ^ n * (x.coeff q * (-1 : K) ^ bitInner n α q *
              (-1 : K) ^ bitInner n α q) =
              (⅟(2 : K)) ^ n * x.coeff q := fun α ↦ by
          rw [mul_assoc (x.coeff q), hinner α, mul_one]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow, mul_invOf_self, one_pow, one_mul]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqp)]
        have hxor_ne : bitXor n q p ≠ 0 := fun h0 ↦ by
          have hqp' := congr_arg (fun z ↦ bitXor n z p) h0
          rw [bitXor_cancel_right, zero_bitXor] at hqp'; exact hqp hqp'
        have hchar : ∀ α : Fin (2 ^ n), (-1 : K) ^ bitInner n α q * (-1 : K) ^ bitInner n α p =
            (-1 : K) ^ bitInner n α (bitXor n q p) := fun α ↦ by
          rw [← pow_add]; exact neg_one_pow_eq_of_mod_two_eq (bitInner_bitXor_mod_two n α q p).symm
        have hterm : ∀ α : Fin (2 ^ n),
            (⅟(2 : K)) ^ n * (x.coeff q * (-1 : K) ^ bitInner n α q *
              (-1 : K) ^ bitInner n α p) =
              ((⅟(2 : K)) ^ n * x.coeff q) * (-1 : K) ^ bitInner n α (bitXor n q p) := fun α ↦ by
          rw [mul_assoc (x.coeff q), hchar α, mul_assoc]
        simp_rw [hterm, ← Finset.mul_sum]
        rw [sum_walsh_char n (bitXor n q p), ite_eq_right_iff.mpr (fun h ↦ absurd h hxor_ne),
          mul_zero]
    simp_rw [hinner_sum, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  right_inv f := by
    funext α; dsimp only
    have hsplit : ∀ p : Fin (2 ^ n),
        ((⅟(2 : K)) ^ n * ∑ β : Fin (2 ^ n), f β * (-1 : K) ^ bitInner n β p) *
          (-1 : K) ^ bitInner n α p =
          ∑ β : Fin (2 ^ n),
            (⅟(2 : K)) ^ n * f β * ((-1 : K) ^ bitInner n β p * (-1 : K) ^ bitInner n α p) :=
      fun p ↦ by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ ↦ by ring
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single α]
    · have hinner : ∀ p : Fin (2 ^ n),
          (-1 : K) ^ bitInner n α p * (-1 : K) ^ bitInner n α p = 1 := fun p ↦ by
        rw [← pow_add, neg_one_pow_eq_of_mod_two_eq (x := bitInner n α p + bitInner n α p)
          (y := 0) (by omega), pow_zero]
      simp_rw [hinner, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      have hcomm : (2 : K) ^ n * ((⅟(2 : K)) ^ n * f α) =
          ((2 : K) ^ n * (⅟(2 : K)) ^ n) * f α := by ring
      rw [hcomm, ← mul_pow, mul_invOf_self, one_pow, one_mul]
    · intro β _ hβα
      have hxor_ne : bitXor n β α ≠ 0 := fun h0 ↦ by
        have hβα' := congr_arg (fun z ↦ bitXor n z α) h0
        rw [bitXor_cancel_right, zero_bitXor] at hβα'; exact hβα hβα'
      have hchar : ∀ p : Fin (2 ^ n), (-1 : K) ^ bitInner n β p * (-1 : K) ^ bitInner n α p =
          (-1 : K) ^ bitInner n p (bitXor n β α) := fun p ↦ by
        rw [← pow_add, bitInner_comm n β p, bitInner_comm n α p]
        exact neg_one_pow_eq_of_mod_two_eq (bitInner_bitXor_mod_two n p β α).symm
      have hswap : ∀ p : Fin (2 ^ n),
          (⅟(2 : K)) ^ n * f β * ((-1 : K) ^ bitInner n β p * (-1 : K) ^ bitInner n α p) =
            ((⅟(2 : K)) ^ n * f β) * (-1 : K) ^ bitInner n p (bitXor n β α) := fun p ↦ by
        rw [hchar p]
      simp_rw [hswap, ← Finset.mul_sum, sum_walsh_char n (bitXor n β α),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hxor_ne), mul_zero]
    · intro hα; exact False.elim (hα (Finset.mem_univ α))
  map_mul' x y := by
    funext α
    change ∑ r : Fin (2 ^ n),
        ModelHypercomplex.mulCoeff (n := n + 0) x y r * (-1 : K) ^ bitInner n α r =
      (∑ p : Fin (2 ^ n), x.coeff p * (-1 : K) ^ bitInner n α p) *
        (∑ q : Fin (2 ^ n), y.coeff q * (-1 : K) ^ bitInner n α q)
    have hcoeff : ∀ r : Fin (2 ^ n),
        ModelHypercomplex.mulCoeff (n := n + 0) x y r =
          ∑ i : Fin (2 ^ n),
            x.coeff i * y.coeff (bitXor n i r) *
              hypercomplexMult (1 : K) (preMulticomplexSign K n 0) i (bitXor n i r) :=
      fun _ ↦ rfl
    simp_rw [hcoeff, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (M := K) (fun r ↦ bitXor n p r) (fun q ↦ bitXor n p q)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun r _ ↦ bitXor_cancel_left n p r) (fun q _ ↦ bitXor_cancel_left n p q) fun r _ ↦ ?_
    have hmult : hypercomplexMult (1 : K) (preMulticomplexSign K n 0) p (bitXor n p r) = 1 :=
      hypercomplexMult_eq_one rfl (fun k ↦ by
        have hk : k = Fin.castAdd 0 k := by ext; rfl
        rw [hk, preMulticomplexSign_castAdd]) p (bitXor n p r)
    have hchar : (-1 : K) ^ bitInner n α r =
        (-1 : K) ^ bitInner n α p * (-1 : K) ^ bitInner n α (bitXor n p r) := by
      conv_lhs => rw [← bitXor_cancel_left n p r]
      rw [← pow_add]
      exact neg_one_pow_eq_of_mod_two_eq (bitInner_bitXor_mod_two n α p (bitXor n p r))
    rw [hmult, mul_one, hchar]; ring
  map_add' _ _ := by funext α; simp [add_mul, Finset.sum_add_distrib]
  commutes' c := by
    funext α
    change ∑ p : Fin (2 ^ (n + 0)),
        (c * (ModelHypercomplex.basisVec 0 : PreMulticomplex K n 0).coeff p) *
          (-1 : K) ^ bitInner (n + 0) α p = c
    rw [Finset.sum_eq_single 0]
    · simp
    · intro p _ hp; simp [ModelHypercomplex.coeff_basisVec_of_ne hp]
    · intro h0; exact False.elim (h0 (Finset.mem_univ 0))

/-- Canonical `ℝ`-algebra isomorphism
`MultiperplexSpace n ≃ₐ[ℝ] Multicomplex.multiperplex ℝ (n + 1)` connecting `𝔻_n := 𝕄_{n,0}(ℝ)`
with `Multicomplex.multiperplex ℝ (n + 1)`. -/
noncomputable def multiperplexSpaceEquivMultiperplex (n : ℕ) :
    MultiperplexSpace n ≃ₐ[ℝ] Multicomplex.multiperplex ℝ (n + 1) :=
  (preMulticomplexZeroEquivPi ℝ n).trans (Multicomplex.multiperplexEquivPi ℝ n).symm

/-- Canonical `ℂ`-algebra isomorphism `MulticomplexSpace n ≃ₐ[ℂ] Multicomplex ℝ (n + 1)`
connecting `𝕄_n := 𝕄_{n,0}(ℂ)` with `Multicomplex ℝ (n + 1)`. -/
noncomputable def multicomplexSpaceEquivMulticomplex (n : ℕ) :
    MulticomplexSpace n ≃ₐ[ℂ] Multicomplex ℝ (n + 1) :=
  (preMulticomplexZeroEquivPi ℂ n).trans (Multicomplex.canonComplexEquiv n).symm

end PreMulticomplexDefs

section Theorem18

private lemma odd_choose_succ (m : ℕ) :
    (∑ l ∈ Finset.range ((m + 2) / 2), Nat.choose (m + 1) (2 * l + 1)) =
      (∑ l ∈ Finset.range ((m + 1) / 2), Nat.choose m (2 * l + 1)) +
        (∑ l ∈ Finset.range (m / 2 + 1), Nat.choose m (2 * l)) := by
  rw [show (m + 2) / 2 = m / 2 + 1 by omega]
  have hsub : (∑ l ∈ Finset.range (m / 2 + 1), Nat.choose m (2 * l + 1)) =
      ∑ l ∈ Finset.range ((m + 1) / 2), Nat.choose m (2 * l + 1) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show (k + k) / 2 + 1 = k + 1 by omega, show (k + k + 1) / 2 = k by omega,
        Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : k + k < 2 * k + 1), add_zero]
    · rw [show (2 * k + 1) / 2 + 1 = k + 1 by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  rw [← hsub, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [Nat.choose_succ_succ, add_comm]

private lemma even_add_odd_choose (m : ℕ) :
    (∑ l ∈ Finset.range (m / 2 + 1), Nat.choose m (2 * l)) +
      (∑ l ∈ Finset.range ((m + 1) / 2), Nat.choose m (2 * l + 1)) = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heven_step : (∑ l ∈ Finset.range ((m + 1) / 2 + 1), Nat.choose (m + 1) (2 * l)) =
        (∑ l ∈ Finset.range (m / 2 + 1), Nat.choose m (2 * l)) +
          (∑ l ∈ Finset.range ((m + 1) / 2), Nat.choose m (2 * l + 1)) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show (k + k + 1) / 2 + 1 = k + 1 by omega, show (k + k) / 2 + 1 = k + 1 by omega,
          show (k + k + 1) / 2 = k by omega, Finset.sum_range_succ', Finset.sum_range_succ',
          Nat.choose_zero_right, Nat.choose_zero_right]
        have hsum : (∑ x ∈ Finset.range k, Nat.choose (k + k + 1) (2 * (x + 1))) =
            (∑ x ∈ Finset.range k, Nat.choose (k + k) (2 * (x + 1))) +
              ∑ x ∈ Finset.range k, Nat.choose (k + k) (2 * x + 1) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [show 2 * (x + 1) = (2 * x + 1) + 1 by ring, Nat.choose_succ_succ, add_comm]
        rw [hsum]; ring
      · rw [show (2 * k + 1 + 1) / 2 + 1 = k + 2 by omega,
          show (2 * k + 1) / 2 + 1 = k + 1 by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
        rw [Finset.sum_range_succ' (fun l ↦ Nat.choose (2 * k + 1 + 1) (2 * l)) (k + 1),
          Finset.sum_range_succ' (fun l ↦ Nat.choose (2 * k + 1) (2 * l)) k]
        have hpart : (∑ x ∈ Finset.range k, Nat.choose (2 * k + 1 + 1) (2 * (x + 1))) =
            (∑ x ∈ Finset.range k, Nat.choose (2 * k + 1) (2 * (x + 1))) +
              ∑ x ∈ Finset.range k, Nat.choose (2 * k + 1) (2 * x + 1) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [show 2 * (x + 1) = (2 * x + 1) + 1 by ring, Nat.choose_succ_succ, add_comm]
        have hlast : Nat.choose (2 * k + 1 + 1) (2 * (k + 1)) =
            Nat.choose (2 * k + 1) (2 * k + 1) := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.choose_succ_succ,
            Nat.choose_eq_zero_of_lt (by omega : 2 * k + 1 < 2 * k + 1 + 1), add_zero]
        simp only [Nat.mul_zero, Nat.choose_zero_right]
        rw [Finset.sum_range_succ (fun x ↦ Nat.choose (2 * k + 1 + 1) (2 * (x + 1))) k,
          Finset.sum_range_succ (fun x ↦ Nat.choose (2 * k + 1) (2 * x + 1)) k, hpart, hlast]
        ring
    rw [heven_step, odd_choose_succ, ih, pow_succ']; omega

/-- Even binomial sum identity: `∑_{l=0}^{⌊m/2⌋} \binom{m}{2l} = 2^{m-1}` for all `m ≥ 1`. -/
theorem sum_even_choose_eq_two_pow {m : ℕ} (hm : 1 ≤ m) :
    ∑ l ∈ Finset.range (m / 2 + 1), Nat.choose m (2 * l) = 2 ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  induction k with
  | zero => simp
  | succ k _ =>
    have h1 := even_add_odd_choose (k + 1)
    have hodd := odd_choose_succ (k + 1)
    have heven_step : (∑ l ∈ Finset.range ((k + 1 + 1) / 2 + 1), Nat.choose (k + 1 + 1) (2 * l)) =
        (∑ l ∈ Finset.range ((k + 1) / 2 + 1), Nat.choose (k + 1) (2 * l)) +
          (∑ l ∈ Finset.range ((k + 1 + 1) / 2), Nat.choose (k + 1) (2 * l + 1)) := by
      have h2 := even_add_odd_choose (k + 1 + 1)
      rw [hodd] at h2
      have hpow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ']; omega
      omega
    rw [show (k + 1 + 1) - 1 = k + 1 by omega, heven_step, h1]

/-- Odd binomial sum identity: `∑_{l=0}^{⌊(m-1)/2⌋} \binom{m}{2l+1} = 2^{m-1}` for all `m ≥ 1`. -/
theorem sum_odd_choose_eq_two_pow {m : ℕ} (hm : 1 ≤ m) :
    ∑ l ∈ Finset.range ((m + 1) / 2), Nat.choose m (2 * l + 1) = 2 ^ (m - 1) := by
  have hall := even_add_odd_choose m; have heven := sum_even_choose_eq_two_pow hm
  have hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    ring
  omega

/-- For every odd integer `m = 2k + 1`, the truncated upper bound `⌊m/2⌋ - 1` (`Finset.range k`)
used in the paper's odd-binomial formula omits the top term `\binom{2k+1}{2k+1} = 1` and evaluates
to `2^(2k) - 1 ≠ 2^(2k)`. -/
theorem odd_choose_paper_bound_ne (k : ℕ) :
    ∑ l ∈ Finset.range ((2 * k + 1) / 2), Nat.choose (2 * k + 1) (2 * l + 1) =
      2 ^ (2 * k + 1 - 1) - 1 ∧
    ∑ l ∈ Finset.range ((2 * k + 1) / 2), Nat.choose (2 * k + 1) (2 * l + 1) ≠
      2 ^ (2 * k + 1 - 1) := by
  have hfull := sum_odd_choose_eq_two_pow (by omega : 1 ≤ 2 * k + 1)
  have hdiv1 : (2 * k + 1) / 2 = k := by omega
  have hdiv2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  rw [hdiv2, Finset.sum_range_succ, Nat.choose_self] at hfull
  rw [hdiv1]
  have hpos : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
  omega

/-- Concrete counterexample at `m = 3` (`k = 1`, where `⌊3/2⌋ - 1 = 0` gives `\binom{3}{1} = 3`
rather than `2^2 = 4`). -/
theorem odd_choose_three_counterexample :
    ∑ l ∈ Finset.range (3 / 2), Nat.choose 3 (2 * l + 1) ≠ 2 ^ (3 - 1) :=
  (odd_choose_paper_bound_ne 1).2

private lemma preMulticomplex_diag_eq_neg_one_pow (a b : ℕ) (p : Fin (2 ^ (a + (b + 1)))) :
    hypercomplexMult (1 : ℝ) (preMulticomplexSign ℝ a (b + 1)) p p =
      (-1 : ℝ) ^ (∑ j : Fin (b + 1), (bin (a + (b + 1)) p (Fin.natAdd a j)).1) := by
  rw [hypercomplexMult_def, one_pow, mul_one, Fin.prod_univ_add]
  have hleft : (∏ i : Fin a,
      if (bin (a + (b + 1)) p (Fin.castAdd (b + 1) i)).1 = 1 ∧
         (bin (a + (b + 1)) p (Fin.castAdd (b + 1) i)).1 = 1
      then preMulticomplexSign ℝ a (b + 1) (Fin.castAdd (b + 1) i) else 1) = 1 :=
    Finset.prod_eq_one fun _ _ ↦ by simp
  rw [hleft, one_mul, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [preMulticomplexSign_natAdd, and_self]
  have hj := (bin (a + (b + 1)) p (Fin.natAdd a j)).2
  split_ifs with h1
  · rw [h1]; simp
  · have h0 : (bin (a + (b + 1)) p (Fin.natAdd a j)).1 = 0 := by omega
    rw [h0]; simp

private lemma card_finset_mod_two (m r : ℕ) (hr : r < 2) (hm : 1 ≤ m) :
    (Finset.univ.filter fun s : Finset (Fin m) ↦ s.card % 2 = r).card = 2 ^ (m - 1) := by
  have hpart : (Finset.univ.filter fun s : Finset (Fin m) ↦ s.card % 2 = r) =
      (Finset.range ((m + 2 - r) / 2)).biUnion fun l ↦
        Finset.powersetCard (2 * l + r) Finset.univ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun hmod ↦ ⟨s.card / 2, by have := s.card_le_univ; simp at this; omega, by omega⟩,
      fun ⟨l, _, hcard⟩ ↦ by omega⟩
  rw [hpart, Finset.card_biUnion]
  · simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · simpa using sum_even_choose_eq_two_pow hm
    · simpa using sum_odd_choose_eq_two_pow hm
  · intro l₁ _ l₂ _ hne; refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
    rw [Finset.mem_powersetCard] at hs₁ hs₂; omega

private def bitsSplitEquiv (a b : ℕ) : Fin (2 ^ (a + b)) ≃ (Fin a → Fin 2) × Finset (Fin b) where
  toFun p := (fun i ↦ bin (a + b) p (Fin.castAdd b i),
    Finset.univ.filter fun j ↦ (bin (a + b) p (Fin.natAdd a j)).1 = 1)
  invFun xy :=
    let g : Fin b → Fin 2 := by classical exact fun j ↦ if j ∈ xy.2 then 1 else 0
    val (a + b) (Fin.addCases xy.1 g)
  left_inv p := by
    apply (binEquiv (a + b)).injective; ext k; simp only [binEquiv_apply, bin_val]
    refine Fin.addCases (fun i ↦ by simp) (fun j ↦ ?_) k; simp only [Fin.addCases_right]
    have hj := (bin (a + b) p (Fin.natAdd a j)).2
    split_ifs with h1 <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
    · rw [Fin.val_one, h1]
    · simp only [Fin.val_zero]; omega
  right_inv xy := by
    ext i
    · simp
    · simp only [bin_val, Fin.addCases_right, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h <;> simp [h]

private theorem card_preMulticomplex_sq_eq (a b r : ℕ) (hr : r < 2) :
    (Finset.univ.filter fun p : Fin (2 ^ (a + (b + 1))) ↦
      hypercomplexMult (1 : ℝ) (preMulticomplexSign ℝ a (b + 1)) p p = (-1 : ℝ) ^ r).card =
      2 ^ (a + b) := by
  have hsum_card : ∀ p : Fin (2 ^ (a + (b + 1))),
      (∑ j : Fin (b + 1), (bin (a + (b + 1)) p (Fin.natAdd a j)).1) =
        (bitsSplitEquiv a (b + 1) p).2.card := fun p ↦ by
    simp only [bitsSplitEquiv, Equiv.coe_fn_mk, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := (bin (a + (b + 1)) p (Fin.natAdd a j)).2; split_ifs <;> omega
  have hiff : ∀ p : Fin (2 ^ (a + (b + 1))),
      hypercomplexMult (1 : ℝ) (preMulticomplexSign ℝ a (b + 1)) p p = (-1 : ℝ) ^ r ↔
        (bitsSplitEquiv a (b + 1) p).2.card % 2 = r := fun p ↦ by
    rw [preMulticomplex_diag_eq_neg_one_pow, hsum_card]
    rcases Nat.mod_two_eq_zero_or_one (bitsSplitEquiv a (b + 1) p).2.card with he | ho <;>
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · have h1 : (-1 : ℝ) ^ (bitsSplitEquiv a (b + 1) p).2.card = 1 := by
        rw [neg_one_pow_eq_of_mod_two_eq (y := 0) he, pow_zero]
      simp [h1, he]
    · have h1 : (-1 : ℝ) ^ (bitsSplitEquiv a (b + 1) p).2.card = 1 := by
        rw [neg_one_pow_eq_of_mod_two_eq (y := 0) he, pow_zero]
      rw [h1]; norm_num [he]
    · have h1 : (-1 : ℝ) ^ (bitsSplitEquiv a (b + 1) p).2.card = -1 := by
        rw [neg_one_pow_eq_of_mod_two_eq (y := 1) ho, pow_one]
      rw [h1]; norm_num [ho]
    · have h1 : (-1 : ℝ) ^ (bitsSplitEquiv a (b + 1) p).2.card = -1 := by
        rw [neg_one_pow_eq_of_mod_two_eq (y := 1) ho, pow_one]
      simp [h1, ho]
  simp_rw [hiff]; rw [← Finset.card_map (bitsSplitEquiv a (b + 1)).toEmbedding]
  have hmap : (Finset.univ.filter fun p : Fin (2 ^ (a + (b + 1))) ↦
      (bitsSplitEquiv a (b + 1) p).2.card % 2 = r).map (bitsSplitEquiv a (b + 1)).toEmbedding =
      Finset.univ ×ˢ (Finset.univ.filter fun s : Finset (Fin (b + 1)) ↦ s.card % 2 = r) := by
    ext xy; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding, Finset.mem_product]
    exact ⟨fun ⟨p, hp, hpeq⟩ ↦ hpeq ▸ hp,
      fun hxy ↦ ⟨(bitsSplitEquiv a (b + 1)).symm xy, by simpa using hxy,
        (bitsSplitEquiv a (b + 1)).apply_symm_apply xy⟩⟩
  rw [hmap, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    card_finset_mod_two (b + 1) r hr (by omega), Nat.add_sub_cancel]
  simp only [Fintype.card_fin, ← pow_add]

/-- In `𝕄_{a,b+1}(ℝ)`, exactly `2 ^ (a + b)` standard basis elements square to `-1`. -/
theorem card_preMulticomplex_sq_neg_one (a b : ℕ) :
    (Finset.univ.filter fun p : Fin (2 ^ (a + (b + 1))) ↦
      hypercomplexMult (1 : ℝ) (preMulticomplexSign ℝ a (b + 1)) p p = -1).card = 2 ^ (a + b) := by
  simpa using card_preMulticomplex_sq_eq a b 1 (by decide)

/-- In `𝕄_{a,b+1}(ℝ)`, exactly `2 ^ (a + b)` standard basis elements square to `+1`. -/
theorem card_preMulticomplex_sq_one (a b : ℕ) :
    (Finset.univ.filter fun p : Fin (2 ^ (a + (b + 1))) ↦
      hypercomplexMult (1 : ℝ) (preMulticomplexSign ℝ a (b + 1)) p p = 1).card = 2 ^ (a + b) := by
  simpa using card_preMulticomplex_sq_eq a b 0 (by decide)

private lemma coeff_sum_basisVec {K : Type*} [CommRing K] {n : ℕ} {lam : K}
    {hlam : lam ^ 2 = 1} {sqSign : Fin n → K} {ι : Type*} (s : Finset ι)
    (f : ι → K) (g : ι → Fin (2 ^ n)) (r : Fin (2 ^ n)) :
    (∑ i ∈ s, f i • (ModelHypercomplex.basisVec (g i) :
      ModelHypercomplex K n lam hlam sqSign)).coeff r =
      ∑ i ∈ s, if g i = r then f i else 0 := by
  classical
  refine Finset.induction_on s (by simp) fun a s' ha ih ↦ ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha, ModelHypercomplex.coeff_add,
    ModelHypercomplex.coeff_smul, ih]
  congr 1; split_ifs with h
  · subst h; simp
  · rw [ModelHypercomplex.coeff_basisVec_of_ne (Ne.symm h), mul_zero]

private lemma hypercomplexMult_complex_eq_ofReal (a b : ℕ) (p q : Fin (2 ^ (a + b))) :
    hypercomplexMult (1 : ℂ) (preMulticomplexSign ℂ a b) p q =
      ((hypercomplexMult (1 : ℝ) (preMulticomplexSign ℝ a b) p q : ℝ) : ℂ) := by
  rw [hypercomplexMult_def, hypercomplexMult_def, one_pow, one_pow, mul_one, mul_one,
    Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  split_ifs
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  · simp

private lemma preMulticomplexSign_assoc (K : Type*) [CommRing K] (a b : ℕ)
    (k : Fin ((a + b) + 1)) :
    preMulticomplexSign K a (b + 1) (finCongr (by omega) k) =
      Fin.lastCases (-1 : K) (fun j : Fin (a + b) ↦ preMulticomplexSign K a b j) k := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · have heq : finCongr (by omega) (Fin.last (a + b)) = Fin.natAdd a (Fin.last b) := by ext; simp
    rw [Fin.lastCases_last, heq, preMulticomplexSign_natAdd]
  · rw [Fin.lastCases_castSucc]
    refine Fin.addCases (fun i : Fin a ↦ ?_) (fun r : Fin b ↦ ?_) j
    · have heq : finCongr (by omega) (Fin.castAdd b i).castSucc = Fin.castAdd (b + 1) i := by
        ext; simp
      rw [heq, preMulticomplexSign_castAdd, preMulticomplexSign_castAdd]
    · have heq : finCongr (by omega) (Fin.natAdd a r).castSucc = Fin.natAdd a r.castSucc := by
        ext; simp
      rw [heq, preMulticomplexSign_natAdd, preMulticomplexSign_natAdd]

private lemma bin_finCongr_eq {n m : ℕ} (h : n = m) (x : Fin (2 ^ n)) (k : Fin n) :
    bin m (finCongr (by rw [h]) x) (finCongr h k) = bin n x k :=
  Fin.ext (by simp [bin_apply])

private lemma hypercomplexMult_succ_half (a b : ℕ) (hi₁ hi₂ : Bool)
    (p q : Fin (2 ^ (a + b))) :
    hypercomplexMult (1 : ℝ) (preMulticomplexSign ℝ a (b + 1))
        (finCongr (by rw [show (a + b) + 1 = a + (b + 1) by omega])
          (if hi₁ then highHalf (a + b) p else lowHalf (a + b) p))
        (finCongr (by rw [show (a + b) + 1 = a + (b + 1) by omega])
          (if hi₂ then highHalf (a + b) q else lowHalf (a + b) q)) =
      (if hi₁ && hi₂ then -1 else 1) *
        hypercomplexMult (1 : ℝ) (preMulticomplexSign ℝ a b) p q := by
  have hdim : (a + b) + 1 = a + (b + 1) := by omega
  rw [hypercomplexMult_def, hypercomplexMult_def, one_pow, one_pow, mul_one, mul_one,
    ← Equiv.prod_comp (finCongr hdim), Fin.prod_univ_castSucc]
  have hlast : (if (bin (a + (b + 1))
        (finCongr (by rw [hdim]) (if hi₁ then highHalf (a + b) p else lowHalf (a + b) p))
        (finCongr hdim (Fin.last (a + b)))).1 = 1 ∧
        (bin (a + (b + 1))
        (finCongr (by rw [hdim]) (if hi₂ then highHalf (a + b) q else lowHalf (a + b) q))
        (finCongr hdim (Fin.last (a + b)))).1 = 1
      then preMulticomplexSign ℝ a (b + 1) (finCongr hdim (Fin.last (a + b))) else 1) =
      if hi₁ && hi₂ then -1 else 1 := by
    simp only [bin_finCongr_eq, preMulticomplexSign_assoc]
    cases hi₁ <;> cases hi₂ <;> simp
  rw [hlast, mul_comm]; congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hbx : bin (a + (b + 1))
      (finCongr (by rw [hdim]) (if hi₁ then highHalf (a + b) p else lowHalf (a + b) p))
      (finCongr hdim j.castSucc) = bin (a + b) p j := by
    simp only [bin_finCongr_eq]; cases hi₁ <;> simp
  have hby : bin (a + (b + 1))
      (finCongr (by rw [hdim]) (if hi₂ then highHalf (a + b) q else lowHalf (a + b) q))
      (finCongr hdim j.castSucc) = bin (a + b) q j := by
    simp only [bin_finCongr_eq]; cases hi₂ <;> simp
  rw [hbx, hby, preMulticomplexSign_assoc, Fin.lastCases_castSucc]

private lemma bitXor_finCongr_half (n m : ℕ) (h : n + 1 = m) (hi₁ hi₂ : Bool) (p q : Fin (2 ^ n)) :
    bitXor m
      (finCongr (by rw [← h]) (if hi₁ then highHalf n p else lowHalf n p))
      (finCongr (by rw [← h]) (if hi₂ then highHalf n q else lowHalf n q)) =
      finCongr (by rw [← h])
        (if xor hi₁ hi₂ then highHalf n (bitXor n p q) else lowHalf n (bitXor n p q)) := by
  apply (binEquiv m).injective; ext k; obtain ⟨k', rfl⟩ := (finCongr h).surjective k
  simp only [binEquiv_apply, bin_bitXor, bin_finCongr_eq]
  refine Fin.lastCases ?_ (fun j ↦ ?_) k'
  · cases hi₁ <;> cases hi₂ <;> simp
  · cases hi₁ <;> cases hi₂ <;> simp

/-- Real algebra isomorphism `𝕄_{a,b}(ℂ) ≃ₐ[ℝ] 𝕄_{a,b+1}(ℝ)`. -/
noncomputable def preMulticomplex_complex_equiv_real (a b : ℕ) :
    PreMulticomplex ℂ a b ≃ₐ[ℝ] PreMulticomplex ℝ a (b + 1) :=
  let hdim : (a + b) + 1 = a + (b + 1) := by omega
  let eIdx : Fin (2 ^ (a + (b + 1))) ≃ Fin (2 ^ ((a + b) + 1)) := finCongr (by rw [hdim])
  let lowIdx : Fin (2 ^ (a + b)) → Fin (2 ^ (a + (b + 1))) :=
    fun p ↦ eIdx.symm (lowHalf (a + b) p)
  let highIdx : Fin (2 ^ (a + b)) → Fin (2 ^ (a + (b + 1))) :=
    fun p ↦ eIdx.symm (highHalf (a + b) p)
  have hsmulR : ∀ (r : ℝ) (z : PreMulticomplex ℂ a b) (p : Fin (2 ^ (a + b))),
      (r • z).coeff p = (r : ℂ) * z.coeff p := fun r z p ↦ by
    change ((r : ℂ) • z).coeff p = (r : ℂ) * z.coeff p
    rfl
  let toReal : PreMulticomplex ℂ a b →ₗ[ℝ] PreMulticomplex ℝ a (b + 1) :=
    { toFun := fun z ↦
        (∑ p : Fin (2 ^ (a + b)), (z.coeff p).re • ModelHypercomplex.basisVec (lowIdx p)) +
          ∑ p : Fin (2 ^ (a + b)), (z.coeff p).im • ModelHypercomplex.basisVec (highIdx p)
      map_add' := fun _ _ ↦ by
        simp only [ModelHypercomplex.coeff_add, Complex.add_re, Complex.add_im, add_smul,
          Finset.sum_add_distrib]; abel
      map_smul' := fun r z ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum, smul_add, smul_smul]
        congr 1 <;> refine Finset.sum_congr rfl fun p _ ↦ ?_
        · rw [hsmulR, Complex.re_ofReal_mul]
        · rw [hsmulR, Complex.im_ofReal_mul] }
  let fromReal : PreMulticomplex ℝ a (b + 1) →ₗ[ℝ] PreMulticomplex ℂ a b :=
    { toFun := fun w ↦ ⟨fun p ↦ ⟨w.coeff (lowIdx p), w.coeff (highIdx p)⟩⟩
      map_add' := fun _ _ ↦ by ext p; apply Complex.ext <;> rfl
      map_smul' := fun r w ↦ by
        ext p
        change (⟨(r • w).coeff (lowIdx p), (r • w).coeff (highIdx p)⟩ : ℂ) =
          (r : ℂ) * ⟨w.coeff (lowIdx p), w.coeff (highIdx p)⟩
        apply Complex.ext <;> simp }
  have hlow_ne_high : ∀ p q : Fin (2 ^ (a + b)), lowIdx p ≠ highIdx q := fun p q h ↦ by
    have h1 := congr_arg (fun r ↦ (bin ((a + b) + 1) (eIdx r) (Fin.last (a + b))).1) h
    simp [lowIdx, highIdx] at h1
  have hlow_inj : Function.Injective lowIdx := fun p q h ↦ by
    have h1 := congr_arg eIdx h; simp only [lowIdx, Equiv.apply_symm_apply] at h1
    exact Fin.ext (by simpa [lowHalf_val] using congr_arg Fin.val h1)
  have hhigh_inj : Function.Injective highIdx := fun p q h ↦ by
    have h1 := congr_arg eIdx h; simp only [highIdx, Equiv.apply_symm_apply] at h1
    have hval := congr_arg Fin.val h1; simp only [highHalf_val] at hval; exact Fin.ext (by omega)
  have hleft : ∀ z : PreMulticomplex ℂ a b, fromReal (toReal z) = z := fun z ↦ by
    ext p; apply Complex.ext
    · change ((toReal z).coeff (lowIdx p)) = (z.coeff p).re
      dsimp only [toReal, LinearMap.coe_mk, AddHom.coe_mk]
      rw [ModelHypercomplex.coeff_add, coeff_sum_basisVec, coeff_sum_basisVec,
        Finset.sum_eq_single p, Finset.sum_eq_zero]
      · simp
      · exact fun q _ ↦ by simp [Ne.symm (hlow_ne_high p q)]
      · intro q _ hqp; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hqp (hlow_inj h))
      · intro hp; exact False.elim (hp (Finset.mem_univ p))
    · change ((toReal z).coeff (highIdx p)) = (z.coeff p).im
      dsimp only [toReal, LinearMap.coe_mk, AddHom.coe_mk]
      rw [ModelHypercomplex.coeff_add, coeff_sum_basisVec, coeff_sum_basisVec,
        Finset.sum_eq_zero, Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hqp (hhigh_inj h))
      · intro hp; exact False.elim (hp (Finset.mem_univ p))
      · exact fun q _ ↦ by simp [hlow_ne_high q p]
  have hright : ∀ w : PreMulticomplex ℝ a (b + 1), toReal (fromReal w) = w := fun w ↦ by
    ext r
    change (∑ p : Fin (2 ^ (a + b)), w.coeff (lowIdx p) •
          (ModelHypercomplex.basisVec (lowIdx p) : PreMulticomplex ℝ a (b + 1)) +
        ∑ p : Fin (2 ^ (a + b)), w.coeff (highIdx p) •
          (ModelHypercomplex.basisVec (highIdx p) : PreMulticomplex ℝ a (b + 1))).coeff r =
      w.coeff r
    rw [ModelHypercomplex.coeff_add, coeff_sum_basisVec, coeff_sum_basisVec]
    obtain ⟨r', hr'⟩ := eIdx.symm.surjective r
    have hlt := r'.2; have hpow : 2 ^ ((a + b) + 1) = 2 ^ (a + b) + 2 ^ (a + b) := by ring
    by_cases hlo : r'.1 < 2 ^ (a + b)
    · let r₀ : Fin (2 ^ (a + b)) := ⟨r'.1, hlo⟩
      have hreq : r = lowIdx r₀ := by rw [← hr']; rfl
      rw [hreq, Finset.sum_eq_single r₀, Finset.sum_eq_zero]
      · simp
      · intro p _; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm (hlow_ne_high r₀ p)))]
      · intro p _ hp; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hlow_inj h) hp)]
      · intro hr0; exact False.elim (hr0 (Finset.mem_univ r₀))
    · let r₀ : Fin (2 ^ (a + b)) := ⟨r'.1 - 2 ^ (a + b), by omega⟩
      have hr'_eq : r' = highHalf (a + b) r₀ := by ext; simp only [highHalf_val, r₀]; omega
      have hreq : r = highIdx r₀ := by rw [← hr', hr'_eq]
      rw [hreq, Finset.sum_eq_zero, Finset.sum_eq_single r₀]
      · simp
      · intro p _ hp; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hhigh_inj h) hp)]
      · intro hr0; exact False.elim (hr0 (Finset.mem_univ r₀))
      · intro p _; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (hlow_ne_high p r₀))]
  let linEquiv : PreMulticomplex ℂ a b ≃ₗ[ℝ] PreMulticomplex ℝ a (b + 1) :=
    { toReal with invFun := fromReal, left_inv := hleft, right_inv := hright }
  have hbasis_re : ∀ p : Fin (2 ^ (a + b)),
      toReal (ModelHypercomplex.basisVec p) = ModelHypercomplex.basisVec (lowIdx p) := fun p ↦ by
    dsimp only [toReal, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single p, Finset.sum_eq_zero]
    · simp
    · exact fun q _ ↦ by
        by_cases hqp : q = p
        · subst hqp; simp
        · simp [ModelHypercomplex.coeff_basisVec_of_ne hqp]
    · intro q _ hqp; simp [ModelHypercomplex.coeff_basisVec_of_ne hqp]
    · intro hp; exact False.elim (hp (Finset.mem_univ p))
  have hbasis_im : ∀ p : Fin (2 ^ (a + b)),
      toReal (Complex.I • (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b)) =
        ModelHypercomplex.basisVec (highIdx p) := fun p ↦ by
    dsimp only [toReal, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_zero, Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      have hc :
          (Complex.I • (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b)).coeff q = 0 := by
        change Complex.I * (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b).coeff q = 0
        simp [ModelHypercomplex.coeff_basisVec_of_ne hqp]
      simp [hc]
    · intro hp; exact False.elim (hp (Finset.mem_univ p))
    · exact fun q _ ↦ by
        have hc :
            ((Complex.I • (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b)).coeff q).re =
              0 := by
          change (Complex.I * (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b).coeff q).re = 0
          by_cases hqp : q = p
          · subst hqp; simp
          · simp [ModelHypercomplex.coeff_basisVec_of_ne hqp]
        rw [hc, zero_smul]
  have hl0 : lowIdx 0 = 0 := by ext; change (lowHalf (a + b) 0).1 = 0; simp
  { linEquiv with
    commutes' := fun r ↦ by
      have h0 : algebraMap ℝ (PreMulticomplex ℂ a b) r =
          r • (ModelHypercomplex.basisVec 0 : PreMulticomplex ℂ a b) := by
        rw [Algebra.algebraMap_eq_smul_one]; rfl
      change toReal (algebraMap ℝ (PreMulticomplex ℂ a b) r) = algebraMap ℝ _ r
      rw [h0, map_smul, hbasis_re 0, hl0, Algebra.algebraMap_eq_smul_one]; rfl
    map_mul' := fun x y ↦ by
      change toReal (x * y) = toReal x * toReal y
      have hdecomp : ∀ z : PreMulticomplex ℂ a b,
          z = (∑ p : Fin (2 ^ (a + b)),
                (z.coeff p).re • (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b)) +
              ∑ p : Fin (2 ^ (a + b)),
                (z.coeff p).im •
                  (Complex.I • (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b)) := fun z ↦ by
        ext r
        rw [ModelHypercomplex.coeff_add]
        have hre_sum : (∑ p : Fin (2 ^ (a + b)),
            (z.coeff p).re • (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b)).coeff r =
            ∑ p : Fin (2 ^ (a + b)), if p = r then ((z.coeff p).re : ℂ) else 0 := by
          have h1 : (∑ p : Fin (2 ^ (a + b)),
              (z.coeff p).re • (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b)) =
              ∑ p : Fin (2 ^ (a + b)),
                ((z.coeff p).re : ℂ) • (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b) :=
            Finset.sum_congr rfl fun p _ ↦ by ext q; rfl
          rw [h1, coeff_sum_basisVec]
        have him_sum : (∑ p : Fin (2 ^ (a + b)),
            (z.coeff p).im •
              (Complex.I • (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b))).coeff r =
            ∑ p : Fin (2 ^ (a + b)),
              if p = r then ((z.coeff p).im : ℂ) * Complex.I else 0 := by
          have h1 : (∑ p : Fin (2 ^ (a + b)),
              (z.coeff p).im •
                (Complex.I • (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b))) =
              ∑ p : Fin (2 ^ (a + b)),
                (((z.coeff p).im : ℂ) * Complex.I) •
                  (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b) :=
            Finset.sum_congr rfl fun p _ ↦ by
              ext q
              rw [hsmulR, ModelHypercomplex.coeff_smul, ModelHypercomplex.coeff_smul, mul_assoc]
          rw [h1, coeff_sum_basisVec]
        rw [hre_sum, him_sum, Finset.sum_eq_single r, Finset.sum_eq_single r]
        · simp only [↓reduceIte]; exact (Complex.re_add_im (z.coeff r)).symm
        · intro p _ hpr; simp [hpr]
        · intro hr; exact False.elim (hr (Finset.mem_univ r))
        · intro p _ hpr; simp [hpr]
        · intro hr; exact False.elim (hr (Finset.mem_univ r))
      have hmul_basis : ∀ p q : Fin (2 ^ (a + b)),
          toReal (ModelHypercomplex.basisVec p * ModelHypercomplex.basisVec q) =
            toReal (ModelHypercomplex.basisVec p) * toReal (ModelHypercomplex.basisVec q) ∧
          toReal (ModelHypercomplex.basisVec p *
              (Complex.I • (ModelHypercomplex.basisVec q : PreMulticomplex ℂ a b))) =
            toReal (ModelHypercomplex.basisVec p) *
              toReal (Complex.I • (ModelHypercomplex.basisVec q : PreMulticomplex ℂ a b)) ∧
          toReal ((Complex.I • (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b)) *
              ModelHypercomplex.basisVec q) =
            toReal (Complex.I • (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b)) *
              toReal (ModelHypercomplex.basisVec q) ∧
          toReal ((Complex.I • (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b)) *
              (Complex.I • (ModelHypercomplex.basisVec q : PreMulticomplex ℂ a b))) =
            toReal (Complex.I • (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b)) *
              toReal (Complex.I • (ModelHypercomplex.basisVec q : PreMulticomplex ℂ a b)) := by
        intro p q; let s := hypercomplexMult (1 : ℝ) (preMulticomplexSign ℝ a b) p q
        have hsC : hypercomplexMult (1 : ℂ) (preMulticomplexSign ℂ a b) p q = (s : ℂ) :=
          hypercomplexMult_complex_eq_ofReal a b p q
        have hsmulC : ∀ w : PreMulticomplex ℂ a b, ((s : ℂ) • w) = s • w := fun w ↦ by
          ext r; rw [hsmulR, ModelHypercomplex.coeff_smul]
        have hI2 : (Complex.I : ℂ) * Complex.I = ((-1 : ℝ) : ℂ) := by simp
        have hlow_e : ∀ u : Fin (2 ^ (a + b)),
            lowIdx u = finCongr (by rw [hdim]) (lowHalf (a + b) u) := fun _ ↦ rfl
        have hhigh_e : ∀ u : Fin (2 ^ (a + b)),
            highIdx u = finCongr (by rw [hdim]) (highHalf (a + b) u) := fun _ ↦ rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · have hm := hypercomplexMult_succ_half a b false false p q
          have hx := bitXor_finCongr_half (a + b) (a + (b + 1)) hdim false false p q
          simp only [show (false = true) ↔ False by decide, ↓reduceIte,
            show ((false && false) = true) ↔ False by decide,
            show (xor false false = true) ↔ False by decide, one_mul] at hm hx
          rw [ModelHypercomplex.basisVec_mul_basisVec, hsC, hsmulC, map_smul,
            hbasis_re, hbasis_re, hbasis_re, ModelHypercomplex.basisVec_mul_basisVec,
            hlow_e p, hlow_e q, hlow_e (bitXor (a + b) p q), hm, hx]
        · have hm := hypercomplexMult_succ_half a b false true p q
          have hx := bitXor_finCongr_half (a + b) (a + (b + 1)) hdim false true p q
          simp only [show (false = true) ↔ False by decide, ↓reduceIte,
            show ((false && true) = true) ↔ False by decide,
            show (xor false true = true) ↔ True by decide, one_mul] at hm hx
          rw [mul_smul_comm, ModelHypercomplex.basisVec_mul_basisVec, hsC, hsmulC,
            smul_comm Complex.I (s : ℝ), map_smul, hbasis_im, hbasis_re, hbasis_im,
            ModelHypercomplex.basisVec_mul_basisVec,
            hlow_e p, hhigh_e q, hhigh_e (bitXor (a + b) p q), hm, hx]
        · have hm := hypercomplexMult_succ_half a b true false p q
          have hx := bitXor_finCongr_half (a + b) (a + (b + 1)) hdim true false p q
          simp only [show (false = true) ↔ False by decide, ↓reduceIte,
            show ((true && false) = true) ↔ False by decide,
            show (xor true false = true) ↔ True by decide, one_mul] at hm hx
          rw [smul_mul_assoc, ModelHypercomplex.basisVec_mul_basisVec, hsC, hsmulC,
            smul_comm Complex.I (s : ℝ), map_smul, hbasis_im, hbasis_im, hbasis_re,
            ModelHypercomplex.basisVec_mul_basisVec,
            hhigh_e p, hlow_e q, hhigh_e (bitXor (a + b) p q), hm, hx]
        · have hm := hypercomplexMult_succ_half a b true true p q
          have hx := bitXor_finCongr_half (a + b) (a + (b + 1)) hdim true true p q
          simp only [↓reduceIte, Bool.and_self,
            show (xor true true = true) ↔ False by decide] at hm hx
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, hI2,
            ModelHypercomplex.basisVec_mul_basisVec, hsC, hsmulC]
          have hneg : (((-1 : ℝ) : ℂ) • (s • (ModelHypercomplex.basisVec (bitXor (a + b) p q) :
              PreMulticomplex ℂ a b))) =
              (-1 * s) • ModelHypercomplex.basisVec (bitXor (a + b) p q) := by
            ext r; simp
          rw [hneg, map_smul, hbasis_re, hbasis_im, hbasis_im,
            ModelHypercomplex.basisVec_mul_basisVec,
            hhigh_e p, hhigh_e q, hlow_e (bitXor (a + b) p q), hm, hx]
      have hre_re : ∀ p q : Fin (2 ^ (a + b)),
          toReal (ModelHypercomplex.basisVec p * ModelHypercomplex.basisVec q) =
            toReal (ModelHypercomplex.basisVec p) * toReal (ModelHypercomplex.basisVec q) :=
        fun p q ↦ (hmul_basis p q).1
      have hre_im : ∀ p q : Fin (2 ^ (a + b)),
          toReal (ModelHypercomplex.basisVec p *
              (Complex.I • (ModelHypercomplex.basisVec q : PreMulticomplex ℂ a b))) =
            toReal (ModelHypercomplex.basisVec p) *
              toReal (Complex.I • (ModelHypercomplex.basisVec q : PreMulticomplex ℂ a b)) :=
        fun p q ↦ (hmul_basis p q).2.1
      have him_re : ∀ p q : Fin (2 ^ (a + b)),
          toReal ((Complex.I • (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b)) *
              ModelHypercomplex.basisVec q) =
            toReal (Complex.I • (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b)) *
              toReal (ModelHypercomplex.basisVec q) :=
        fun p q ↦ (hmul_basis p q).2.2.1
      have him_im : ∀ p q : Fin (2 ^ (a + b)),
          toReal ((Complex.I • (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b)) *
              (Complex.I • (ModelHypercomplex.basisVec q : PreMulticomplex ℂ a b))) =
            toReal (Complex.I • (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b)) *
              toReal (Complex.I • (ModelHypercomplex.basisVec q : PreMulticomplex ℂ a b)) :=
        fun p q ↦ (hmul_basis p q).2.2.2
      have hsum_mul_double : ∀ (f g : Fin (2 ^ (a + b)) → ℝ)
          (u v : Fin (2 ^ (a + b)) → PreMulticomplex ℝ a (b + 1)),
          (∑ p : Fin (2 ^ (a + b)), f p • u p) * (∑ q : Fin (2 ^ (a + b)), g q • v q) =
            ∑ p : Fin (2 ^ (a + b)), ∑ q : Fin (2 ^ (a + b)), (f p * g q) • (u p * v q) :=
        fun f g u v ↦ by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      have hmap_sum_mul : ∀ (f g : Fin (2 ^ (a + b)) → ℝ)
          (u v : Fin (2 ^ (a + b)) → PreMulticomplex ℂ a b),
          (∀ p q, toReal (u p * v q) = toReal (u p) * toReal (v q)) →
          toReal ((∑ p : Fin (2 ^ (a + b)), f p • u p) *
              (∑ q : Fin (2 ^ (a + b)), g q • v q)) =
            ∑ p : Fin (2 ^ (a + b)), ∑ q : Fin (2 ^ (a + b)),
              (f p * g q) • (toReal (u p) * toReal (v q)) :=
        fun f g u v huv ↦ by
          rw [Finset.sum_mul, map_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, map_smul, huv p q]
      have hLHS_mul :
          toReal (x * y) =
            ((∑ p : Fin (2 ^ (a + b)), ∑ q : Fin (2 ^ (a + b)),
              ((x.coeff p).re * (y.coeff q).re) •
                (toReal (ModelHypercomplex.basisVec p) * toReal (ModelHypercomplex.basisVec q))) +
             ∑ p : Fin (2 ^ (a + b)), ∑ q : Fin (2 ^ (a + b)),
              ((x.coeff p).re * (y.coeff q).im) •
                (toReal (ModelHypercomplex.basisVec p) *
                  toReal
                    (Complex.I • (ModelHypercomplex.basisVec q : PreMulticomplex ℂ a b)))) +
            ((∑ p : Fin (2 ^ (a + b)), ∑ q : Fin (2 ^ (a + b)),
              ((x.coeff p).im * (y.coeff q).re) •
                (toReal (Complex.I • (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b)) *
                  toReal (ModelHypercomplex.basisVec q))) +
             ∑ p : Fin (2 ^ (a + b)), ∑ q : Fin (2 ^ (a + b)),
              ((x.coeff p).im * (y.coeff q).im) •
                (toReal (Complex.I • (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b)) *
                  toReal
                    (Complex.I • (ModelHypercomplex.basisVec q : PreMulticomplex ℂ a b)))) := by
        conv_lhs => rw [hdecomp x, hdecomp y]
        rw [add_mul, mul_add, mul_add, map_add, map_add, map_add,
          hmap_sum_mul _ _ _ _ hre_re, hmap_sum_mul _ _ _ _ hre_im,
          hmap_sum_mul _ _ _ _ him_re, hmap_sum_mul _ _ _ _ him_im]
      have hRHS_mul :
          toReal x * toReal y =
            ((∑ p : Fin (2 ^ (a + b)), ∑ q : Fin (2 ^ (a + b)),
              ((x.coeff p).re * (y.coeff q).re) •
                (toReal (ModelHypercomplex.basisVec p) * toReal (ModelHypercomplex.basisVec q))) +
             ∑ p : Fin (2 ^ (a + b)), ∑ q : Fin (2 ^ (a + b)),
              ((x.coeff p).re * (y.coeff q).im) •
                (toReal (ModelHypercomplex.basisVec p) *
                  toReal
                    (Complex.I • (ModelHypercomplex.basisVec q : PreMulticomplex ℂ a b)))) +
            ((∑ p : Fin (2 ^ (a + b)), ∑ q : Fin (2 ^ (a + b)),
              ((x.coeff p).im * (y.coeff q).re) •
                (toReal (Complex.I • (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b)) *
                  toReal (ModelHypercomplex.basisVec q))) +
             ∑ p : Fin (2 ^ (a + b)), ∑ q : Fin (2 ^ (a + b)),
              ((x.coeff p).im * (y.coeff q).im) •
                (toReal (Complex.I • (ModelHypercomplex.basisVec p : PreMulticomplex ℂ a b)) *
                  toReal
                    (Complex.I • (ModelHypercomplex.basisVec q : PreMulticomplex ℂ a b)))) := by
        conv_lhs => rw [hdecomp x, hdecomp y]
        rw [map_add, map_add, add_mul, mul_add, mul_add, map_sum, map_sum, map_sum, map_sum]
        simp_rw [map_smul]
        rw [hsum_mul_double, hsum_mul_double, hsum_mul_double, hsum_mul_double]
      rw [hLHS_mul, hRHS_mul] }

private lemma list_ofFn_prod_eq_finset_prod {M : Type*} [CommMonoid M] :
    ∀ {n : ℕ} (f : Fin n → M), (List.ofFn f).prod = ∏ k : Fin n, f k
  | 0, _ => by simp
  | n + 1, f => by
    rw [List.ofFn_succ' f, List.concat_eq_append, List.prod_append, List.prod_singleton,
      Fin.prod_univ_castSucc, list_ofFn_prod_eq_finset_prod (fun j : Fin n ↦ f j.castSucc)]

/-- Constructs a `K`-algebra equivalence
`ModelHypercomplex K n lam hlam sqSign₁ ≃ₐ[K] ModelHypercomplex K m lam hlam sqSign₂` from `m`
generators `u` whose binary products permute and scale the standard basis by units `w`. -/
noncomputable def algEquivModelOfUnits {K : Type*} [CommRing K] {n m : ℕ}
    (lam : K) (hlam : lam ^ 2 = 1) (sqSign₁ : Fin n → K) (sqSign₂ : Fin m → K)
    (hsq₂ : ∀ i : Fin m, sqSign₂ i ∈ ({-1, 0, 1} : Set K))
    (u : Fin m → ModelHypercomplex K n lam hlam sqSign₁)
    (hu_sq : ∀ k : Fin m, u k * u k = algebraMap K _ (sqSign₂ k))
    (hu_comm : ∀ i j : Fin m, i ≠ j → u i * u j = lam • (u j * u i))
    (σ : Fin (2 ^ m) ≃ Fin (2 ^ n)) (w : Fin (2 ^ m) → Kˣ)
    (hbin : ∀ p : Fin (2 ^ m), binaryProd u p = (w p : K) • ModelHypercomplex.basisVec (σ p)) :
    ModelHypercomplex K n lam hlam sqSign₁ ≃ₐ[K] ModelHypercomplex K m lam hlam sqSign₂ :=
  let b : Module.Basis (Fin (2 ^ m)) K (ModelHypercomplex K n lam hlam sqSign₁) :=
    ((ModelHypercomplex.stdBasis K n lam hlam sqSign₁).reindex σ.symm).unitsSMul w
  have hb_apply : ∀ p : Fin (2 ^ m), b p = binaryProd u p := fun p ↦ by
    rw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
      ModelHypercomplex.stdBasis_apply, hbin p]; rfl
  have hb_mult : HasMultIndex b (hypercomplexMult lam sqSign₂) (bitXor m) := fun p q ↦ by
    rw [hb_apply p, hb_apply q, hb_apply (bitXor m p q)]
    exact binaryProd_mul_binaryProd hu_sq hu_comm p q
  have hb_zero : b 0 = 1 := by rw [hb_apply 0, binaryProd_zero]
  let hModel := ModelHypercomplex.hypercomplexBasis m lam hlam sqSign₂ hsq₂
  algEquivOfSameMultIndex b (ModelHypercomplex.stdBasis K m lam hlam sqSign₂)
    hb_mult hModel.hasMultIndex_xor 0 hb_zero hModel.stdBasis_zero

/-- Bit-twisting map sending `Fin (0 + (a + b + 1)) → Fin 2` to `Fin (a + (b + 1)) → Fin 2` by
adding the parity of the first `a` bits into the `(a + b)`-th bit. -/
def twistBits (a b : ℕ) (c : Fin (0 + (a + b + 1)) → Fin 2) : Fin (a + (b + 1)) → Fin 2 :=
  fun k ↦ if hk : k.1 = a + b then c ⟨a + b, by omega⟩ + ∑ i : Fin a, c ⟨i.1, by omega⟩
    else c ⟨k.1, by omega⟩

private lemma twistBits_involutive (a b : ℕ) (c : Fin (0 + (a + b + 1)) → Fin 2) :
    (fun k : Fin (0 + (a + b + 1)) ↦
      twistBits a b (fun r : Fin (0 + (a + b + 1)) ↦ twistBits a b c ⟨r.1, by omega⟩)
        ⟨k.1, by omega⟩) = c := by
  ext k; simp only [twistBits]
  by_cases hk : k.1 = a + b
  · have hnot : ∀ i : Fin a, i.1 ≠ a + b := fun i ↦ by omega
    simp only [hk, ↓reduceDIte, hnot]
    have hsum : (∑ i : Fin a, c ⟨i.1, by omega⟩) + ∑ i : Fin a, c ⟨i.1, by omega⟩ = 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h2 := (c ⟨i.1, by omega⟩).2
      ext; change ((c ⟨i.1, by omega⟩).1 + (c ⟨i.1, by omega⟩).1) % 2 = 0; omega
    exact congr_arg Fin.val (by
      calc c ⟨a + b, by omega⟩ + ∑ i : Fin a, c ⟨i.1, by omega⟩ + ∑ i : Fin a, c ⟨i.1, by omega⟩
          = c ⟨a + b, by omega⟩ +
              ((∑ i : Fin a, c ⟨i.1, by omega⟩) + ∑ i : Fin a, c ⟨i.1, by omega⟩) := by
            rw [add_assoc]
        _ = c ⟨a + b, by omega⟩ := by rw [hsum, add_zero]
        _ = c k := by congr 1; ext; exact hk.symm)
  · simp [hk]

/-- Involution `Fin (2 ^ (0 + (a + b + 1))) ≃ Fin (2 ^ (a + (b + 1)))` induced by `twistBits`. -/
def twistIndexEquiv (a b : ℕ) : Fin (2 ^ (0 + (a + b + 1))) ≃ Fin (2 ^ (a + (b + 1))) where
  toFun p := val (a + (b + 1)) (twistBits a b (bin (0 + (a + b + 1)) p))
  invFun q := val (0 + (a + b + 1)) (fun k : Fin (0 + (a + b + 1)) ↦
    twistBits a b (fun r : Fin (0 + (a + b + 1)) ↦ bin (a + (b + 1)) q ⟨r.1, by omega⟩)
      ⟨k.1, by omega⟩)
  left_inv p := by
    apply (binEquiv (0 + (a + b + 1))).injective; simp only [binEquiv_apply, bin_val]
    exact twistBits_involutive a b (bin (0 + (a + b + 1)) p)
  right_inv q := by
    apply (binEquiv (a + (b + 1))).injective; ext k; simp only [binEquiv_apply, bin_val]
    exact congr_arg Fin.val (congr_fun (twistBits_involutive a b
      (fun r : Fin (0 + (a + b + 1)) ↦ bin (a + (b + 1)) q ⟨r.1, by omega⟩)) ⟨k.1, by omega⟩)

/-- Real algebra isomorphism `𝕄_{a,b+1}(ℝ) ≃ₐ[ℝ] 𝕄_{0,a+b+1}(ℝ)`. -/
noncomputable def preMulticomplex_real_equiv_imag (a b : ℕ) :
    PreMulticomplex ℝ a (b + 1) ≃ₐ[ℝ] PreMulticomplex ℝ 0 (a + b + 1) :=
  let cm : CommMonoid (PreMulticomplex ℝ a (b + 1)) :=
    { (inferInstance : Monoid _) with mul_comm := modelHypercomplex_mul_comm }
  let u₀ : Fin (a + (b + 1)) → PreMulticomplex ℝ a (b + 1) :=
    fun k ↦ ModelHypercomplex.basisVec (unitIndex (a + (b + 1)) k)
  let uLast : PreMulticomplex ℝ a (b + 1) := u₀ (Fin.natAdd a (Fin.last b))
  have huLast_sq : uLast * uLast = -1 := by
    have h := ModelHypercomplex.basisVec_u_sq
      (K := ℝ) (lam := (1 : ℝ)) (hlam := one_pow 2) (sqSign := preMulticomplexSign ℝ a (b + 1))
      (Fin.natAdd a (Fin.last b))
    rw [preMulticomplexSign_natAdd, Algebra.algebraMap_eq_smul_one, neg_one_smul] at h; exact h
  have huLast_pow : ∀ m : ℕ, uLast ^ m = ((-1 : ℝ) ^ (m / 2)) • uLast ^ (m % 2) := fun m ↦ by
    conv_lhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul, sq, huLast_sq]
    have hneg : ((-1 : PreMulticomplex ℝ a (b + 1)) ^ (m / 2)) =
        ((-1 : ℝ) ^ (m / 2)) • (1 : PreMulticomplex ℝ a (b + 1)) := by
      induction (m / 2) with
      | zero => simp
      | succ d ih => rw [pow_succ, ih, pow_succ, mul_neg_one, ← neg_smul, mul_neg_one]
    rw [hneg, smul_mul_assoc, one_mul]
  let tildeU : Fin (0 + (a + b + 1)) → PreMulticomplex ℝ a (b + 1) := fun k ↦
    if hk : k.1 < a then u₀ (Fin.castAdd (b + 1) ⟨k.1, hk⟩) * uLast
    else u₀ (Fin.natAdd a ⟨k.1 - a, by omega⟩)
  have htilde_sq : ∀ k : Fin (0 + (a + b + 1)),
      tildeU k * tildeU k = algebraMap ℝ _ (preMulticomplexSign ℝ 0 (a + b + 1) k) := fun k ↦ by
    rw [preMulticomplexSign_zero_left, Algebra.algebraMap_eq_smul_one, neg_one_smul]
    dsimp only [tildeU]; split_ifs with hk
    · have hu1_sq : u₀ (Fin.castAdd (b + 1) ⟨k.1, hk⟩) *
          u₀ (Fin.castAdd (b + 1) ⟨k.1, hk⟩) = 1 := by
        have h := ModelHypercomplex.basisVec_u_sq
          (K := ℝ) (lam := (1 : ℝ)) (hlam := one_pow 2) (sqSign := preMulticomplexSign ℝ a (b + 1))
          (Fin.castAdd (b + 1) ⟨k.1, hk⟩)
        rw [preMulticomplexSign_castAdd, Algebra.algebraMap_eq_smul_one, one_smul] at h; exact h
      calc (u₀ (Fin.castAdd (b + 1) ⟨k.1, hk⟩) * uLast) *
              (u₀ (Fin.castAdd (b + 1) ⟨k.1, hk⟩) * uLast)
          = (u₀ (Fin.castAdd (b + 1) ⟨k.1, hk⟩) * u₀ (Fin.castAdd (b + 1) ⟨k.1, hk⟩)) *
              (uLast * uLast) := by
                rw [mul_assoc, ← mul_assoc uLast, modelHypercomplex_mul_comm uLast, mul_assoc,
                  mul_assoc]
        _ = -1 := by rw [hu1_sq, huLast_sq, one_mul]
    · have h := ModelHypercomplex.basisVec_u_sq
        (K := ℝ) (lam := (1 : ℝ)) (hlam := one_pow 2) (sqSign := preMulticomplexSign ℝ a (b + 1))
        (Fin.natAdd a ⟨k.1 - a, by omega⟩)
      rw [preMulticomplexSign_natAdd, Algebra.algebraMap_eq_smul_one, neg_one_smul] at h; exact h
  let expLast : Fin (2 ^ (0 + (a + b + 1))) → ℕ := fun p ↦
    (bin (0 + (a + b + 1)) p ⟨a + b, by omega⟩).1 +
      ∑ i : Fin a, (bin (0 + (a + b + 1)) p ⟨i.1, by omega⟩).1
  let unitsVec : Fin (2 ^ (0 + (a + b + 1))) → ℝˣ := fun p ↦ (-1 : ℝˣ) ^ (expLast p / 2)
  algEquivModelOfUnits (1 : ℝ) (one_pow 2) (preMulticomplexSign ℝ a (b + 1))
    (preMulticomplexSign ℝ 0 (a + b + 1))
    (preMulticomplexSign_mem_negOne_zero_one 0 (a + b + 1))
    tildeU htilde_sq (fun _ _ _ ↦ by rw [one_smul, modelHypercomplex_mul_comm])
    (twistIndexEquiv a b) unitsVec fun p ↦ by
      rw [binaryProd_def, @list_ofFn_prod_eq_finset_prod _ cm]
      let e0 : Fin (a + b + 1) ≃ Fin (0 + (a + b + 1)) := finCongr (by omega)
      rw [← Equiv.prod_comp e0, Fin.prod_univ_castSucc, Fin.prod_univ_add]
      set P_a := ∏ i : Fin a,
        u₀ (Fin.castAdd (b + 1) i) ^ (bin (0 + (a + b + 1)) p ⟨i.1, by omega⟩).1
      set P_b := ∏ j : Fin b,
        u₀ (Fin.natAdd a j.castSucc) ^ (bin (0 + (a + b + 1)) p ⟨a + j.1, by omega⟩).1
      have hprod_a : (∏ i : Fin a, tildeU (e0 (Fin.castAdd b i).castSucc) ^
          (bin (0 + (a + b + 1)) p (e0 (Fin.castAdd b i).castSucc)).1) =
          P_a * uLast ^ (∑ i : Fin a, (bin (0 + (a + b + 1)) p ⟨i.1, by omega⟩).1) := by
        have hterm : ∀ i : Fin a, tildeU (e0 (Fin.castAdd b i).castSucc) ^
            (bin (0 + (a + b + 1)) p (e0 (Fin.castAdd b i).castSucc)).1 =
            u₀ (Fin.castAdd (b + 1) i) ^ (bin (0 + (a + b + 1)) p ⟨i.1, by omega⟩).1 *
              uLast ^ (bin (0 + (a + b + 1)) p ⟨i.1, by omega⟩).1 := fun i ↦ by
          have heq_idx : e0 (Fin.castAdd b i).castSucc = ⟨i.1, by omega⟩ := by ext; simp [e0]
          rw [heq_idx]; simp only [tildeU, show i.1 < a from i.2, ↓reduceDIte]
          exact Commute.mul_pow (modelHypercomplex_mul_comm _ _) _
        simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
      have hprod_b : (∏ j : Fin b, tildeU (e0 (Fin.natAdd a j).castSucc) ^
          (bin (0 + (a + b + 1)) p (e0 (Fin.natAdd a j).castSucc)).1) = P_b := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have heq_idx : e0 (Fin.natAdd a j).castSucc = ⟨a + j.1, by omega⟩ := by ext; simp [e0]
        rw [heq_idx]; simp only [tildeU, show ¬ a + j.1 < a by omega, ↓reduceDIte]
        have hj_eq : Fin.natAdd a (⟨a + j.1 - a, by omega⟩ : Fin (b + 1)) =
            Fin.natAdd a j.castSucc := by
          ext; simp
        rw [hj_eq]
      have hprod_last : tildeU (e0 (Fin.last (a + b))) ^
          (bin (0 + (a + b + 1)) p (e0 (Fin.last (a + b)))).1 =
          uLast ^ (bin (0 + (a + b + 1)) p ⟨a + b, by omega⟩).1 := by
        have heq_idx : e0 (Fin.last (a + b)) = ⟨a + b, by omega⟩ := by ext; simp [e0]
        rw [heq_idx]; simp only [tildeU, show ¬ a + b < a by omega, ↓reduceDIte]
        have hlast_eq : Fin.natAdd a (⟨a + b - a, by omega⟩ : Fin (b + 1)) =
            Fin.natAdd a (Fin.last b) := by
          ext; simp
        rw [hlast_eq]
      rw [hprod_a, hprod_b, hprod_last]
      have h1 : (P_a * uLast ^ (∑ i : Fin a, (bin (0 + (a + b + 1)) p ⟨i.1, by omega⟩).1)) *
          P_b * uLast ^ (bin (0 + (a + b + 1)) p ⟨a + b, by omega⟩).1 =
          P_a * (P_b * uLast ^ expLast p) := by
        dsimp only [expLast]
        rw [add_comm (bin (0 + (a + b + 1)) p ⟨a + b, by omega⟩).1, pow_add,
          mul_assoc P_a _ P_b, mul_assoc P_a _ (uLast ^ _),
          modelHypercomplex_mul_comm (uLast ^ _) P_b, mul_assoc P_b]
      rw [h1, huLast_pow (expLast p), mul_smul_comm, mul_smul_comm]
      have hunit_val : ((unitsVec p : ℝˣ) : ℝ) = (-1 : ℝ) ^ (expLast p / 2) := by simp [unitsVec]
      rw [hunit_val]; congr 1
      have htarget : ModelHypercomplex.basisVec (twistIndexEquiv a b p) =
          binaryProd u₀ (twistIndexEquiv a b p) :=
        ModelHypercomplex.basisVec_eq_binaryProd (lam := (1 : ℝ)) (hlam := one_pow 2)
          (sqSign := preMulticomplexSign ℝ a (b + 1)) (twistIndexEquiv a b p).1
          (twistIndexEquiv a b p) rfl
      rw [htarget, binaryProd_def, @list_ofFn_prod_eq_finset_prod _ cm,
        Fin.prod_univ_add, Fin.prod_univ_castSucc]
      have hbin_twist : ∀ k : Fin (a + (b + 1)),
          (bin (a + (b + 1)) (twistIndexEquiv a b p) k).1 =
            (twistBits a b (bin (0 + (a + b + 1)) p) k).1 := fun k ↦ by simp [twistIndexEquiv]
      simp_rw [hbin_twist]
      have hleft_eq : (∏ i : Fin a, u₀ (Fin.castAdd (b + 1) i) ^
          (twistBits a b (bin (0 + (a + b + 1)) p) (Fin.castAdd (b + 1) i)).1) = P_a :=
        Finset.prod_congr rfl fun i _ ↦ by
          have hne : (Fin.castAdd (b + 1) i).1 ≠ a + b := by simp; omega
          simp only [twistBits, hne, ↓reduceDIte]; rfl
      have hmid_eq : (∏ j : Fin b, u₀ (Fin.natAdd a j.castSucc) ^
          (twistBits a b (bin (0 + (a + b + 1)) p) (Fin.natAdd a j.castSucc)).1) = P_b :=
        Finset.prod_congr rfl fun j _ ↦ by
          have hne : (Fin.natAdd a j.castSucc).1 ≠ a + b := by simp; omega
          simp only [twistBits, hne, ↓reduceDIte]; rfl
      have hright_eq : u₀ (Fin.natAdd a (Fin.last b)) ^
          (twistBits a b (bin (0 + (a + b + 1)) p) (Fin.natAdd a (Fin.last b))).1 =
          uLast ^ (expLast p % 2) := by
        have heq : (Fin.natAdd a (Fin.last b)).1 = a + b := by simp
        simp only [twistBits, heq, ↓reduceDIte, uLast]; congr 1
        have hfin : ∀ x y : Fin 2, (x + y).1 = (x.1 + y.1) % 2 := fun _ _ ↦ rfl
        have hfin_sum : ∀ (s : Finset (Fin a)) (f : Fin a → Fin 2),
            (∑ i ∈ s, f i).1 = (∑ i ∈ s, (f i).1) % 2 := by
          intro s f; classical
          refine Finset.induction_on s (by simp) fun i s' hi ih ↦ ?_
          rw [Finset.sum_insert hi, Finset.sum_insert hi, hfin, ih, Nat.add_mod_mod]
        rw [hfin, hfin_sum, Nat.add_mod_mod]
      rw [hleft_eq, hmid_eq, hright_eq]

/-- Real algebra isomorphism `𝕄_{0,a+b+1}(ℝ) ≃ₐ[ℝ] 𝕄_{0,a+b}(ℂ)`. -/
noncomputable def preMulticomplex_imag_equiv_complex (a b : ℕ) :
    PreMulticomplex ℝ 0 (a + b + 1) ≃ₐ[ℝ] PreMulticomplex ℂ 0 (a + b) :=
  (preMulticomplex_complex_equiv_real 0 (a + b)).symm

/-- Complex algebra isomorphism `𝕄_{a,b}(ℂ) ≃ₐ[ℂ] 𝕄_{0,a+b}(ℂ)`. -/
noncomputable def preMulticomplex_complex_equiv_imag (a b : ℕ) :
    PreMulticomplex ℂ a b ≃ₐ[ℂ] PreMulticomplex ℂ 0 (a + b) :=
  let cm : CommMonoid (PreMulticomplex ℂ a b) :=
    { (inferInstance : Monoid _) with mul_comm := modelHypercomplex_mul_comm }
  let u₀ : Fin (a + b) → PreMulticomplex ℂ a b :=
    fun k ↦ ModelHypercomplex.basisVec (unitIndex (a + b) k)
  let tildeU : Fin (0 + (a + b)) → PreMulticomplex ℂ a b := fun k ↦
    if hk : k.1 < a then Complex.I • u₀ (Fin.castAdd b ⟨k.1, hk⟩)
    else u₀ (Fin.natAdd a ⟨k.1 - a, by omega⟩)
  have htilde_sq : ∀ k : Fin (0 + (a + b)),
      tildeU k * tildeU k = algebraMap ℂ _ (preMulticomplexSign ℂ 0 (a + b) k) := fun k ↦ by
    rw [preMulticomplexSign_zero_left, Algebra.algebraMap_eq_smul_one, neg_one_smul]
    dsimp only [tildeU]; split_ifs with hk
    · have hu1_sq : u₀ (Fin.castAdd b ⟨k.1, hk⟩) * u₀ (Fin.castAdd b ⟨k.1, hk⟩) = 1 := by
        have h := ModelHypercomplex.basisVec_u_sq
          (K := ℂ) (lam := (1 : ℂ)) (hlam := one_pow 2) (sqSign := preMulticomplexSign ℂ a b)
          (Fin.castAdd b ⟨k.1, hk⟩)
        rw [preMulticomplexSign_castAdd, Algebra.algebraMap_eq_smul_one, one_smul] at h; exact h
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, hu1_sq, Complex.I_mul_I, neg_one_smul]
    · have h := ModelHypercomplex.basisVec_u_sq
        (K := ℂ) (lam := (1 : ℂ)) (hlam := one_pow 2) (sqSign := preMulticomplexSign ℂ a b)
        (Fin.natAdd a ⟨k.1 - a, by omega⟩)
      rw [preMulticomplexSign_natAdd, Algebra.algebraMap_eq_smul_one, neg_one_smul] at h; exact h
  let eIdx : Fin (2 ^ (0 + (a + b))) ≃ Fin (2 ^ (a + b)) := finCongr (by rw [Nat.zero_add])
  let expI : Fin (2 ^ (0 + (a + b))) → ℕ := fun p ↦
    ∑ i : Fin a, (bin (0 + (a + b)) p ⟨i.1, by omega⟩).1
  let uI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  algEquivModelOfUnits (1 : ℂ) (one_pow 2) (preMulticomplexSign ℂ a b)
    (preMulticomplexSign ℂ 0 (a + b))
    (preMulticomplexSign_mem_negOne_zero_one 0 (a + b))
    tildeU htilde_sq (fun _ _ _ ↦ by rw [one_smul, modelHypercomplex_mul_comm])
    eIdx (fun p ↦ uI ^ expI p) fun p ↦ by
      rw [binaryProd_def, @list_ofFn_prod_eq_finset_prod _ cm]
      let e0 : Fin (a + b) ≃ Fin (0 + (a + b)) := finCongr (by omega)
      rw [← Equiv.prod_comp e0, Fin.prod_univ_add]
      have hprod_a : (∏ i : Fin a, tildeU (e0 (Fin.castAdd b i)) ^
          (bin (0 + (a + b)) p (e0 (Fin.castAdd b i))).1) =
          (Complex.I ^ expI p) •
            ∏ i : Fin a, u₀ (Fin.castAdd b i) ^ (bin (0 + (a + b)) p ⟨i.1, by omega⟩).1 := by
        have hterm : ∀ i : Fin a, tildeU (e0 (Fin.castAdd b i)) ^
            (bin (0 + (a + b)) p (e0 (Fin.castAdd b i))).1 =
            (Complex.I ^ (bin (0 + (a + b)) p ⟨i.1, by omega⟩).1) •
              u₀ (Fin.castAdd b i) ^ (bin (0 + (a + b)) p ⟨i.1, by omega⟩).1 := fun i ↦ by
          have heq_idx : e0 (Fin.castAdd b i) = ⟨i.1, by omega⟩ := by ext; simp [e0]
          rw [heq_idx]; simp only [tildeU, show i.1 < a from i.2, ↓reduceDIte, smul_pow]
        simp_rw [hterm]
        have hprod_smul : ∀ (s : Finset (Fin a)),
            (∏ i ∈ s, (Complex.I ^ (bin (0 + (a + b)) p ⟨i.1, by omega⟩).1) •
              u₀ (Fin.castAdd b i) ^ (bin (0 + (a + b)) p ⟨i.1, by omega⟩).1) =
            (Complex.I ^ ∑ i ∈ s, (bin (0 + (a + b)) p ⟨i.1, by omega⟩).1) •
              ∏ i ∈ s, u₀ (Fin.castAdd b i) ^ (bin (0 + (a + b)) p ⟨i.1, by omega⟩).1 := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | insert i s' hi ih =>
            rw [Finset.prod_insert hi, Finset.prod_insert hi, ih, smul_mul_assoc, mul_smul_comm,
              smul_smul, Finset.sum_insert hi, pow_add]
        exact hprod_smul Finset.univ
      have hprod_b : (∏ j : Fin b, tildeU (e0 (Fin.natAdd a j)) ^
          (bin (0 + (a + b)) p (e0 (Fin.natAdd a j))).1) =
          ∏ j : Fin b, u₀ (Fin.natAdd a j) ^ (bin (0 + (a + b)) p ⟨a + j.1, by omega⟩).1 := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have heq_idx : e0 (Fin.natAdd a j) = ⟨a + j.1, by omega⟩ := by ext; simp [e0]
        rw [heq_idx]; simp only [tildeU, show ¬ a + j.1 < a by omega, ↓reduceDIte]
        have hj_eq : Fin.natAdd a (⟨a + j.1 - a, by omega⟩ : Fin b) = Fin.natAdd a j := by
          ext; simp
        rw [hj_eq]
      rw [hprod_a, hprod_b, smul_mul_assoc]
      have hunit_val : (((uI ^ expI p : ℂˣ)) : ℂ) = Complex.I ^ expI p := by simp [uI]
      rw [hunit_val]; congr 1
      have htarget : ModelHypercomplex.basisVec (eIdx p) = binaryProd u₀ (eIdx p) :=
        ModelHypercomplex.basisVec_eq_binaryProd (lam := (1 : ℂ)) (hlam := one_pow 2)
          (sqSign := preMulticomplexSign ℂ a b) (eIdx p).1 (eIdx p) rfl
      rw [htarget, binaryProd_def, @list_ofFn_prod_eq_finset_prod _ cm, Fin.prod_univ_add]
      have hbin_e : ∀ k : Fin (a + b),
          (bin (a + b) (eIdx p) k).1 = (bin (0 + (a + b)) p ⟨k.1, by omega⟩).1 := fun k ↦ by
        simp [eIdx, bin_apply]
      simp_rw [hbin_e]; rfl

end Theorem18

end Papers.arxiv_2509_23369
