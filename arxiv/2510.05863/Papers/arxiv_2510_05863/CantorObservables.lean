module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Caravelli and Jean-Charles Delvenne, "Analog and Symbolic Computation through the
Koopman Framework", arXiv:2510.05863 (v1), https://arxiv.org/abs/2510.05863, J. Phys. Complex.
7 025012 (2026). Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_05863.KoopmanHaltingRE

import Mathlib.Data.List.GetD

/-!
# Effective Piecewise-Constant Observable Algebra on Cantor Space

This module constructs the canonical effective countable dense algebra of observables on binary
Cantor space $X = (\mathbb{N} \to \mathrm{Bool})$ from Sections 2.3, 3, and 4 of
Caravelli–Delvenne (`arXiv:2510.05863v1`):

1. **Gaussian rationals (`gaussRatToComplex`)**: represents $\mathbb{Q}[i]$ as `ℚ × ℚ`, proving
   injectivity, ring/module casting laws, `‖gaussRatToComplex z‖ ^ 2 = z.1 ^ 2 + z.2 ^ 2`, and
   computability of multiplication and squared norm.
2. **Binary prefix indexing (`wordPrefixIndex`, `prefixIndex`, `wordOfPrefixIndex`,
   `streamOfPrefixIndex`)**: big-endian depth-$\ell$ prefix index `< 2 ^ ℓ` with primitive-recursive
   right inverse `streamOfPrefixIndex` and cylinder characterizations.
3. **Effective piecewise-constant observables (`cantorObs`, `cantorEffectiveAlgebra`)**: codes
   depth-$\ell$ Gaussian-rational lookup tables into `ℕ` with computable `cantorObsDepth`,
   refinement evaluation `cantorObsEvalAtLevel`, zero/equality deciders `cantorObsIsZeroBool` and
   `cantorObsEqBool`, computable supremum norms into `cauchyRepReal`, norm density in
   $C(\mathbb{N} \to \mathrm{Bool}, \mathbb{C})$, word-cylinder indicator realization, and
   `cantorEffectiveAlgebra : EffectiveObservableAlgebra (ℕ → Bool)`.

## Main declarations

- `Papers.arxiv_2510_05863.gaussRatToComplex`,
  `Papers.arxiv_2510_05863.gaussRatToComplex_injective`,
  `Papers.arxiv_2510_05863.gaussRatMul`, `Papers.arxiv_2510_05863.gaussRatNormSq`.
- `Papers.arxiv_2510_05863.wordPrefixIndex`, `Papers.arxiv_2510_05863.prefixIndex`,
  `Papers.arxiv_2510_05863.prefixIndex_lt_two_pow`, `Papers.arxiv_2510_05863.prefixIndex_congr`,
  `Papers.arxiv_2510_05863.continuous_prefixIndex`, `Papers.arxiv_2510_05863.wordOfPrefixIndex`,
  `Papers.arxiv_2510_05863.streamOfPrefixIndex`,
  `Papers.arxiv_2510_05863.prefixIndex_streamOfPrefixIndex`,
  `Papers.arxiv_2510_05863.prefixIndex_eq_wordPrefixIndex_take`.
- `Papers.arxiv_2510_05863.encodeCantorObs`, `Papers.arxiv_2510_05863.cantorObsDepth`,
  `Papers.arxiv_2510_05863.cantorObsTable`, `Papers.arxiv_2510_05863.cantorObs`,
  `Papers.arxiv_2510_05863.cantorObsEvalAtLevel`,
  `Papers.arxiv_2510_05863.cantorObs_eq_evalAtLevel`,
  `Papers.arxiv_2510_05863.cantorObsIsZeroBool`, `Papers.arxiv_2510_05863.cantorObsEqBool`,
  `Papers.arxiv_2510_05863.gaussSmulCode`,
  `Papers.arxiv_2510_05863.exists_cantorObs_eq_clopenIndicator_wordCylinder`,
  `Papers.arxiv_2510_05863.cantorEffectiveAlgebra`.

## Source correspondence

- `main2.tex` (`arXiv:2510.05863v1`), Section 2.3, Section 3, and
  Section 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_05863

open scoped Topology BigOperators
open Computability Weihrauch Filter Set Function

/-! ### 1. Gaussian rationals `ℚ × ℚ` and complex embedding -/

section GaussianRationals

/-- Embeds a Gaussian rational $z = (a, b) \in \mathbb{Q} \times \mathbb{Q}$ into $\mathbb{C}$. -/
noncomputable def gaussRatToComplex (z : ℚ × ℚ) : ℂ :=
  ((z.1 : ℝ) : ℂ) + ((z.2 : ℝ) : ℂ) * Complex.I
theorem gaussRatToComplex_def (z : ℚ × ℚ) :
    gaussRatToComplex z = ((z.1 : ℝ) : ℂ) + ((z.2 : ℝ) : ℂ) * Complex.I := by rfl
@[simp, grind =] theorem gaussRatToComplex_re (z : ℚ × ℚ) :
    (gaussRatToComplex z).re = (z.1 : ℝ) := by simp [gaussRatToComplex]
@[simp, grind =] theorem gaussRatToComplex_im (z : ℚ × ℚ) :
    (gaussRatToComplex z).im = (z.2 : ℝ) := by simp [gaussRatToComplex]

/-- The embedding `gaussRatToComplex : ℚ × ℚ → ℂ` is injective. -/
theorem gaussRatToComplex_injective : Injective gaussRatToComplex := fun _ _ h ↦ by
  rw [Complex.ext_iff, gaussRatToComplex_re, gaussRatToComplex_re,
    gaussRatToComplex_im, gaussRatToComplex_im] at h
  exact Prod.ext (Rat.cast_injective h.1) (Rat.cast_injective h.2)
@[simp, grind =] theorem gaussRatToComplex_eq_iff {z w : ℚ × ℚ} :
    gaussRatToComplex z = gaussRatToComplex w ↔ z = w := gaussRatToComplex_injective.eq_iff
@[simp, grind =] theorem gaussRatToComplex_zero : gaussRatToComplex 0 = 0 := by
  simp [gaussRatToComplex]
@[simp, grind =] theorem gaussRatToComplex_one_zero : gaussRatToComplex (1, 0) = 1 := by
  simp [gaussRatToComplex]
@[simp, grind =] theorem gaussRatToComplex_zero_one : gaussRatToComplex (0, 1) = Complex.I := by
  simp [gaussRatToComplex]
@[simp, grind =] theorem gaussRatToComplex_add (z w : ℚ × ℚ) :
    gaussRatToComplex (z + w) = gaussRatToComplex z + gaussRatToComplex w := by
  simp only [gaussRatToComplex, Prod.fst_add, Prod.snd_add, Rat.cast_add, Complex.ofReal_add]; ring
@[simp, grind =] theorem gaussRatToComplex_neg (z : ℚ × ℚ) :
    gaussRatToComplex (-z) = -gaussRatToComplex z := by
  simp only [gaussRatToComplex, Prod.fst_neg, Prod.snd_neg, Rat.cast_neg, Complex.ofReal_neg]; ring
@[simp, grind =] theorem gaussRatToComplex_sub (z w : ℚ × ℚ) :
    gaussRatToComplex (z - w) = gaussRatToComplex z - gaussRatToComplex w := by
  simp only [gaussRatToComplex, Prod.fst_sub, Prod.snd_sub, Rat.cast_sub, Complex.ofReal_sub]; ring
@[simp, grind =] theorem gaussRatToComplex_smul (q : ℚ) (z : ℚ × ℚ) :
    gaussRatToComplex (q • z) = ((q : ℝ) : ℂ) • gaussRatToComplex z := by
  simp only [gaussRatToComplex, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Rat.cast_mul,
    Complex.ofReal_mul]; ring

/-- Gaussian-rational product $(a_1, b_1)(a_2, b_2) = (a_1 a_2 - b_1 b_2, a_1 b_2 + b_1 a_2)$. -/
def gaussRatMul (z w : ℚ × ℚ) : ℚ × ℚ := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
theorem gaussRatMul_def (z w : ℚ × ℚ) :
    gaussRatMul z w = (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1) := by rfl
@[simp, grind =] theorem gaussRatMul_zero_right (z : ℚ × ℚ) : gaussRatMul z 0 = 0 := by
  ext <;> simp [gaussRatMul]
@[simp, grind =] theorem gaussRatMul_zero_left (z : ℚ × ℚ) : gaussRatMul 0 z = 0 := by
  ext <;> simp [gaussRatMul]
@[simp, grind =] theorem gaussRatToComplex_mul (z w : ℚ × ℚ) :
    gaussRatToComplex (gaussRatMul z w) = gaussRatToComplex z * gaussRatToComplex w := by
  apply Complex.ext <;> simp [gaussRatMul, gaussRatToComplex]

/-- Squared Euclidean norm $a^2 + b^2 \in \mathbb{Q}$ of a Gaussian rational $z = (a, b)$. -/
def gaussRatNormSq (z : ℚ × ℚ) : ℚ := z.1 ^ 2 + z.2 ^ 2
theorem gaussRatNormSq_def (z : ℚ × ℚ) : gaussRatNormSq z = z.1 ^ 2 + z.2 ^ 2 := by rfl

/-- The squared norm of any Gaussian rational is nonnegative. -/
theorem gaussRatNormSq_nonneg (z : ℚ × ℚ) : 0 ≤ gaussRatNormSq z := by
  rw [gaussRatNormSq_def]; positivity
@[simp, grind =] theorem norm_sq_gaussRatToComplex (z : ℚ × ℚ) :
    ‖gaussRatToComplex z‖ ^ 2 = (gaussRatNormSq z : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, gaussRatToComplex_re,
    gaussRatToComplex_im, gaussRatNormSq_def]; push_cast; ring

/-- The complex norm of `gaussRatToComplex z` equals $\sqrt{z_1^2 + z_2^2}$. -/
theorem norm_gaussRatToComplex (z : ℚ × ℚ) :
    ‖gaussRatToComplex z‖ = Real.sqrt (gaussRatNormSq z : ℝ) := by
  rw [← norm_sq_gaussRatToComplex, Real.sqrt_sq (norm_nonneg _)]

private lemma computable_gaussRatAdd : Computable₂ ((· + ·) : (ℚ × ℚ) → (ℚ × ℚ) → ℚ × ℚ) :=
  Computable₂.mk ((Computable.pair
    (computable_rat_add.comp (Computable.fst.comp Computable.fst)
      (Computable.fst.comp Computable.snd))
    (computable_rat_add.comp (Computable.snd.comp Computable.fst)
      (Computable.snd.comp Computable.snd))).of_eq fun _ ↦ rfl)

/-- Multiplication `gaussRatMul` on `ℚ × ℚ` is computable. -/
theorem computable_gaussRatMul : Computable₂ gaussRatMul := by
  have hz1 := Computable.fst.comp (@Computable.fst (ℚ × ℚ) (ℚ × ℚ) _ _)
  have hz2 := Computable.snd.comp (@Computable.fst (ℚ × ℚ) (ℚ × ℚ) _ _)
  have hw1 := Computable.fst.comp (@Computable.snd (ℚ × ℚ) (ℚ × ℚ) _ _)
  have hw2 := Computable.snd.comp (@Computable.snd (ℚ × ℚ) (ℚ × ℚ) _ _)
  exact Computable₂.mk ((Computable.pair
    (computable_rat_sub.comp (computable_rat_mul.comp hz1 hw1) (computable_rat_mul.comp hz2 hw2))
    (computable_rat_add.comp (computable_rat_mul.comp hz1 hw2)
      (computable_rat_mul.comp hz2 hw1))).of_eq fun _ ↦ rfl)

/-- Squared-norm evaluation `gaussRatNormSq` on `ℚ × ℚ` is computable. -/
theorem computable_gaussRatNormSq : Computable gaussRatNormSq :=
  (computable_rat_add.comp (computable_rat_pow.comp Computable.fst (Computable.const 2))
    (computable_rat_pow.comp Computable.snd (Computable.const 2))).of_eq fun _ ↦ rfl

end GaussianRationals

/-! ### 2. Binary prefix indexing on Cantor space `ℕ → Bool` -/

section PrefixIndexing

private lemma primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

/-- Big-endian binary natural-number index of a finite binary word `w : List Bool`. -/
def wordPrefixIndex (w : List Bool) : ℕ :=
  w.foldl (fun acc b ↦ 2 * acc + bif b then 1 else 0) 0
theorem wordPrefixIndex_def (w : List Bool) :
    wordPrefixIndex w = w.foldl (fun acc b ↦ 2 * acc + bif b then 1 else 0) 0 := by rfl
@[simp, grind =] theorem wordPrefixIndex_nil : wordPrefixIndex [] = 0 := by rfl
@[simp, grind =] theorem wordPrefixIndex_append_singleton (w : List Bool) (b : Bool) :
    wordPrefixIndex (w ++ [b]) = 2 * wordPrefixIndex w + bif b then 1 else 0 := by
  simp [wordPrefixIndex]

/-- For every binary word $w$, `wordPrefixIndex w < 2 ^ w.length`. -/
theorem wordPrefixIndex_lt_two_pow (w : List Bool) : wordPrefixIndex w < 2 ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u b ih =>
    rw [wordPrefixIndex_append_singleton, List.length_append, List.length_singleton, pow_succ']
    cases b <;> simp <;> omega

/-- `wordPrefixIndex : List Bool → ℕ` is primitive recursive. -/
theorem primrec_wordPrefixIndex : Primrec wordPrefixIndex := by
  have hbit : Primrec fun p : List Bool × (ℕ × Bool) ↦ bif p.2.2 then 1 else 0 :=
    Primrec.cond (Primrec.snd.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0)
  exact (Primrec.list_foldl Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.nat_double.comp (Primrec.fst.comp Primrec.snd)) hbit).to₂).of_eq
    fun _ ↦ rfl

/-- Big-endian binary natural-number index of the length-$\ell$ prefix of `x : ℕ → Bool`. -/
def prefixIndex (ℓ : ℕ) (x : ℕ → Bool) : ℕ :=
  (List.ofFn fun i : Fin ℓ ↦ x i).foldl (fun acc b ↦ 2 * acc + bif b then 1 else 0) 0
theorem prefixIndex_def (ℓ : ℕ) (x : ℕ → Bool) :
    prefixIndex ℓ x =
      (List.ofFn fun i : Fin ℓ ↦ x i).foldl (fun acc b ↦ 2 * acc + bif b then 1 else 0) 0 := by rfl

/-- `prefixIndex ℓ x` coincides with `wordPrefixIndex` applied to `prefixWord x ℓ`. -/
theorem prefixIndex_eq_wordPrefixIndex (ℓ : ℕ) (x : ℕ → Bool) :
    prefixIndex ℓ x = wordPrefixIndex (prefixWord x ℓ) := by
  rw [prefixIndex_def, prefixWord_def, wordPrefixIndex_def]
@[simp, grind =] theorem prefixIndex_zero (x : ℕ → Bool) : prefixIndex 0 x = 0 := by rfl
@[simp, grind =] theorem prefixIndex_succ (ℓ : ℕ) (x : ℕ → Bool) :
    prefixIndex (ℓ + 1) x = 2 * prefixIndex ℓ x + bif x ℓ then 1 else 0 := by
  rw [prefixIndex_eq_wordPrefixIndex, prefixWord_succ, wordPrefixIndex_append_singleton,
    ← prefixIndex_eq_wordPrefixIndex]

/-- Every stream prefix index at depth $\ell$ satisfies `prefixIndex ℓ x < 2 ^ ℓ`. -/
theorem prefixIndex_lt_two_pow (ℓ : ℕ) (x : ℕ → Bool) : prefixIndex ℓ x < 2 ^ ℓ := by
  simpa [prefixIndex_eq_wordPrefixIndex] using wordPrefixIndex_lt_two_pow (prefixWord x ℓ)

/-- `prefixIndex ℓ x` depends only on the coordinates $i < \ell$ of $x$. -/
theorem prefixIndex_congr {ℓ : ℕ} {x y : ℕ → Bool} (h : ∀ i < ℓ, x i = y i) :
    prefixIndex ℓ x = prefixIndex ℓ y := by
  rw [prefixIndex_eq_wordPrefixIndex, prefixIndex_eq_wordPrefixIndex]
  exact congrArg wordPrefixIndex (List.ext_getElem (by simp) fun i hi _ ↦ by
    rw [getElem_prefixWord, getElem_prefixWord, h i (by simpa using hi)])

/-- For every depth $\ell$, `prefixIndex ℓ : (ℕ → Bool) → ℕ` is continuous into discrete `ℕ`. -/
theorem continuous_prefixIndex (ℓ : ℕ) : Continuous (prefixIndex ℓ) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [(PiNat.isOpen_cylinder (fun _ ↦ Bool) x ℓ).mem_nhds
    (PiNat.self_mem_cylinder x ℓ)] with y hy
  exact (prefixIndex_congr (PiNat.mem_cylinder_iff.mp hy)).symm

/-- For any word $u$, depth $\ell \le |u|$, and $y \in \mathrm{wordCylinder}\,u$, `prefixIndex ℓ y`
equals `wordPrefixIndex (u.take ℓ)`. -/
theorem prefixIndex_eq_wordPrefixIndex_take {u : List Bool} {ℓ : ℕ} (hℓ : ℓ ≤ u.length)
    {y : ℕ → Bool} (hy : y ∈ PiNat.wordCylinder u) :
    prefixIndex ℓ y = wordPrefixIndex (u.take ℓ) := by
  rw [prefixIndex_eq_wordPrefixIndex]
  exact congrArg wordPrefixIndex (List.ext_getElem (by simp [hℓ]) fun i hi _ ↦ by
    rw [getElem_prefixWord, List.getElem_take]
    exact PiNat.mem_wordCylinder_iff.mp hy i (lt_of_lt_of_le (by simpa using hi) hℓ))

/-- Canonical binary word of length $\ell$ decoding a prefix index $j$ in big-endian order. -/
def wordOfPrefixIndex : ℕ → ℕ → List Bool
  | 0, _ => []
  | ℓ + 1, j => wordOfPrefixIndex ℓ (j / 2) ++ [decide (j % 2 = 1)]
@[simp, grind =] theorem wordOfPrefixIndex_zero (j : ℕ) : wordOfPrefixIndex 0 j = [] := by rfl
@[simp, grind =] theorem wordOfPrefixIndex_succ (ℓ j : ℕ) :
    wordOfPrefixIndex (ℓ + 1) j = wordOfPrefixIndex ℓ (j / 2) ++ [decide (j % 2 = 1)] := by rfl
@[simp, grind =] theorem length_wordOfPrefixIndex (ℓ j : ℕ) :
    (wordOfPrefixIndex ℓ j).length = ℓ := by
  induction ℓ generalizing j with | zero => rfl | succ ℓ ih => simp [ih]

/-- Right-inverse law on words: for $j < 2^\ell$, `wordPrefixIndex (wordOfPrefixIndex ℓ j) = j`. -/
theorem wordPrefixIndex_wordOfPrefixIndex {ℓ j : ℕ} (hj : j < 2 ^ ℓ) :
    wordPrefixIndex (wordOfPrefixIndex ℓ j) = j := by
  induction ℓ generalizing j with
  | zero => simp at hj; simp [hj]
  | succ ℓ ih =>
    rw [pow_succ] at hj
    rw [wordOfPrefixIndex_succ, wordPrefixIndex_append_singleton, ih (by omega)]
    rcases Nat.mod_two_eq_zero_or_one j with hm | hm <;> simp [hm] <;> omega

/-- Left-inverse law on words: `wordOfPrefixIndex w.length (wordPrefixIndex w) = w`. -/
theorem wordOfPrefixIndex_wordPrefixIndex (w : List Bool) :
    wordOfPrefixIndex w.length (wordPrefixIndex w) = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u b ih =>
    rw [List.length_append, List.length_singleton, wordPrefixIndex_append_singleton,
      wordOfPrefixIndex_succ]
    cases b
    · simp [Nat.mul_mod_right, ih]
    · simp [show (2 * wordPrefixIndex u + 1) / 2 = wordPrefixIndex u by omega,
        show (2 * wordPrefixIndex u + 1) % 2 = 1 by omega, ih]

/-- Two binary words of equal length have equal `wordPrefixIndex` if and only if they are equal. -/
theorem wordPrefixIndex_eq_iff_of_length_eq {u v : List Bool} (hlen : u.length = v.length) :
    wordPrefixIndex u = wordPrefixIndex v ↔ u = v :=
  ⟨fun h ↦ by rw [← wordOfPrefixIndex_wordPrefixIndex u,
    ← wordOfPrefixIndex_wordPrefixIndex v, hlen, h], fun h ↦ h ▸ rfl⟩

/-- Explicit coordinate formula for `wordOfPrefixIndex ℓ j` at $i < \ell$. -/
theorem getElem_wordOfPrefixIndex (ℓ j i : ℕ) (hi : i < (wordOfPrefixIndex ℓ j).length) :
    (wordOfPrefixIndex ℓ j)[i] = decide ((j / 2 ^ (ℓ - 1 - i)) % 2 = 1) := by
  induction ℓ generalizing j with
  | zero => simp at hi
  | succ ℓ ih =>
    have hi' : i < ℓ + 1 := by simpa using hi
    simp only [wordOfPrefixIndex_succ]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi') with hlt | rfl
    · have hlt_len : i < (wordOfPrefixIndex ℓ (j / 2)).length := by simpa using hlt
      rw [List.getElem_append_left hlt_len, ih (j / 2) hlt_len,
        show ℓ + 1 - 1 - i = (ℓ - 1 - i) + 1 by omega, pow_succ', ← Nat.div_div_eq_div_mul]
    · simp [List.getElem_append_right]

/-- Stream in `ℕ → Bool` realizing prefix index $j < 2^\ell$ below $\ell$ and `false` above. -/
def streamOfPrefixIndex (ℓ j i : ℕ) : Bool :=
  if i < ℓ then decide ((j / 2 ^ (ℓ - 1 - i)) % 2 = 1) else false
theorem streamOfPrefixIndex_def (ℓ j i : ℕ) :
    streamOfPrefixIndex ℓ j i =
      if i < ℓ then decide ((j / 2 ^ (ℓ - 1 - i)) % 2 = 1) else false := by rfl

/-- The coordinates $((\ell, j), i) \mapsto \mathrm{streamOfPrefixIndex}\,\ell\,j\,i$ are primitive
recursive. -/
theorem primrec_streamOfPrefixIndex :
    Primrec fun p : (ℕ × ℕ) × ℕ ↦ streamOfPrefixIndex p.1.1 p.1.2 p.2 := by
  have hℓ : Primrec fun p : (ℕ × ℕ) × ℕ ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hpow := primrec_nat_pow.comp (Primrec.const 2)
    (Primrec.nat_sub.comp (Primrec.pred.comp hℓ) Primrec.snd)
  have hbit := Primrec.eq.decide.comp (Primrec.nat_mod.comp
    (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst) hpow) (Primrec.const 2)) (Primrec.const 1)
  exact (Primrec.ite (Primrec.nat_lt.comp Primrec.snd hℓ) hbit
    (Primrec.const false)).of_eq fun _ ↦ rfl

/-- `wordOfPrefixIndex : ℕ → ℕ → List Bool` is binary primitive recursive. -/
theorem primrec_wordOfPrefixIndex : Primrec₂ wordOfPrefixIndex := by
  refine Primrec₂.mk ((Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    primrec_streamOfPrefixIndex.to₂).of_eq fun ⟨ℓ, j⟩ ↦ ?_)
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp [getElem_wordOfPrefixIndex ℓ j i hi₂, streamOfPrefixIndex_def, show i < ℓ by simpa using hi₁]

@[simp, grind =] theorem prefixWord_streamOfPrefixIndex (ℓ j : ℕ) :
    prefixWord (streamOfPrefixIndex ℓ j) ℓ = wordOfPrefixIndex ℓ j := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp [getElem_wordOfPrefixIndex ℓ j i hi₂, streamOfPrefixIndex_def, show i < ℓ by simpa using hi₁]

/-- Right-inverse law: for $j < 2^\ell$, `prefixIndex ℓ (streamOfPrefixIndex ℓ j) = j`. -/
@[simp, grind =] theorem prefixIndex_streamOfPrefixIndex {ℓ j : ℕ} (hj : j < 2 ^ ℓ) :
    prefixIndex ℓ (streamOfPrefixIndex ℓ j) = j := by
  rw [prefixIndex_eq_wordPrefixIndex, prefixWord_streamOfPrefixIndex]
  exact wordPrefixIndex_wordOfPrefixIndex hj

/-- Stream $x$ agrees with `streamOfPrefixIndex ℓ (prefixIndex ℓ x)` on coordinates $i < \ell$. -/
theorem eq_streamOfPrefixIndex_of_lt {ℓ : ℕ} (x : ℕ → Bool) {i : ℕ} (hi : i < ℓ) :
    streamOfPrefixIndex ℓ (prefixIndex ℓ x) i = x i := by
  have hword : prefixWord (streamOfPrefixIndex ℓ (prefixIndex ℓ x)) ℓ = prefixWord x ℓ := by
    rw [prefixWord_streamOfPrefixIndex, prefixIndex_eq_wordPrefixIndex]
    simpa using wordOfPrefixIndex_wordPrefixIndex (prefixWord x ℓ)
  have hget := congrArg (fun w : List Bool ↦ w[i]?) hword
  rw [List.getElem?_eq_getElem (by simpa using hi),
    List.getElem?_eq_getElem (by simpa using hi), getElem_prefixWord, getElem_prefixWord] at hget
  exact Option.some.inj hget

/-- Membership in `PiNat.wordCylinder u` is equivalent to matching `wordPrefixIndex u` at $|u|$. -/
theorem mem_wordCylinder_iff_prefixIndex_eq {u : List Bool} {y : ℕ → Bool} :
    y ∈ PiNat.wordCylinder u ↔ prefixIndex u.length y = wordPrefixIndex u := by
  refine ⟨fun hy ↦ by simpa using prefixIndex_eq_wordPrefixIndex_take le_rfl hy, fun heq ↦ ?_⟩
  rw [prefixIndex_eq_wordPrefixIndex] at heq
  have hw : prefixWord y u.length = u := (wordPrefixIndex_eq_iff_of_length_eq (by simp)).mp heq
  exact mem_wordCylinder_iff_isPrefix_prefixWord.mpr (by rw [hw])

end PrefixIndexing

/-! ### 3. Piecewise-constant Gaussian-rational observables on Cantor space -/

section CantorObservables

/-- Decodes the Gaussian-rational lookup table of the $k$-th Cantor observable `cantorObs k`. -/
def cantorObsTable (k : ℕ) : List (ℚ × ℚ) :=
  (@Encodable.decode (List (ℚ × ℚ)) Primcodable.toEncodable k.unpair.2).getD []
theorem cantorObsTable_def (k : ℕ) :
    cantorObsTable k =
      (@Encodable.decode (List (ℚ × ℚ)) Primcodable.toEncodable k.unpair.2).getD [] := by rfl

/-- `cantorObsTable : ℕ → List (ℚ × ℚ)` is primitive recursive. -/
theorem primrec_cantorObsTable : Primrec cantorObsTable :=
  (Primrec.option_getD.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair))
    (Primrec.const ([] : List (ℚ × ℚ)))).of_eq fun _ ↦ rfl

/-- Encodes a depth $\ell \in \mathbb{N}$ and lookup table `tab : List (ℚ × ℚ)` into `ℕ`. -/
def encodeCantorObs (ℓ : ℕ) (tab : List (ℚ × ℚ)) : ℕ :=
  Nat.pair ℓ (@Encodable.encode (List (ℚ × ℚ)) Primcodable.toEncodable tab)
theorem encodeCantorObs_def (ℓ : ℕ) (tab : List (ℚ × ℚ)) :
    encodeCantorObs ℓ tab =
      Nat.pair ℓ (@Encodable.encode (List (ℚ × ℚ)) Primcodable.toEncodable tab) := by rfl

/-- Encoding `(ℓ, tab)` via `encodeCantorObs` is binary primitive recursive. -/
theorem primrec_encodeCantorObs : Primrec₂ encodeCantorObs :=
  (Primrec₂.natPair.comp Primrec.fst (Primrec.encode.comp Primrec.snd)).to₂.of_eq fun _ _ ↦ rfl

/-- Encoding `(ℓ, tab)` via `encodeCantorObs` is computable. -/
theorem computable_encodeCantorObs : Computable₂ encodeCantorObs := primrec_encodeCantorObs.to_comp
@[simp, grind =] theorem cantorObsTable_encodeCantorObs (ℓ : ℕ) (tab : List (ℚ × ℚ)) :
    cantorObsTable (encodeCantorObs ℓ tab) = tab := by simp [cantorObsTable, encodeCantorObs]

/-- Coordinate depth $\ell$ of the $k$-th piecewise-constant Cantor observable `cantorObs k`. -/
def cantorObsDepth (k : ℕ) : ℕ := k.unpair.1
theorem cantorObsDepth_def (k : ℕ) : cantorObsDepth k = k.unpair.1 := by rfl
@[simp, grind =] theorem cantorObsDepth_encodeCantorObs (ℓ : ℕ) (tab : List (ℚ × ℚ)) :
    cantorObsDepth (encodeCantorObs ℓ tab) = ℓ := by simp [cantorObsDepth, encodeCantorObs]

/-- `cantorObsDepth : ℕ → ℕ` is primitive recursive. -/
theorem primrec_cantorObsDepth : Primrec cantorObsDepth :=
  (Primrec.fst.comp Primrec.unpair).of_eq fun _ ↦ rfl

/-- `cantorObsDepth : ℕ → ℕ` is computable. -/
theorem computable_cantorObsDepth : Computable cantorObsDepth := primrec_cantorObsDepth.to_comp

/-- The $k$-th Gaussian-rational piecewise-constant continuous observable in
$C(\mathbb{N} \to \mathrm{Bool}, \mathbb{C})$. -/
noncomputable def cantorObs (k : ℕ) : C(ℕ → Bool, ℂ) where
  toFun x := gaussRatToComplex ((cantorObsTable k).getD (prefixIndex (cantorObsDepth k) x) 0)
  continuous_toFun :=
    (continuous_of_discreteTopology
      (f := fun j : ℕ ↦ gaussRatToComplex ((cantorObsTable k).getD j 0))).comp
      (continuous_prefixIndex (cantorObsDepth k))
theorem cantorObs_apply_def (k : ℕ) (x : ℕ → Bool) :
    cantorObs k x =
      gaussRatToComplex ((cantorObsTable k).getD (prefixIndex (cantorObsDepth k) x) 0) := by rfl
@[simp, grind =] theorem cantorObs_encodeCantorObs_apply (ℓ : ℕ) (tab : List (ℚ × ℚ))
    (x : ℕ → Bool) :
    cantorObs (encodeCantorObs ℓ tab) x = gaussRatToComplex (tab.getD (prefixIndex ℓ x) 0) := by
  simp [cantorObs_apply_def]

/-- `cantorObs k` depends only on coordinates strictly below `cantorObsDepth k`. -/
theorem cantorObs_congr_of_lt_depth (k : ℕ) {x y : ℕ → Bool}
    (h : ∀ i < cantorObsDepth k, x i = y i) : cantorObs k x = cantorObs k y := by
  rw [cantorObs_apply_def, cantorObs_apply_def, prefixIndex_congr h]

/-- Evaluates the Gaussian-rational value of `cantorObs k` on the $j$-th prefix cell at any
refinement depth $\ell \ge \mathrm{cantorObsDepth}\,k$. -/
def cantorObsEvalAtLevel (k ℓ j : ℕ) : ℚ × ℚ :=
  (cantorObsTable k).getD (wordPrefixIndex ((wordOfPrefixIndex ℓ j).take (cantorObsDepth k))) 0
theorem cantorObsEvalAtLevel_def (k ℓ j : ℕ) :
    cantorObsEvalAtLevel k ℓ j =
      (cantorObsTable k).getD
        (wordPrefixIndex ((wordOfPrefixIndex ℓ j).take (cantorObsDepth k))) 0 := by rfl

/-- `cantorObsEvalAtLevel` is primitive recursive in `(k, ℓ, j)`. -/
theorem primrec_cantorObsEvalAtLevel :
    Primrec fun p : (ℕ × ℕ) × ℕ ↦ cantorObsEvalAtLevel p.1.1 p.1.2 p.2 := by
  have hk : Primrec fun p : (ℕ × ℕ) × ℕ ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have htake := Primrec.list_take.comp (primrec_cantorObsDepth.comp hk)
    (primrec_wordOfPrefixIndex.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact ((Primrec.list_getD (0 : ℚ × ℚ)).comp (primrec_cantorObsTable.comp hk)
    (primrec_wordPrefixIndex.comp htake)).of_eq fun _ ↦ rfl

/-- `cantorObsEvalAtLevel` is computable in `(k, ℓ, j)`. -/
theorem computable_cantorObsEvalAtLevel :
    Computable fun p : (ℕ × ℕ) × ℕ ↦ cantorObsEvalAtLevel p.1.1 p.1.2 p.2 :=
  primrec_cantorObsEvalAtLevel.to_comp

/-- Whenever `cantorObsDepth k ≤ ℓ`, `cantorObs k x` equals `gaussRatToComplex` applied to
`cantorObsEvalAtLevel k ℓ (prefixIndex ℓ x)`. -/
theorem cantorObs_eq_evalAtLevel {k ℓ : ℕ} (hd : cantorObsDepth k ≤ ℓ) (x : ℕ → Bool) :
    cantorObs k x = gaussRatToComplex (cantorObsEvalAtLevel k ℓ (prefixIndex ℓ x)) := by
  have hw : wordOfPrefixIndex ℓ (prefixIndex ℓ x) = prefixWord x ℓ := by
    rw [prefixIndex_eq_wordPrefixIndex]
    simpa using wordOfPrefixIndex_wordPrefixIndex (prefixWord x ℓ)
  have htake : (prefixWord x ℓ).take (cantorObsDepth k) = prefixWord x (cantorObsDepth k) :=
    List.ext_getElem (by simp [hd]) fun i hi _ ↦ by simp
  rw [cantorObs_apply_def, cantorObsEvalAtLevel_def, hw, htake, ← prefixIndex_eq_wordPrefixIndex]

/-- Whenever `cantorObsDepth k ≤ ℓ` and `j < 2 ^ ℓ`, evaluating `cantorObs k` at
`streamOfPrefixIndex ℓ j` recovers `gaussRatToComplex (cantorObsEvalAtLevel k ℓ j)`. -/
theorem cantorObs_streamOfPrefixIndex {k ℓ j : ℕ} (hd : cantorObsDepth k ≤ ℓ) (hj : j < 2 ^ ℓ) :
    cantorObs k (streamOfPrefixIndex ℓ j) = gaussRatToComplex (cantorObsEvalAtLevel k ℓ j) := by
  rw [cantorObs_eq_evalAtLevel hd, prefixIndex_streamOfPrefixIndex hj]

private lemma primrec_list_all_id : Primrec (fun l : List Bool ↦ l.all id) := by
  refine (Primrec.list_foldr (α := List Bool) (β := Bool) (σ := Bool) Primrec.id
    (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun l ↦ ?_
  dsimp only [id_eq]; induction l with | nil => rfl | cons b l ih => simp [ih]

private lemma computable_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → β → Bool} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a ↦ (f a).all (g a) :=
  (primrec_list_all_id.to_comp.comp (Computable.list_map hf hg)).of_eq fun _ ↦ by
    simp [List.all_map]

private lemma primrec_maxCantorDepth :
    Primrec fun p : ℕ × ℕ ↦ max (cantorObsDepth p.1) (cantorObsDepth p.2) :=
  Primrec.nat_max.comp (primrec_cantorObsDepth.comp Primrec.fst)
    (primrec_cantorObsDepth.comp Primrec.snd)

private lemma primrec_evalPairAtMaxDepth :
    Primrec fun q : (ℕ × ℕ) × ℕ ↦
      let ℓ := max (cantorObsDepth q.1.1) (cantorObsDepth q.1.2)
      (cantorObsEvalAtLevel q.1.1 ℓ q.2, cantorObsEvalAtLevel q.1.2 ℓ q.2) := by
  have hℓ := primrec_maxCantorDepth.comp (@Primrec.fst (ℕ × ℕ) ℕ _ _)
  exact (Primrec.pair
    (primrec_cantorObsEvalAtLevel.comp
      (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) hℓ) Primrec.snd))
    (primrec_cantorObsEvalAtLevel.comp
      (Primrec.pair (Primrec.pair (Primrec.snd.comp Primrec.fst) hℓ) Primrec.snd))).of_eq
    fun _ ↦ rfl

/-- Boolean decision procedure testing whether `cantorObs k = 0`. -/
def cantorObsIsZeroBool (k : ℕ) : Bool :=
  (List.range (2 ^ cantorObsDepth k)).all fun j ↦
    decide (cantorObsEvalAtLevel k (cantorObsDepth k) j = 0)
theorem cantorObsIsZeroBool_def (k : ℕ) :
    cantorObsIsZeroBool k =
      (List.range (2 ^ cantorObsDepth k)).all fun j ↦
        decide (cantorObsEvalAtLevel k (cantorObsDepth k) j = 0) := by rfl

/-- `cantorObsIsZeroBool : ℕ → Bool` is computable. -/
theorem computable_cantorObsIsZeroBool : Computable cantorObsIsZeroBool := by
  have hrange := (Primrec.list_range.comp
    (primrec_nat_pow.comp (Primrec.const 2) primrec_cantorObsDepth)).to_comp
  have hev : Primrec fun p : ℕ × ℕ ↦ cantorObsEvalAtLevel p.1 (cantorObsDepth p.1) p.2 :=
    primrec_cantorObsEvalAtLevel.comp
      (Primrec.pair (Primrec.pair Primrec.fst (primrec_cantorObsDepth.comp Primrec.fst))
        Primrec.snd)
  exact (computable_list_all hrange
    (Primrec.eq.decide.comp hev (Primrec.const (0 : ℚ × ℚ))).to_comp.to₂).of_eq fun _ ↦ rfl

/-- `cantorObsIsZeroBool k = true` if and only if `cantorObs k = 0`. -/
@[simp, grind =] theorem cantorObsIsZeroBool_eq_true_iff {k : ℕ} :
    cantorObsIsZeroBool k = true ↔ cantorObs k = 0 := by
  rw [cantorObsIsZeroBool_def, List.all_eq_true]
  simp only [List.mem_range, decide_eq_true_eq]
  refine ⟨fun hall ↦ ContinuousMap.ext fun x ↦ ?_, fun hzero j hj ↦ ?_⟩
  · rw [cantorObs_eq_evalAtLevel le_rfl, hall _ (prefixIndex_lt_two_pow _ x),
      gaussRatToComplex_zero, ContinuousMap.zero_apply]
  · have hev := congrArg (fun f : C(ℕ → Bool, ℂ) ↦ f (streamOfPrefixIndex (cantorObsDepth k) j))
      hzero
    rwa [cantorObs_streamOfPrefixIndex le_rfl hj, ContinuousMap.zero_apply,
      ← gaussRatToComplex_zero, gaussRatToComplex_eq_iff] at hev

/-- Boolean decision procedure testing whether `cantorObs k₁ = cantorObs k₂`. -/
def cantorObsEqBool (k₁ k₂ : ℕ) : Bool :=
  let ℓ := max (cantorObsDepth k₁) (cantorObsDepth k₂)
  (List.range (2 ^ ℓ)).all fun j ↦
    decide (cantorObsEvalAtLevel k₁ ℓ j = cantorObsEvalAtLevel k₂ ℓ j)
theorem cantorObsEqBool_def (k₁ k₂ : ℕ) :
    cantorObsEqBool k₁ k₂ =
      let ℓ := max (cantorObsDepth k₁) (cantorObsDepth k₂)
      (List.range (2 ^ ℓ)).all fun j ↦
        decide (cantorObsEvalAtLevel k₁ ℓ j = cantorObsEvalAtLevel k₂ ℓ j) := by rfl

/-- `cantorObsEqBool : ℕ → ℕ → Bool` is binary computable. -/
theorem computable_cantorObsEqBool : Computable₂ cantorObsEqBool := by
  have hrange := (Primrec.list_range.comp
    (primrec_nat_pow.comp (Primrec.const 2) primrec_maxCantorDepth)).to_comp
  have htest := (Primrec.eq.decide.comp (Primrec.fst.comp primrec_evalPairAtMaxDepth)
    (Primrec.snd.comp primrec_evalPairAtMaxDepth)).to_comp.to₂
  exact Computable₂.mk ((computable_list_all hrange htest).of_eq fun _ ↦ rfl)

/-- `cantorObsEqBool k₁ k₂ = true` if and only if `cantorObs k₁ = cantorObs k₂`. -/
@[simp, grind =] theorem cantorObsEqBool_eq_true_iff {k₁ k₂ : ℕ} :
    cantorObsEqBool k₁ k₂ = true ↔ cantorObs k₁ = cantorObs k₂ := by
  rw [cantorObsEqBool_def, List.all_eq_true]
  set ℓ := max (cantorObsDepth k₁) (cantorObsDepth k₂)
  simp only [List.mem_range, decide_eq_true_eq]
  refine ⟨fun hall ↦ ContinuousMap.ext fun x ↦ ?_, fun heq j hj ↦ ?_⟩
  · rw [cantorObs_eq_evalAtLevel (le_max_left _ _), cantorObs_eq_evalAtLevel (le_max_right _ _),
      hall _ (prefixIndex_lt_two_pow ℓ x)]
  · have hev := congrArg (fun f : C(ℕ → Bool, ℂ) ↦ f (streamOfPrefixIndex ℓ j)) heq
    rwa [cantorObs_streamOfPrefixIndex (le_max_left _ _) hj,
      cantorObs_streamOfPrefixIndex (le_max_right _ _) hj, gaussRatToComplex_eq_iff] at hev

/-- Every clopen word-cylinder indicator `clopenIndicator (PiNat.isClopen_wordCylinder u)` lies in
`Set.range cantorObs`. -/
theorem exists_cantorObs_eq_clopenIndicator_wordCylinder (u : List Bool) :
    ∃ k : ℕ, cantorObs k = clopenIndicator (PiNat.isClopen_wordCylinder u) := by
  let tab : List (ℚ × ℚ) :=
    (List.range (2 ^ u.length)).map fun j ↦ if j = wordPrefixIndex u then (1, 0) else 0
  refine ⟨encodeCantorObs u.length tab, ContinuousMap.ext fun y ↦ ?_⟩
  have hj : prefixIndex u.length y < 2 ^ u.length := prefixIndex_lt_two_pow u.length y
  rw [cantorObs_encodeCantorObs_apply, List.getD_eq_getElem _ _ (by simpa [tab] using hj),
    List.getElem_map, List.getElem_range]
  by_cases hy : y ∈ PiNat.wordCylinder u
  · simp [mem_wordCylinder_iff_prefixIndex_eq.mp hy, clopenIndicator_of_mem _ hy]
  · simp [mt mem_wordCylinder_iff_prefixIndex_eq.mpr hy, clopenIndicator_of_notMem _ hy]

/-! ### 4. Effective algebra operations, norm computability, and density -/

/-- Canonical code for the zero observable in `cantorObs`. -/
def cantorZeroCode : ℕ := encodeCantorObs 0 []
theorem cantorZeroCode_def : cantorZeroCode = encodeCantorObs 0 [] := by rfl
@[simp, grind =] theorem cantorObs_cantorZeroCode : cantorObs cantorZeroCode = 0 := by
  ext x; simp [cantorZeroCode]

private def cantorBinOpCode (op : (ℚ × ℚ) → (ℚ × ℚ) → ℚ × ℚ) (k₁ k₂ : ℕ) : ℕ :=
  let ℓ := max (cantorObsDepth k₁) (cantorObsDepth k₂)
  encodeCantorObs ℓ ((List.range (2 ^ ℓ)).map fun j ↦
    op (cantorObsEvalAtLevel k₁ ℓ j) (cantorObsEvalAtLevel k₂ ℓ j))

private lemma computable_cantorBinOpCode {op : (ℚ × ℚ) → (ℚ × ℚ) → ℚ × ℚ}
    (hop : Computable₂ op) : Computable₂ (cantorBinOpCode op) := by
  have hrange := (Primrec.list_range.comp
    (primrec_nat_pow.comp (Primrec.const 2) primrec_maxCantorDepth)).to_comp
  have hcomb := (hop.comp (Computable.fst.comp primrec_evalPairAtMaxDepth.to_comp)
    (Computable.snd.comp primrec_evalPairAtMaxDepth.to_comp)).to₂
  exact Computable₂.mk ((computable_encodeCantorObs.comp primrec_maxCantorDepth.to_comp
    (Computable.list_map hrange hcomb)).of_eq fun _ ↦ rfl)

private lemma cantorObs_cantorBinOpCode_apply (op : (ℚ × ℚ) → (ℚ × ℚ) → ℚ × ℚ)
    (cOp : ℂ → ℂ → ℂ)
    (hop : ∀ z w, gaussRatToComplex (op z w) = cOp (gaussRatToComplex z) (gaussRatToComplex w))
    (k₁ k₂ : ℕ) (x : ℕ → Bool) :
    cantorObs (cantorBinOpCode op k₁ k₂) x = cOp (cantorObs k₁ x) (cantorObs k₂ x) := by
  set ℓ := max (cantorObsDepth k₁) (cantorObsDepth k₂)
  have hj : prefixIndex ℓ x < 2 ^ ℓ := prefixIndex_lt_two_pow ℓ x
  dsimp only [cantorBinOpCode]
  rw [cantorObs_encodeCantorObs_apply, List.getD_eq_getElem _ _ (by simpa using hj),
    List.getElem_map, List.getElem_range, hop,
    cantorObs_eq_evalAtLevel (le_max_left _ _), cantorObs_eq_evalAtLevel (le_max_right _ _)]

/-- Computable index addition for `cantorObs`. -/
def cantorAddCode (k₁ k₂ : ℕ) : ℕ := cantorBinOpCode (· + ·) k₁ k₂
theorem cantorAddCode_def (k₁ k₂ : ℕ) :
    cantorAddCode k₁ k₂ =
      let ℓ := max (cantorObsDepth k₁) (cantorObsDepth k₂)
      encodeCantorObs ℓ ((List.range (2 ^ ℓ)).map fun j ↦
        cantorObsEvalAtLevel k₁ ℓ j + cantorObsEvalAtLevel k₂ ℓ j) := by rfl

/-- `cantorAddCode` is binary computable. -/
theorem computable_cantorAddCode : Computable₂ cantorAddCode :=
  Computable₂.mk ((computable_cantorBinOpCode computable_gaussRatAdd).of_eq fun _ ↦ rfl)
@[simp, grind =] theorem cantorObs_cantorAddCode (k₁ k₂ : ℕ) :
    cantorObs (cantorAddCode k₁ k₂) = cantorObs k₁ + cantorObs k₂ :=
  ContinuousMap.ext (cantorObs_cantorBinOpCode_apply _ _ gaussRatToComplex_add k₁ k₂)

/-- Computable index operation for Gaussian-rational scalar multiplication on `cantorObs`. -/
def gaussSmulCode (z : ℚ × ℚ) (k : ℕ) : ℕ :=
  encodeCantorObs (cantorObsDepth k) ((cantorObsTable k).map (gaussRatMul z))
theorem gaussSmulCode_def (z : ℚ × ℚ) (k : ℕ) :
    gaussSmulCode z k =
      encodeCantorObs (cantorObsDepth k) ((cantorObsTable k).map (gaussRatMul z)) := by rfl

/-- `gaussSmulCode : (ℚ × ℚ) → ℕ → ℕ` is binary computable. -/
theorem computable_gaussSmulCode : Computable₂ gaussSmulCode := by
  have hmap := Computable.list_map (α := (ℚ × ℚ) × ℕ)
    (primrec_cantorObsTable.to_comp.comp Computable.snd)
    (computable_gaussRatMul.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂
  exact Computable₂.mk ((computable_encodeCantorObs.comp
    (computable_cantorObsDepth.comp Computable.snd) hmap).of_eq fun _ ↦ rfl)
@[simp, grind =] theorem cantorObs_gaussSmulCode (z : ℚ × ℚ) (k : ℕ) :
    cantorObs (gaussSmulCode z k) = gaussRatToComplex z • cantorObs k := by
  ext x
  rw [gaussSmulCode_def, cantorObs_encodeCantorObs_apply, ContinuousMap.smul_apply, smul_eq_mul,
    cantorObs_apply_def]
  set tab := cantorObsTable k
  set j := prefixIndex (cantorObsDepth k) x
  by_cases hj : j < tab.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
      List.getD_eq_getElem _ _ hj, gaussRatToComplex_mul]
  · have hge : tab.length ≤ j := not_lt.mp hj
    rw [List.getD_eq_default _ _ (by simpa using hge), List.getD_eq_default _ _ hge,
      gaussRatToComplex_zero, mul_zero]

/-- Computable index operation for real-rational scalar multiplication on `cantorObs`. -/
def cantorRatSmulCode (q : ℚ) (k : ℕ) : ℕ := gaussSmulCode (q, 0) k
theorem cantorRatSmulCode_def (q : ℚ) (k : ℕ) :
    cantorRatSmulCode q k = gaussSmulCode (q, 0) k := by rfl

/-- `cantorRatSmulCode : ℚ → ℕ → ℕ` is binary computable. -/
theorem computable_cantorRatSmulCode : Computable₂ cantorRatSmulCode :=
  Computable₂.mk ((computable_gaussSmulCode.comp
    (Computable.pair Computable.fst (Computable.const (0 : ℚ))) Computable.snd).of_eq fun _ ↦ rfl)
@[simp, grind =] theorem cantorObs_cantorRatSmulCode (q : ℚ) (k : ℕ) :
    cantorObs (cantorRatSmulCode q k) = ((q : ℝ) : ℂ) • cantorObs k := by
  rw [cantorRatSmulCode_def, cantorObs_gaussSmulCode,
    show gaussRatToComplex (q, 0) = ((q : ℝ) : ℂ) by simp [gaussRatToComplex]]

/-- Computable index multiplication for `cantorObs`. -/
def cantorMulCode (k₁ k₂ : ℕ) : ℕ := cantorBinOpCode gaussRatMul k₁ k₂
theorem cantorMulCode_def (k₁ k₂ : ℕ) :
    cantorMulCode k₁ k₂ =
      let ℓ := max (cantorObsDepth k₁) (cantorObsDepth k₂)
      encodeCantorObs ℓ ((List.range (2 ^ ℓ)).map fun j ↦
        gaussRatMul (cantorObsEvalAtLevel k₁ ℓ j) (cantorObsEvalAtLevel k₂ ℓ j)) := by rfl

/-- `cantorMulCode` is binary computable. -/
theorem computable_cantorMulCode : Computable₂ cantorMulCode :=
  Computable₂.mk ((computable_cantorBinOpCode computable_gaussRatMul).of_eq fun _ ↦ rfl)
@[simp, grind =] theorem cantorObs_cantorMulCode (k₁ k₂ : ℕ) :
    cantorObs (cantorMulCode k₁ k₂) = cantorObs k₁ * cantorObs k₂ :=
  ContinuousMap.ext (cantorObs_cantorBinOpCode_apply _ _ gaussRatToComplex_mul k₁ k₂)

/-- Maximum squared norm of `cantorObs k` across all prefix cells at depth `cantorObsDepth k`. -/
def cantorMaxNormSq (k : ℕ) : ℚ :=
  let ℓ := cantorObsDepth k
  (List.range (2 ^ ℓ)).foldl
    (fun acc j ↦ max acc (gaussRatNormSq (cantorObsEvalAtLevel k ℓ j))) 0
theorem cantorMaxNormSq_def (k : ℕ) :
    cantorMaxNormSq k =
      let ℓ := cantorObsDepth k
      (List.range (2 ^ ℓ)).foldl
        (fun acc j ↦ max acc (gaussRatNormSq (cantorObsEvalAtLevel k ℓ j))) 0 := by rfl

private lemma foldl_max_init_le (l : List ℕ) (f : ℕ → ℚ) (init : ℚ) :
    init ≤ l.foldl (fun acc j ↦ max acc (f j)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a l ih => exact (le_max_left init (f a)).trans (ih _)

private lemma le_foldl_max_of_mem {l : List ℕ} {f : ℕ → ℚ} {j : ℕ} (hj : j ∈ l) (init : ℚ) :
    f j ≤ l.foldl (fun acc i ↦ max acc (f i)) init := by
  induction l generalizing init with
  | nil => cases hj
  | cons a l ih =>
    rcases List.mem_cons.mp hj with rfl | hmem
    · exact (le_max_right init (f j)).trans (foldl_max_init_le l f _)
    · exact ih hmem _

private lemma foldl_max_eq_init_or_exists_mem (l : List ℕ) (f : ℕ → ℚ) (init : ℚ) :
    l.foldl (fun acc i ↦ max acc (f i)) init = init ∨
      ∃ j ∈ l, l.foldl (fun acc i ↦ max acc (f i)) init = f j := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    rcases ih (max init (f a)) with hinit | ⟨j, hj, heq⟩
    · rcases max_choice init (f a) with hmax | hmax
      · exact Or.inl (hinit.trans hmax)
      · exact Or.inr ⟨a, List.mem_cons_self, hinit.trans hmax⟩
    · exact Or.inr ⟨j, List.mem_cons_of_mem a hj, heq⟩

/-- `cantorMaxNormSq k` is nonnegative for every `k`. -/
theorem cantorMaxNormSq_nonneg (k : ℕ) : 0 ≤ cantorMaxNormSq k := foldl_max_init_le _ _ 0

/-- Exact supremum-norm identity `‖cantorObs k‖ = √(cantorMaxNormSq k)` in `ℝ`. -/
theorem norm_cantorObs_eq_sqrt (k : ℕ) :
    ‖cantorObs k‖ = Real.sqrt (cantorMaxNormSq k : ℝ) := by
  set ℓ := cantorObsDepth k
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le _ (Real.sqrt_nonneg _)]
    intro x
    rw [cantorObs_eq_evalAtLevel (le_refl ℓ), norm_gaussRatToComplex]
    exact Real.sqrt_le_sqrt
      (by exact_mod_cast le_foldl_max_of_mem (List.mem_range.mpr (prefixIndex_lt_two_pow ℓ x)) 0)
  · rcases foldl_max_eq_init_or_exists_mem (List.range (2 ^ ℓ))
      (fun j ↦ gaussRatNormSq (cantorObsEvalAtLevel k ℓ j)) 0 with h0 | ⟨j, hj, heq⟩
    · change (List.range (2 ^ ℓ)).foldl _ 0 = 0 at h0
      rw [cantorMaxNormSq_def, h0, Rat.cast_zero, Real.sqrt_zero]; exact norm_nonneg _
    · have hj_lt : j < 2 ^ ℓ := List.mem_range.mp hj
      rw [show Real.sqrt (cantorMaxNormSq k : ℝ) = ‖cantorObs k (streamOfPrefixIndex ℓ j)‖ by
        rw [cantorObs_streamOfPrefixIndex (le_refl ℓ) hj_lt, norm_gaussRatToComplex,
          cantorMaxNormSq_def, heq]]
      exact ContinuousMap.norm_coe_le_norm (cantorObs k) (streamOfPrefixIndex ℓ j)

private lemma computable_rat_max : Computable₂ (max : ℚ → ℚ → ℚ) := by
  obtain ⟨leB, hle_comp, hle_spec⟩ := ComputablePred.computable_iff.mp computablePred_rat_le
  refine Computable₂.mk ((Computable.cond hle_comp Computable.snd Computable.fst).of_eq fun p ↦ ?_)
  have hp : (p.1 ≤ p.2) = (leB p = true) := congrFun hle_spec p
  by_cases h : p.1 ≤ p.2
  · simp [show leB p = true from hp ▸ h, max_eq_right h]
  · simp [Bool.eq_false_iff.mpr fun ht ↦ h (hp.symm ▸ ht), max_eq_left (le_of_not_ge h)]

/-- `cantorMaxNormSq : ℕ → ℚ` is computable. -/
theorem computable_cantorMaxNormSq : Computable cantorMaxNormSq := by
  have hlen := (primrec_nat_pow.comp (Primrec.const 2) primrec_cantorObsDepth).to_comp
  have hval : Computable fun p : ℕ × (ℕ × ℚ) ↦
      gaussRatNormSq (cantorObsEvalAtLevel p.1 (cantorObsDepth p.1) p.2.1) :=
    computable_gaussRatNormSq.comp
      (primrec_cantorObsEvalAtLevel.comp
        (Primrec.pair (Primrec.pair Primrec.fst (primrec_cantorObsDepth.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd))).to_comp
  refine (Computable.nat_rec hlen (Computable.const (0 : ℚ))
    (computable_rat_max.comp (Computable.snd.comp Computable.snd) hval).to₂).of_eq fun k ↦ ?_
  dsimp only [cantorMaxNormSq]
  suffices ∀ n : ℕ,
      Nat.rec (motive := fun _ ↦ ℚ) (0 : ℚ)
        (fun j acc ↦ max acc (gaussRatNormSq (cantorObsEvalAtLevel k (cantorObsDepth k) j))) n =
      (List.range n).foldl
        (fun acc j ↦ max acc (gaussRatNormSq (cantorObsEvalAtLevel k (cantorObsDepth k) j))) 0
    from this _
  intro n; induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]

private lemma primrec_int_toNat : Primrec Int.toNat :=
  (Primrec.sumCasesOn primrec_intEquivNatSumNat Primrec.snd.to₂ (Primrec.const 0).to₂).of_eq
    fun z ↦ by cases z <;> rfl

private def ratSqrtApprox (S : ℚ) (m : ℕ) : ℚ :=
  ((Nat.sqrt ((S.num.toNat * 4 ^ m) / S.den) : ℕ) : ℚ) / (2 : ℚ) ^ m

private lemma computable_ratSqrtApprox : Computable₂ ratSqrtApprox := by
  have hsqrt : Computable fun p : ℚ × ℕ ↦ Nat.sqrt ((p.1.num.toNat * 4 ^ p.2) / p.1.den) :=
    Primrec.nat_sqrt.to_comp.comp (Primrec.nat_div.to_comp.comp
      (Primrec.nat_mul.to_comp.comp
        (primrec_int_toNat.to_comp.comp (computable_rat_num.comp Computable.fst))
        ((primrec_nat_pow.comp (Primrec.const 4) Primrec.snd).to_comp))
      (computable_rat_den.comp Computable.fst))
  exact Computable₂.mk ((computable_rat_div.comp (computable_rat_ofNat.comp hsqrt)
    (computable_rat_pow.comp (Computable.const (2 : ℚ)) Computable.snd)).of_eq fun _ ↦ rfl)

private lemma abs_sqrt_sub_ratSqrtApprox_le {S : ℚ} (hS : 0 ≤ S) (m : ℕ) :
    |Real.sqrt (S : ℝ) - (ratSqrtApprox S m : ℝ)| ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
  set A : ℕ := S.num.toNat * 4 ^ m
  set N : ℕ := A / S.den
  set M : ℕ := Nat.sqrt N
  have hden_pos : (0 : ℝ) < (S.den : ℝ) := by exact_mod_cast S.den_pos
  have htoNat_eq : (S.num.toNat : ℝ) = (S.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hS)
  have hA_eq : (A : ℝ) = (S : ℝ) * (S.den : ℝ) * (4 : ℝ) ^ m := by
    dsimp only [A]; rw [Nat.cast_mul, htoNat_eq, Nat.cast_pow, Nat.cast_ofNat, Rat.cast_def S,
      div_mul_cancel₀ _ hden_pos.ne']
  have hdiv_lo : (M * M) * S.den ≤ A :=
    (Nat.mul_le_mul_right S.den (Nat.sqrt_le N)).trans (Nat.div_mul_le_self A S.den)
  have hdiv_hi : A < ((M + 1) * (M + 1)) * S.den :=
    lt_of_lt_of_le (by
        have := Nat.div_add_mod A S.den; have := Nat.mod_lt A S.den_pos; dsimp only [N]; nlinarith)
      (Nat.mul_le_mul_right S.den (Nat.succ_le_of_lt (Nat.lt_succ_sqrt N)))
  have h4_eq : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
  have hlo : (M : ℝ) / (2 : ℝ) ^ m ≤ Real.sqrt (S : ℝ) := Real.le_sqrt_of_sq_le <| by
    have hcast : ((M : ℝ) * (M : ℝ)) * (S.den : ℝ) ≤ (S : ℝ) * (S.den : ℝ) * (4 : ℝ) ^ m := by
      rw [← hA_eq]; exact_mod_cast hdiv_lo
    rw [div_pow, ← h4_eq, div_le_iff₀ (by positivity)]; nlinarith
  have hhi : Real.sqrt (S : ℝ) ≤ ((M : ℝ) + 1) / (2 : ℝ) ^ m :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      have hcast : (S : ℝ) * (S.den : ℝ) * (4 : ℝ) ^ m ≤
          (((M : ℝ) + 1) * ((M : ℝ) + 1)) * (S.den : ℝ) := by
        rw [← hA_eq]; exact_mod_cast hdiv_hi.le
      rw [div_pow, ← h4_eq, le_div_iff₀ (by positivity)]; nlinarith⟩
  have happrox_cast : (ratSqrtApprox S m : ℝ) = (M : ℝ) / (2 : ℝ) ^ m := by
    dsimp only [ratSqrtApprox, M, N, A]; push_cast; rfl
  have hzpow : (1 : ℝ) / (2 : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℤ)) := by
    rw [zpow_neg, zpow_natCast, one_div]
  rw [happrox_cast, abs_le]
  exact ⟨by linarith [zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(m : ℤ))],
    by linarith [add_div (M : ℝ) 1 ((2 : ℝ) ^ m)]⟩

/-- The norm sequence `k ↦ ‖cantorObs k‖` is `(Representation.natRep, cauchyRepReal)`-computable. -/
theorem isComputableMap_norm_cantorObs :
    IsComputableMap Representation.natRep cauchyRepReal
      ((fun k : ℕ ↦ ‖cantorObs k‖) : ℕ →. ℝ) := by
  refine isComputableMap_nat_cauchyRepReal_iff.mpr
    ⟨fun k m ↦ ratSqrtApprox (cantorMaxNormSq k) m,
      (computable_ratSqrtApprox.comp (computable_cantorMaxNormSq.comp Computable.fst)
        Computable.snd).to₂, fun k m ↦ ?_⟩
  rw [norm_cantorObs_eq_sqrt k]
  exact abs_sqrt_sub_ratSqrtApprox_le (cantorMaxNormSq_nonneg k) m

/-- The family `Set.range cantorObs` is norm-dense in $C(\mathbb{N} \to \mathrm{Bool},
\mathbb{C})$. -/
theorem dense_range_cantorObs : Dense (Set.range cantorObs) := by
  rw [Metric.dense_iff]
  intro f ε hε
  have hex_mod : ∀ x : ℕ → Bool, ∃ r : ℕ, ∀ y ∈ PiNat.cylinder x r, ‖f y - f x‖ < ε / 6 :=
    fun x ↦ by
      have hx : x ∈ (f : (ℕ → Bool) → ℂ) ⁻¹' Metric.ball (f x) (ε / 6) :=
        Metric.mem_ball_self (by positivity)
      obtain ⟨U, ⟨z, r, rfl⟩, hxU, hUsub⟩ :=
        (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ ↦ Bool)).exists_subset_of_mem_open
          hx (Metric.isOpen_ball.preimage f.continuous)
      rw [← PiNat.mem_cylinder_iff_eq.mp hxU] at hUsub
      exact ⟨r, fun y hy ↦ by simpa [dist_eq_norm] using hUsub hy⟩
  choose r hr using hex_mod
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : ℕ → Bool ↦ PiNat.cylinder x (r x))
    (fun x ↦ PiNat.isOpen_cylinder (fun _ ↦ Bool) x (r x))
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, PiNat.self_mem_cylinder x (r x)⟩)
  let ℓ : ℕ := t.sup r
  have hosc : ∀ x y : ℕ → Bool, (∀ i < ℓ, x i = y i) → ‖f x - f y‖ ≤ ε / 3 := fun x y hxy ↦ by
    obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    have hyz : y ∈ PiNat.cylinder z (r z) := PiNat.mem_cylinder_iff.mpr fun i hi ↦
      (hxy i (lt_of_lt_of_le hi (Finset.le_sup hzt))).symm.trans
        (PiNat.mem_cylinder_iff.mp hxz i hi)
    have htri : ‖f x - f y‖ ≤ ‖f x - f z‖ + ‖f y - f z‖ := by
      rw [show f x - f y = (f x - f z) - (f y - f z) by ring]; exact norm_sub_le _ _
    linarith [hr z x hxz, hr z y hyz]
  have hex_rat : ∀ j : ℕ, ∃ z : ℚ × ℚ,
      ‖gaussRatToComplex z - f (streamOfPrefixIndex ℓ j)‖ ≤ ε / 3 := fun j ↦ by
    set w : ℂ := f (streamOfPrefixIndex ℓ j)
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show w.re < w.re + ε / 6 by linarith)
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show w.im < w.im + ε / 6 by linarith)
    refine ⟨(q₁, q₂), ?_⟩
    rw [show gaussRatToComplex (q₁, q₂) - w =
      (((q₁ : ℝ) - w.re : ℝ) : ℂ) + (((q₂ : ℝ) - w.im : ℝ) : ℂ) * Complex.I by
      apply Complex.ext <;> simp [gaussRatToComplex]]
    have hre : ‖(((q₁ : ℝ) - w.re : ℝ) : ℂ)‖ ≤ ε / 6 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have him : ‖(((q₂ : ℝ) - w.im : ℝ) : ℂ) * Complex.I‖ ≤ ε / 6 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact (norm_add_le _ _).trans (by linarith)
  choose z hz using hex_rat
  let k : ℕ := encodeCantorObs ℓ ((List.range (2 ^ ℓ)).map z)
  refine ⟨cantorObs k, ?_, k, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt (b := 2 * ε / 3) ?_ (by linarith)
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  set j := prefixIndex ℓ x
  have hj : j < 2 ^ ℓ := prefixIndex_lt_two_pow ℓ x
  have hev : cantorObs k x = gaussRatToComplex (z j) := by
    dsimp only [k]; rw [cantorObs_encodeCantorObs_apply,
      List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
  rw [ContinuousMap.sub_apply, hev]
  have htri : ‖gaussRatToComplex (z j) - f x‖ ≤
      ‖gaussRatToComplex (z j) - f (streamOfPrefixIndex ℓ j)‖ +
        ‖f (streamOfPrefixIndex ℓ j) - f x‖ := by
    rw [show gaussRatToComplex (z j) - f x =
      (gaussRatToComplex (z j) - f (streamOfPrefixIndex ℓ j)) +
        (f (streamOfPrefixIndex ℓ j) - f x) by ring]; exact norm_add_le _ _
  linarith [hz j, hosc (streamOfPrefixIndex ℓ j) x fun i hi ↦ eq_streamOfPrefixIndex_of_lt x hi]

/-- Canonical `EffectiveObservableAlgebra` on Cantor space `ℕ → Bool`. -/
noncomputable def cantorEffectiveAlgebra : EffectiveObservableAlgebra (ℕ → Bool) where
  obs := cantorObs
  dense_range := dense_range_cantorObs
  computable_norm := isComputableMap_norm_cantorObs
  zeroCode := cantorZeroCode
  obs_zeroCode := cantorObs_cantorZeroCode
  addCode := cantorAddCode
  computable_addCode := computable_cantorAddCode
  obs_addCode := cantorObs_cantorAddCode
  ratSmulCode := cantorRatSmulCode
  computable_ratSmulCode := computable_cantorRatSmulCode
  obs_ratSmulCode := cantorObs_cantorRatSmulCode
  mulCode := cantorMulCode
  computable_mulCode := computable_cantorMulCode
  obs_mulCode := cantorObs_cantorMulCode
@[simp, grind =] theorem cantorEffectiveAlgebra_obs :
    cantorEffectiveAlgebra.obs = cantorObs := by rfl

end CantorObservables

end Papers.arxiv_2510_05863
