module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Ernest Bognini, Hamdi Ammar, "A new
   factorization of the generalized period-doubling sequences through kernel words and gaps
   sequences", arXiv:2511.20881 (v1), https://arxiv.org/abs/2511.20881. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.RunLength
public import PaperLib.Computability.AutomaticSequence.PeriodDoubling
public import Papers.arxiv_2511_20881.WordGaps

/-!
# Generalized Period-Doubling Substitutions, Blocks, and Palindromic Prefixes

Foundational substitutions, infinite word, block decompositions, and palindromic prefixes for
K. Ernest Bognini and Hamdi Ammar, *A new factorization of the generalized period-doubling
sequences through kernel words and gaps sequences* (`arXiv:2511.20881v1`), Section 3
(lines 201–305, 314–333, and 340–348).

## Main declarations

- `pdLetter`, `genPeriodDoublingExchange`, `genPeriodDoublingMorphism`, `genPeriodDoublingSubst`,
  `genPeriodDoublingMirrorMorphism`, `genPeriodDoublingMirrorSubst`: modular alphabet cast, cyclic
  exchange map, and direct and mirror `2`-uniform substitutions.
- `genPeriodDoublingSeq`, `genPeriodDoublingSeq_eq_padicValNat`, `isAutomatic_genPeriodDoublingSeq`,
  `isUniformlyRecurrent_genPeriodDoublingSeq`, `isRecurrent_genPeriodDoublingSeq`: the infinite
  generalized period-doubling word and its `2`-adic valuation, automatic, and recurrence laws.
- `genPeriodDoublingBlock`, `genPeriodDoublingWord`, `genPeriodDoublingNum`,
  `genPeriodDoublingBlockNum`, `genPeriodDoublingPalPrefix`: iterated blocks, finite period-doubling
  words and lengths, palindromic prefixes, descending product decompositions, and order-`k`
  recurrences.

## Source correspondence

- Section 3 (lines 201–252, Remark 1): `pdLetter`, `genPeriodDoublingExchange`,
  `genPeriodDoublingMorphism`, `genPeriodDoublingSubst`, `genPeriodDoublingSubst_singleton`,
  `genPeriodDoublingMirrorMorphism`, `genPeriodDoublingMirrorSubst`,
  `genPeriodDoublingMirrorSubst_singleton_eq_reverse`, `genPeriodDoublingSeq`,
  `genPeriodDoublingSeq_two_eq_periodDoubling`, `val_genPeriodDoublingSeq_mod_dvd`,
  `val_genPeriodDoublingSeq_mod_two`, `val_genPeriodDoublingSeq_three_seven_mod_two_ne`,
  `exists_val_genPeriodDoublingSeq_mod_pred_ne`, `genPeriodDoublingBlock`,
  `genPeriodDoublingWord`.
- Lemma 1 (lines 253–262): `genPeriodDoublingWord_eq_descWordProd_append`,
  `genPeriodDoublingBlock_succ`, `genPeriodDoublingBlock_eq_piecewise` (with the trailing letter
  written $(n)$ in Lemma 1(1), line 256, denoting the modular alphabet symbol
  $\vartheta_n = n \bmod k$ made explicit in Lemma 2, line 326, represented by `pdLetter k n`).
- Proposition 1 (lines 289–291): `isFactorOfInf_genPeriodDoublingWord_append`.
- Eq. (1), Remark 2, and Lemma 2 (lines 314–333):
  `genPeriodDoublingPalPrefix`, `palindrome_genPeriodDoublingPalPrefix`,
  `genPeriodDoublingBlock_eq_palPrefix_append`, `genPeriodDoublingWord_eq_palPrefix_append`,
  `genPeriodDoublingPalPrefix_succ_eq_subst_append_zero`, `genPeriodDoublingPalPrefix_eq_infPrefix`,
  `genPeriodDoublingPalPrefix_succ_eq_descWordProd`.
- Section 3, Definition 1 (lines 340–348): `genPeriodDoublingNum`, `genPeriodDoublingWord_rec`,
  `genPeriodDoublingNum_rec`.
-/

public section

namespace Papers.arxiv_2511_20881

open List InfiniteWord TauCeti

/-! ### 1. Modular Alphabet Cast and Cyclic Exchange Map -/

section AlphabetAndExchange

/-- Modular alphabet cast `ϑ_n = n mod k` in `Fin k` for `k ≥ 1`. -/
def pdLetter (k : ℕ) [NeZero k] (n : ℕ) : Fin k := ⟨n % k, Nat.mod_lt n (NeZero.pos k)⟩

lemma pdLetter_def (k : ℕ) [NeZero k] (n : ℕ) :
    pdLetter k n = ⟨n % k, Nat.mod_lt n (NeZero.pos k)⟩ := by rfl

@[simp, grind =] lemma val_pdLetter (k : ℕ) [NeZero k] (n : ℕ) : (pdLetter k n).1 = n % k := by
  rfl

@[simp] lemma pdLetter_zero (k : ℕ) [NeZero k] : pdLetter k 0 = 0 := by ext; simp

lemma pdLetter_of_lt {k : ℕ} [NeZero k] {n : ℕ} (h : n < k) : pdLetter k n = ⟨n, h⟩ := by
  ext; simp [Nat.mod_eq_of_lt h]

@[simp] lemma pdLetter_val {k : ℕ} [NeZero k] (m : Fin k) : pdLetter k m.1 = m :=
  pdLetter_of_lt m.isLt

lemma pdLetter_add_right (k : ℕ) [NeZero k] (n : ℕ) : pdLetter k (n + k) = pdLetter k n := by
  ext; simp

lemma pdLetter_eq_zero_iff (k : ℕ) [NeZero k] (n : ℕ) : pdLetter k n = 0 ↔ k ∣ n := by
  rw [Fin.ext_iff, val_pdLetter, Fin.val_zero, Nat.dvd_iff_mod_eq_zero]

/-- For `0 < n < k`, the modular alphabet letter `pdLetter k n` is nonzero. -/
theorem pdLetter_ne_zero_of_pos_of_lt {k : ℕ} [NeZero k] {n : ℕ} (hpos : 0 < n) (hlt : n < k) :
    pdLetter k n ≠ 0 := by
  intro h; have hv := congrArg Fin.val h
  rw [val_pdLetter, Fin.val_zero, Nat.mod_eq_of_lt hlt] at hv; omega

/-- The cyclic exchange map `𝐄_k : Fin k → Fin k` sending `m` to `(m + 1) mod k`. -/
def genPeriodDoublingExchange {k : ℕ} (m : Fin k) : Fin k := ⟨(m.1 + 1) % k, Nat.mod_lt _ m.pos⟩

lemma genPeriodDoublingExchange_def {k : ℕ} (m : Fin k) :
    genPeriodDoublingExchange m = ⟨(m.1 + 1) % k, Nat.mod_lt _ m.pos⟩ := by rfl

@[simp, grind =] lemma val_genPeriodDoublingExchange {k : ℕ} (m : Fin k) :
    (genPeriodDoublingExchange m).1 = (m.1 + 1) % k := by rfl

lemma val_genPeriodDoublingExchange_eq_ite {k : ℕ} (m : Fin k) :
    (genPeriodDoublingExchange m).1 = if m.1 < k - 1 then m.1 + 1 else 0 := by
  have hm := m.isLt; rw [val_genPeriodDoublingExchange]; split_ifs with hlt
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show m.1 + 1 = k by omega, Nat.mod_self]

lemma genPeriodDoublingExchange_eq_dite {k : ℕ} [NeZero k] (m : Fin k) :
    genPeriodDoublingExchange m = if h : m.1 < k - 1 then ⟨m.1 + 1, by omega⟩ else 0 := by
  ext; rw [val_genPeriodDoublingExchange_eq_ite]; split_ifs <;> rfl

lemma genPeriodDoublingExchange_pdLetter (k : ℕ) [NeZero k] (n : ℕ) :
    genPeriodDoublingExchange (pdLetter k n) = pdLetter k (n + 1) := by ext; simp [Nat.add_mod]

/-- Injectivity of the cyclic exchange map `genPeriodDoublingExchange`. -/
theorem genPeriodDoublingExchange_injective {k : ℕ} :
    Function.Injective (@genPeriodDoublingExchange k) := fun m₁ m₂ h ↦ by
  have hv := congrArg Fin.val h
  rw [val_genPeriodDoublingExchange_eq_ite, val_genPeriodDoublingExchange_eq_ite] at hv
  have := m₁.isLt; have := m₂.isLt; ext; split_ifs at hv <;> omega

/-- Bijectivity of the cyclic exchange map `genPeriodDoublingExchange` on `Fin k`. -/
theorem genPeriodDoublingExchange_bijective {k : ℕ} :
    Function.Bijective (@genPeriodDoublingExchange k) :=
  Finite.injective_iff_bijective.mp genPeriodDoublingExchange_injective

/-- `genPeriodDoublingExchange` vanishes precisely at `pdLetter k (k - 1)`. -/
theorem genPeriodDoublingExchange_eq_zero_iff {k : ℕ} [NeZero k] (m : Fin k) :
    genPeriodDoublingExchange m = 0 ↔ m = pdLetter k (k - 1) := by
  have h0 : genPeriodDoublingExchange (pdLetter k (k - 1)) = 0 := by
    have := NeZero.pos k
    rw [genPeriodDoublingExchange_pdLetter, show k - 1 + 1 = k by omega]; ext; simp
  exact ⟨fun h ↦ genPeriodDoublingExchange_injective (h.trans h0.symm), fun h ↦ h ▸ h0⟩

end AlphabetAndExchange

/-! ### 2. Direct and Mirror `2`-Uniform Substitutions -/

section Substitutions

/-- The `2`-uniform generalized `k`-period-doubling morphism on `Fin k`, sending `m` to `0` on
digit `0` and `genPeriodDoublingExchange m` on digit `1`. -/
def genPeriodDoublingMorphism (k : ℕ) [NeZero k] : UniformMorphism 2 (Fin k) where
  block m d := if (d : ℕ) = 0 then 0 else genPeriodDoublingExchange m

lemma genPeriodDoublingMorphism_def (k : ℕ) [NeZero k] :
    genPeriodDoublingMorphism k =
      ⟨fun m d ↦ if (d : ℕ) = 0 then 0 else genPeriodDoublingExchange m⟩ := by rfl

@[simp, grind =] lemma genPeriodDoublingMorphism_block_zero (k : ℕ) [NeZero k] (m : Fin k) :
    (genPeriodDoublingMorphism k).block m 0 = 0 := by rfl

@[simp, grind =] lemma genPeriodDoublingMorphism_block_one (k : ℕ) [NeZero k] (m : Fin k) :
    (genPeriodDoublingMorphism k).block m 1 = genPeriodDoublingExchange m := by rfl

lemma wordBlock_genPeriodDoublingMorphism (k : ℕ) [NeZero k] (m : Fin k) :
    (genPeriodDoublingMorphism k).wordBlock m = [0, genPeriodDoublingExchange m] := by
  rw [UniformMorphism.wordBlock_def]; rfl

lemma isProlongable_genPeriodDoublingMorphism (k : ℕ) [NeZero k] :
    (genPeriodDoublingMorphism k).IsProlongable 0 := by simp

/-- The generalized `k`-period-doubling substitution `s_k : List (Fin k) → List (Fin k)`. -/
def genPeriodDoublingSubst (k : ℕ) [NeZero k] (u : List (Fin k)) : List (Fin k) :=
  (genPeriodDoublingMorphism k).expandWord u

lemma genPeriodDoublingSubst_def (k : ℕ) [NeZero k] (u : List (Fin k)) :
    genPeriodDoublingSubst k u = (genPeriodDoublingMorphism k).expandWord u := by rfl

@[simp, grind =] lemma genPeriodDoublingSubst_nil (k : ℕ) [NeZero k] :
    genPeriodDoublingSubst k [] = [] := by simp [genPeriodDoublingSubst_def]

@[simp, grind =] lemma genPeriodDoublingSubst_cons (k : ℕ) [NeZero k] (m : Fin k)
    (u : List (Fin k)) : genPeriodDoublingSubst k (m :: u) =
      0 :: genPeriodDoublingExchange m :: genPeriodDoublingSubst k u := by
  rw [genPeriodDoublingSubst_def, UniformMorphism.expandWord_cons,
    wordBlock_genPeriodDoublingMorphism]; rfl

/-- Single-letter image `s_k([m]) = [0, 𝐄_k(m)]`. -/
theorem genPeriodDoublingSubst_singleton (k : ℕ) [NeZero k] (m : Fin k) :
    genPeriodDoublingSubst k [m] = [0, genPeriodDoublingExchange m] := by simp

@[simp, grind =] lemma genPeriodDoublingSubst_append (k : ℕ) [NeZero k] (u v : List (Fin k)) :
    genPeriodDoublingSubst k (u ++ v) = genPeriodDoublingSubst k u ++ genPeriodDoublingSubst k v :=
  by exact (genPeriodDoublingMorphism k).expandWord_append u v

@[simp, grind =] lemma length_genPeriodDoublingSubst (k : ℕ) [NeZero k] (u : List (Fin k)) :
    (genPeriodDoublingSubst k u).length = 2 * u.length :=
  by exact (genPeriodDoublingMorphism k).length_expandWord u

@[simp, grind =] lemma getElem_genPeriodDoublingSubst_two_mul (k : ℕ) [NeZero k]
    (u : List (Fin k)) (j : ℕ) (hj : j < u.length) :
    (genPeriodDoublingSubst k u)[2 * j]'(by simp; omega) = 0 := by
  induction u generalizing j with
  | nil => simp at hj
  | cons m u ih => cases j with
    | zero => simp
    | succ j => simpa [Nat.mul_succ] using ih j (by simpa using hj)

@[simp, grind =] lemma getElem_genPeriodDoublingSubst_two_mul_add_one (k : ℕ) [NeZero k]
    (u : List (Fin k)) (j : ℕ) (hj : j < u.length) :
    (genPeriodDoublingSubst k u)[2 * j + 1]'(by simp; omega) =
      genPeriodDoublingExchange u[j] := by
  induction u generalizing j with
  | nil => simp at hj
  | cons m u ih => cases j with
    | zero => simp
    | succ j =>
      simpa [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by omega] using ih j (by simpa using hj)

/-- Injectivity of the word morphism `genPeriodDoublingSubst k`. -/
theorem genPeriodDoublingSubst_injective (k : ℕ) [NeZero k] :
    Function.Injective (genPeriodDoublingSubst k) := fun u v h ↦ by
  have hlen : u.length = v.length := by simpa using congrArg List.length h
  refine List.ext_getElem hlen fun j hj₁ hj₂ ↦ genPeriodDoublingExchange_injective ?_
  have hget := congrArg (·[2 * j + 1]?) h
  rwa [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
    Option.some.injEq, getElem_genPeriodDoublingSubst_two_mul_add_one k u j hj₁,
    getElem_genPeriodDoublingSubst_two_mul_add_one k v j hj₂] at hget

/-- For every nonempty word `v`, `genPeriodDoublingSubst k v` begins with `0`, so prepending `0` to
`(genPeriodDoublingSubst k v).tail` recovers `genPeriodDoublingSubst k v`. -/
theorem zero_cons_tail_genPeriodDoublingSubst {k : ℕ} [NeZero k] {v : List (Fin k)} (hv : v ≠ []) :
    (0 : Fin k) :: (genPeriodDoublingSubst k v).tail = genPeriodDoublingSubst k v := by
  cases v <;> simp at hv ⊢

lemma leadingRun_zero_genPeriodDoublingSubst_cons (k : ℕ) [NeZero k] (m : Fin k)
    (u : List (Fin k)) : List.leadingRun (0 : Fin k) (genPeriodDoublingSubst k (m :: u)) =
      if genPeriodDoublingExchange m = 0 then
        List.leadingRun 0 (genPeriodDoublingSubst k u) + 2 else 1 := by
  rw [genPeriodDoublingSubst_cons, List.leadingRun_cons_self, List.leadingRun_cons]
  split_ifs <;> omega

/-- The `2`-uniform mirror morphism `\tilde{s}_k` on `Fin k`, sending `m` to
`[genPeriodDoublingExchange m, 0]`. -/
def genPeriodDoublingMirrorMorphism (k : ℕ) [NeZero k] : UniformMorphism 2 (Fin k) where
  block m d := if (d : ℕ) = 0 then genPeriodDoublingExchange m else 0

lemma genPeriodDoublingMirrorMorphism_def (k : ℕ) [NeZero k] :
    genPeriodDoublingMirrorMorphism k =
      ⟨fun m d ↦ if (d : ℕ) = 0 then genPeriodDoublingExchange m else 0⟩ := by rfl

@[simp, grind =] lemma genPeriodDoublingMirrorMorphism_block_zero (k : ℕ) [NeZero k] (m : Fin k) :
    (genPeriodDoublingMirrorMorphism k).block m 0 = genPeriodDoublingExchange m := by rfl

@[simp, grind =] lemma genPeriodDoublingMirrorMorphism_block_one (k : ℕ) [NeZero k] (m : Fin k) :
    (genPeriodDoublingMirrorMorphism k).block m 1 = 0 := by rfl

lemma wordBlock_genPeriodDoublingMirrorMorphism (k : ℕ) [NeZero k] (m : Fin k) :
    (genPeriodDoublingMirrorMorphism k).wordBlock m = [genPeriodDoublingExchange m, 0] := by
  rw [UniformMorphism.wordBlock_def]; rfl

/-- The mirror word substitution `\tilde{s}_k : List (Fin k) → List (Fin k)`. -/
def genPeriodDoublingMirrorSubst (k : ℕ) [NeZero k] (u : List (Fin k)) : List (Fin k) :=
  (genPeriodDoublingMirrorMorphism k).expandWord u

lemma genPeriodDoublingMirrorSubst_def (k : ℕ) [NeZero k] (u : List (Fin k)) :
    genPeriodDoublingMirrorSubst k u = (genPeriodDoublingMirrorMorphism k).expandWord u := by rfl

@[simp, grind =] lemma genPeriodDoublingMirrorSubst_nil (k : ℕ) [NeZero k] :
    genPeriodDoublingMirrorSubst k [] = [] := by simp [genPeriodDoublingMirrorSubst_def]

@[simp, grind =] lemma genPeriodDoublingMirrorSubst_cons (k : ℕ) [NeZero k] (m : Fin k)
    (u : List (Fin k)) : genPeriodDoublingMirrorSubst k (m :: u) =
      genPeriodDoublingExchange m :: 0 :: genPeriodDoublingMirrorSubst k u := by
  rw [genPeriodDoublingMirrorSubst_def, UniformMorphism.expandWord_cons,
    wordBlock_genPeriodDoublingMirrorMorphism]; rfl

lemma genPeriodDoublingMirrorSubst_singleton (k : ℕ) [NeZero k] (m : Fin k) :
    genPeriodDoublingMirrorSubst k [m] = [genPeriodDoublingExchange m, 0] := by simp

@[simp, grind =] lemma genPeriodDoublingMirrorSubst_append (k : ℕ) [NeZero k] (u v : List (Fin k)) :
    genPeriodDoublingMirrorSubst k (u ++ v) =
      genPeriodDoublingMirrorSubst k u ++ genPeriodDoublingMirrorSubst k v :=
  by exact (genPeriodDoublingMirrorMorphism k).expandWord_append u v

@[simp, grind =] lemma length_genPeriodDoublingMirrorSubst (k : ℕ) [NeZero k] (u : List (Fin k)) :
    (genPeriodDoublingMirrorSubst k u).length = 2 * u.length :=
  by exact (genPeriodDoublingMirrorMorphism k).length_expandWord u

/-- Mirror identity `\tilde{s}_k([m]) = (s_k([m])).reverse` on single letters. -/
theorem genPeriodDoublingMirrorSubst_singleton_eq_reverse (k : ℕ) [NeZero k] (m : Fin k) :
    genPeriodDoublingMirrorSubst k [m] = (genPeriodDoublingSubst k [m]).reverse := by simp

/-- Word-reversal duality `(s_k(u)).reverse = \tilde{s}_k(u.reverse)`. -/
theorem reverse_genPeriodDoublingSubst (k : ℕ) [NeZero k] (u : List (Fin k)) :
    (genPeriodDoublingSubst k u).reverse = genPeriodDoublingMirrorSubst k u.reverse := by
  induction u with
  | nil => simp
  | cons m u ih =>
    rw [List.reverse_cons, genPeriodDoublingMirrorSubst_append,
      genPeriodDoublingMirrorSubst_singleton, ← ih]; simp [List.append_assoc]

lemma reverse_genPeriodDoublingMirrorSubst (k : ℕ) [NeZero k] (u : List (Fin k)) :
    (genPeriodDoublingMirrorSubst k u).reverse = genPeriodDoublingSubst k u.reverse := by
  simpa using (congrArg List.reverse (reverse_genPeriodDoublingSubst k u.reverse)).symm

lemma zero_cons_genPeriodDoublingMirrorSubst (k : ℕ) [NeZero k] (u : List (Fin k)) :
    (0 : Fin k) :: genPeriodDoublingMirrorSubst k u = genPeriodDoublingSubst k u ++ [0] := by
  induction u with
  | nil => simp
  | cons m u ih => simp [List.cons_append, ih]

lemma tail_genPeriodDoublingSubst_append_zero_eq_mirrorSubst (k : ℕ) [NeZero k] (u : List (Fin k)) :
    (genPeriodDoublingSubst k u ++ [0]).tail = genPeriodDoublingMirrorSubst k u := by
  rw [← zero_cons_genPeriodDoublingMirrorSubst, List.tail_cons]

end Substitutions

/-! ### 3. Generalized `k`-Period-Doubling Sequence, Blocks, and Palindromic Prefixes -/

section InfiniteSequenceAndBlocks

/-- The infinite generalized `k`-period-doubling sequence `𝐏_k = s_k^∞(0) : ℕ → Fin k`. -/
def genPeriodDoublingSeq (k : ℕ) [NeZero k] : ℕ → Fin k :=
  (genPeriodDoublingMorphism k).fixedPoint 0

lemma genPeriodDoublingSeq_def (k : ℕ) [NeZero k] :
    genPeriodDoublingSeq k = (genPeriodDoublingMorphism k).fixedPoint 0 := by rfl

@[simp, grind =] lemma genPeriodDoublingSeq_zero (k : ℕ) [NeZero k] :
    genPeriodDoublingSeq k 0 = 0 := by
  rw [genPeriodDoublingSeq_def, UniformMorphism.fixedPoint_zero]

@[simp, grind =] lemma genPeriodDoublingSeq_two_mul (k : ℕ) [NeZero k] (n : ℕ) :
    genPeriodDoublingSeq k (2 * n) = 0 := by
  simpa [genPeriodDoublingSeq_def] using
    (isProlongable_genPeriodDoublingMorphism k).fixedPoint_mul (by decide) n

@[simp, grind =] lemma genPeriodDoublingSeq_two_mul_add_one (k : ℕ) [NeZero k] (n : ℕ) :
    genPeriodDoublingSeq k (2 * n + 1) = genPeriodDoublingExchange (genPeriodDoublingSeq k n) := by
  simpa [genPeriodDoublingSeq_def] using
    (isProlongable_genPeriodDoublingMorphism k).fixedPoint_mul_add (by decide) 1 n

/-- Explicit `2`-adic valuation formula `𝐏_k(n) = (ν_2(n + 1) mod k)` for all `n : ℕ`. -/
theorem genPeriodDoublingSeq_eq_padicValNat (k : ℕ) [NeZero k] (n : ℕ) :
    genPeriodDoublingSeq k n = pdLetter k (padicValNat 2 (n + 1)) := by
  have heq : (fun m ↦ pdLetter k (padicValNat 2 (m + 1))) = genPeriodDoublingSeq k := by
    rw [genPeriodDoublingSeq_def]
    refine ((isProlongable_genPeriodDoublingMorphism k).eq_fixedPoint_iff (by decide)).mpr
      ⟨?_, fun m ↦ Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [Nat.zero_add, Nat.padicValNat_def,
        multiplicity_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 1), pdLetter_zero]
    · simp only [Fin.val_zero, Nat.add_zero, genPeriodDoublingMorphism_block_zero]
      rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * m + 1),
        pdLetter_zero]
    · simp only [Fin.val_one, genPeriodDoublingMorphism_block_one]
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, Nat.padicValNat_def, Nat.padicValNat_def,
        multiplicity_base_mul one_lt_two (Nat.succ_ne_zero m), ← genPeriodDoublingExchange_pdLetter]
  exact congrFun heq.symm n

/-- At every dyadic predecessor `2 ^ m - 1`, `genPeriodDoublingSeq k` equals `pdLetter k m`. -/
@[simp, grind =] theorem genPeriodDoublingSeq_two_pow_sub_one (k : ℕ) [NeZero k] (m : ℕ) :
    genPeriodDoublingSeq k (2 ^ m - 1) = pdLetter k m := by
  rw [genPeriodDoublingSeq_eq_padicValNat, Nat.sub_add_cancel Nat.one_le_two_pow,
    Nat.padicValNat_def, multiplicity_base_pow one_lt_two m]

/-- The generalized period-doubling sequence `genPeriodDoublingSeq k` is `2`-automatic. -/
theorem isAutomatic_genPeriodDoublingSeq (k : ℕ) [NeZero k] :
    IsAutomatic 2 (genPeriodDoublingSeq k) :=
  by exact (genPeriodDoublingMorphism k).isAutomatic_fixedPoint 0

/-- For `k = 2`, `genPeriodDoublingSeq 2` agrees with the Boolean `periodDoubling` sequence under
`false ↦ 0`, `true ↦ 1`. -/
theorem genPeriodDoublingSeq_two_eq_periodDoubling (n : ℕ) :
    genPeriodDoublingSeq 2 n = if periodDoubling n then 1 else 0 := by
  rw [genPeriodDoublingSeq_eq_padicValNat, periodDoubling_def]
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (n + 1)) with h | h <;> (ext; simp [h])

/-- Whenever `d ∣ k`, reducing `(genPeriodDoublingSeq k n).1` modulo `d` recovers
`(genPeriodDoublingSeq d n).1`. -/
theorem val_genPeriodDoublingSeq_mod_dvd {k d : ℕ} [NeZero k] [NeZero d] (hd : d ∣ k) (n : ℕ) :
    (genPeriodDoublingSeq k n).1 % d = (genPeriodDoublingSeq d n).1 := by
  rw [genPeriodDoublingSeq_eq_padicValNat, genPeriodDoublingSeq_eq_padicValNat, val_pdLetter,
    val_pdLetter, Nat.mod_mod_of_dvd _ hd]

/-- Whenever `2 ∣ k`, reducing `(genPeriodDoublingSeq k n).1` modulo `2` recovers
`(genPeriodDoublingSeq 2 n).1`. -/
theorem val_genPeriodDoublingSeq_mod_two {k : ℕ} [NeZero k] (hk : 2 ∣ k) (n : ℕ) :
    (genPeriodDoublingSeq k n).1 % 2 = (genPeriodDoublingSeq 2 n).1 :=
  val_genPeriodDoublingSeq_mod_dvd hk n

/-- At `k = 3` and index `7` (`2 ^ 3 - 1`), `(𝐏_3(7)).1 % (3 - 1) = 0 ≠ 1 = (𝐏_2(7)).1`. -/
theorem val_genPeriodDoublingSeq_three_seven_mod_two_ne :
    (genPeriodDoublingSeq 3 7).1 % (3 - 1) ≠ (genPeriodDoublingSeq 2 7).1 := by
  change (genPeriodDoublingSeq 3 (2 ^ 3 - 1)).1 % 2 ≠ (genPeriodDoublingSeq 2 (2 ^ 3 - 1)).1
  rw [genPeriodDoublingSeq_two_pow_sub_one, genPeriodDoublingSeq_two_pow_sub_one]; decide

/-- For every `k ≥ 3`, reducing `(genPeriodDoublingSeq k n).1` modulo `k - 1` disagrees with
`(genPeriodDoublingSeq 2 n).1` at some index `n`. -/
theorem exists_val_genPeriodDoublingSeq_mod_pred_ne {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    ∃ n : ℕ, (genPeriodDoublingSeq k n).1 % (k - 1) ≠ (genPeriodDoublingSeq 2 n).1 := by
  rcases eq_or_lt_of_le hk with rfl | hk4
  · exact ⟨7, val_genPeriodDoublingSeq_three_seven_mod_two_ne⟩
  · refine ⟨2 ^ 2 - 1, ?_⟩
    rw [genPeriodDoublingSeq_two_pow_sub_one, genPeriodDoublingSeq_two_pow_sub_one, val_pdLetter,
      val_pdLetter, Nat.mod_eq_of_lt (by omega : 2 < k), Nat.mod_eq_of_lt (by omega : 2 < k - 1)]
    omega

lemma infSlice_two_mul_genPeriodDoublingSeq (k : ℕ) [NeZero k] (i n : ℕ) :
    List.infSlice (genPeriodDoublingSeq k) (2 * i) (2 * n) =
      genPeriodDoublingSubst k (List.infSlice (genPeriodDoublingSeq k) i n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.infSlice_succ, List.infSlice_succ, ih,
      List.infSlice_succ, genPeriodDoublingSubst_append, genPeriodDoublingSubst_singleton,
      show 2 * i + 2 * n = 2 * (i + n) by omega,
      show 2 * i + (2 * n + 1) = 2 * (i + n) + 1 by omega,
      genPeriodDoublingSeq_two_mul, genPeriodDoublingSeq_two_mul_add_one, List.append_assoc]; rfl

lemma infPrefix_two_mul_genPeriodDoublingSeq (k : ℕ) [NeZero k] (n : ℕ) :
    List.infPrefix (genPeriodDoublingSeq k) (2 * n) =
      genPeriodDoublingSubst k (List.infPrefix (genPeriodDoublingSeq k) n) := by
  simpa using infSlice_two_mul_genPeriodDoublingSeq k 0 n

lemma isFactorOfInf_genPeriodDoublingSubst {k : ℕ} [NeZero k] {v : List (Fin k)}
    (hv : List.IsFactorOfInf v (genPeriodDoublingSeq k)) :
    List.IsFactorOfInf (genPeriodDoublingSubst k v) (genPeriodDoublingSeq k) := by
  rcases hv with ⟨i, hi⟩
  exact ⟨2 * i, by rw [length_genPeriodDoublingSubst, infSlice_two_mul_genPeriodDoublingSeq, hi]⟩

lemma isFactorOfInf_genPeriodDoublingSubst_append_zero {k : ℕ} [NeZero k] {v : List (Fin k)}
    (hv : List.IsFactorOfInf v (genPeriodDoublingSeq k)) :
    List.IsFactorOfInf (genPeriodDoublingSubst k v ++ [0]) (genPeriodDoublingSeq k) := by
  rcases hv with ⟨i, hi⟩
  refine ⟨2 * i, ?_⟩
  rw [List.length_append, List.length_singleton, length_genPeriodDoublingSubst, List.infSlice_succ,
    infSlice_two_mul_genPeriodDoublingSeq, hi,
    show 2 * i + 2 * v.length = 2 * (i + v.length) by omega, genPeriodDoublingSeq_two_mul]

lemma isFactorOfInf_tail_genPeriodDoublingSubst {k : ℕ} [NeZero k] {v : List (Fin k)}
    (hv : List.IsFactorOfInf v (genPeriodDoublingSeq k)) :
    List.IsFactorOfInf (genPeriodDoublingSubst k v).tail (genPeriodDoublingSeq k) :=
  List.IsFactorOfInf.of_infix (List.tail_suffix _).isInfix (isFactorOfInf_genPeriodDoublingSubst hv)

lemma iterate_genPeriodDoublingSubst_append (k : ℕ) [NeZero k] (n : ℕ) (u v : List (Fin k)) :
    (genPeriodDoublingSubst k)^[n] (u ++ v) =
      (genPeriodDoublingSubst k)^[n] u ++ (genPeriodDoublingSubst k)^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, genPeriodDoublingSubst_append, ih,
      ← Function.iterate_succ_apply, ← Function.iterate_succ_apply]

/-- The `n`-th iterated substitution block `W_{n,m} = s_k^n([m])` starting from `m : Fin k`. -/
def genPeriodDoublingBlock (k : ℕ) [NeZero k] (n : ℕ) (m : Fin k) : List (Fin k) :=
  (genPeriodDoublingSubst k)^[n] [m]

lemma genPeriodDoublingBlock_def (k : ℕ) [NeZero k] (n : ℕ) (m : Fin k) :
    genPeriodDoublingBlock k n m = (genPeriodDoublingSubst k)^[n] [m] := by rfl

@[simp, grind =] lemma genPeriodDoublingBlock_zero (k : ℕ) [NeZero k] (m : Fin k) :
    genPeriodDoublingBlock k 0 m = [m] := by rfl

lemma genPeriodDoublingBlock_one (k : ℕ) [NeZero k] (m : Fin k) :
    genPeriodDoublingBlock k 1 m = [0, genPeriodDoublingExchange m] := by
  simp [genPeriodDoublingBlock_def]

lemma genPeriodDoublingSubst_genPeriodDoublingBlock (k : ℕ) [NeZero k] (n : ℕ) (m : Fin k) :
    genPeriodDoublingSubst k (genPeriodDoublingBlock k n m) = genPeriodDoublingBlock k (n + 1) m :=
  by exact (Function.iterate_succ_apply' (genPeriodDoublingSubst k) n [m]).symm

@[simp, grind =] lemma length_genPeriodDoublingBlock (k : ℕ) [NeZero k] (n : ℕ) (m : Fin k) :
    (genPeriodDoublingBlock k n m).length = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← genPeriodDoublingSubst_genPeriodDoublingBlock, length_genPeriodDoublingSubst, ih,
      pow_succ']

/-- The `n`-th finite generalized period-doubling word `W_n = W_{n,0} = s_k^n([0])`. -/
def genPeriodDoublingWord (k : ℕ) [NeZero k] (n : ℕ) : List (Fin k) := genPeriodDoublingBlock k n 0

lemma genPeriodDoublingWord_def (k : ℕ) [NeZero k] (n : ℕ) :
    genPeriodDoublingWord k n = genPeriodDoublingBlock k n 0 := by rfl

@[simp, grind =] lemma genPeriodDoublingWord_zero (k : ℕ) [NeZero k] :
    genPeriodDoublingWord k 0 = [0] := by rfl

lemma genPeriodDoublingWord_eq_iterWord (k : ℕ) [NeZero k] (n : ℕ) :
    genPeriodDoublingWord k n = (genPeriodDoublingMorphism k).iterWord 0 n := by
  rw [genPeriodDoublingWord_def, genPeriodDoublingBlock_def, UniformMorphism.iterWord_def]; rfl

lemma genPeriodDoublingWord_eq_infPrefix (k : ℕ) [NeZero k] (n : ℕ) :
    genPeriodDoublingWord k n = List.infPrefix (genPeriodDoublingSeq k) (2 ^ n) := by
  rw [genPeriodDoublingWord_eq_iterWord,
    (isProlongable_genPeriodDoublingMorphism k).iterWord_eq_map_range (by decide),
    List.infPrefix_def, genPeriodDoublingSeq_def]

@[simp, grind =] lemma length_genPeriodDoublingWord (k : ℕ) [NeZero k] (n : ℕ) :
    (genPeriodDoublingWord k n).length = 2 ^ n := by exact length_genPeriodDoublingBlock k n 0

lemma genPeriodDoublingSubst_genPeriodDoublingWord (k : ℕ) [NeZero k] (n : ℕ) :
    genPeriodDoublingSubst k (genPeriodDoublingWord k n) = genPeriodDoublingWord k (n + 1) :=
  by exact genPeriodDoublingSubst_genPeriodDoublingBlock k n 0

/-- Block recurrence `W_{n+1,m} = W_n ++ W_{n, 𝐄_k(m)}`. -/
theorem genPeriodDoublingBlock_succ (k : ℕ) [NeZero k] (n : ℕ) (m : Fin k) :
    genPeriodDoublingBlock k (n + 1) m =
      genPeriodDoublingWord k n ++ genPeriodDoublingBlock k n (genPeriodDoublingExchange m) := by
  rw [genPeriodDoublingBlock_def, Function.iterate_succ_apply, genPeriodDoublingSubst_singleton,
    show ([0, genPeriodDoublingExchange m] : List (Fin k)) = [0] ++ [genPeriodDoublingExchange m]
      from rfl, iterate_genPeriodDoublingSubst_append]; rfl

lemma genPeriodDoublingWord_succ (k : ℕ) [NeZero k] (n : ℕ) :
    genPeriodDoublingWord k (n + 1) =
      genPeriodDoublingWord k n ++ genPeriodDoublingBlock k n (pdLetter k 1) := by
  rw [genPeriodDoublingWord_def, genPeriodDoublingBlock_succ, ← pdLetter_zero k,
    genPeriodDoublingExchange_pdLetter]

/-- Piecewise block decomposition of `W_{n,m}` for `2 ≤ k` and `1 ≤ n`:
`W_{n-1} W_{n-1, m+1}` if `m ≤ k - 2`, and `W_{n-1} W_{n-1}` if `m = k - 1`. -/
theorem genPeriodDoublingBlock_eq_piecewise {k : ℕ} [NeZero k] (hk : 2 ≤ k) {n : ℕ}
    (hn : 1 ≤ n) (m : Fin k) : genPeriodDoublingBlock k n m =
      if hm : m.1 ≤ k - 2 then
        genPeriodDoublingWord k (n - 1) ++ genPeriodDoublingBlock k (n - 1) ⟨m.1 + 1, by omega⟩
      else genPeriodDoublingWord k (n - 1) ++ genPeriodDoublingWord k (n - 1) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, Nat.add_comm 1 l, genPeriodDoublingBlock_succ,
    genPeriodDoublingExchange_eq_dite]
  have := m.isLt; split_ifs <;> first | rfl | omega

/-- Exact value `W_{2, k-2} = [0, 1, 0, 0]` for `3 ≤ k` (vs `0101` in Section 3 display). -/
theorem genPeriodDoublingBlock_two_sub_two {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    genPeriodDoublingBlock k 2 ⟨k - 2, by omega⟩ = [0, 1, 0, 0] := by
  have hex0 : genPeriodDoublingExchange (0 : Fin k) = 1 :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < k)])
  have hexk2 : genPeriodDoublingExchange (⟨k - 2, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : k - 1 < k), show k - 2 + 1 = k - 1 by omega])
  have hexk1 : genPeriodDoublingExchange (⟨k - 1, by omega⟩ : Fin k) = 0 :=
    Fin.ext (by simp [show k - 1 + 1 = k by omega])
  simp [genPeriodDoublingBlock_def, hex0, hexk2, hexk1]

/-- Exact value `W_{3, k-3} = [0, 1, 0, 2, 0, 1, 0, 0]` for `4 ≤ k` (vs `01020102`). -/
theorem genPeriodDoublingBlock_three_sub_three {k : ℕ} [NeZero k] (hk : 4 ≤ k) :
    genPeriodDoublingBlock k 3 ⟨k - 3, by omega⟩ = [0, 1, 0, 2, 0, 1, 0, 0] := by
  have hex0 : genPeriodDoublingExchange (0 : Fin k) = 1 :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < k)])
  have hex1 : genPeriodDoublingExchange (1 : Fin k) = 2 := Fin.ext (by
    simp [Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_eq_of_lt (by omega : 2 < k)])
  have hexk3 : genPeriodDoublingExchange (⟨k - 3, by omega⟩ : Fin k) = ⟨k - 2, by omega⟩ :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : k - 2 < k), show k - 3 + 1 = k - 2 by omega])
  have hexk2 : genPeriodDoublingExchange (⟨k - 2, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : k - 1 < k), show k - 2 + 1 = k - 1 by omega])
  have hexk1 : genPeriodDoublingExchange (⟨k - 1, by omega⟩ : Fin k) = 0 :=
    Fin.ext (by simp [show k - 1 + 1 = k by omega])
  simp [genPeriodDoublingBlock_def, hex0, hex1, hexk3, hexk2, hexk1]

lemma infSlice_two_pow_mul_genPeriodDoublingSeq (k : ℕ) [NeZero k] (m q : ℕ) :
    List.infSlice (genPeriodDoublingSeq k) (2 ^ m * q) (2 ^ m) =
      genPeriodDoublingBlock k m (genPeriodDoublingSeq k q) := by
  induction m generalizing q with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Nat.mul_assoc 2 (2 ^ m) q, infSlice_two_mul_genPeriodDoublingSeq, ih,
      genPeriodDoublingSubst_genPeriodDoublingBlock]

/-- The generalized period-doubling sequence `genPeriodDoublingSeq k` is uniformly recurrent. -/
theorem isUniformlyRecurrent_genPeriodDoublingSeq (k : ℕ) [NeZero k] :
    IsUniformlyRecurrentOneSided (genPeriodDoublingSeq k) := fun u hu ↦ by
  rw [mem_oneSidedWordFactors_iff_isFactorOfInf,
    List.isFactorOfInf_iff_exists_infix_infPrefix] at hu
  obtain ⟨N, hN⟩ := hu
  have hu_word : u <:+: genPeriodDoublingWord k N := by
    rw [genPeriodDoublingWord_eq_infPrefix]
    exact hN.trans (List.infPrefix_prefix_of_le Nat.lt_two_pow_self.le).isInfix
  let P := 2 ^ (N + 1)
  refine ⟨2 * P, fun j ↦ ?_⟩
  let q := j / P + 1
  have hjb : j ≤ P * q := (Nat.lt_mul_div_succ j (Nat.pos_of_ne_zero (by positivity))).le
  have hbj : P * q ≤ j + P := by
    have := Nat.div_mul_le_self j P; rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm P (j / P)]; omega
  have halign : u <:+: List.infSlice (genPeriodDoublingSeq k) (P * q) P := by
    rw [infSlice_two_pow_mul_genPeriodDoublingSeq, genPeriodDoublingBlock_succ]
    exact hu_word.trans (List.prefix_append _ _).isInfix
  rcases halign with ⟨s, t, hst⟩
  have hlen : s.length + u.length ≤ P := by
    have := congrArg List.length hst
    simp only [List.length_append, List.length_infSlice] at this; omega
  refine ⟨P * q + s.length, by omega, by omega, ?_⟩
  rw [infSlice_eq_listInfSlice]
  simpa only [List.infSlice_drop, List.infSlice_take,
    Nat.min_eq_left (by omega : u.length ≤ P - s.length), List.append_assoc, List.drop_left,
    List.take_left] using congrArg (fun l ↦ (l.drop s.length).take u.length) hst.symm

/-- The generalized period-doubling sequence `genPeriodDoublingSeq k` is recurrent. -/
theorem isRecurrent_genPeriodDoublingSeq (k : ℕ) [NeZero k] :
    IsRecurrentOneSided (genPeriodDoublingSeq k) :=
  (isUniformlyRecurrent_genPeriodDoublingSeq k).isRecurrentOneSided

/-- The `n`-th `k`-period-doubling number `w_n = |W_n|`. -/
def genPeriodDoublingNum (k : ℕ) [NeZero k] (n : ℕ) : ℕ := (genPeriodDoublingWord k n).length

lemma genPeriodDoublingNum_def (k : ℕ) [NeZero k] (n : ℕ) :
    genPeriodDoublingNum k n = (genPeriodDoublingWord k n).length := by rfl

@[simp, grind =] lemma genPeriodDoublingNum_eq_two_pow (k : ℕ) [NeZero k] (n : ℕ) :
    genPeriodDoublingNum k n = 2 ^ n := by exact length_genPeriodDoublingWord k n

/-- Length `w_{n,m} = |W_{n,m}|` of the `n`-th iterated substitution block starting from `m`. -/
def genPeriodDoublingBlockNum (k : ℕ) [NeZero k] (n : ℕ) (m : Fin k) : ℕ :=
  (genPeriodDoublingBlock k n m).length

lemma genPeriodDoublingBlockNum_def (k : ℕ) [NeZero k] (n : ℕ) (m : Fin k) :
    genPeriodDoublingBlockNum k n m = (genPeriodDoublingBlock k n m).length := by rfl

@[simp, grind =] lemma genPeriodDoublingBlockNum_eq_two_pow (k : ℕ) [NeZero k] (n : ℕ) (m : Fin k) :
    genPeriodDoublingBlockNum k n m = 2 ^ n := by exact length_genPeriodDoublingBlock k n m

/-- The sequence of palindromic prefixes `p_n` of `𝐏_k`, defined by `p_0 = []` and
`p_{n+1} = p_n ++ [ϑ_n] ++ p_n` (`ϑ_n = pdLetter k n`). -/
def genPeriodDoublingPalPrefix (k : ℕ) [NeZero k] : ℕ → List (Fin k)
  | 0 => []
  | n + 1 => genPeriodDoublingPalPrefix k n ++ [pdLetter k n] ++ genPeriodDoublingPalPrefix k n

lemma genPeriodDoublingPalPrefix_def (k : ℕ) [NeZero k] (n : ℕ) :
    genPeriodDoublingPalPrefix k n = match n with
      | 0 => []
      | m + 1 => genPeriodDoublingPalPrefix k m ++ [pdLetter k m] ++
          genPeriodDoublingPalPrefix k m := by cases n <;> rfl

@[simp, grind =] lemma genPeriodDoublingPalPrefix_zero (k : ℕ) [NeZero k] :
    genPeriodDoublingPalPrefix k 0 = [] := by rfl

lemma genPeriodDoublingPalPrefix_succ (k : ℕ) [NeZero k] (n : ℕ) :
    genPeriodDoublingPalPrefix k (n + 1) =
      genPeriodDoublingPalPrefix k n ++ [pdLetter k n] ++ genPeriodDoublingPalPrefix k n := by rfl

@[simp, grind =] lemma length_genPeriodDoublingPalPrefix (k : ℕ) [NeZero k] (n : ℕ) :
    (genPeriodDoublingPalPrefix k n).length = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [genPeriodDoublingPalPrefix_succ, List.length_append, List.length_append,
      List.length_singleton, ih, pow_succ']; have := @Nat.one_le_two_pow n; omega

/-- Every word `genPeriodDoublingPalPrefix k n` (`p_n`) is a palindrome. -/
theorem palindrome_genPeriodDoublingPalPrefix (k : ℕ) [NeZero k] (n : ℕ) :
    (genPeriodDoublingPalPrefix k n).Palindrome := by
  induction n with
  | zero => exact List.Palindrome.nil
  | succ n ih =>
    rw [List.Palindrome.iff_reverse_eq] at ih ⊢; simp [genPeriodDoublingPalPrefix_succ, ih]

/-- Master block decomposition `W_{n,m} = p_n ++ [ϑ_{m + n}]`. -/
theorem genPeriodDoublingBlock_eq_palPrefix_append (k : ℕ) [NeZero k] (n : ℕ) (m : Fin k) :
    genPeriodDoublingBlock k n m = genPeriodDoublingPalPrefix k n ++ [pdLetter k (m.1 + n)] := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [genPeriodDoublingBlock_succ, genPeriodDoublingWord_def, ih 0,
      ih (genPeriodDoublingExchange m), Fin.val_zero, Nat.zero_add, genPeriodDoublingPalPrefix_succ,
      show pdLetter k ((genPeriodDoublingExchange m).1 + n) = pdLetter k (m.1 + (n + 1)) by
        ext; simp [Nat.add_assoc, Nat.add_comm 1 n]]; simp [List.append_assoc]

/-- Palindromic-prefix decomposition `W_n = p_n ++ [ϑ_n]` of the `n`-th period-doubling word. -/
theorem genPeriodDoublingWord_eq_palPrefix_append (k : ℕ) [NeZero k] (n : ℕ) :
    genPeriodDoublingWord k n = genPeriodDoublingPalPrefix k n ++ [pdLetter k n] := by
  simpa [genPeriodDoublingWord_def] using genPeriodDoublingBlock_eq_palPrefix_append k n 0

/-- Substitution recurrence `p_{n+1} = s_k(p_n) ++ [0]` for the palindromic prefixes. -/
theorem genPeriodDoublingPalPrefix_succ_eq_subst_append_zero (k : ℕ) [NeZero k] (n : ℕ) :
    genPeriodDoublingPalPrefix k (n + 1) =
      genPeriodDoublingSubst k (genPeriodDoublingPalPrefix k n) ++ [0] := by
  apply List.append_cancel_right (bs := [pdLetter k (n + 1)])
  rw [← genPeriodDoublingWord_eq_palPrefix_append, ← genPeriodDoublingSubst_genPeriodDoublingWord,
    genPeriodDoublingWord_eq_palPrefix_append, genPeriodDoublingSubst_append,
    genPeriodDoublingSubst_singleton, genPeriodDoublingExchange_pdLetter]; simp [List.append_assoc]

/-- `genPeriodDoublingPalPrefix k n` is the prefix of `𝐏_k` of length `2 ^ n - 1`. -/
theorem genPeriodDoublingPalPrefix_eq_infPrefix (k : ℕ) [NeZero k] (n : ℕ) :
    genPeriodDoublingPalPrefix k n = List.infPrefix (genPeriodDoublingSeq k) (2 ^ n - 1) := by
  have h := congrArg (List.take (2 ^ n - 1)) (genPeriodDoublingWord_eq_palPrefix_append k n)
  rw [genPeriodDoublingWord_eq_infPrefix, List.infPrefix_take,
    Nat.min_eq_left (Nat.sub_le (2 ^ n) 1),
    List.take_left' (length_genPeriodDoublingPalPrefix k n)] at h; exact h.symm

lemma infSlice_two_pow_genPeriodDoublingSeq_eq_palPrefix (k : ℕ) [NeZero k] (n : ℕ) :
    List.infSlice (genPeriodDoublingSeq k) (2 ^ n) (2 ^ n - 1) =
      genPeriodDoublingPalPrefix k n := by
  apply List.append_cancel_left (as := List.infPrefix (genPeriodDoublingSeq k) (2 ^ n))
  have := @Nat.one_le_two_pow n
  rw [← List.infPrefix_add, show 2 ^ n + (2 ^ n - 1) = 2 ^ (n + 1) - 1 by rw [pow_succ']; omega,
    ← genPeriodDoublingPalPrefix_eq_infPrefix, ← genPeriodDoublingWord_eq_infPrefix,
    genPeriodDoublingPalPrefix_succ, ← genPeriodDoublingWord_eq_palPrefix_append]

lemma infSlice_two_pow_genPeriodDoublingSeq_eq_infPrefix (k : ℕ) [NeZero k] {n m : ℕ}
    (hm : m ≤ 2 ^ n - 1) : List.infSlice (genPeriodDoublingSeq k) (2 ^ n) m =
      List.infPrefix (genPeriodDoublingSeq k) m := by
  have h := congrArg (List.take m) (infSlice_two_pow_genPeriodDoublingSeq_eq_palPrefix k n)
  rwa [List.infSlice_take, Nat.min_eq_left hm, genPeriodDoublingPalPrefix_eq_infPrefix,
    List.infPrefix_take, Nat.min_eq_left hm] at h

/-- Descending product representation `p_{n+1} = W_n W_{n-1} ... W_1 W_0`. -/
theorem genPeriodDoublingPalPrefix_succ_eq_descWordProd (k : ℕ) [NeZero k] (n : ℕ) :
    genPeriodDoublingPalPrefix k (n + 1) = descWordProd (genPeriodDoublingWord k) n 0 := by
  induction n with
  | zero => simp [genPeriodDoublingPalPrefix_succ]
  | succ n ih =>
    rw [genPeriodDoublingPalPrefix_succ, ← genPeriodDoublingWord_eq_palPrefix_append, ih,
      ← descWordProd_succ_left _ (Nat.zero_le _)]

/-- Descending product decomposition `W_n = (\prod_{l = n - 1}^0 W_l) ++ [ϑ_n]` for `1 ≤ n`. -/
theorem genPeriodDoublingWord_eq_descWordProd_append {k : ℕ} [NeZero k] {n : ℕ} (hn : 1 ≤ n) :
    genPeriodDoublingWord k n =
      descWordProd (genPeriodDoublingWord k) (n - 1) 0 ++ [pdLetter k n] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, Nat.add_comm 1 m, genPeriodDoublingWord_eq_palPrefix_append,
    genPeriodDoublingPalPrefix_succ_eq_descWordProd]

private lemma genPeriodDoublingWord_isSuffix_add_mul (k : ℕ) [NeZero k] (n t : ℕ) :
    genPeriodDoublingWord k n <:+ genPeriodDoublingWord k (n + t * k) := by
  have hpal_pref : genPeriodDoublingPalPrefix k n <+: genPeriodDoublingPalPrefix k (n + t * k) := by
    rw [genPeriodDoublingPalPrefix_eq_infPrefix, genPeriodDoublingPalPrefix_eq_infPrefix]
    exact List.infPrefix_prefix_of_le
      (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (Nat.le_add_right n (t * k))) 1)
  have hpal_suff : genPeriodDoublingPalPrefix k n <:+ genPeriodDoublingPalPrefix k (n + t * k) := by
    have hr := List.reverse_suffix.mpr hpal_pref
    rwa [List.Palindrome.iff_reverse_eq.mp (palindrome_genPeriodDoublingPalPrefix k n),
      List.Palindrome.iff_reverse_eq.mp (palindrome_genPeriodDoublingPalPrefix k (n + t * k))] at hr
  rw [genPeriodDoublingWord_eq_palPrefix_append, genPeriodDoublingWord_eq_palPrefix_append,
    show pdLetter k (n + t * k) = pdLetter k n by ext; simp]
  rcases hpal_suff with ⟨s, hs⟩; exact ⟨s, by rw [← hs, List.append_assoc]⟩

/-- For all `n, l : ℕ`, the concatenation `W_n ++ W_l` is a factor of `genPeriodDoublingSeq k`. -/
theorem isFactorOfInf_genPeriodDoublingWord_append (k : ℕ) [NeZero k] (n l : ℕ) :
    List.IsFactorOfInf (genPeriodDoublingWord k n ++ genPeriodDoublingWord k l)
      (genPeriodDoublingSeq k) := by
  let M := n + (l + 1) * k
  have hk_pos : 1 ≤ k := NeZero.pos k
  have hlM : l ≤ M := by have := Nat.le_mul_of_pos_right (l + 1) hk_pos; omega
  have hsuff := genPeriodDoublingWord_isSuffix_add_mul k n (l + 1)
  have hpref : genPeriodDoublingWord k l <+: genPeriodDoublingWord k M := by
    rw [genPeriodDoublingWord_eq_infPrefix, genPeriodDoublingWord_eq_infPrefix]
    exact List.infPrefix_prefix_of_le (Nat.pow_le_pow_right (by omega) hlM)
  have hsq : List.IsFactorOfInf (genPeriodDoublingWord k M ++ genPeriodDoublingWord k M)
      (genPeriodDoublingSeq k) := by
    let q := 2 ^ (k - 1) - 1
    have hseq : genPeriodDoublingExchange (genPeriodDoublingSeq k q) = 0 := by
      rw [genPeriodDoublingSeq_two_pow_sub_one, genPeriodDoublingExchange_pdLetter,
        show k - 1 + 1 = k by omega]; ext; simp
    have hslice := infSlice_two_pow_mul_genPeriodDoublingSeq k (M + 1) q
    rw [genPeriodDoublingBlock_succ, hseq, ← genPeriodDoublingWord_def] at hslice
    exact hslice ▸ List.isFactorOfInf_infSlice (genPeriodDoublingSeq k) (2 ^ (M + 1) * q) _
  rcases hsuff with ⟨s, hs⟩; rcases hpref with ⟨t, ht⟩
  refine List.IsFactorOfInf.of_infix ⟨s, t, ?_⟩ hsq
  nth_rw 1 [← hs]; nth_rw 1 [← ht]; simp only [List.append_assoc]

/-- Order-`k` word recurrence `W_m = W_{m-1} ... W_{m-(k-1)} W_{m-k} W_{m-k}` for `k ≤ m`. -/
theorem genPeriodDoublingWord_rec {k : ℕ} [NeZero k] {m : ℕ} (hm : k ≤ m) :
    genPeriodDoublingWord k m =
      descWordProd (genPeriodDoublingWord k) (m - 1) (m - (k - 1)) ++
        genPeriodDoublingWord k (m - k) ++ genPeriodDoublingWord k (m - k) := by
  have hk_pos : 1 ≤ k := NeZero.pos k
  rw [genPeriodDoublingWord_eq_descWordProd_append (hk_pos.trans hm)]
  have hsplit := descWordProd_append_consecutive (genPeriodDoublingWord k)
    (hi := m - 1) (mid := m - k) (lo := 0) (Nat.zero_le _) (by omega)
  rw [show m - k + 1 = m - (k - 1) by omega] at hsplit
  rw [← hsplit, List.append_assoc, ← genPeriodDoublingPalPrefix_succ_eq_descWordProd,
    genPeriodDoublingPalPrefix_succ, show pdLetter k m = pdLetter k (m - k) by
      conv_lhs => rw [show m = m - k + k by omega]
      exact pdLetter_add_right k (m - k)]
  simp only [genPeriodDoublingWord_eq_palPrefix_append, List.append_assoc]

/-- Order-`k` linear recurrence `w_m = (∑_{j=1}^{k-1} w_{m-j}) + 2 w_{m-k}` for `k ≤ m`. -/
theorem genPeriodDoublingNum_rec {k : ℕ} [NeZero k] {m : ℕ} (hm : k ≤ m) :
    genPeriodDoublingNum k m =
      (∑ j ∈ Finset.Ico 1 k, genPeriodDoublingNum k (m - j)) +
        2 * genPeriodDoublingNum k (m - k) := by
  have hk_pos : 1 ≤ k := NeZero.pos k
  have hlen := congrArg List.length (genPeriodDoublingWord_rec hm)
  simp only [List.length_append, ← genPeriodDoublingNum_def, length_descWordProd] at hlen
  rw [show m - 1 + 1 = m by omega] at hlen
  rw [hlen, Nat.add_assoc, ← Nat.two_mul]; congr 1; symm
  refine Finset.sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
  · intro j₁ hj₁ j₂ hj₂ _; rw [Finset.mem_Ico] at hj₁ hj₂; omega
  · intro i hi; rw [Finset.mem_Ico] at hi
    exact ⟨m - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩

end InfiniteSequenceAndBlocks

end Papers.arxiv_2511_20881
