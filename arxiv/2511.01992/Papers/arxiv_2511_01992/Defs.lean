module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shreyas Singh, Zhuo Zhang, and AJ Hildebrand, "An Elementary Characterization of the
Gauss--Kuzmin Measure in the Theory of Continued Fractions", arXiv:2511.01992 (v1),
https://arxiv.org/abs/2511.01992v1 (Integers 25 (2025), Paper No. A89, 32 pp.). Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Algebra.ContinuedFractions.Cylinders

/-!
# Continued-Fraction Digit Permutations, Evaluations, and Convergent Matrices

Foundational definitions and algebraic lemmas for finite continued-fraction digit strings and
their `2 × 2` convergent matrices: (1) index permutations `permuteString` of finite strings, list
permutation equivalence, and injectivity on duplicate-free strings; (2) zero-headed continued
fraction evaluation `cfListVal` (`[0; a₁, …, aₙ]`), the trailing-one rational ambiguity identity,
and existence and uniqueness of infinite continued-fraction expansions of irrational real numbers;
and (3) continued-fraction digit matrices `cfDigitMatrix` and convergent matrices
`convergentMatrix` defined from convergent numerators and denominators, matrix-product
factorizations, Cassini determinant laws, reversal transposition, single-digit extension formulas,
and column coprimality under standard Lean axioms.

## Main declarations

`permuteString`, `perm_permuteString`, `perm_iff_exists_permuteString`,
`permuteString_injective_of_nodup`, `cfStringSeq`, `cfListVal`,
`finEvalList_append_sub_one_one`, `cfListVal_append_sub_one_one`,
`irrational_iff_existsUnique_infEvalInt`, `cfDigitMatrix`, `convergentMatrix`,
`convergentMatrix_eq_prod`, `headMatrix_mul_prod_cfDigitMatrix`, `det_convergentMatrix_int`,
`convergentMatrix_det_sub`, `convergentMatrix_reverse`, `convergentMatrix_reverse_eq_of`,
`convergentMatrix_concat`, `convergentMatrix_cons`, `convergentMatrix_cons_reverse`,
`isCoprime_convergentMatrix_col_one`, `coprime_convergentMatrix_col_one`,
`cfListVal_eq_convergentMatrix_div`, `cfListVal_eq_convs_ofSimpList`.

## Source correspondence

In `cf-uniqueness-final-revised2.tex` (`arXiv:2511.01992v1`):
- Index permutations `\sigma(\bfa)` (lines 574--582): `permuteString`, `perm_permuteString`,
  `perm_iff_exists_permuteString`, `permuteString_injective_of_nodup`.
- `\label{eq:cf-nonuniqueness}`: `finEvalList_append_sub_one_one`, `cfListVal_append_sub_one_one`.
- `\label{eq:cf-infinite-def}`: `irrational_iff_existsUnique_infEvalInt`.
- `\label{eq:pn-qn-conventions}`, `\label{eq:determinant-formula}`:
  `headMatrix_mul_prod_cfDigitMatrix`, `det_convergentMatrix_int`, `convergentMatrix_det_sub`,
  `isCoprime_convergentMatrix_col_one`, `coprime_convergentMatrix_col_one`.
- `\label{def:convergent-matrix}`, `\label{eq:key1}`:
  `cfDigitMatrix`, `convergentMatrix`, `convergentMatrix_eq_prod`,
  `cfListVal_eq_convergentMatrix_div`.
- `\label{lem:convergent-matrices}`, `\label{rem:symmetry-property}`:
  `convergentMatrix_reverse`, `convergentMatrix_reverse_eq_of`, `convergentMatrix_concat`,
  `convergentMatrix_cons`, `convergentMatrix_cons_reverse`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_01992

open Filter Function GenContFract MeasureTheory Set Topology

/-! ### 1. Index Permutations of Finite Strings -/

section PermuteString

/-- Permutation of `a : List α` induced by `σ : Equiv.Perm (Fin a.length)` (`i ↦ a[σ i]`). -/
def permuteString {α : Type*} (a : List α) (σ : Equiv.Perm (Fin a.length)) : List α :=
  List.ofFn fun i ↦ a[σ i]

theorem permuteString_def {α : Type*} (a : List α) (σ : Equiv.Perm (Fin a.length)) :
    permuteString a σ = List.ofFn fun i ↦ a[σ i] := by rfl

@[simp, grind =]
theorem length_permuteString {α : Type*} (a : List α) (σ : Equiv.Perm (Fin a.length)) :
    (permuteString a σ).length = a.length := by
  simp [permuteString_def]

@[simp, grind =]
theorem getElem_permuteString {α : Type*} (a : List α) (σ : Equiv.Perm (Fin a.length)) (i : ℕ)
    (hi : i < (permuteString a σ).length) :
    (permuteString a σ)[i] = a[σ ⟨i, by simpa using hi⟩] := by
  simp [permuteString_def]

@[simp, grind =]
theorem permuteString_refl {α : Type*} (a : List α) :
    permuteString a (Equiv.refl (Fin a.length)) = a := by
  simp [permuteString_def]

/-- Every index-permuted string `permuteString a σ` is a list permutation of `a`. -/
theorem perm_permuteString {α : Type*} (a : List α) (σ : Equiv.Perm (Fin a.length)) :
    (permuteString a σ).Perm a := by
  have hcomp : permuteString a σ = List.ofFn ((fun i : Fin a.length ↦ a[i]) ∘ σ) := rfl
  rw [hcomp]
  exact (σ.ofFn_comp_perm fun i : Fin a.length ↦ a[i]).trans (by simp)

@[simp, grind =]
theorem mem_permuteString_iff {α : Type*} {a : List α} {σ : Equiv.Perm (Fin a.length)} {x : α} :
    x ∈ permuteString a σ ↔ x ∈ a :=
  (perm_permuteString a σ).mem_iff

@[simp, grind =]
theorem nodup_permuteString_iff {α : Type*} {a : List α} {σ : Equiv.Perm (Fin a.length)} :
    (permuteString a σ).Nodup ↔ a.Nodup :=
  (perm_permuteString a σ).nodup_iff

/-- On a duplicate-free list `a`, `σ ↦ permuteString a σ` is injective. -/
theorem permuteString_injective_of_nodup {α : Type*} {a : List α} (ha : a.Nodup) :
    Injective (permuteString a) := by
  intro σ τ hστ
  ext i
  have hi := congrArg (fun l : List α ↦ l[i.val]?) hστ
  simp only [permuteString_def, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hi
  exact (List.Nodup.getElem_inj_iff ha).mp hi

private lemma permuteString_permuteString {α : Type*} (a : List α)
    (σ : Equiv.Perm (Fin a.length)) (τ : Equiv.Perm (Fin (permuteString a σ).length)) :
    permuteString (permuteString a σ) τ = permuteString a
      (((finCongr (length_permuteString a σ)).symm.trans τ).trans
        ((finCongr (length_permuteString a σ)).trans σ)) :=
  List.ext_getElem (by simp) fun i _ _ ↦ by
    simp only [permuteString_def, Fin.getElem_fin, List.getElem_ofFn, Equiv.trans_apply,
      finCongr_symm_apply, finCongr_apply]
    exact congrArg (fun k : Fin a.length ↦ a[k.val]) (congrArg σ (Fin.ext rfl))

private lemma exists_permuteString_of_perm {α : Type*} {a b : List α} (hab : a.Perm b) :
    ∃ σ : Equiv.Perm (Fin a.length), permuteString a σ = b := by
  induction hab with
  | nil => exact ⟨Equiv.refl _, by simp [permuteString_def]⟩
  | cons x _ ih =>
    rcases ih with ⟨σ, rfl⟩
    exact ⟨{ toFun := Fin.cases 0 fun i ↦ (σ i).succ
             invFun := Fin.cases 0 fun i ↦ (σ.symm i).succ
             left_inv := fun i ↦ by cases i using Fin.cases <;> simp
             right_inv := fun i ↦ by cases i using Fin.cases <;> simp },
      List.ext_getElem (by simp) fun i _ _ ↦ by cases i <;> simp⟩
  | swap x y l =>
    refine ⟨Equiv.swap 0 1, List.ext_getElem (by simp) fun i h1 _ ↦ ?_⟩
    rcases i with _ | _ | k <;> [simp; simp; skip]
    have hne0 : (⟨k + 2, by simpa using h1⟩ : Fin (l.length + 2)) ≠ 0 := by simp [Fin.ext_iff]
    have hne1 : (⟨k + 2, by simpa using h1⟩ : Fin (l.length + 2)) ≠ 1 := by simp [Fin.ext_iff]
    simp [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨σ₁, rfl⟩
    rcases ih₂ with ⟨σ₂, rfl⟩
    exact ⟨_, (permuteString_permuteString _ σ₁ σ₂).symm⟩

/-- A list `b` is a multiset permutation of `a` iff `b = permuteString a σ` for some `σ`. -/
theorem perm_iff_exists_permuteString {α : Type*} {a b : List α} :
    b.Perm a ↔ ∃ σ : Equiv.Perm (Fin a.length), permuteString a σ = b :=
  ⟨fun hp ↦ exists_permuteString_of_perm hp.symm, fun ⟨σ, h⟩ ↦ h ▸ perm_permuteString a σ⟩

end PermuteString

/-! ### 2. Continued-Fraction Evaluation and Infinite Representation -/

section StringEval

/-- `1`-indexed sequence padding `a : List ℕ` with `0` outside `{1, …, a.length}`. -/
def cfStringSeq (a : List ℕ) : ℕ → ℕ :=
  fun i ↦ if h : 1 ≤ i ∧ i ≤ a.length then a[i - 1]'(by omega) else 0

theorem cfStringSeq_def (a : List ℕ) (i : ℕ) :
    cfStringSeq a i = if h : 1 ≤ i ∧ i ≤ a.length then a[i - 1]'(by omega) else 0 := by rfl

@[simp, grind =]
theorem cfStringSeq_zero (a : List ℕ) : cfStringSeq a 0 = 0 := by
  simp [cfStringSeq_def]

/-- On `i ∈ Set.Icc 1 a.length`, `cfStringSeq a i` reads `a[i - 1]`. -/
theorem cfStringSeq_of_mem_Icc (a : List ℕ) {i : ℕ} (hi : i ∈ Icc 1 a.length) :
    cfStringSeq a i = a[i - 1]'(by rw [mem_Icc] at hi; omega) := by
  rw [mem_Icc] at hi
  simp [cfStringSeq_def, hi]

@[simp, grind =]
theorem cfStringSeq_succ_of_lt (a : List ℕ) {k : ℕ} (hk : k < a.length) :
    cfStringSeq a (k + 1) = a[k] := by
  have h : 1 ≤ k + 1 ∧ k + 1 ≤ a.length := ⟨by omega, by omega⟩
  simp [cfStringSeq_def, h]

/-- If every entry of `a` is at least `1`, then `1 ≤ cfStringSeq a i` for `1 ≤ i ≤ a.length`. -/
theorem one_le_cfStringSeq_of_pos {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) (i : ℕ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ a.length) : 1 ≤ cfStringSeq a i := by
  rw [cfStringSeq_of_mem_Icc a ⟨hi1, hi2⟩]
  exact ha _ (List.getElem_mem _)

private lemma map_range_cfStringSeq (a : List ℕ) :
    ((List.range a.length).map fun i ↦ cfStringSeq a (i + 1)) = a :=
  List.ext_getElem (by simp) fun i h1 _ ↦ by simp [show i < a.length by simpa using h1]

/-- Value `[0; a₁, …, aₙ] ∈ ℝ` of the zero-headed finite continued fraction of `a`. -/
noncomputable def cfListVal (a : List ℕ) : ℝ := finEvalList 0 a

theorem cfListVal_def (a : List ℕ) : cfListVal a = finEvalList 0 a := by rfl

@[simp, grind =]
theorem cfListVal_nil : cfListVal [] = 0 := by simp [cfListVal_def]

@[simp, grind =]
theorem cfListVal_singleton (d : ℕ) : cfListVal [d] = 1 / (d : ℝ) := by
  simp [cfListVal_def, one_div]

/-- Top-down recurrence `[0; d, a₁, …, aₙ] = 1 / (d + [0; a₁, …, aₙ])` for `cfListVal`. -/
theorem cfListVal_cons (d : ℕ) (a : List ℕ) :
    cfListVal (d :: a) = 1 / ((d : ℝ) + cfListVal a) := by
  rw [cfListVal_def, finEvalList_cons, finEvalList_eq_add, Int.cast_zero, zero_add,
    Int.cast_natCast, ← cfListVal_def, one_div]

/-- `cfListVal a` is nonnegative for every `a : List ℕ`. -/
theorem cfListVal_nonneg (a : List ℕ) : 0 ≤ cfListVal a := by
  induction a with
  | nil => simp
  | cons _ _ _ =>
    rw [cfListVal_cons]
    positivity

/-- For any nonempty string `a` of positive integers, `0 < cfListVal a`. -/
theorem cfListVal_pos {a : List ℕ} (ha_ne : a ≠ []) (ha : ∀ d ∈ a, 1 ≤ d) : 0 < cfListVal a := by
  cases a with
  | nil => exact absurd rfl ha_ne
  | cons d rest =>
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast ha d List.mem_cons_self
    rw [cfListVal_cons]
    exact one_div_pos.mpr (by linarith [cfListVal_nonneg rest])

/-- For any string `a` of positive integers, `cfListVal a ≤ 1`. -/
theorem cfListVal_le_one {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) : cfListVal a ≤ 1 := by
  cases a with
  | nil => simp
  | cons d rest =>
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast ha d List.mem_cons_self
    have hnn := cfListVal_nonneg rest
    rw [cfListVal_cons]
    exact div_le_one_of_le₀ (by linarith) (by positivity)

/-- For any string `a` of positive integers of length at least `2`, `cfListVal a < 1`. -/
theorem cfListVal_lt_one_of_two_le_length {a : List ℕ} (hlen : 2 ≤ a.length)
    (ha : ∀ d ∈ a, 1 ≤ d) : cfListVal a < 1 := by
  rcases a with _ | ⟨d₁, _ | ⟨d₂, rest⟩⟩ <;> [simp at hlen; simp at hlen; skip]
  have hd₁ : (1 : ℝ) ≤ d₁ := by exact_mod_cast ha d₁ List.mem_cons_self
  have htail :=
    cfListVal_pos (List.cons_ne_nil d₂ rest) fun x hx ↦ ha x (List.mem_cons_of_mem _ hx)
  rw [cfListVal_cons, div_lt_one (by linarith)]
  linarith

/-- Trailing-one identity `[a₀; a₁, …, c] = [a₀; a₁, …, c - 1, 1]` for `2 ≤ c`. -/
theorem finEvalList_append_sub_one_one (a₀ : ℤ) (a : List ℕ) {c : ℕ} (hc : 2 ≤ c) :
    finEvalList a₀ (a ++ [c]) = finEvalList a₀ (a ++ [c - 1, 1]) := by
  have hcol := finEvalList_append_collapse a₀ a (c - 1)
  rwa [Nat.sub_add_cancel (by omega), eq_comm] at hcol

/-- Zero-headed trailing-one identity `[0; a₁, …, c] = [0; a₁, …, c - 1, 1]` for `2 ≤ c`. -/
theorem cfListVal_append_sub_one_one (a : List ℕ) {c : ℕ} (hc : 2 ≤ c) :
    cfListVal (a ++ [c]) = cfListVal (a ++ [c - 1, 1]) := by
  rw [cfListVal_def, cfListVal_def]
  exact finEvalList_append_sub_one_one 0 a hc

/-- A real number `x` is irrational iff it has a unique infinite continued-fraction representation
`x = infEvalInt a₀ a` with `a 0 = 0` and `1 ≤ a i` for all `1 ≤ i`. -/
theorem irrational_iff_existsUnique_infEvalInt (x : ℝ) :
    Irrational x ↔
      ∃! p : ℤ × (ℕ → ℕ), p.2 0 = 0 ∧ (∀ i, 1 ≤ i → 1 ≤ p.2 i) ∧ x = infEvalInt p.1 p.2 := by
  refine ⟨fun hirr ↦ ?_, fun ⟨⟨a₀, a⟩, ⟨_, ha, hx⟩, _⟩ ↦ hx.symm ▸ irrational_infEvalInt a₀ ha⟩
  have hfr_mem : Int.fract x ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hfr_irr : Irrational (Int.fract x) := fun ⟨q, hq⟩ ↦
    hirr ⟨q + ⌊x⌋, by push_cast; rw [Int.fract] at hq; linarith⟩
  have ha := (irrational_iff_forall_one_le_cfDigit hfr_mem).mp hfr_irr
  have hx_eq : x = infEvalInt ⌊x⌋ (cfDigit (Int.fract x)) := by
    rw [infEvalInt_eq_add ⌊x⌋ ha, ← eq_infEvalInt_of_one_le_cfDigit hfr_mem ha,
      Int.floor_add_fract]
  refine ⟨(⌊x⌋, cfDigit (Int.fract x)), ⟨cfDigit_zero _, ha, hx_eq⟩, ?_⟩
  rintro ⟨b₀, b⟩ ⟨hb0, hb, hxb⟩
  dsimp only at hb0 hb hxb
  have hxb_add : x = (b₀ : ℝ) + infEvalInt 0 b := hxb.trans (infEvalInt_eq_add b₀ hb)
  have hfloor : b₀ = ⌊x⌋ := (Int.floor_eq_iff.mpr
    ⟨by linarith [infEvalInt_zero_pos hb], by linarith [infEvalInt_zero_lt_one hb]⟩).symm
  have hfract : Int.fract x = infEvalInt 0 b := by rw [Int.fract, ← hfloor]; linarith
  refine Prod.ext hfloor (funext fun n ↦ ?_)
  dsimp only
  cases n with
  | zero => rw [hb0, cfDigit_zero]
  | succ k => rw [hfract, cfDigit_infEvalInt_zero hb (Nat.succ_pos k)]

end StringEval

/-! ### 3. Digit Matrices and Convergent Matrices -/

section ConvergentMatrices

/-- The `2 × 2` continued-fraction digit matrix `[[0, 1], [1, d]]`. -/
def cfDigitMatrix {R : Type*} [Zero R] [One R] (d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => d

theorem cfDigitMatrix_def {R : Type*} [Zero R] [One R] (d : R) :
    cfDigitMatrix d = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => d := by rfl

@[simp, grind =]
theorem cfDigitMatrix_zero_zero {R : Type*} [Zero R] [One R] (d : R) :
    cfDigitMatrix d 0 0 = 0 := by rfl

@[simp, grind =]
theorem cfDigitMatrix_zero_one {R : Type*} [Zero R] [One R] (d : R) :
    cfDigitMatrix d 0 1 = 1 := by rfl

@[simp, grind =]
theorem cfDigitMatrix_one_zero {R : Type*} [Zero R] [One R] (d : R) :
    cfDigitMatrix d 1 0 = 1 := by rfl

@[simp, grind =]
theorem cfDigitMatrix_one_one {R : Type*} [Zero R] [One R] (d : R) :
    cfDigitMatrix d 1 1 = d := by rfl

@[simp]
theorem transpose_cfDigitMatrix {R : Type*} [Zero R] [One R] (d : R) :
    (cfDigitMatrix d).transpose = cfDigitMatrix d := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem det_cfDigitMatrix {R : Type*} [CommRing R] (d : R) :
    (cfDigitMatrix d).det = -1 := by
  rw [Matrix.det_fin_two]; simp

/-- Mapping a `0`- and `1`-preserving function across `cfDigitMatrix d`. -/
theorem map_cfDigitMatrix {R S : Type*} [Zero R] [One R] [Zero S] [One S]
    (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1) (d : R) :
    (cfDigitMatrix d).map f = cfDigitMatrix (f d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hf0, hf1]

/-- The `2 × 2` convergent matrix `C(a) = [[p_{n-1}, p_n], [q_{n-1}, q_n]]` of `a : List ℕ`,
defined directly from convergent numerators and denominators (`C([]) = 1`). -/
def convergentMatrix (a : List ℕ) : Matrix (Fin 2) (Fin 2) ℕ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (cfNumZeroPrev (cfStringSeq a) a.length).toNat
    | 0, 1 => cfNumSeq (cfStringSeq a) a.length
    | 1, 0 => cfDenPrev (cfStringSeq a) a.length
    | 1, 1 => cfDenSeq (cfStringSeq a) a.length

theorem convergentMatrix_def (a : List ℕ) :
    convergentMatrix a = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (cfNumZeroPrev (cfStringSeq a) a.length).toNat
      | 0, 1 => cfNumSeq (cfStringSeq a) a.length
      | 1, 0 => cfDenPrev (cfStringSeq a) a.length
      | 1, 1 => cfDenSeq (cfStringSeq a) a.length := by rfl

theorem convergentMatrix_zero_zero (a : List ℕ) :
    convergentMatrix a 0 0 = (cfNumZeroPrev (cfStringSeq a) a.length).toNat := by rfl

theorem convergentMatrix_zero_one (a : List ℕ) :
    convergentMatrix a 0 1 = cfNumSeq (cfStringSeq a) a.length := by rfl

theorem convergentMatrix_one_zero (a : List ℕ) :
    convergentMatrix a 1 0 = cfDenPrev (cfStringSeq a) a.length := by rfl

theorem convergentMatrix_one_one (a : List ℕ) :
    convergentMatrix a 1 1 = cfDenSeq (cfStringSeq a) a.length := by rfl

@[simp, grind =]
theorem convergentMatrix_nil : convergentMatrix [] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [convergentMatrix_def]

private lemma cfNumSeqInt_zero_cfStringSeq (a : List ℕ) (m : ℕ) :
    cfNumSeqInt 0 (cfStringSeq a) m = (cfNumSeq (cfStringSeq a) m : ℤ) := by
  rw [show (0 : ℤ) = (cfStringSeq a 0 : ℤ) by simp, cfNumSeqInt_natCast]

private lemma cast_convergentMatrix_zero_zero_int (a : List ℕ) :
    (convergentMatrix a 0 0 : ℤ) = cfNumZeroPrev (cfStringSeq a) a.length := by
  rw [convergentMatrix_zero_zero]
  exact Int.toNat_of_nonneg (cfNumZeroPrev_nonneg _ _)

/-- Coercion of `convergentMatrix a 0 0` to `ℝ` equals `cfNumZeroPrev (cfStringSeq a) a.length`. -/
theorem cast_convergentMatrix_zero_zero_real (a : List ℕ) :
    (convergentMatrix a 0 0 : ℝ) = (cfNumZeroPrev (cfStringSeq a) a.length : ℝ) := by
  exact_mod_cast cast_convergentMatrix_zero_zero_int a

private lemma convergentMatrix_concat_mul (a : List ℕ) (d : ℕ) :
    convergentMatrix (a ++ [d]) = convergentMatrix a * cfDigitMatrix d := by
  have hlen : (a ++ [d]).length = a.length + 1 := by simp
  have hcongr : ∀ j, 1 ≤ j → j ≤ a.length → cfStringSeq (a ++ [d]) j = cfStringSeq a j := by
    intro j hj1 hj2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    have hk : k < a.length := by omega
    rw [cfStringSeq_succ_of_lt _ (by simp; omega), cfStringSeq_succ_of_lt _ hk,
      List.getElem_append_left hk]
  have hlast : cfStringSeq (a ++ [d]) (a.length + 1) = d := by
    rw [cfStringSeq_succ_of_lt _ (by simp)]; simp
  have hp_prev : convergentMatrix (a ++ [d]) 0 0 = convergentMatrix a 0 1 :=
    Nat.cast_injective (R := ℤ) <| by
      rw [cast_convergentMatrix_zero_zero_int, hlen, cfNumZeroPrev_succ,
        cfNumSeqInt_zero_congr hcongr, cfNumSeqInt_zero_cfStringSeq, convergentMatrix_zero_one]
  have hp_cur : convergentMatrix (a ++ [d]) 0 1 =
      convergentMatrix a 0 0 + convergentMatrix a 0 1 * d := Nat.cast_injective (R := ℤ) <| by
    rw [Nat.cast_add, Nat.cast_mul, convergentMatrix_zero_one, ← cfNumSeqInt_zero_cfStringSeq,
      hlen, cfNumSeqInt_zero_succ_eq_mul_add_prev, hlast, cfNumSeqInt_zero_congr hcongr,
      cfNumZeroPrev_congr fun j h1 h2 ↦ hcongr j h1 (by omega),
      ← cast_convergentMatrix_zero_zero_int, cfNumSeqInt_zero_cfStringSeq,
      convergentMatrix_zero_one]
    ring
  have hq_prev : convergentMatrix (a ++ [d]) 1 0 = convergentMatrix a 1 1 := by
    rw [convergentMatrix_one_zero, hlen, cfDenPrev_succ, cfDenSeq_congr hcongr,
      convergentMatrix_one_one]
  have hq_cur : convergentMatrix (a ++ [d]) 1 1 =
      convergentMatrix a 1 0 + convergentMatrix a 1 1 * d := by
    rw [convergentMatrix_one_one, hlen, cfDenSeq_succ_eq_mul_add_prev, hlast,
      cfDenSeq_congr hcongr, cfDenPrev_congr fun j h1 h2 ↦ hcongr j h1 (by omega),
      convergentMatrix_one_zero, convergentMatrix_one_one]
    ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hp_prev, hp_cur, hq_prev, hq_cur]

/-- Matrix-product factorization `C(a) = M(a₁) ⋯ M(aₙ)` of the convergent matrix. -/
theorem convergentMatrix_eq_prod (a : List ℕ) :
    convergentMatrix a = (a.map cfDigitMatrix).prod := by
  induction a using List.reverseRecOn with
  | nil => simp
  | append_singleton init d ih =>
    rw [convergentMatrix_concat_mul, ih, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton]

@[simp, grind =]
theorem convergentMatrix_append (a b : List ℕ) :
    convergentMatrix (a ++ b) = convergentMatrix a * convergentMatrix b := by
  rw [convergentMatrix_eq_prod, convergentMatrix_eq_prod, convergentMatrix_eq_prod,
    List.map_append, List.prod_append]

@[simp, grind =]
theorem convergentMatrix_singleton (d : ℕ) :
    convergentMatrix [d] = cfDigitMatrix d := by
  rw [convergentMatrix_eq_prod, List.map_singleton, List.prod_singleton]

private lemma map_int_convergentMatrix_eq_prod (a : List ℕ) :
    (convergentMatrix a).map (Nat.cast : ℕ → ℤ) =
      (a.map fun d : ℕ ↦ cfDigitMatrix (d : ℤ)).prod := by
  induction a with
  | nil => ext i j; fin_cases i <;> fin_cases j <;> simp
  | cons d rest ih =>
    rw [show d :: rest = [d] ++ rest from rfl, convergentMatrix_append, convergentMatrix_singleton,
      List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, ← ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix factorization for `[a₀; a₁, …, aₙ]` (`1 ≤ a.length`):
`[[1, a₀], [0, 1]] * ∏ M(aᵢ) = [[p_{n-1}, p_n], [q_{n-1}, q_n]]`. -/
theorem headMatrix_mul_prod_cfDigitMatrix (a₀ : ℤ) {a : List ℕ} (ha : 1 ≤ a.length) :
    Matrix.of (fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (1 : ℤ) | 0, 1 => a₀ | 1, 0 => 0 | 1, 1 => 1) *
        (a.map fun d : ℕ ↦ cfDigitMatrix (d : ℤ)).prod =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => cfNumSeqInt a₀ (cfStringSeq a) (a.length - 1)
        | 0, 1 => cfNumSeqInt a₀ (cfStringSeq a) a.length
        | 1, 0 => (cfDenSeq (cfStringSeq a) (a.length - 1) : ℤ)
        | 1, 1 => (cfDenSeq (cfStringSeq a) a.length : ℤ) := by
  rw [← map_int_convergentMatrix_eq_prod]
  have hp0 : (convergentMatrix a 0 0 : ℤ) = (cfNumSeq (cfStringSeq a) (a.length - 1) : ℤ) := by
    rw [cast_convergentMatrix_zero_zero_int, cfNumZeroPrev_eq_sub_one _ ha,
      cfNumSeqInt_zero_cfStringSeq]
  have hq0 : convergentMatrix a 1 0 = cfDenSeq (cfStringSeq a) (a.length - 1) := by
    rw [convergentMatrix_one_zero, cfDenPrev_eq_sub_one _ ha]
  have hnum : ∀ m : ℕ, cfNumSeqInt a₀ (cfStringSeq a) m =
      (cfNumSeq (cfStringSeq a) m : ℤ) + a₀ * (cfStringSeq a 0 + cfDenSeq (cfStringSeq a) m : ℤ) :=
    fun m ↦ by
      have h0 := cfNumSeqInt_zero_cfStringSeq a m
      rw [cfStringSeq_zero, Nat.cast_zero, zero_add]
      rw [cfNumSeqInt_def] at h0 ⊢
      linarith
  simp only [cfStringSeq_zero, Nat.cast_zero, zero_add] at hnum
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hp0, hq0, convergentMatrix_zero_one,
      convergentMatrix_one_one, hnum]

/-- Determinant identity `det C(a) = (-1) ^ a.length` over `ℤ` for every finite digit string `a`. -/
theorem det_convergentMatrix_int (a : List ℕ) :
    ((convergentMatrix a).map (Nat.cast : ℕ → ℤ)).det = (-1 : ℤ) ^ a.length := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.map_apply, cast_convergentMatrix_zero_zero_int, convergentMatrix_zero_one,
    convergentMatrix_one_zero, convergentMatrix_one_one, ← cfNumSeqInt_zero_cfStringSeq]
  exact cfNumZeroPrev_mul_cfDenSeq_sub (cfStringSeq a) a.length

/-- Signed Cassini determinant `p_n q_{n-1} - q_n p_{n-1} = (-1) ^ (a.length - 1)` (`a ≠ []`). -/
theorem convergentMatrix_det_sub {a : List ℕ} (ha : a ≠ []) :
    (convergentMatrix a 0 1 : ℤ) * (convergentMatrix a 1 0 : ℤ) -
      (convergentMatrix a 1 1 : ℤ) * (convergentMatrix a 0 0 : ℤ) = (-1 : ℤ) ^ (a.length - 1) := by
  have hlen : a.length = (a.length - 1) + 1 := by have := List.length_pos_of_ne_nil ha; omega
  have hdet := det_convergentMatrix_int a
  rw [Matrix.det_fin_two, hlen, pow_succ] at hdet
  simp only [Matrix.map_apply] at hdet
  linarith

/-- Reversal-transposition law `C(a.reverse) = C(a)ᵀ` for the convergent matrix. -/
theorem convergentMatrix_reverse (a : List ℕ) :
    convergentMatrix a.reverse = (convergentMatrix a).transpose := by
  induction a with
  | nil => simp
  | cons d rest ih =>
    rw [List.reverse_cons, convergentMatrix_append, convergentMatrix_singleton, ih,
      show d :: rest = [d] ++ rest from rfl, convergentMatrix_append, Matrix.transpose_mul,
      convergentMatrix_singleton, transpose_cfDigitMatrix]

/-- Explicit entry formula for `convergentMatrix a.reverse`, interchanging `(0, 1)` and `(1, 0)`. -/
theorem convergentMatrix_reverse_eq_of (a : List ℕ) :
    convergentMatrix a.reverse = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => convergentMatrix a 0 0 | 0, 1 => convergentMatrix a 1 0
      | 1, 0 => convergentMatrix a 0 1 | 1, 1 => convergentMatrix a 1 1 := by
  rw [convergentMatrix_reverse]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Explicit entry formula for `convergentMatrix (a ++ [t])` in terms of `convergentMatrix a`. -/
theorem convergentMatrix_concat (a : List ℕ) (t : ℕ) :
    convergentMatrix (a ++ [t]) = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => convergentMatrix a 0 1 | 0, 1 => convergentMatrix a 0 0 + t * convergentMatrix a 0 1
      | 1, 0 => convergentMatrix a 1 1
      | 1, 1 => convergentMatrix a 1 0 + t * convergentMatrix a 1 1 := by
  rw [convergentMatrix_append, convergentMatrix_singleton]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- Explicit entry formula for `convergentMatrix (t :: a)` in terms of `convergentMatrix a`. -/
theorem convergentMatrix_cons (t : ℕ) (a : List ℕ) :
    convergentMatrix (t :: a) = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => convergentMatrix a 1 0 | 0, 1 => convergentMatrix a 1 1
      | 1, 0 => convergentMatrix a 0 0 + t * convergentMatrix a 1 0
      | 1, 1 => convergentMatrix a 0 1 + t * convergentMatrix a 1 1 := by
  rw [show t :: a = [t] ++ a from rfl, convergentMatrix_append, convergentMatrix_singleton]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit entry formula for `convergentMatrix (t :: a.reverse)`. -/
theorem convergentMatrix_cons_reverse (t : ℕ) (a : List ℕ) :
    convergentMatrix (t :: a.reverse) = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => convergentMatrix a 0 1 | 0, 1 => convergentMatrix a 1 1
      | 1, 0 => convergentMatrix a 0 0 + t * convergentMatrix a 0 1
      | 1, 1 => convergentMatrix a 1 0 + t * convergentMatrix a 1 1 := by
  rw [convergentMatrix_cons, convergentMatrix_reverse_eq_of]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Integer Bézout coprimality `IsCoprime p_n q_n` of the second column of `convergentMatrix a`. -/
theorem isCoprime_convergentMatrix_col_one (a : List ℕ) :
    IsCoprime (convergentMatrix a 0 1 : ℤ) (convergentMatrix a 1 1 : ℤ) := by
  rw [convergentMatrix_zero_one, convergentMatrix_one_one, ← cfNumSeqInt_zero_cfStringSeq]
  exact isCoprime_cfNumSeqInt_cfDenSeq 0 (cfStringSeq a) a.length

/-- Natural coprimality `Nat.Coprime p_n q_n` of the second column of `convergentMatrix a`. -/
theorem coprime_convergentMatrix_col_one (a : List ℕ) :
    Nat.Coprime (convergentMatrix a 0 1) (convergentMatrix a 1 1) :=
  Nat.isCoprime_iff_coprime.mp (isCoprime_convergentMatrix_col_one a)

/-- For any string `a` of positive integers, `1 ≤ q_n = convergentMatrix a 1 1`. -/
theorem one_le_convergentMatrix_one_one {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    1 ≤ convergentMatrix a 1 1 := by
  rw [convergentMatrix_one_one]
  exact one_le_cfDenSeq (one_le_cfStringSeq_of_pos ha)

/-- For any nonempty string `a` of positive integers, `1 ≤ p_n = convergentMatrix a 0 1`. -/
theorem one_le_convergentMatrix_zero_one {a : List ℕ} (ha_ne : a ≠ []) (ha : ∀ d ∈ a, 1 ≤ d) :
    1 ≤ convergentMatrix a 0 1 := by
  cases a with
  | nil => exact absurd rfl ha_ne
  | cons d rest =>
    rw [convergentMatrix_cons]
    simpa using one_le_convergentMatrix_one_one fun x hx ↦ ha x (List.mem_cons_of_mem d hx)

/-- For any string `a` of positive integers, `p_n ≤ q_n`. -/
theorem convergentMatrix_zero_one_le_one_one {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    convergentMatrix a 0 1 ≤ convergentMatrix a 1 1 := by
  cases a with
  | nil => simp
  | cons d _ =>
    rw [convergentMatrix_cons]
    simp only [Matrix.of_apply]
    exact le_trans (Nat.le_mul_of_pos_left _ (ha d List.mem_cons_self)) (Nat.le_add_left _ _)

/-- For any string `a` of positive integers of length at least `2`, `p_n < q_n`. -/
theorem convergentMatrix_zero_one_lt_one_one {a : List ℕ} (hlen : 2 ≤ a.length)
    (ha : ∀ d ∈ a, 1 ≤ d) : convergentMatrix a 0 1 < convergentMatrix a 1 1 := by
  rcases a with _ | ⟨d, rest⟩ <;> [simp at hlen; skip]
  have hrest_ne : rest ≠ [] := List.ne_nil_of_length_pos (by simp at hlen; omega)
  have hp := one_le_convergentMatrix_zero_one hrest_ne fun x hx ↦ ha x (List.mem_cons_of_mem d hx)
  have hmul := Nat.le_mul_of_pos_left (convergentMatrix rest 1 1) (ha d List.mem_cons_self)
  rw [convergentMatrix_cons]
  simp only [Matrix.of_apply]
  omega

/-- Rational evaluation `[0; a₁, …, aₙ] = p_n / q_n` from the second column of `C(a)`. -/
theorem cfListVal_eq_convergentMatrix_div {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    cfListVal a = (convergentMatrix a 0 1 : ℝ) / (convergentMatrix a 1 1 : ℝ) := by
  have hfin : cfListVal a = finEval (cfStringSeq a) a.length := by
    rw [cfListVal_def, finEval_def, cfStringSeq_zero, Nat.cast_zero, finEvalInt_def,
      map_range_cfStringSeq]
  rw [hfin, finEval_eq_div (one_le_cfStringSeq_of_pos ha), convergentMatrix_zero_one,
    convergentMatrix_one_one]

/-- Bridge from `cfListVal a` to the terminal convergent of `GenContFract.ofSimpList`. -/
theorem cfListVal_eq_convs_ofSimpList {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    cfListVal a = (ofSimpList (0 : ℝ) (a.map Nat.cast)).convs a.length := by
  rw [cfListVal_def, finEvalList_eq_convs_ofSimpList 0 ha, Int.cast_zero]

end ConvergentMatrices

end Papers.arxiv_2511_01992
