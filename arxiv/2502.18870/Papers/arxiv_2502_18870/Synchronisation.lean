module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns, "Chung-Graham and Zeckendorf
   representations", arXiv:2502.18870, https://arxiv.org/abs/2502.18870. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18870.Addition
public import Mathlib.Data.Nat.Digits.Defs

/-!
# Synchronised Sequences in Base-`k`, Zeckendorf, and Chung–Graham Numeration

This module formalizes the general synchronisation definitions (`(k, l)`-synchronised,
`k`-synchronised, Fibonacci-synchronised, and Chung–Graham-synchronised functions on `ℕ`) and the
unconditional equivalence between Fibonacci-synchronisation and Chung–Graham-synchronisation via
the conversion automaton `fibcg` from Section 4 of Rob Burns,
*Chung-Graham and Zeckendorf representations* (`arXiv:2502.18870`).

## Main declarations

* `Papers.arxiv_2502_18870.baseWordEval`, `Papers.arxiv_2502_18870.baseKLSyncLanguage`,
  `Papers.arxiv_2502_18870.IsBaseKLSynchronised`,
  `Papers.arxiv_2502_18870.IsBaseKSynchronised`: LSD base-`k` / `(k, l)`-synchronised functions
  defined via `Nat.ofDigits`.
* `Papers.arxiv_2502_18870.fibSyncLanguage`, `Papers.arxiv_2502_18870.mem_fibSyncLanguage_iff`,
  `Papers.arxiv_2502_18870.IsFibonacciSynchronised`: LSD Zeckendorf (Fibonacci) synchronisation.
* `Papers.arxiv_2502_18870.cgSyncLanguage`, `Papers.arxiv_2502_18870.mem_cgSyncLanguage_iff`,
  `Papers.arxiv_2502_18870.IsChungGrahamSynchronised`: LSD Chung–Graham synchronisation.
* `Papers.arxiv_2502_18870.walnut_cgSync_iff`,
  `Papers.arxiv_2502_18870.isChungGrahamSynchronised_of_isFibonacciSynchronised`,
  `Papers.arxiv_2502_18870.isFibonacciSynchronised_of_isChungGrahamSynchronised`,
  `Papers.arxiv_2502_18870.isFibonacciSynchronised_iff_isChungGrahamSynchronised`:
  equivalence between Fibonacci-synchronisation and Chung–Graham-synchronisation for arbitrary
  `f : ℕ → ℕ`, together with the Walnut existential formula relating `fibSyncLanguage f` and
  `cgSyncLanguage f` via `fibcgLanguage`.

## Source correspondence

* Section 4 (definitions of `(k, l)`-synchronised, `k`-synchronised, Fibonacci-synchronised, and
  Chung–Graham-synchronised functions): `baseWordEval`, `baseKLSyncLanguage`,
  `IsBaseKLSynchronised`, `IsBaseKSynchronised`, `fibSyncLanguage`, `IsFibonacciSynchronised`,
  `cgSyncLanguage`, `IsChungGrahamSynchronised`.
* Section 4 ("a function is Fibonacci synchronised if and only if it is
  Chung-Graham-synchronised"): `isFibonacciSynchronised_iff_isChungGrahamSynchronised`,
  `isChungGrahamSynchronised_of_isFibonacciSynchronised`,
  `isFibonacciSynchronised_of_isChungGrahamSynchronised`, `walnut_cgSync_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_18870

/-! ### Base-`k` and `(k, l)`-synchronised functions -/

/-- Least-significant-digit-first base-`k` evaluation of a word `w : List (Fin k)` via Mathlib's
canonical `Nat.ofDigits`. -/
def baseWordEval (k : ℕ) (w : List (Fin k)) : ℕ :=
  Nat.ofDigits k (w.map Fin.val)

/-- Definitional unfolding of `baseWordEval`. -/
theorem baseWordEval_def (k : ℕ) (w : List (Fin k)) :
    baseWordEval k w = Nat.ofDigits k (w.map Fin.val) := by
  unfold baseWordEval; rfl

@[simp, grind =]
theorem baseWordEval_nil (k : ℕ) : baseWordEval k ([] : List (Fin k)) = 0 := by
  simp [baseWordEval]

@[simp, grind =]
theorem baseWordEval_cons (k : ℕ) (a : Fin k) (w : List (Fin k)) :
    baseWordEval k (a :: w) = (a : ℕ) + k * baseWordEval k w := by
  simp [baseWordEval, Nat.ofDigits_cons]

@[simp, grind =]
theorem baseWordEval_append_replicate_zero (k : ℕ) [NeZero k] (w : List (Fin k)) (m : ℕ) :
    baseWordEval k (w ++ List.replicate m (0 : Fin k)) = baseWordEval k w := by
  simp [baseWordEval, List.map_append, List.map_replicate, Nat.ofDigits_append_replicate_zero]

/-- The LSD `(k, l)`-synchronising language of `f : ℕ → ℕ` over `Fin k × Fin l`, consisting of
equal-length pairs `(u, v)` whose base-`k` and base-`l` values satisfy `f (eval_k u) = eval_l v`.
-/
def baseKLSyncLanguage (k l : ℕ) (f : ℕ → ℕ) : Language (Fin k × Fin l) :=
  { p | f (baseWordEval k (p.map Prod.fst)) = baseWordEval l (p.map Prod.snd) }

/-- Definitional unfolding of `baseKLSyncLanguage`. -/
theorem baseKLSyncLanguage_def (k l : ℕ) (f : ℕ → ℕ) :
    baseKLSyncLanguage k l f =
      { p : List (Fin k × Fin l) |
        f (baseWordEval k (p.map Prod.fst)) = baseWordEval l (p.map Prod.snd) } := by
  unfold baseKLSyncLanguage; rfl

/-- Membership characterization for `baseKLSyncLanguage` on equal-length words `(u, v)`. -/
@[simp, grind =]
theorem mem_baseKLSyncLanguage_iff {k l : ℕ} {f : ℕ → ℕ} {u : List (Fin k)} {v : List (Fin l)}
    (huv : u.length = v.length) :
    List.zip u v ∈ baseKLSyncLanguage k l f ↔
      f (baseWordEval k u) = baseWordEval l v := by
  change f (baseWordEval k ((List.zip u v).map Prod.fst)) =
      baseWordEval l ((List.zip u v).map Prod.snd) ↔ _
  rw [map_fst_zip_eq huv, map_snd_zip_eq huv]

/-- A function `f : ℕ → ℕ` is `(k, l)`-synchronised if its LSD `(k, l)`-synchronising language
`baseKLSyncLanguage k l f` is regular. -/
def IsBaseKLSynchronised (k l : ℕ) (f : ℕ → ℕ) : Prop :=
  Language.IsRegular (baseKLSyncLanguage k l f)

/-- Definitional unfolding of `IsBaseKLSynchronised`. -/
theorem isBaseKLSynchronised_def (k l : ℕ) (f : ℕ → ℕ) :
    IsBaseKLSynchronised k l f ↔ Language.IsRegular (baseKLSyncLanguage k l f) := Iff.rfl

/-- A function `f : ℕ → ℕ` is `k`-synchronised if it is `(k, k)`-synchronised. -/
def IsBaseKSynchronised (k : ℕ) (f : ℕ → ℕ) : Prop :=
  IsBaseKLSynchronised k k f

/-- Definitional unfolding of `IsBaseKSynchronised`. -/
theorem isBaseKSynchronised_def (k : ℕ) (f : ℕ → ℕ) :
    IsBaseKSynchronised k f ↔ Language.IsRegular (baseKLSyncLanguage k k f) := Iff.rfl

/-! ### Fibonacci-synchronised and Chung–Graham-synchronised functions -/

/-- The LSD Fibonacci (Zeckendorf) synchronising language of `f : ℕ → ℕ` over `Fin 2 × Fin 2`,
accepting equal-length pairs `(x, y)` of valid Zeckendorf words with
`f (finWordEval x) = finWordEval y`. -/
def fibSyncLanguage (f : ℕ → ℕ) : Language (Fin 2 × Fin 2) :=
  { p | IsValidZeckWord (p.map Prod.fst) ∧
        IsValidZeckWord (p.map Prod.snd) ∧
        f (finWordEval (p.map Prod.fst)) = finWordEval (p.map Prod.snd) }

/-- Definitional unfolding of `fibSyncLanguage`. -/
theorem fibSyncLanguage_def (f : ℕ → ℕ) :
    fibSyncLanguage f =
      { p : List (Fin 2 × Fin 2) |
        IsValidZeckWord (p.map Prod.fst) ∧
        IsValidZeckWord (p.map Prod.snd) ∧
        f (finWordEval (p.map Prod.fst)) = finWordEval (p.map Prod.snd) } := by
  unfold fibSyncLanguage; rfl

/-- Membership characterization for `fibSyncLanguage` on equal-length binary words `(x, y)`. -/
@[simp, grind =]
theorem mem_fibSyncLanguage_iff {f : ℕ → ℕ} {x y : List (Fin 2)} (hxy : x.length = y.length) :
    List.zip x y ∈ fibSyncLanguage f ↔
      IsValidZeckWord x ∧ IsValidZeckWord y ∧ f (finWordEval x) = finWordEval y := by
  change IsValidZeckWord ((List.zip x y).map Prod.fst) ∧
      IsValidZeckWord ((List.zip x y).map Prod.snd) ∧
      f (finWordEval ((List.zip x y).map Prod.fst)) =
        finWordEval ((List.zip x y).map Prod.snd) ↔ _
  rw [map_fst_zip_eq hxy, map_snd_zip_eq hxy]

/-- A function `f : ℕ → ℕ` is Fibonacci-synchronised if `fibSyncLanguage f` is regular. -/
def IsFibonacciSynchronised (f : ℕ → ℕ) : Prop :=
  Language.IsRegular (fibSyncLanguage f)

/-- Definitional unfolding of `IsFibonacciSynchronised`. -/
theorem isFibonacciSynchronised_def (f : ℕ → ℕ) :
    IsFibonacciSynchronised f ↔ Language.IsRegular (fibSyncLanguage f) := Iff.rfl

/-- The LSD Chung–Graham synchronising language of `f : ℕ → ℕ` over `Fin 3 × Fin 3`, accepting
equal-length pairs `(u, v)` of valid Chung–Graham words with `f (finWordEval u) = finWordEval v`.
-/
def cgSyncLanguage (f : ℕ → ℕ) : Language (Fin 3 × Fin 3) :=
  { p | IsValidCGWord (p.map Prod.fst) ∧
        IsValidCGWord (p.map Prod.snd) ∧
        f (finWordEval (p.map Prod.fst)) = finWordEval (p.map Prod.snd) }

/-- Definitional unfolding of `cgSyncLanguage`. -/
theorem cgSyncLanguage_def (f : ℕ → ℕ) :
    cgSyncLanguage f =
      { p : List (Fin 3 × Fin 3) |
        IsValidCGWord (p.map Prod.fst) ∧
        IsValidCGWord (p.map Prod.snd) ∧
        f (finWordEval (p.map Prod.fst)) = finWordEval (p.map Prod.snd) } := by
  unfold cgSyncLanguage; rfl

/-- Membership characterization for `cgSyncLanguage` on equal-length ternary words `(u, v)`. -/
@[simp, grind =]
theorem mem_cgSyncLanguage_iff {f : ℕ → ℕ} {u v : List (Fin 3)} (huv : u.length = v.length) :
    List.zip u v ∈ cgSyncLanguage f ↔
      IsValidCGWord u ∧ IsValidCGWord v ∧ f (finWordEval u) = finWordEval v := by
  change IsValidCGWord ((List.zip u v).map Prod.fst) ∧
      IsValidCGWord ((List.zip u v).map Prod.snd) ∧
      f (finWordEval ((List.zip u v).map Prod.fst)) =
        finWordEval ((List.zip u v).map Prod.snd) ↔ _
  rw [map_fst_zip_eq huv, map_snd_zip_eq huv]

/-- A function `f : ℕ → ℕ` is Chung–Graham-synchronised if `cgSyncLanguage f` is regular. -/
def IsChungGrahamSynchronised (f : ℕ → ℕ) : Prop :=
  Language.IsRegular (cgSyncLanguage f)

/-- Definitional unfolding of `IsChungGrahamSynchronised`. -/
theorem isChungGrahamSynchronised_def (f : ℕ → ℕ) :
    IsChungGrahamSynchronised f ↔ Language.IsRegular (cgSyncLanguage f) := Iff.rfl

/-! ### Equivalence of Fibonacci-synchronisation and Chung–Graham-synchronisation -/

/-- Exact characterization of the equal-length Walnut existential formula
`∃ x y, |x| = |u| ∧ |y| = |v| ∧ fibSync(x, y) ∧ fibcg(x, u) ∧ fibcg(y, v)`: it accepts `(u, v)` if
and only if `(u, v) ∈ cgSyncLanguage f` and both evaluations fit in length-`|u|` Zeckendorf words
(`< F_{|u| + 2}`). -/
theorem walnut_cgSync_iff (f : ℕ → ℕ) (p : List (Fin 3 × Fin 3)) :
    (∃ xy : List (Fin 2 × Fin 2), p.length = xy.length ∧
      xy ∈ fibSyncLanguage f ∧
      ((List.zip p xy).map fun q ↦ (q.2.1, q.1.1)) ∈ fibcgLanguage ∧
      ((List.zip p xy).map fun q ↦ (q.2.2, q.1.2)) ∈ fibcgLanguage) ↔
    p ∈ cgSyncLanguage f ∧
      finWordEval (p.map Prod.fst) < Nat.fib (p.length + 2) ∧
      finWordEval (p.map Prod.snd) < Nat.fib (p.length + 2) := by
  rw [cgSyncLanguage_def]
  constructor
  · rintro ⟨xy, hlen, hsync, hfx, hfy⟩
    rw [fibSyncLanguage_def] at hsync
    rw [fibcgLanguage_def] at hfx hfy
    obtain ⟨hx, hy, hfxy⟩ := hsync
    obtain ⟨_, hu, hevx⟩ := hfx
    obtain ⟨_, hv, hevy⟩ := hfy
    have hmap_u : ((List.zip p xy).map fun q ↦ (q.2.1, q.1.1)).map Prod.snd =
        p.map Prod.fst := by
      apply List.ext_getElem (by simp [hlen]); intro i hi1 hi2; simp
    have hmap_v : ((List.zip p xy).map fun q ↦ (q.2.2, q.1.2)).map Prod.snd =
        p.map Prod.snd := by
      apply List.ext_getElem (by simp [hlen]); intro i hi1 hi2; simp
    have hmap_x : ((List.zip p xy).map fun q ↦ (q.2.1, q.1.1)).map Prod.fst =
        xy.map Prod.fst := by
      apply List.ext_getElem (by simp [hlen]); intro i hi1 hi2; simp
    have hmap_y : ((List.zip p xy).map fun q ↦ (q.2.2, q.1.2)).map Prod.fst =
        xy.map Prod.snd := by
      apply List.ext_getElem (by simp [hlen]); intro i hi1 hi2; simp
    rw [hmap_u] at hu hevx
    rw [hmap_v] at hv hevy
    rw [hmap_x] at hevx
    rw [hmap_y] at hevy
    have hlt_x : finWordEval (xy.map Prod.fst) < Nat.fib (p.length + 2) := by
      simpa [hlen] using finWordEval_lt_fib_of_isValidZeckWord hx
    have hlt_y : finWordEval (xy.map Prod.snd) < Nat.fib (p.length + 2) := by
      simpa [hlen] using finWordEval_lt_fib_of_isValidZeckWord hy
    exact ⟨⟨hu, hv, by rw [← hevx, hfxy, hevy]⟩, hevx ▸ hlt_x, hevy ▸ hlt_y⟩
  · rintro ⟨⟨hu, hv, heq⟩, hlt_u, hlt_v⟩
    let L := p.length
    let x := zeckendorfWord (finWordEval (p.map Prod.fst)) L
    let y := zeckendorfWord (finWordEval (p.map Prod.snd)) L
    have hx_len : x.length = L := length_zeckendorfWord _ _
    have hy_len : y.length = L := length_zeckendorfWord _ _
    refine ⟨List.zip x y, by simp [hx_len, hy_len, L], ?_, ?_, ?_⟩
    · rw [mem_fibSyncLanguage_iff (hx_len.trans hy_len.symm)]
      exact ⟨isValidZeckWord_zeckendorfWord _ _, isValidZeckWord_zeckendorfWord _ _, by
        rw [finWordEval_zeckendorfWord_of_lt_fib hlt_u,
          finWordEval_zeckendorfWord_of_lt_fib hlt_v, heq]⟩
    · have hmap : (List.zip p (List.zip x y)).map (fun q ↦ (q.2.1, q.1.1)) =
          List.zip x (p.map Prod.fst) := by
        apply List.ext_getElem (by simp [hx_len, hy_len, L]); intro i hi1 hi2; simp
      rw [hmap, mem_fibcgLanguage_iff (by simp [hx_len, L])]
      exact ⟨isValidZeckWord_zeckendorfWord _ _, hu, finWordEval_zeckendorfWord_of_lt_fib hlt_u⟩
    · have hmap : (List.zip p (List.zip x y)).map (fun q ↦ (q.2.2, q.1.2)) =
          List.zip y (p.map Prod.snd) := by
        apply List.ext_getElem (by simp [hx_len, hy_len, L]); intro i hi1 hi2; simp
      rw [hmap, mem_fibcgLanguage_iff (by simp [hy_len, L])]
      exact ⟨isValidZeckWord_zeckendorfWord _ _, hv, finWordEval_zeckendorfWord_of_lt_fib hlt_v⟩

/-- Every Fibonacci-synchronised function `f : ℕ → ℕ` is Chung–Graham-synchronised. -/
theorem isChungGrahamSynchronised_of_isFibonacciSynchronised {f : ℕ → ℕ}
    (hf : IsFibonacciSynchronised f) : IsChungGrahamSynchronised f := by
  let L1 : Language ((Fin 3 × Fin 3) × (Fin 2 × Fin 2)) :=
    (List.map Prod.snd) ⁻¹' fibSyncLanguage f
  let L2 : Language ((Fin 3 × Fin 3) × (Fin 2 × Fin 2)) :=
    (List.map fun q : (Fin 3 × Fin 3) × (Fin 2 × Fin 2) ↦ (q.2.1, q.1.1)) ⁻¹' fibcgLanguage
  let L3 : Language ((Fin 3 × Fin 3) × (Fin 2 × Fin 2)) :=
    (List.map fun q : (Fin 3 × Fin 3) × (Fin 2 × Fin 2) ↦ (q.2.2, q.1.2)) ⁻¹' fibcgLanguage
  have hpad : Language.IsRegular
      { p : List (Fin 3 × Fin 3) | ∃ xy : List (Fin 2 × Fin 2),
        p.length = xy.length ∧ List.zip p xy ∈ { q | q ∈ L1 ∧ q ∈ L2 ∧ q ∈ L3 } } :=
    isRegular_exists_snd
      (isRegular_inter (isRegular_comap _ hf)
        (isRegular_inter (isRegular_comap _ isRegular_fibcgLanguage)
          (isRegular_comap _ isRegular_fibcgLanguage)))
  have hquot := isRegular_preimage_append hpad [((0, 0) : Fin 3 × Fin 3)]
  suffices hlang : cgSyncLanguage f =
      { w : List (Fin 3 × Fin 3) |
        w ++ [((0, 0) : Fin 3 × Fin 3)] ∈
          { p : List (Fin 3 × Fin 3) | ∃ xy : List (Fin 2 × Fin 2),
            p.length = xy.length ∧ List.zip p xy ∈ { q | q ∈ L1 ∧ q ∈ L2 ∧ q ∈ L3 } } } by
    rw [isChungGrahamSynchronised_def, hlang]
    exact hquot
  ext w
  have heq_ex :
      (∃ xy : List (Fin 2 × Fin 2), (w ++ [(0, 0)]).length = xy.length ∧
        (List.zip (w ++ [(0, 0)]) xy).map Prod.snd ∈ fibSyncLanguage f ∧
        ((List.zip (w ++ [(0, 0)]) xy).map fun q ↦ (q.2.1, q.1.1)) ∈ fibcgLanguage ∧
        ((List.zip (w ++ [(0, 0)]) xy).map fun q ↦ (q.2.2, q.1.2)) ∈ fibcgLanguage) ↔
      (w ++ [(0, 0)]) ∈ cgSyncLanguage f ∧
        finWordEval ((w ++ [(0, 0)]).map Prod.fst) < Nat.fib ((w ++ [(0, 0)]).length + 2) ∧
        finWordEval ((w ++ [(0, 0)]).map Prod.snd) < Nat.fib ((w ++ [(0, 0)]).length + 2) := by
    have hrew : ∀ xy : List (Fin 2 × Fin 2), (w ++ [(0, 0)]).length = xy.length →
        (List.zip (w ++ [(0, 0)]) xy).map Prod.snd = xy := fun _ h ↦ map_snd_zip_eq h
    constructor
    · rintro ⟨xy, hlen, h1, h2, h3⟩
      exact (walnut_cgSync_iff f (w ++ [(0, 0)])).mp ⟨xy, hlen, hrew xy hlen ▸ h1, h2, h3⟩
    · intro h
      obtain ⟨xy, hlen, h1, h2, h3⟩ := (walnut_cgSync_iff f (w ++ [(0, 0)])).mpr h
      exact ⟨xy, hlen, (hrew xy hlen).symm ▸ h1, h2, h3⟩
  change w ∈ cgSyncLanguage f ↔
    ∃ xy : List (Fin 2 × Fin 2), (w ++ [(0, 0)]).length = xy.length ∧
      (List.zip (w ++ [(0, 0)]) xy).map Prod.snd ∈ fibSyncLanguage f ∧
      ((List.zip (w ++ [(0, 0)]) xy).map fun q ↦ (q.2.1, q.1.1)) ∈ fibcgLanguage ∧
      ((List.zip (w ++ [(0, 0)]) xy).map fun q ↦ (q.2.2, q.1.2)) ∈ fibcgLanguage
  rw [heq_ex]
  rw [cgSyncLanguage_def]
  have hmap1 : (w ++ [((0, 0) : Fin 3 × Fin 3)]).map Prod.fst =
      w.map Prod.fst ++ List.replicate 1 (0 : Fin 3) := by
    simp [List.replicate_one]
  have hmap2 : (w ++ [((0, 0) : Fin 3 × Fin 3)]).map Prod.snd =
      w.map Prod.snd ++ List.replicate 1 (0 : Fin 3) := by
    simp [List.replicate_one]
  constructor
  · rintro ⟨hu, hv, heq⟩
    have hlt_u : finWordEval (w.map Prod.fst) < Nat.fib ((w ++ [(0, 0)]).length + 2) := by
      simpa using finWordEval_lt_fib_add_three_of_isValidCGWord hu
    have hlt_v : finWordEval (w.map Prod.snd) < Nat.fib ((w ++ [(0, 0)]).length + 2) := by
      simpa using finWordEval_lt_fib_add_three_of_isValidCGWord hv
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hmap1, isValidCGWord_append_replicate_zero]; exact hu
    · rw [hmap2, isValidCGWord_append_replicate_zero]; exact hv
    · rw [hmap1, hmap2, finWordEval_append_replicate_zero, finWordEval_append_replicate_zero]
      exact heq
    · rw [hmap1, finWordEval_append_replicate_zero]; exact hlt_u
    · rw [hmap2, finWordEval_append_replicate_zero]; exact hlt_v
  · rintro ⟨⟨hu, hv, heq⟩, _, _⟩
    rw [hmap1, isValidCGWord_append_replicate_zero] at hu
    rw [hmap2, isValidCGWord_append_replicate_zero] at hv
    rw [hmap1, hmap2, finWordEval_append_replicate_zero, finWordEval_append_replicate_zero] at heq
    exact ⟨hu, hv, heq⟩

/-- Every Chung–Graham-synchronised function `f : ℕ → ℕ` is Fibonacci-synchronised. -/
theorem isFibonacciSynchronised_of_isChungGrahamSynchronised {f : ℕ → ℕ}
    (hf : IsChungGrahamSynchronised f) : IsFibonacciSynchronised f := by
  let L1 : Language ((Fin 2 × Fin 2) × (Fin 3 × Fin 3)) :=
    (List.map Prod.snd) ⁻¹' cgSyncLanguage f
  let L2 : Language ((Fin 2 × Fin 2) × (Fin 3 × Fin 3)) :=
    (List.map fun q : (Fin 2 × Fin 2) × (Fin 3 × Fin 3) ↦ (q.1.1, q.2.1)) ⁻¹' fibcgLanguage
  let L3 : Language ((Fin 2 × Fin 2) × (Fin 3 × Fin 3)) :=
    (List.map fun q : (Fin 2 × Fin 2) × (Fin 3 × Fin 3) ↦ (q.1.2, q.2.2)) ⁻¹' fibcgLanguage
  have hreg : Language.IsRegular
      { p : List (Fin 2 × Fin 2) | ∃ uv : List (Fin 3 × Fin 3),
        p.length = uv.length ∧ List.zip p uv ∈ { q | q ∈ L1 ∧ q ∈ L2 ∧ q ∈ L3 } } :=
    isRegular_exists_snd
      (isRegular_inter (isRegular_comap _ hf)
        (isRegular_inter (isRegular_comap _ isRegular_fibcgLanguage)
          (isRegular_comap _ isRegular_fibcgLanguage)))
  suffices hlang : fibSyncLanguage f =
      { p : List (Fin 2 × Fin 2) | ∃ uv : List (Fin 3 × Fin 3),
        p.length = uv.length ∧ List.zip p uv ∈ { q | q ∈ L1 ∧ q ∈ L2 ∧ q ∈ L3 } } by
    rw [isFibonacciSynchronised_def, hlang]
    exact hreg
  ext p
  change p ∈ fibSyncLanguage f ↔
    ∃ uv : List (Fin 3 × Fin 3), p.length = uv.length ∧
      (List.zip p uv).map Prod.snd ∈ cgSyncLanguage f ∧
      ((List.zip p uv).map fun q ↦ (q.1.1, q.2.1)) ∈ fibcgLanguage ∧
      ((List.zip p uv).map fun q ↦ (q.1.2, q.2.2)) ∈ fibcgLanguage
  rw [fibSyncLanguage_def]
  constructor
  · rintro ⟨hx, hy, heq⟩
    let L := p.length
    let u := cgWord (finWordEval (p.map Prod.fst)) L
    let v := cgWord (finWordEval (p.map Prod.snd)) L
    have hu_len : u.length = L := length_cgWord _ _
    have hv_len : v.length = L := length_cgWord _ _
    have hfib_le : Nat.fib (L + 2) ≤ Nat.fib (2 * ((L + 1) / 2) + 2) :=
      Nat.fib_mono (by omega)
    have hlt_x : finWordEval (p.map Prod.fst) < Nat.fib (2 * ((L + 1) / 2) + 2) :=
      lt_of_lt_of_le (by simpa [L] using finWordEval_lt_fib_of_isValidZeckWord hx) hfib_le
    have hlt_y : finWordEval (p.map Prod.snd) < Nat.fib (2 * ((L + 1) / 2) + 2) :=
      lt_of_lt_of_le (by simpa [L] using finWordEval_lt_fib_of_isValidZeckWord hy) hfib_le
    refine ⟨List.zip u v, by simp [hu_len, hv_len, L], ?_, ?_, ?_⟩
    · rw [map_snd_zip_eq (by simp [hu_len, hv_len, L]),
        mem_cgSyncLanguage_iff (hu_len.trans hv_len.symm)]
      exact ⟨isValidCGWord_cgWord _ _, isValidCGWord_cgWord _ _, by
        rw [finWordEval_cgWord_of_lt_fib hlt_x, finWordEval_cgWord_of_lt_fib hlt_y, heq]⟩
    · have hmap : (List.zip p (List.zip u v)).map (fun q ↦ (q.1.1, q.2.1)) =
          List.zip (p.map Prod.fst) u := by
        apply List.ext_getElem (by simp [hu_len, hv_len, L]); intro i hi1 hi2; simp
      rw [hmap, mem_fibcgLanguage_iff (by simp [hu_len, L])]
      exact ⟨hx, isValidCGWord_cgWord _ _, (finWordEval_cgWord_of_lt_fib hlt_x).symm⟩
    · have hmap : (List.zip p (List.zip u v)).map (fun q ↦ (q.1.2, q.2.2)) =
          List.zip (p.map Prod.snd) v := by
        apply List.ext_getElem (by simp [hu_len, hv_len, L]); intro i hi1 hi2; simp
      rw [hmap, mem_fibcgLanguage_iff (by simp [hv_len, L])]
      exact ⟨hy, isValidCGWord_cgWord _ _, (finWordEval_cgWord_of_lt_fib hlt_y).symm⟩
  · rintro ⟨uv, hlen, hcg, hfx, hfy⟩
    rw [map_snd_zip_eq hlen, cgSyncLanguage_def] at hcg
    rw [fibcgLanguage_def] at hfx hfy
    obtain ⟨_, _, hfuv⟩ := hcg
    obtain ⟨hx, _, hevx⟩ := hfx
    obtain ⟨hy, _, hevy⟩ := hfy
    have hmap_x : ((List.zip p uv).map fun q ↦ (q.1.1, q.2.1)).map Prod.fst =
        p.map Prod.fst := by
      apply List.ext_getElem (by simp [hlen]); intro i hi1 hi2; simp
    have hmap_y : ((List.zip p uv).map fun q ↦ (q.1.2, q.2.2)).map Prod.fst =
        p.map Prod.snd := by
      apply List.ext_getElem (by simp [hlen]); intro i hi1 hi2; simp
    have hmap_u : ((List.zip p uv).map fun q ↦ (q.1.1, q.2.1)).map Prod.snd =
        uv.map Prod.fst := by
      apply List.ext_getElem (by simp [hlen]); intro i hi1 hi2; simp
    have hmap_v : ((List.zip p uv).map fun q ↦ (q.1.2, q.2.2)).map Prod.snd =
        uv.map Prod.snd := by
      apply List.ext_getElem (by simp [hlen]); intro i hi1 hi2; simp
    rw [hmap_x] at hx hevx
    rw [hmap_y] at hy hevy
    rw [hmap_u] at hevx
    rw [hmap_v] at hevy
    exact ⟨hx, hy, by rw [hevx, hfuv, ← hevy]⟩

/-- Section 4 main equivalence: a function `f : ℕ → ℕ` is Fibonacci-synchronised if and only if
it is Chung–Graham-synchronised. -/
theorem isFibonacciSynchronised_iff_isChungGrahamSynchronised (f : ℕ → ℕ) :
    IsFibonacciSynchronised f ↔ IsChungGrahamSynchronised f :=
  ⟨isChungGrahamSynchronised_of_isFibonacciSynchronised,
   isFibonacciSynchronised_of_isChungGrahamSynchronised⟩

end Papers.arxiv_2502_18870
