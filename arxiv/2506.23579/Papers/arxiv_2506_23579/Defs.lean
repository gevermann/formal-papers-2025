module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, Ana Maria Acu, Margareta
   Heilmann, Ioan Raşa, "Kernels for composition of positive linear operators",
   arXiv:2506.23579 (v1), https://arxiv.org/abs/2506.23579v1, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130052. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.Durrmeyer.Bernstein
public import PaperLib.Analysis.Approximation.Durrmeyer.SzaszMirakjan

/-!
# Recursive Composition Kernels for Positive Integral Operators (`arXiv:2506.23579v1`, Section 1)

Defines the recursively composed integral kernels $K_{n_r, \dots, n_1}$ and operator compositions
$L_{n_r} \circ \cdots \circ L_{n_1}$ from Section 1 of Abel, Acu, Heilmann, and Raşa
(`arXiv:2506.23579v1`) for both classical Bernstein–Durrmeyer operators on $[0, 1]$ and
Szász–Mirakjan–Durrmeyer operators on $[0, \infty)$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_23579.bernsteinCompKernel`, `Papers.arxiv_2506_23579.bernsteinCompOp`,
  `Papers.arxiv_2506_23579.bernsteinCompCLM`, and tuple interfaces
  `bernsteinCompKernelTuple`, `bernsteinCompOpTuple`, `bernsteinCompCLMTuple`.
* `Papers.arxiv_2506_23579.bernsteinMinDeg`,
  `Papers.arxiv_2506_23579.bernsteinCompKernel_eq_sum_shiftedLegendreRodrigues`,
  `Papers.arxiv_2506_23579.bernsteinCompOp_eq_integral`.
* `Papers.arxiv_2506_23579.szaszCompKernel`, `Papers.arxiv_2506_23579.szaszCompOp`, and tuple
  interfaces `szaszCompKernelTuple`, `szaszCompKernelForward`, `szaszCompOpTuple`.

## Source correspondence

* `AAHR-Kernel-representations-arXiv.tex`, Section 1
  (`\label{intro}`, lines 138–155) and Section 2 spectral composition formulas (lines 204–220).

## Formalization Notes

None in Section 1.
-/

public section
noncomputable section

open MeasureTheory Polynomial Set
open scoped Topology ENNReal

namespace Papers.arxiv_2506_23579

/-! ### Recursive Bernstein–Durrmeyer Composition Kernels and Operators -/

/-- Minimum degree $\min \{n_1, \dots, n_r\}$ of a list of Bernstein–Durrmeyer indices
`[n_r, ..., n_1]` (defaulting to `0` on the empty list). -/
def bernsteinMinDeg : List ℕ → ℕ
  | [] => 0
  | [n] => n
  | m :: n :: ns => min m (bernsteinMinDeg (n :: ns))

@[simp, grind =]
theorem bernsteinMinDeg_nil : bernsteinMinDeg [] = 0 := by rfl

@[simp, grind =]
theorem bernsteinMinDeg_singleton (n : ℕ) : bernsteinMinDeg [n] = n := by rfl

@[simp, grind =]
theorem bernsteinMinDeg_cons_cons (m n : ℕ) (ns : List ℕ) :
    bernsteinMinDeg (m :: n :: ns) = min m (bernsteinMinDeg (n :: ns)) := by rfl

/-- Recursive unfolding of `bernsteinMinDeg` on a nonempty tail. -/
theorem bernsteinMinDeg_cons_of_ne_nil (m : ℕ) {ns : List ℕ} (hns : ns ≠ []) :
    bernsteinMinDeg (m :: ns) = min m (bernsteinMinDeg ns) := by
  cases ns with
  | nil => contradiction
  | cons n rest => rfl

/-- Minimum degree of a two-element Bernstein–Durrmeyer index list. -/
theorem bernsteinMinDeg_two (m n : ℕ) : bernsteinMinDeg [m, n] = min m n := by rfl

/-- Minimum degree of a three-element Bernstein–Durrmeyer index list. -/
theorem bernsteinMinDeg_three (n₃ n₂ n₁ : ℕ) :
    bernsteinMinDeg [n₃, n₂, n₁] = min n₃ (min n₂ n₁) := by rfl

/-- `bernsteinMinDeg l` is bounded above by every member of `l`. -/
theorem bernsteinMinDeg_le_of_mem {l : List ℕ} {m : ℕ} (hm : m ∈ l) :
    bernsteinMinDeg l ≤ m := by
  induction l with
  | nil => simp at hm
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hm
      subst hm
      exact le_rfl
    | cons b tail =>
      simp only [bernsteinMinDeg_cons_cons, List.mem_cons] at hm ⊢
      rcases hm with rfl | hmem
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih (List.mem_cons.mpr hmem))

/-- Every nonempty list achieves its minimum degree `bernsteinMinDeg l` at some element of `l`. -/
theorem exists_mem_eq_bernsteinMinDeg {l : List ℕ} (hl : l ≠ []) :
    ∃ m ∈ l, bernsteinMinDeg l = m := by
  induction l with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨a, by simp, rfl⟩
    | cons b tail =>
      obtain ⟨m, hm_mem, hm_eq⟩ := ih (List.cons_ne_nil b tail)
      simp only [bernsteinMinDeg_cons_cons, hm_eq]
      rcases le_total a m with ham | hma
      · exact ⟨a, by simp, min_eq_left ham⟩
      · exact ⟨m, List.mem_cons_of_mem a hm_mem, min_eq_right hma⟩

@[simp]
theorem bernsteinMinDeg_replicate {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    bernsteinMinDeg (List.replicate r n) = n := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases r with _ | r
    · simp
    · rw [List.replicate_succ, bernsteinMinDeg_cons_of_ne_nil n (by simp), ih (by omega), min_self]

/-- Recursively defined composition kernel $K_{n_r, \dots, n_1}(x, y)$ for the Bernstein–Durrmeyer
composition $M_{n_r} \circ \cdots \circ M_{n_1}$, indexed by the operator list `[n_r, ..., n_1]`:
$K_{[n_1]}(x, y) = K_{n_1}(x, y)$ and
$K_{n_r :: \ell}(x, y) = \int_0^1 K_\ell(t, y)\, K_{n_r}(x, t)\,\mathrm{d}t$. -/
def bernsteinCompKernel : List ℕ → ℝ → ℝ → ℝ
  | [] => fun _ _ ↦ 0
  | [n] => bernsteinDurrmeyerKernel n
  | m :: n :: ns => fun x y ↦
      ∫ t in Set.Icc (0 : ℝ) 1,
        bernsteinCompKernel (n :: ns) t y * bernsteinDurrmeyerKernel m x t

@[simp, grind =]
theorem bernsteinCompKernel_nil (x y : ℝ) : bernsteinCompKernel [] x y = 0 := by rfl

@[simp, grind =]
theorem bernsteinCompKernel_singleton (n : ℕ) (x y : ℝ) :
    bernsteinCompKernel [n] x y = bernsteinDurrmeyerKernel n x y := by rfl

@[simp, grind =]
theorem bernsteinCompKernel_cons_cons (m n : ℕ) (ns : List ℕ) (x y : ℝ) :
    bernsteinCompKernel (m :: n :: ns) x y =
      ∫ t in Set.Icc (0 : ℝ) 1,
        bernsteinCompKernel (n :: ns) t y * bernsteinDurrmeyerKernel m x t := by rfl

/-- Recursive step for `bernsteinCompKernel` on a nonempty tail. -/
theorem bernsteinCompKernel_cons_of_ne_nil (m : ℕ) {ns : List ℕ} (hns : ns ≠ []) (x y : ℝ) :
    bernsteinCompKernel (m :: ns) x y =
      ∫ t in Set.Icc (0 : ℝ) 1,
        bernsteinCompKernel ns t y * bernsteinDurrmeyerKernel m x t := by
  cases ns with
  | nil => contradiction
  | cons n rest => rfl

/-- Two-operator composition kernel
$K_{m, n}(x, y) = \int_0^1 K_n(t, y)\, K_m(x, t)\,\mathrm{d}t$. -/
theorem bernsteinCompKernel_two (m n : ℕ) (x y : ℝ) :
    bernsteinCompKernel [m, n] x y =
      ∫ t in Set.Icc (0 : ℝ) 1,
        bernsteinDurrmeyerKernel n t y * bernsteinDurrmeyerKernel m x t := by rfl

/-- Three-operator composition kernel $K_{n_3, n_2, n_1}(x, y)$. -/
theorem bernsteinCompKernel_three (n₃ n₂ n₁ : ℕ) (x y : ℝ) :
    bernsteinCompKernel [n₃, n₂, n₁] x y =
      ∫ t in Set.Icc (0 : ℝ) 1,
        bernsteinCompKernel [n₂, n₁] t y * bernsteinDurrmeyerKernel n₃ x t := by rfl

/-- Pointwise composition $(M_{n_r} \circ \cdots \circ M_{n_1}) f$ for a list `[n_r, ..., n_1]` of
Bernstein–Durrmeyer degrees. -/
def bernsteinCompOp (l : List ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  l.foldr bernsteinDurrmeyer f

theorem bernsteinCompOp_def (l : List ℕ) (f : ℝ → ℝ) :
    bernsteinCompOp l f = l.foldr bernsteinDurrmeyer f := by rfl

@[simp, grind =]
theorem bernsteinCompOp_nil (f : ℝ → ℝ) : bernsteinCompOp [] f = f := by rfl

@[simp, grind =]
theorem bernsteinCompOp_cons (n : ℕ) (ns : List ℕ) (f : ℝ → ℝ) :
    bernsteinCompOp (n :: ns) f = bernsteinDurrmeyer n (bernsteinCompOp ns f) := by rfl

/-- Single-operator specialization of `bernsteinCompOp`. -/
theorem bernsteinCompOp_singleton (n : ℕ) (f : ℝ → ℝ) :
    bernsteinCompOp [n] f = bernsteinDurrmeyer n f := by rfl

@[simp]
theorem bernsteinCompOp_replicate (r n : ℕ) (f : ℝ → ℝ) :
    bernsteinCompOp (List.replicate r n) f = (bernsteinDurrmeyer n)^[r] f := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, bernsteinCompOp_cons, ih, Function.iterate_succ_apply']

/-- Continuous linear operator composition $M_{n_r} \circ \cdots \circ M_{n_1}$ in the Banach
algebra of bounded linear operators on $L^1([0, 1])$. -/
def bernsteinCompCLM (l : List ℕ) :
    Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  l.foldr (fun n T ↦ bernsteinDurrmeyerCLM n ∘L T) (ContinuousLinearMap.id ℝ _)

theorem bernsteinCompCLM_def (l : List ℕ) :
    bernsteinCompCLM l =
      l.foldr (fun n T ↦ bernsteinDurrmeyerCLM n ∘L T) (ContinuousLinearMap.id ℝ _) := by rfl

@[simp, grind =]
theorem bernsteinCompCLM_nil :
    bernsteinCompCLM [] = ContinuousLinearMap.id ℝ _ := by rfl

@[simp, grind =]
theorem bernsteinCompCLM_cons (n : ℕ) (ns : List ℕ) :
    bernsteinCompCLM (n :: ns) = bernsteinDurrmeyerCLM n ∘L bernsteinCompCLM ns := by rfl

/-- Single-operator specialization of `bernsteinCompCLM`. -/
theorem bernsteinCompCLM_singleton (n : ℕ) :
    bernsteinCompCLM [n] = bernsteinDurrmeyerCLM n := by
  simp [bernsteinCompCLM_cons]

@[simp]
theorem bernsteinCompCLM_replicate (r n : ℕ) :
    bernsteinCompCLM (List.replicate r n) = (bernsteinDurrmeyerCLM n) ^ r := by
  induction r with
  | zero => simp; rfl
  | succ r ih =>
    rw [List.replicate_succ, bernsteinCompCLM_cons, ih, pow_succ', ContinuousLinearMap.mul_def]

/-- Reversed index list `[n_{r-1}, ..., n_0]` corresponding to $M_{n_r} \circ \cdots \circ M_{n_1}$
for a tuple `ns : Fin r → ℕ` (where `ns 0` is $n_1$ and `ns ⟨r - 1, _⟩` is $n_r$). -/
def bernsteinCompList {r : ℕ} (ns : Fin r → ℕ) : List ℕ :=
  List.ofFn (fun i : Fin r ↦ ns i.rev)

theorem bernsteinCompList_def {r : ℕ} (ns : Fin r → ℕ) :
    bernsteinCompList ns = List.ofFn (fun i : Fin r ↦ ns i.rev) := by rfl

@[simp]
theorem length_bernsteinCompList {r : ℕ} (ns : Fin r → ℕ) :
    (bernsteinCompList ns).length = r := by
  simp [bernsteinCompList]

/-- Nonemptiness of `bernsteinCompList ns` when $1 \le r$. -/
theorem bernsteinCompList_ne_nil {r : ℕ} (hr : 1 ≤ r) (ns : Fin r → ℕ) :
    bernsteinCompList ns ≠ [] := by
  intro h
  have hlen := congr_arg List.length h
  simp only [length_bernsteinCompList, List.length_nil] at hlen
  omega

/-- Tuple-indexed composition kernel $K_{n_r, \dots, n_1}(x, y)$ for `ns : Fin r → ℕ`. -/
def bernsteinCompKernelTuple {r : ℕ} (ns : Fin r → ℕ) (x y : ℝ) : ℝ :=
  bernsteinCompKernel (bernsteinCompList ns) x y

theorem bernsteinCompKernelTuple_def {r : ℕ} (ns : Fin r → ℕ) :
    bernsteinCompKernelTuple ns = bernsteinCompKernel (bernsteinCompList ns) := by rfl

@[simp, grind =]
theorem bernsteinCompKernelTuple_apply {r : ℕ} (ns : Fin r → ℕ) (x y : ℝ) :
    bernsteinCompKernelTuple ns x y = bernsteinCompKernel (bernsteinCompList ns) x y := by rfl

/-- Tuple-indexed pointwise operator composition $(M_{n_r} \circ \cdots \circ M_{n_1}) f$. -/
def bernsteinCompOpTuple {r : ℕ} (ns : Fin r → ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  bernsteinCompOp (bernsteinCompList ns) f

theorem bernsteinCompOpTuple_def {r : ℕ} (ns : Fin r → ℕ) (f : ℝ → ℝ) :
    bernsteinCompOpTuple ns f = bernsteinCompOp (bernsteinCompList ns) f := by rfl

@[simp, grind =]
theorem bernsteinCompOpTuple_apply {r : ℕ} (ns : Fin r → ℕ) (f : ℝ → ℝ) (x : ℝ) :
    bernsteinCompOpTuple ns f x = bernsteinCompOp (bernsteinCompList ns) f x := by rfl

/-- Tuple-indexed continuous linear operator composition $M_{n_r} \circ \cdots \circ M_{n_1}$ on
$L^1([0, 1])$. -/
def bernsteinCompCLMTuple {r : ℕ} (ns : Fin r → ℕ) :
    Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  bernsteinCompCLM (bernsteinCompList ns)

theorem bernsteinCompCLMTuple_def {r : ℕ} (ns : Fin r → ℕ) :
    bernsteinCompCLMTuple ns = bernsteinCompCLM (bernsteinCompList ns) := by rfl

/-- Spectral expansion of the recursively composed Bernstein–Durrmeyer kernel $K_{n_r, \dots, n_1}$
in terms of the orthonormal shifted Legendre polynomials $Q_k$. -/
theorem bernsteinCompKernel_eq_sum_shiftedLegendreRodrigues {l : List ℕ} (hl : l ≠ []) (x y : ℝ) :
    bernsteinCompKernel l x y =
      ∑ k ∈ Finset.range (bernsteinMinDeg l + 1),
        (l.map fun m ↦ bernsteinDurrmeyerEigenval m k).prod *
          (shiftedLegendreRodrigues k).eval x * (shiftedLegendreRodrigues k).eval y := by
  induction l generalizing x y with
  | nil => contradiction
  | cons m rest ih =>
    cases rest with
    | nil =>
      simpa [bernsteinCompKernel_singleton, bernsteinMinDeg_singleton] using
        bernsteinDurrmeyerKernel_eq_sum_shiftedLegendreRodrigues m x y
    | cons n tail =>
      have hne : n :: tail ≠ [] := List.cons_ne_nil n tail
      rw [bernsteinCompKernel_cons_of_ne_nil m hne, bernsteinMinDeg_cons_of_ne_nil m hne]
      have hfun :
          (fun t : ℝ ↦ bernsteinCompKernel (n :: tail) t y * bernsteinDurrmeyerKernel m x t) =
            fun t : ℝ ↦
              ∑ k ∈ Finset.range (bernsteinMinDeg (n :: tail) + 1),
                ((n :: tail).map fun j ↦ bernsteinDurrmeyerEigenval j k).prod *
                  (shiftedLegendreRodrigues k).eval y *
                  ((shiftedLegendreRodrigues k).eval t * bernsteinDurrmeyerKernel m t x) := by
        ext t
        rw [ih hne t y, bernsteinDurrmeyerKernel_comm m x t, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hfun, integral_finsetSum _ fun k _ ↦
        ((by fun_prop : Continuous fun t : ℝ ↦ _)).integrableOn_Icc]
      have hterm (k : ℕ) :
          ∫ t in Set.Icc (0 : ℝ) 1,
              ((n :: tail).map fun j ↦ bernsteinDurrmeyerEigenval j k).prod *
                (shiftedLegendreRodrigues k).eval y *
                ((shiftedLegendreRodrigues k).eval t * bernsteinDurrmeyerKernel m t x) =
            ((m :: n :: tail).map fun j ↦ bernsteinDurrmeyerEigenval j k).prod *
              (shiftedLegendreRodrigues k).eval x * (shiftedLegendreRodrigues k).eval y := by
        rw [integral_const_mul]
        have hMk :
            ∫ t in Set.Icc (0 : ℝ) 1,
                (shiftedLegendreRodrigues k).eval t * bernsteinDurrmeyerKernel m t x =
              bernsteinDurrmeyerEigenval m k * (shiftedLegendreRodrigues k).eval x := by
          have hsym :
              (fun t : ℝ ↦ (shiftedLegendreRodrigues k).eval t * bernsteinDurrmeyerKernel m t x) =
                fun t : ℝ ↦
                  (shiftedLegendreRodrigues k).eval t * bernsteinDurrmeyerKernel m x t := by
            ext t
            rw [bernsteinDurrmeyerKernel_comm m t x]
          rw [hsym, ← bernsteinDurrmeyer_apply]
          exact bernsteinDurrmeyer_shiftedLegendreRodrigues m k x
        have hprod :
            ((m :: n :: tail).map fun j ↦ bernsteinDurrmeyerEigenval j k).prod =
              bernsteinDurrmeyerEigenval m k *
                ((n :: tail).map fun j ↦ bernsteinDurrmeyerEigenval j k).prod := rfl
        rw [hMk, hprod]
        ring
      simp_rw [hterm]
      symm
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right _ _))) ?_
      intro k hk hknot
      have hmk : m < k := by
        have hlt : min m (bernsteinMinDeg (n :: tail)) < k := by
          simp only [Finset.mem_range, not_lt] at hknot
          exact hknot
        have hle : k ≤ bernsteinMinDeg (n :: tail) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        omega
      have hprod :
          ((m :: n :: tail).map fun j ↦ bernsteinDurrmeyerEigenval j k).prod =
            bernsteinDurrmeyerEigenval m k *
              ((n :: tail).map fun j ↦ bernsteinDurrmeyerEigenval j k).prod := rfl
      rw [hprod, bernsteinDurrmeyerEigenval_of_lt hmk]
      simp

/-- Continuity of the recursively composed Bernstein–Durrmeyer kernel on $\mathbb{R}^2$. -/
theorem continuous_bernsteinCompKernel (l : List ℕ) :
    Continuous fun p : ℝ × ℝ ↦ bernsteinCompKernel l p.1 p.2 := by
  by_cases hl : l = []
  · subst hl
    have h0 : (fun p : ℝ × ℝ ↦ bernsteinCompKernel [] p.1 p.2) = fun _ ↦ 0 := by
      ext p; simp
    rw [h0]
    exact continuous_const
  · have h :
        (fun p : ℝ × ℝ ↦ bernsteinCompKernel l p.1 p.2) =
          fun p : ℝ × ℝ ↦
            ∑ k ∈ Finset.range (bernsteinMinDeg l + 1),
              (l.map fun m ↦ bernsteinDurrmeyerEigenval m k).prod *
                (shiftedLegendreRodrigues k).eval p.1 *
                (shiftedLegendreRodrigues k).eval p.2 := by
      ext p
      exact bernsteinCompKernel_eq_sum_shiftedLegendreRodrigues hl p.1 p.2
    rw [h]
    fun_prop

/-- Integral-kernel representation $((M_{n_r} \circ \cdots \circ M_{n_1}) f)(x) =
\int_0^1 f(y)\, K_{n_r, \dots, n_1}(x, y)\,\mathrm{d}y$ for every $f \in L^1([0, 1])$. -/
theorem bernsteinCompOp_eq_integral {l : List ℕ} (hl : l ≠ []) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    bernsteinCompOp l f x =
      ∫ y in Set.Icc (0 : ℝ) 1, f y * bernsteinCompKernel l x y := by
  have hspec :
      bernsteinCompOp l f x =
        ∑ k ∈ Finset.range (bernsteinMinDeg l + 1),
          (l.map fun m ↦ bernsteinDurrmeyerEigenval m k).prod *
            (∫ y in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues k).eval y * f y) *
            (shiftedLegendreRodrigues k).eval x := by
    induction l generalizing x with
    | nil => contradiction
    | cons m rest ih =>
      cases rest with
      | nil =>
        simpa [bernsteinCompOp_singleton, bernsteinMinDeg_singleton] using
          bernsteinDurrmeyer_eq_sum_shiftedLegendreRodrigues m hf x
      | cons n tail =>
        have hne : n :: tail ≠ [] := List.cons_ne_nil n tail
        rw [bernsteinCompOp_cons, bernsteinMinDeg_cons_of_ne_nil m hne]
        have hfun :
            bernsteinCompOp (n :: tail) f =
              fun t : ℝ ↦
                ∑ k ∈ Finset.range (bernsteinMinDeg (n :: tail) + 1),
                  (((n :: tail).map fun j ↦ bernsteinDurrmeyerEigenval j k).prod *
                    (∫ y in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues k).eval y * f y)) *
                    (shiftedLegendreRodrigues k).eval t := by
          ext t
          exact ih hne t
        rw [hfun, bernsteinDurrmeyer_apply]
        have hint :
            ∫ t in Set.Icc (0 : ℝ) 1,
                (∑ k ∈ Finset.range (bernsteinMinDeg (n :: tail) + 1),
                  (((n :: tail).map fun j ↦ bernsteinDurrmeyerEigenval j k).prod *
                    (∫ y in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues k).eval y * f y)) *
                    (shiftedLegendreRodrigues k).eval t) *
                  bernsteinDurrmeyerKernel m x t =
              ∑ k ∈ Finset.range (bernsteinMinDeg (n :: tail) + 1),
                (((n :: tail).map fun j ↦ bernsteinDurrmeyerEigenval j k).prod *
                  (∫ y in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues k).eval y * f y)) *
                  bernsteinDurrmeyer m (shiftedLegendreRodrigues k).eval x := by
          rw [show (fun t : ℝ ↦
                (∑ k ∈ Finset.range (bernsteinMinDeg (n :: tail) + 1),
                  (((n :: tail).map fun j ↦ bernsteinDurrmeyerEigenval j k).prod *
                    (∫ y in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues k).eval y * f y)) *
                    (shiftedLegendreRodrigues k).eval t) *
                  bernsteinDurrmeyerKernel m x t) =
              fun t : ℝ ↦
                ∑ k ∈ Finset.range (bernsteinMinDeg (n :: tail) + 1),
                  (((n :: tail).map fun j ↦ bernsteinDurrmeyerEigenval j k).prod *
                    (∫ y in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues k).eval y * f y)) *
                    ((shiftedLegendreRodrigues k).eval t * bernsteinDurrmeyerKernel m x t) by
              ext t; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
          rw [integral_finsetSum _ fun k _ ↦
            ((by fun_prop : Continuous fun t : ℝ ↦ _)).integrableOn_Icc]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_const_mul, ← bernsteinDurrmeyer_apply]
        rw [hint]
        simp_rw [bernsteinDurrmeyer_shiftedLegendreRodrigues]
        have hstep :
            ∑ k ∈ Finset.range (bernsteinMinDeg (n :: tail) + 1),
                (((n :: tail).map fun j ↦ bernsteinDurrmeyerEigenval j k).prod *
                  (∫ y in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues k).eval y * f y)) *
                  (bernsteinDurrmeyerEigenval m k * (shiftedLegendreRodrigues k).eval x) =
              ∑ k ∈ Finset.range (bernsteinMinDeg (n :: tail) + 1),
                ((m :: n :: tail).map fun j ↦ bernsteinDurrmeyerEigenval j k).prod *
                  (∫ y in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues k).eval y * f y) *
                  (shiftedLegendreRodrigues k).eval x := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hprod :
              ((m :: n :: tail).map fun j ↦ bernsteinDurrmeyerEigenval j k).prod =
                bernsteinDurrmeyerEigenval m k *
                  ((n :: tail).map fun j ↦ bernsteinDurrmeyerEigenval j k).prod := rfl
          rw [hprod]
          ring
        rw [hstep]
        symm
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right _ _))) ?_
        intro k hk hknot
        have hmk : m < k := by
          simp only [Finset.mem_range, not_lt] at hk hknot
          omega
        have hprod :
            ((m :: n :: tail).map fun j ↦ bernsteinDurrmeyerEigenval j k).prod =
              bernsteinDurrmeyerEigenval m k *
                ((n :: tail).map fun j ↦ bernsteinDurrmeyerEigenval j k).prod := rfl
        rw [hprod, bernsteinDurrmeyerEigenval_of_lt hmk]
        ring
  rw [hspec]
  have hrhs :
      ∫ y in Set.Icc (0 : ℝ) 1, f y * bernsteinCompKernel l x y =
        ∑ k ∈ Finset.range (bernsteinMinDeg l + 1),
          (l.map fun m ↦ bernsteinDurrmeyerEigenval m k).prod *
            (∫ y in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues k).eval y * f y) *
            (shiftedLegendreRodrigues k).eval x := by
    have hint (k : ℕ) (_ : k ∈ Finset.range (bernsteinMinDeg l + 1)) :
        IntegrableOn
          (fun y : ℝ ↦
            f y * (((l.map fun m ↦ bernsteinDurrmeyerEigenval m k).prod *
              (shiftedLegendreRodrigues k).eval x) * (shiftedLegendreRodrigues k).eval y))
          (Set.Icc (0 : ℝ) 1) volume :=
      hf.mul_continuousOn
        (continuous_const.mul (shiftedLegendreRodrigues k).continuous).continuousOn isCompact_Icc
    have hfun :
        (fun y : ℝ ↦ f y * bernsteinCompKernel l x y) =
          fun y : ℝ ↦
            ∑ k ∈ Finset.range (bernsteinMinDeg l + 1),
              f y * (((l.map fun m ↦ bernsteinDurrmeyerEigenval m k).prod *
                (shiftedLegendreRodrigues k).eval x) * (shiftedLegendreRodrigues k).eval y) := by
      ext y
      rw [bernsteinCompKernel_eq_sum_shiftedLegendreRodrigues hl x y, Finset.mul_sum]
    rw [hfun, integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (fun y : ℝ ↦
          f y * (((l.map fun m ↦ bernsteinDurrmeyerEigenval m k).prod *
            (shiftedLegendreRodrigues k).eval x) * (shiftedLegendreRodrigues k).eval y)) =
        fun y : ℝ ↦
          ((l.map fun m ↦ bernsteinDurrmeyerEigenval m k).prod *
            (shiftedLegendreRodrigues k).eval x) *
            ((shiftedLegendreRodrigues k).eval y * f y) by ext y; ring,
      integral_const_mul]
    ring
  exact hrhs.symm

/-- Almost-everywhere agreement on $[0, 1]$ between `bernsteinCompCLM l f` and
`bernsteinCompOp l f` for any $f \in L^1([0, 1])$. -/
theorem coeFn_bernsteinCompCLM (l : List ℕ)
    (f : Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    bernsteinCompCLM l f =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] bernsteinCompOp l f := by
  induction l with
  | nil =>
    rw [bernsteinCompCLM_nil, bernsteinCompOp_nil, ContinuousLinearMap.id_apply]
  | cons n ns ih =>
    rw [bernsteinCompCLM_cons, bernsteinCompOp_cons, ContinuousLinearMap.comp_apply]
    refine (coeFn_bernsteinDurrmeyerCLM n (bernsteinCompCLM ns f)).trans ?_
    exact Filter.Eventually.of_forall fun x ↦ bernsteinDurrmeyer_congr_ae n ih x

/-! ### Recursive Szász–Mirakjan–Durrmeyer Composition Kernels and Operators -/

/-- Recursively defined composition kernel $K_{n_r, \dots, n_1}(x, y)$ on $[0, \infty)$ for the
Szász–Mirakjan–Durrmeyer composition $S_{n_r} \circ \cdots \circ S_{n_1}$, indexed by
`[n_r, ..., n_1]`. -/
def szaszCompKernel : List ℝ → ℝ → ℝ → ℝ
  | [] => fun _ _ ↦ 0
  | [n] => szaszDurrmeyerKernel n
  | m :: n :: ns => fun x y ↦
      ∫ t in Set.Ici (0 : ℝ),
        szaszCompKernel (n :: ns) t y * szaszDurrmeyerKernel m x t

@[simp, grind =]
theorem szaszCompKernel_nil (x y : ℝ) : szaszCompKernel [] x y = 0 := by rfl

@[simp, grind =]
theorem szaszCompKernel_singleton (n x y : ℝ) :
    szaszCompKernel [n] x y = szaszDurrmeyerKernel n x y := by rfl

@[simp, grind =]
theorem szaszCompKernel_cons_cons (m n : ℝ) (ns : List ℝ) (x y : ℝ) :
    szaszCompKernel (m :: n :: ns) x y =
      ∫ t in Set.Ici (0 : ℝ),
        szaszCompKernel (n :: ns) t y * szaszDurrmeyerKernel m x t := by rfl

/-- Recursive step for `szaszCompKernel` on a nonempty tail. -/
theorem szaszCompKernel_cons_of_ne_nil (m : ℝ) {ns : List ℝ} (hns : ns ≠ []) (x y : ℝ) :
    szaszCompKernel (m :: ns) x y =
      ∫ t in Set.Ici (0 : ℝ),
        szaszCompKernel ns t y * szaszDurrmeyerKernel m x t := by
  cases ns with
  | nil => contradiction
  | cons n rest => rfl

/-- Two-operator Szász–Mirakjan–Durrmeyer composition kernel
$K_{m, n}(x, y) = \int_0^\infty K_n(t, y)\, K_m(x, t)\,\mathrm{d}t$. -/
theorem szaszCompKernel_two (m n x y : ℝ) :
    szaszCompKernel [m, n] x y =
      ∫ t in Set.Ici (0 : ℝ),
        szaszDurrmeyerKernel n t y * szaszDurrmeyerKernel m x t := by rfl

/-- Pointwise composition $(S_{n_r} \circ \cdots \circ S_{n_1}) f$ for a list `[n_r, ..., n_1]` of
Szász–Mirakjan–Durrmeyer parameters. -/
def szaszCompOp (l : List ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  l.foldr szaszDurrmeyer f

theorem szaszCompOp_def (l : List ℝ) (f : ℝ → ℝ) :
    szaszCompOp l f = l.foldr szaszDurrmeyer f := by rfl

@[simp, grind =]
theorem szaszCompOp_nil (f : ℝ → ℝ) : szaszCompOp [] f = f := by rfl

@[simp, grind =]
theorem szaszCompOp_cons (n : ℝ) (ns : List ℝ) (f : ℝ → ℝ) :
    szaszCompOp (n :: ns) f = szaszDurrmeyer n (szaszCompOp ns f) := by rfl

/-- Single-operator specialization of `szaszCompOp`. -/
theorem szaszCompOp_singleton (n : ℝ) (f : ℝ → ℝ) :
    szaszCompOp [n] f = szaszDurrmeyer n f := by rfl

@[simp]
theorem szaszCompOp_replicate (r : ℕ) (n : ℝ) (f : ℝ → ℝ) :
    szaszCompOp (List.replicate r n) f = (szaszDurrmeyer n)^[r] f := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, szaszCompOp_cons, ih, Function.iterate_succ_apply']

/-- Reversed parameter list `[n_{r-1}, ..., n_0]` for $S_{n_r} \circ \cdots \circ S_{n_1}$
given a tuple `ns : Fin r → ℝ`. -/
def szaszCompList {r : ℕ} (ns : Fin r → ℝ) : List ℝ :=
  List.ofFn (fun i : Fin r ↦ ns i.rev)

theorem szaszCompList_def {r : ℕ} (ns : Fin r → ℝ) :
    szaszCompList ns = List.ofFn (fun i : Fin r ↦ ns i.rev) := by rfl

/-- Tuple-indexed composition kernel $K_{n_r, \dots, n_1}(x, y)$ for `ns : Fin r → ℝ`. -/
def szaszCompKernelTuple {r : ℕ} (ns : Fin r → ℝ) (x y : ℝ) : ℝ :=
  szaszCompKernel (szaszCompList ns) x y

theorem szaszCompKernelTuple_def {r : ℕ} (ns : Fin r → ℝ) :
    szaszCompKernelTuple ns = szaszCompKernel (szaszCompList ns) := by rfl

@[simp, grind =]
theorem szaszCompKernelTuple_apply {r : ℕ} (ns : Fin r → ℝ) (x y : ℝ) :
    szaszCompKernelTuple ns x y = szaszCompKernel (szaszCompList ns) x y := by rfl

/-- Forward-ordered tuple composition kernel $K_{n_1, \dots, n_r}(x, y)$ evaluating
`szaszCompKernel` on `List.ofFn ns` for `ns : Fin r → ℝ`. -/
def szaszCompKernelForward {r : ℕ} (ns : Fin r → ℝ) (x y : ℝ) : ℝ :=
  szaszCompKernel (List.ofFn ns) x y

theorem szaszCompKernelForward_def {r : ℕ} (ns : Fin r → ℝ) :
    szaszCompKernelForward ns = szaszCompKernel (List.ofFn ns) := by rfl

@[simp, grind =]
theorem szaszCompKernelForward_apply {r : ℕ} (ns : Fin r → ℝ) (x y : ℝ) :
    szaszCompKernelForward ns x y = szaszCompKernel (List.ofFn ns) x y := by rfl

/-- Tuple-indexed pointwise operator composition $(S_{n_r} \circ \cdots \circ S_{n_1}) f$. -/
def szaszCompOpTuple {r : ℕ} (ns : Fin r → ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  szaszCompOp (szaszCompList ns) f

theorem szaszCompOpTuple_def {r : ℕ} (ns : Fin r → ℝ) (f : ℝ → ℝ) :
    szaszCompOpTuple ns f = szaszCompOp (szaszCompList ns) f := by rfl

@[simp, grind =]
theorem szaszCompOpTuple_apply {r : ℕ} (ns : Fin r → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    szaszCompOpTuple ns f x = szaszCompOp (szaszCompList ns) f x := by rfl

end Papers.arxiv_2506_23579
