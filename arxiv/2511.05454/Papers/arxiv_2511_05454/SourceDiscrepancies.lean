module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Kettinger, "Finite groupoids of
   configurations of lines in $\mathbb{P}^{3}_{\mathbb{C}}$", arXiv:2511.05454,
   https://arxiv.org/abs/2511.05454. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_05454/README.md.
-/

public import Papers.arxiv_2511_05454.BackgroundExamples
public import Papers.arxiv_2511_05454.GroupoidBackground
public import Papers.arxiv_2511_05454.ProjectiveStabilizer
public import Papers.arxiv_2511_05454.PenroseConfig
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Set.Card

/-!
# Formal Notes and Counterexamples for Source Discrepancies

Formal `0`-`sorry` constructions and counterexamples under standard Lean axioms for the four
mathematical source discrepancies in the compiled source of Kettinger (`arXiv:2511.05454`), plus
a characteristic-2 note on Example 1 (stated over $\mathbb{C}$ by the paper's standing field
convention):

1. **$D_4$ printed table (`main.tex` L296–315, L333)**: printed $\mathbf{L}_{11}$ coincides
   literally with $\mathbf{L}_7$, so at most $15$ lines are distinct and `(7, 11)` has at least
   six common skew lines while `(0, 2)` has at most one.
2. **Klein printed point $(1, -1, -i, 1)$ (`main.tex` L1160 col 3)**: lies on none of the ten
   lines $L_0, \dots, L_9$ (`main.tex` L1175–1206) and does not belong to $\mathcal{K}$
   (`main.tex` L1275), whereas the repaired point $(1, -1, -i, i)$ does.
3. **Theorem `HPA4` proper-subgroup claim (`main.tex` L817)**: $\mathrm{stabSetPGL}(X) \le
   \mathrm{PGL}(2, \mathbb{C})$ contains a Klein four subgroup
   $V_4 \cong (\mathbb{Z}/2\mathbb{Z})^2$ isomorphic to a proper nontrivial subgroup of $A_4$,
   distinct from $C_2$ and $C_3$.
4. **Example 2 finite-order claim (`main.tex` L261)**: explicit $d$ skew to $a, b, c$ over
   $\mathbb{C}$ whose composition matrix is the parabolic Jordan block $\begin{pmatrix} 2 & 1 \\
   0 & 2 \end{pmatrix}$, whose eigenvalue ratio $2/2 = 1$ is a root of unity yet the class in
   $\mathrm{PGL}(2, \mathbb{C})$ has infinite order.

Also documents the sharp `[NeZero (2 : K)]` characteristic boundary for Section 2 Example 1 when
generalized from the standing field $\mathbb{C}$ to arbitrary fields: over $\mathbb{F}_2$
(`ZMod 2`), $c = d$.
-/

public section

namespace Papers.arxiv_2511_05454

open scoped LinearAlgebra.Projectivization MatrixGroups Matrix OnePoint
open CategoryTheory

/-! ### Local Computable Determinant Helpers -/

section ComputableDet

private def det4C {R : Type*} [CommRing R] (a b c d : Fin 4 → R) : R :=
  a 0 * (b 1 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 1 * d 3 - c 3 * d 1) +
    b 3 * (c 1 * d 2 - c 2 * d 1)) - a 1 * (b 0 * (c 2 * d 3 - c 3 * d 2) -
    b 2 * (c 0 * d 3 - c 3 * d 0) + b 3 * (c 0 * d 2 - c 2 * d 0)) +
  a 2 * (b 0 * (c 1 * d 3 - c 3 * d 1) - b 1 * (c 0 * d 3 - c 3 * d 0) +
    b 3 * (c 0 * d 1 - c 1 * d 0)) - a 3 * (b 0 * (c 1 * d 2 - c 2 * d 1) -
    b 1 * (c 0 * d 2 - c 2 * d 0) + b 2 * (c 0 * d 1 - c 1 * d 0))

private lemma det4C_eq {R : Type*} [CommRing R] (a b c d : Fin 4 → R) :
    det4C a b c d = det4 a b c d := by simp only [det4C, det4_eq]

private def ePair (x : EisensteinInt) : ℤ × ℤ := (x.re, x.im)
private def eAdd (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)
private def eSub (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 - y.1, x.2 - y.2)
private def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
private def detPair (M : Fin 2 → Fin 2 → ℤ × ℤ) : ℤ × ℤ :=
  eSub (eMul (M 0 0) (M 1 1)) (eMul (M 0 1) (M 1 0))
private lemma ePair_add (x y : EisensteinInt) : ePair (x + y) = eAdd (ePair x) (ePair y) := rfl
private lemma ePair_sub (x y : EisensteinInt) : ePair (x - y) = eSub (ePair x) (ePair y) := rfl
private lemma ePair_mul (x y : EisensteinInt) : ePair (x * y) = eMul (ePair x) (ePair y) := by
  simp only [ePair, eMul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  ext <;> ring
private lemma ePair_det_fin_two (M : Matrix (Fin 2) (Fin 2) EisensteinInt) :
    ePair M.det = detPair (fun r s ↦ ePair (M r s)) := by
  rw [Matrix.det_fin_two]; simp only [detPair, ePair_sub, ePair_mul]
private lemma ePair_injective : Function.Injective ePair := fun _ _ h ↦
  QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

end ComputableDet

/-! ### Source Discrepancy 1: $D_4$ Printed Table Has $\mathbf{L}_{11} = \mathbf{L}_7$ -/

section D4PrintedTableNote

/-- The literal $16$ generating $2 \times 4$ integer matrices $\mathbf{L}_0, \dots,
\mathbf{L}_{15}$ printed in Section 3 (`main.tex` L268–332), where $\mathbf{L}_{11}$ duplicates
$\mathbf{L}_7$. -/
def d4PrintedMatZ : Fin 16 → Fin 2 → Fin 4 → ℤ :=
  ![![![0, 0, 0, 1], ![0, 0, 1, 0]], ![![0, 0, 0, 1], ![0, 1, 0, 0]],
    ![![0, 0, 0, 1], ![1, 0, 0, 0]], ![![0, 0, 0, 1], ![1, 1, 1, 2]],
    ![![1, 1, 0, 1], ![0, 0, 1, 0]], ![![1, 1, 0, 1], ![0, 1, 0, 0]],
    ![![1, 1, 0, 1], ![1, 0, 0, 0]], ![![1, 1, 0, 1], ![1, 1, 1, 2]],
    ![![1, 0, 1, 1], ![0, 0, 1, 0]], ![![1, 0, 1, 1], ![0, 1, 0, 0]],
    ![![1, 0, 1, 1], ![1, 0, 0, 0]], ![![1, 1, 0, 1], ![1, 1, 1, 2]],
    ![![0, 1, 1, 1], ![0, 0, 1, 0]], ![![0, 1, 1, 1], ![0, 1, 0, 0]],
    ![![0, 1, 1, 1], ![1, 0, 0, 0]], ![![0, 1, 1, 1], ![1, 1, 1, 2]]]

/-- Unapplied definitional equality for `d4PrintedMatZ`. -/
theorem d4PrintedMatZ_def : d4PrintedMatZ =
    ![![![0, 0, 0, 1], ![0, 0, 1, 0]], ![![0, 0, 0, 1], ![0, 1, 0, 0]],
      ![![0, 0, 0, 1], ![1, 0, 0, 0]], ![![0, 0, 0, 1], ![1, 1, 1, 2]],
      ![![1, 1, 0, 1], ![0, 0, 1, 0]], ![![1, 1, 0, 1], ![0, 1, 0, 0]],
      ![![1, 1, 0, 1], ![1, 0, 0, 0]], ![![1, 1, 0, 1], ![1, 1, 1, 2]],
      ![![1, 0, 1, 1], ![0, 0, 1, 0]], ![![1, 0, 1, 1], ![0, 1, 0, 0]],
      ![![1, 0, 1, 1], ![1, 0, 0, 0]], ![![1, 1, 0, 1], ![1, 1, 1, 2]],
      ![![0, 1, 1, 1], ![0, 0, 1, 0]], ![![0, 1, 1, 1], ![0, 1, 0, 0]],
      ![![0, 1, 1, 1], ![1, 0, 0, 0]], ![![0, 1, 1, 1], ![1, 1, 1, 2]]] := by rfl

private lemma d4PrintedMatZ_minor_one : ∀ i : Fin 16, ∃ k₀ k₁ : Fin 4,
    let d := d4PrintedMatZ i 0 k₀ * d4PrintedMatZ i 1 k₁ -
      d4PrintedMatZ i 0 k₁ * d4PrintedMatZ i 1 k₀
    d = 1 ∨ d = -1 := by decide

private lemma linearIndependent_d4PrintedMatZ (K : Type*) [Field K] (i : Fin 16) :
    LinearIndependent K ![fun k ↦ (d4PrintedMatZ i 0 k : K),
      fun k ↦ (d4PrintedMatZ i 1 k : K)] := by
  obtain ⟨k₀, k₁, hdet⟩ := d4PrintedMatZ_minor_one i
  let r₀ : Fin 4 → K := fun k ↦ (d4PrintedMatZ i 0 k : K)
  let r₁ : Fin 4 → K := fun k ↦ (d4PrintedMatZ i 1 k : K)
  have hdetK : r₀ k₀ * r₁ k₁ - r₀ k₁ * r₁ k₀ ≠ 0 := by
    have hz : ((d4PrintedMatZ i 0 k₀ * d4PrintedMatZ i 1 k₁ -
        d4PrintedMatZ i 0 k₁ * d4PrintedMatZ i 1 k₀ : ℤ) : K) ≠ 0 := by
      rcases hdet with h | h <;> simp [h]
    simpa [r₀, r₁] using hz
  rw [Fintype.linearIndependent_iff]; intro c hc m
  have hk0 : c 0 * r₀ k₀ + c 1 * r₁ k₀ = 0 := by
    simpa [r₀, r₁, Fin.sum_univ_two] using congrFun hc k₀
  have hk1 : c 0 * r₀ k₁ + c 1 * r₁ k₁ = 0 := by
    simpa [r₀, r₁, Fin.sum_univ_two] using congrFun hc k₁
  fin_cases m
  · exact (mul_eq_zero.mp (show (r₀ k₀ * r₁ k₁ - r₀ k₁ * r₁ k₀) * c 0 = 0 by
      linear_combination r₁ k₁ * hk0 - r₁ k₀ * hk1)).resolve_left hdetK
  · exact (mul_eq_zero.mp (show (r₀ k₀ * r₁ k₁ - r₀ k₁ * r₁ k₀) * c 1 = 0 by
      linear_combination -r₀ k₁ * hk0 + r₀ k₀ * hk1)).resolve_left hdetK

/-- The $i$-th parametrized projective line from the literal printed $D_4$ table over `K`. -/
def d4PrintedParamLine (K : Type*) [Field K] (i : Fin 16) : ParamLine K where
  p₀ k := (d4PrintedMatZ i 0 k : K)
  p₁ k := (d4PrintedMatZ i 1 k : K)
  linIndep := linearIndependent_d4PrintedMatZ K i

/-- The $i$-th projective line from the literal printed $D_4$ table in $\mathbb{P}^3_K$. -/
abbrev d4PrintedLine (K : Type*) [Field K] (i : Fin 16) : ProjLine K :=
  (d4PrintedParamLine K i).line

/-- In the printed $D_4$ table (`main.tex` L296–299 vs L312–315), $L_{11}$ equals $L_7$ over every
field `K`. -/
theorem d4Printed_L11_eq_L7 (K : Type*) [Field K] :
    d4PrintedLine K 11 = d4PrintedLine K 7 := by
  have hmat : d4PrintedMatZ 11 = d4PrintedMatZ 7 := by decide
  exact congrArg ParamLine.line (ParamLine.ext (funext fun r ↦ congrArg (fun M ↦ (M 0 r : K)) hmat)
    (funext fun r ↦ congrArg (fun M ↦ (M 1 r : K)) hmat))

/-- Consequently, the printed $D_4$ table defines at most $15$ distinct projective lines (not
$16$). -/
theorem d4Printed_ncard_le (K : Type*) [Field K] :
    (Set.range (d4PrintedLine K)).ncard ≤ 15 := by
  classical
  let s : Finset (Fin 16) := Finset.univ.erase 11
  have hsub : Set.range (d4PrintedLine K) ⊆ (s.image (d4PrintedLine K) : Set (ProjLine K)) := by
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = 11
    · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨7, by decide, hi ▸ (d4Printed_L11_eq_L7 K).symm⟩)
    · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩)
  calc (Set.range (d4PrintedLine K)).ncard
      ≤ (s.image (d4PrintedLine K) : Set (ProjLine K)).ncard := Set.ncard_le_ncard hsub
    _ ≤ s.card := by rw [Set.ncard_coe_finset]; exact Finset.card_image_le
    _ = 15 := by decide

private lemma d4Printed_det4_eq (K : Type*) [Field K] (i j : Fin 16) :
    det4 (d4PrintedParamLine K i).p₀ (d4PrintedParamLine K i).p₁
      (d4PrintedParamLine K j).p₀ (d4PrintedParamLine K j).p₁ =
      ((det4C (d4PrintedMatZ i 0) (d4PrintedMatZ i 1)
        (d4PrintedMatZ j 0) (d4PrintedMatZ j 1) : ℤ) : K) := by
  rw [det4C_eq]
  exact (det4_map (Int.castRingHom K) (d4PrintedMatZ i 0) (d4PrintedMatZ i 1)
    (d4PrintedMatZ j 0) (d4PrintedMatZ j 1)).symm

private lemma d4Printed_7_skew_set :
    ∀ j ∈ ({1, 2, 8, 9, 12, 14} : Finset (Fin 16)),
      let d := det4C (d4PrintedMatZ 7 0) (d4PrintedMatZ 7 1) (d4PrintedMatZ j 0) (d4PrintedMatZ j 1)
      d = 1 ∨ d = -1 := by decide

private lemma d4Printed_0_2_unique : ∀ j : Fin 16,
    det4C (d4PrintedMatZ 0 0) (d4PrintedMatZ 0 1) (d4PrintedMatZ j 0) (d4PrintedMatZ j 1) ≠ 0 →
    det4C (d4PrintedMatZ j 0) (d4PrintedMatZ j 1) (d4PrintedMatZ 2 0) (d4PrintedMatZ 2 1) ≠ 0 →
    j = 9 := by decide

/-- For the printed $D_4$ table over any field `K`, all six lines $L_j$
($j \in \{1, 2, 8, 9, 12, 14\}$) are skew to both $L_7$ and $L_{11}$, and $(L_0, L_2)$ has at
most one common skew line ($L_9$), directly refuting the "exactly two" claim of `main.tex` L333. -/
theorem d4Printed_common_skew_seven_eleven (K : Type*) [Field K] :
    ∀ j ∈ ({1, 2, 8, 9, 12, 14} : Finset (Fin 16)),
      j ≠ 7 ∧ j ≠ 11 ∧ AreSkew (d4PrintedLine K 7) (d4PrintedLine K j) ∧
        AreSkew (d4PrintedLine K j) (d4PrintedLine K 11) := by
  intro j hj
  have hne7 : j ≠ 7 := by fin_cases j <;> simp_all
  have hne11 : j ≠ 11 := by fin_cases j <;> simp_all
  have hskew : AreSkew (d4PrintedLine K 7) (d4PrintedLine K j) := by
    rw [areSkew_span_iff_det4_ne_zero (d4PrintedParamLine K 7).line_submodule.symm
      (d4PrintedParamLine K j).line_submodule.symm, d4Printed_det4_eq]
    rcases d4Printed_7_skew_set j hj with h | h <;> simp [h]
  exact ⟨hne7, hne11, hskew, d4Printed_L11_eq_L7 K ▸ hskew.symm⟩

/-- Direct refutation of the literal "exactly two common skew lines" claim (`main.tex` L333) for
the printed $D_4$ matrices over any field `K`. -/
theorem d4Printed_not_exactly_two_common_skew (K : Type*) [Field K] :
    ¬ (∀ i k : Fin 16, ∃ j₁ j₂ : Fin 16, j₁ ≠ j₂ ∧
        AreSkew (d4PrintedLine K i) (d4PrintedLine K j₁) ∧
        AreSkew (d4PrintedLine K j₁) (d4PrintedLine K k) ∧
        AreSkew (d4PrintedLine K i) (d4PrintedLine K j₂) ∧
        AreSkew (d4PrintedLine K j₂) (d4PrintedLine K k) ∧
        ∀ j : Fin 16, AreSkew (d4PrintedLine K i) (d4PrintedLine K j) →
          AreSkew (d4PrintedLine K j) (d4PrintedLine K k) → j = j₁ ∨ j = j₂) := by
  intro h; obtain ⟨j₁, j₂, hne, h01, h12, h02, h22, _⟩ := h 0 2
  have huniq : ∀ j : Fin 16, AreSkew (d4PrintedLine K 0) (d4PrintedLine K j) →
      AreSkew (d4PrintedLine K j) (d4PrintedLine K 2) → j = 9 := fun j hj0 hj2 ↦ by
    rw [areSkew_span_iff_det4_ne_zero (d4PrintedParamLine K 0).line_submodule.symm
      (d4PrintedParamLine K j).line_submodule.symm, d4Printed_det4_eq] at hj0
    rw [areSkew_span_iff_det4_ne_zero (d4PrintedParamLine K j).line_submodule.symm
      (d4PrintedParamLine K 2).line_submodule.symm, d4Printed_det4_eq] at hj2
    exact d4Printed_0_2_unique j (fun hz ↦ hj0 (by rw [hz, Int.cast_zero]))
      (fun hz ↦ hj2 (by rw [hz, Int.cast_zero]))
  exact hne ((huniq j₁ h01 h12).trans (huniq j₂ h02 h22).symm)

end D4PrintedTableNote

/-! ### Source Discrepancy 2: Klein Printed Point $(1, -1, -i,
  1)$ Is Not on Any $L_k$ or in $\mathcal{K}$ -/

section KleinPrintedPointNote

/-- Gaussian imaginary unit $i = \langle 0, 1 \rangle \in \mathbb{Z}[i]$. -/
def kleinIG : GaussianInt := ⟨0, 1⟩

@[simp] private lemma kleinIG_toComplex : GaussianInt.toComplex kleinIG = Complex.I := by
  simp [kleinIG, GaussianInt.toComplex_def']

/-- Literal $10$ generating $2 \times 4$ Gaussian-integer matrices $\mathbf{L}_0, \dots,
\mathbf{L}_9$ of the Klein configuration from `main.tex` L1175–1206. -/
def kleinPrintedMatG : Fin 10 → Fin 2 → Fin 4 → GaussianInt :=
  ![![![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 1, 0, -kleinIG], ![1, 0, kleinIG, 0]],
    ![![0, 1, 1, 0], ![1, 0, 0, -1]], ![![0, 1, kleinIG, 0], ![1, 0, 0, kleinIG]],
    ![![0, 1, -1, 0], ![1, 0, 0, 1]], ![![0, 1, -kleinIG, 0], ![1, 0, 0, -kleinIG]],
    ![![0, 1, 0, 1], ![1, 0, 1, 0]], ![![1, 0, 0, 0], ![0, 1, 0, 0]],
    ![![0, 1, 0, kleinIG], ![1, 0, -kleinIG, 0]], ![![0, 1, 0, -1], ![1, 0, -1, 0]]]

/-- Unapplied definitional equality for `kleinPrintedMatG`. -/
theorem kleinPrintedMatG_def : kleinPrintedMatG =
    ![![![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 1, 0, -kleinIG], ![1, 0, kleinIG, 0]],
      ![![0, 1, 1, 0], ![1, 0, 0, -1]], ![![0, 1, kleinIG, 0], ![1, 0, 0, kleinIG]],
      ![![0, 1, -1, 0], ![1, 0, 0, 1]], ![![0, 1, -kleinIG, 0], ![1, 0, 0, -kleinIG]],
      ![![0, 1, 0, 1], ![1, 0, 1, 0]], ![![1, 0, 0, 0], ![0, 1, 0, 0]],
      ![![0, 1, 0, kleinIG], ![1, 0, -kleinIG, 0]], ![![0, 1, 0, -1], ![1, 0, -1, 0]]] := by
  rfl

private lemma kleinPrintedMatG_det4_ne_zero : ∀ a b : Fin 10, a ≠ b →
    det4C (kleinPrintedMatG a 0) (kleinPrintedMatG a 1)
      (kleinPrintedMatG b 0) (kleinPrintedMatG b 1) ≠ 0 := by decide

/-- Parametrized projective line `kleinPrintedParamLine k` for `k : Fin 10` (`main.tex`
L1175–1206). -/
noncomputable def kleinPrintedParamLine (k : Fin 10) : ParamLine ℂ where
  p₀ := GaussianInt.toComplex ∘ kleinPrintedMatG k 0
  p₁ := GaussianInt.toComplex ∘ kleinPrintedMatG k 1
  linIndep := by
    let k' : Fin 10 := if k = 0 then 1 else 0
    have hdet : det4 (GaussianInt.toComplex ∘ kleinPrintedMatG k 0)
        (GaussianInt.toComplex ∘ kleinPrintedMatG k 1)
        (GaussianInt.toComplex ∘ kleinPrintedMatG k' 0)
        (GaussianInt.toComplex ∘ kleinPrintedMatG k' 1) ≠ 0 := by
      rw [← det4_map GaussianInt.toComplex, ← det4C_eq]
      exact fun h ↦ kleinPrintedMatG_det4_ne_zero k k' (by fin_cases k <;> decide)
        (GaussianInt.toComplex_eq_zero.mp h)
    rw [det4_def] at hdet
    convert (Matrix.linearIndependent_rows_of_det_ne_zero hdet).comp
      ![(0 : Fin 4), (1 : Fin 4)] (by decide)
    ext i; fin_cases i <;> rfl

/-- The $k$-th Klein line $L_k$ from `main.tex` L1175–1206. -/
noncomputable abbrev kleinPrintedLine (k : Fin 10) : ProjLine ℂ :=
  (kleinPrintedParamLine k).line

/-- Gaussian-integer ray `(1, -1, -i, 1)` printed in `main.tex` L1160 col 3. -/
def kleinPrintedBadVecG : Fin 4 → GaussianInt := ![1, -1, -kleinIG, 1]

/-- Unapplied definitional equality for `kleinPrintedBadVecG`. -/
theorem kleinPrintedBadVecG_def : kleinPrintedBadVecG = ![1, -1, -kleinIG, 1] := by rfl

private lemma kleinPrintedBadVecC_ne_zero :
    GaussianInt.toComplex ∘ kleinPrintedBadVecG ≠ 0 := fun h0 ↦
  (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [kleinPrintedBadVecG] using congrFun h0 0)

/-- The literal printed point `[1 : -1 : -i : 1]` in $\mathbb{P}^3_{\mathbb{C}}$ from `main.tex`
L1160 col 3. -/
noncomputable def kleinPrintedBadPt : ℙ ℂ (Fin 4 → ℂ) :=
  Projectivization.mk ℂ (GaussianInt.toComplex ∘ kleinPrintedBadVecG) kleinPrintedBadVecC_ne_zero

private def kleinBasisVecG : Fin 4 → Fin 4 → GaussianInt :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

private lemma kleinPrintedBad_det4_ne_zero : ∀ k : Fin 10, ∃ m : Fin 4,
    det4C (kleinPrintedMatG k 0) (kleinPrintedMatG k 1)
      kleinPrintedBadVecG (kleinBasisVecG m) ≠ 0 := by decide

private lemma det4_eq_zero_of_mem_span_two {K : Type*} [Field K] {u₀ u₁ v w : Fin 4 → K}
    (hv : v ∈ Submodule.span K ({u₀, u₁} : Set (Fin 4 → K))) : det4 u₀ u₁ v w = 0 := by
  rw [Submodule.mem_span_pair] at hv; obtain ⟨α, β, rfl⟩ := hv
  simp only [det4_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The literal printed Klein point `[1 : -1 : -i : 1]` does not lie on any of the ten Klein
lines $L_0, \dots, L_9$ (`main.tex` L1175–1206). -/
theorem kleinPrintedBadPt_notMem_line (k : Fin 10) :
    kleinPrintedBadPt ∉ (kleinPrintedLine k : Set (ℙ ℂ (Fin 4 → ℂ))) := by
  intro hmem
  rw [SetLike.mem_coe, ← Projectivization.mem_coe_line, kleinPrintedBadPt,
    ← Projectivization.Subspace.mem_submodule_iff (kleinPrintedLine k).coe _] at hmem
  change _ ∈ (kleinPrintedParamLine k).line.coe.submodule at hmem
  rw [(kleinPrintedParamLine k).line_submodule] at hmem
  obtain ⟨m, hm⟩ := kleinPrintedBad_det4_ne_zero k
  have hdet0 := det4_eq_zero_of_mem_span_two (w := GaussianInt.toComplex ∘ kleinBasisVecG m) hmem
  change det4 (GaussianInt.toComplex ∘ kleinPrintedMatG k 0)
    (GaussianInt.toComplex ∘ kleinPrintedMatG k 1) _ _ = 0 at hdet0
  rw [← det4_map GaussianInt.toComplex, ← det4C_eq] at hdet0
  exact hm (GaussianInt.toComplex_eq_zero.mp hdet0)

/-- Homogeneous coordinates of $E = \{\infty, 0, 1, -1, i, -i\}$ (`main.tex` L1263–1275). -/
def kleinPrintedEG : Fin 6 → GaussianInt × GaussianInt :=
  ![(1, 0), (0, 1), (1, 1), (-1, 1), (kleinIG, 1), (-kleinIG, 1)]

/-- Parameter set $E \subset \mathbb{P}^1_{\mathbb{C}}$ (`main.tex` L1263–1275). -/
noncomputable def kleinPrintedESet : Set (OnePoint ℂ) :=
  Set.range fun j : Fin 6 ↦ ptOfVec GaussianInt.toComplex (kleinPrintedEG j).1
    (kleinPrintedEG j).2

/-- The $60$-point union $\mathcal{K} = \{\vec{e}^{\mathsf{T}} \cdot \mathbf{L}_k : \vec{e} \in E,
0 \le k \le 9\}$ from `main.tex` L1275. -/
noncomputable def kleinPrintedUnionSet : Set (ℙ ℂ (Fin 4 → ℂ)) :=
  { p | ∃ k : Fin 10, ∃ e ∈ kleinPrintedESet,
    Projectivization.map (kleinPrintedLine k).coe.submodule.subtype (Submodule.subtype_injective _)
      ((kleinPrintedParamLine k).paramEquiv e) = p }

/-- Unapplied definitional equality for `kleinPrintedUnionSet`. -/
theorem kleinPrintedUnionSet_def : kleinPrintedUnionSet =
    { p | ∃ k : Fin 10, ∃ e ∈ kleinPrintedESet,
      Projectivization.map (kleinPrintedLine k).coe.submodule.subtype
        (Submodule.subtype_injective _) ((kleinPrintedParamLine k).paramEquiv e) = p } := by rfl

/-- The literal printed Klein point `[1 : -1 : -i : 1]` (`main.tex` L1160 col 3) does not belong
to the $60$-point union $\mathcal{K}$ (`main.tex` L1275). -/
theorem kleinPrintedBadPt_notMem_kleinUnionSet :
    kleinPrintedBadPt ∉ kleinPrintedUnionSet := by
  rintro ⟨k, e, _, heq⟩
  apply kleinPrintedBadPt_notMem_line k
  rw [← heq, SetLike.mem_coe, ← Projectivization.mem_coe_line]
  induction (kleinPrintedParamLine k).paramEquiv e using Projectivization.ind with | h v _ =>
  exact (Projectivization.Subspace.mem_submodule_iff (kleinPrintedLine k).coe _).mp v.2

/-- The repaired point `[1 : -1 : -i : i]` (replacing `main.tex` L1160 col 3) belongs to
`kleinPrintedLine 3` and `kleinPrintedUnionSet`. -/
theorem kleinRepairedPt_mem_kleinUnionSet :
    let vG : Fin 4 → GaussianInt := ![1, -1, -kleinIG, kleinIG]
    let hv : GaussianInt.toComplex ∘ vG ≠ 0 := fun h0 ↦
      (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [vG] using congrFun h0 0)
    Projectivization.mk ℂ (GaussianInt.toComplex ∘ vG) hv ∈ kleinPrintedUnionSet := by
  refine ⟨3, ptOfVec GaussianInt.toComplex (kleinPrintedEG 3).1 (kleinPrintedEG 3).2, ⟨3, rfl⟩, ?_⟩
  have h1 : (GaussianInt.toComplex 1 : ℂ) ≠ 0 := by simp
  have he : ptOfVec GaussianInt.toComplex (kleinPrintedEG 3).1 (kleinPrintedEG 3).2 =
      ((-1 : ℂ) : OnePoint ℂ) := by
    simp only [kleinPrintedEG, Matrix.cons_val]
    rw [ptOfVec_of_ne_zero GaussianInt.toComplex h1]; simp
  rw [he, ParamLine.paramEquiv_coe, Projectivization.map_mk]
  refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, funext fun i ↦ ?_⟩
  fin_cases i <;>
    simp [kleinPrintedParamLine, kleinPrintedMatG, GaussianInt.toComplex_def', kleinIG]

end KleinPrintedPointNote

/-! ### Source Discrepancy 3: `HPA4` Proper-Subgroup Claim ($C_2$ / $C_3$ vs $V_4 \le A_4$) -/

section HPA4KleinFourNote

/-- Four `EisensteinInt` matrices generating a $V_4 \le \mathrm{stabSetPGL}(X)$ subgroup for
`penroseXSet t ht`. -/
def penroseV4MatE (x : ZMod 2 × ZMod 2) : Matrix (Fin 2) (Fin 2) EisensteinInt :=
  let w : EisensteinInt := QuadraticAlgebra.omega
  if x.1 = 0 then (if x.2 = 0 then !![1, 0; 0, 1] else !![w, 1; 1, -w])
  else (if x.2 = 0 then !![0, -1; 1, 0] else !![-1, w; w, 1])

/-- Unapplied definitional equality for `penroseV4MatE`. -/
theorem penroseV4MatE_def (x : ZMod 2 × ZMod 2) : penroseV4MatE x =
    let w : EisensteinInt := QuadraticAlgebra.omega
    if x.1 = 0 then (if x.2 = 0 then !![1, 0; 0, 1] else !![w, 1; 1, -w])
    else (if x.2 = 0 then !![0, -1; 1, 0] else !![-1, w; w, 1]) := by rfl

private def v4MatPair (x : ZMod 2 × ZMod 2) : Fin 2 → Fin 2 → ℤ × ℤ :=
  if x.1 = 0 then (if x.2 = 0 then ![![(1, 0), (0, 0)], ![(0, 0), (1, 0)]]
    else ![![(0, 1), (1, 0)], ![(1, 0), (0, -1)]])
  else (if x.2 = 0 then ![![(0, 0), (-1, 0)], ![(1, 0), (0, 0)]]
    else ![![(-1, 0), (0, 1)], ![(0, 1), (1, 0)]])

private lemma ePair_penroseV4MatE :
    ∀ x : ZMod 2 × ZMod 2, ∀ r s : Fin 2, ePair (penroseV4MatE x r s) = v4MatPair x r s := by
  decide

private lemma penroseV4MatE_det_ne_zero (x : ZMod 2 × ZMod 2) : (penroseV4MatE x).det ≠ 0 := by
  have hdet : ∀ y : ZMod 2 × ZMod 2, detPair (v4MatPair y) ≠ (0, 0) := by decide
  intro h0; have hp := congrArg ePair h0
  rw [ePair_det_fin_two] at hp; simp only [ePair_penroseV4MatE] at hp; exact hdet x hp

private def v4PermFun (x : ZMod 2 × ZMod 2) : Fin 4 → Fin 4 :=
  if x.1 = 0 then (if x.2 = 0 then ![0, 1, 2, 3] else ![2, 3, 0, 1])
  else (if x.2 = 0 then ![1, 0, 3, 2] else ![3, 2, 1, 0])

private lemma v4PermFun_invol (x : ZMod 2 × ZMod 2) (k : Fin 4) :
    v4PermFun x (v4PermFun x k) = k := by revert x k; decide

private def v4Perm (x : ZMod 2 × ZMod 2) : Equiv.Perm (Fin 4) :=
  ⟨v4PermFun x, v4PermFun x, v4PermFun_invol x, v4PermFun_invol x⟩

private lemma v4Perm_add (x y : ZMod 2 × ZMod 2) : v4Perm (x + y) = v4Perm x * v4Perm y :=
  Equiv.ext fun k ↦ by
    change v4PermFun (x + y) k = v4PermFun x (v4PermFun y k); revert x y k; decide

private lemma v4Perm_sign (x : ZMod 2 × ZMod 2) : (v4Perm x).sign = 1 := by
  rcases x with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

private lemma v4Perm_injective : Function.Injective v4Perm := fun x y hxy ↦ by
  have h0 : v4PermFun x 0 = v4PermFun y 0 := DFunLike.congr_fun hxy 0
  revert x y h0; decide

private def penroseXPair : Fin 4 → (ℤ × ℤ) × (ℤ × ℤ) :=
  ![((1, 0), (0, 0)), ((0, 0), (1, 0)), ((0, 1), (1, 0)), ((1, 1), (1, 0))]

private lemma ePair_penroseXE (k : Fin 4) :
    ePair (penroseXE k).1 = (penroseXPair k).1 ∧
      ePair (penroseXE k).2 = (penroseXPair k).2 := by
  rw [penroseXE_def]; revert k; decide

private lemma v4_action_pair :
    ∀ x : ZMod 2 × ZMod 2, ∀ k : Fin 4,
      let M := v4MatPair x; let uv := penroseXPair k; let xy := penroseXPair (v4PermFun x k)
      eMul (eAdd (eMul (M 0 0) uv.1) (eMul (M 0 1) uv.2)) xy.2 =
        eMul xy.1 (eAdd (eMul (M 1 0) uv.1) (eMul (M 1 1) uv.2)) := by decide

private lemma eisensteinPGL_smul_X (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (M : Matrix (Fin 2) (Fin 2) EisensteinInt) (hM : M.det ≠ 0) (k k' : Fin 4)
    (hpair : let uv := penroseXPair k; let xy := penroseXPair k'
      eMul (eAdd (eMul (ePair (M 0 0)) uv.1) (eMul (ePair (M 0 1)) uv.2)) xy.2 =
        eMul xy.1 (eAdd (eMul (ePair (M 1 0)) uv.1) (eMul (ePair (M 1 1)) uv.2))) :
    RingHom.mapPGL (eisensteinToComplex t ht) M (fun h ↦ hM
      (eisensteinToComplex_injective t ht (h.trans (map_zero _).symm))) •
      penroseXPt t ht k = penroseXPt t ht k' := by
  have hk_ne : (penroseXE k).1 ≠ 0 ∨ (penroseXE k).2 ≠ 0 := by fin_cases k <;> simp [penroseXE_def]
  have hk_neC : eisensteinToComplex t ht (penroseXE k).1 ≠ 0 ∨
      eisensteinToComplex t ht (penroseXE k).2 ≠ 0 := hk_ne.elim
    (fun h1 ↦ Or.inl (eisensteinToComplex_ne_zero t ht h1))
    (fun h2 ↦ Or.inr (eisensteinToComplex_ne_zero t ht h2))
  have hxk_ne : (penroseXE k').1 ≠ 0 ∨ (penroseXE k').2 ≠ 0 := by
    fin_cases k' <;> simp [penroseXE_def]
  have himg_ne : (M 0 0 * (penroseXE k).1 + M 0 1 * (penroseXE k).2) ≠ 0 ∨
      (M 1 0 * (penroseXE k).1 + M 1 1 * (penroseXE k).2) ≠ 0 := by
    by_contra h0; push Not at h0
    have hdet : M.det * (penroseXE k).1 = 0 ∧ M.det * (penroseXE k).2 = 0 := by
      rw [Matrix.det_fin_two]
      exact ⟨by linear_combination (M 1 1) * h0.1 - (M 0 1) * h0.2,
        by linear_combination -(M 1 0) * h0.1 + (M 0 0) * h0.2⟩
    exact hk_ne.elim (fun h1 ↦ mul_ne_zero hM h1 hdet.1) (fun h2 ↦ mul_ne_zero hM h2 hdet.2)
  rw [penroseXPt_apply, RingHom.mapPGL_smul_ptOfVec _ _ _ _ _ hk_neC, penroseXPt_apply,
    ptOfVec_eq_iff (eisensteinToComplex t ht)
      (eisensteinToComplex_injective t ht) himg_ne hxk_ne]
  exact ePair_injective (by simpa only [ePair_mul, ePair_add, ePair_penroseXE] using hpair)

/-- The four `PGL(2, ℂ)` elements generated by `penroseV4MatE`. -/
noncomputable def penroseV4Elt (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (x : ZMod 2 × ZMod 2) : PGL(2, ℂ) :=
  RingHom.mapPGL (eisensteinToComplex t ht) (penroseV4MatE x) (fun h ↦
    penroseV4MatE_det_ne_zero x
      (eisensteinToComplex_injective t ht (h.trans (map_zero _).symm)))

private lemma penroseV4Elt_smul_X (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (x : ZMod 2 × ZMod 2) (k : Fin 4) :
    penroseV4Elt t ht x • penroseXPt t ht k = penroseXPt t ht (v4Perm x k) :=
  eisensteinPGL_smul_X t ht (penroseV4MatE x) (penroseV4MatE_det_ne_zero x) k (v4Perm x k) (by
    dsimp [v4Perm]; simp only [ePair_penroseV4MatE]; exact v4_action_pair x k)

/-- Each of the four elements `penroseV4Elt t ht x` preserves `penroseXSet t ht`. -/
theorem penroseV4Elt_mem_stab (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (x : ZMod 2 × ZMod 2) :
    penroseV4Elt t ht x ∈ stabSetPGL (penroseXSet t ht) := by
  refine mem_stabSetPGL_of_finite (penroseXSet_finite t ht) fun z hz ↦ ?_
  rw [mem_penroseXSet_iff] at hz; obtain ⟨k, rfl⟩ := hz
  exact (mem_penroseXSet_iff t ht _).mpr ⟨v4Perm x k, (penroseV4Elt_smul_X t ht x k).symm⟩

private noncomputable def penroseXPtEquiv (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Fin 4 ≃ penroseXSet t ht :=
  Equiv.ofBijective (fun k ↦ ⟨penroseXPt t ht k, (mem_penroseXSet_iff t ht _).mpr ⟨k, rfl⟩⟩)
    ⟨fun _ _ h ↦ penroseXPt_injective t ht (congrArg Subtype.val h),
     fun ⟨z, hz⟩ ↦ by obtain ⟨k, rfl⟩ := (mem_penroseXSet_iff t ht z).mp hz; exact ⟨k, rfl⟩⟩

private noncomputable def penroseStabToPerm (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    stabSetPGL (penroseXSet t ht) →* Equiv.Perm (Fin 4) where
  toFun γ := (penroseXPtEquiv t ht).symm.permCongr (stabSetPGL.toPerm (penroseXSet t ht) γ)
  map_one' := Equiv.ext fun k ↦ by simp
  map_mul' a b := by rw [map_mul, Equiv.permCongr_mul]

private lemma penroseStabToPerm_injective (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Function.Injective (penroseStabToPerm t ht) :=
  (penroseXPtEquiv t ht).symm.permCongr.injective.comp
    (stabSetPGL.toPerm_injective ⟨penroseXPt t ht 0, penroseXPt t ht 1, penroseXPt t ht 2,
      (mem_penroseXSet_iff t ht _).mpr ⟨0, rfl⟩, (mem_penroseXSet_iff t ht _).mpr ⟨1, rfl⟩,
      (mem_penroseXSet_iff t ht _).mpr ⟨2, rfl⟩, (penroseXPt_injective t ht).ne (by decide),
      (penroseXPt_injective t ht).ne (by decide), (penroseXPt_injective t ht).ne (by decide)⟩)

private lemma penroseStabToPerm_v4 (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (x : ZMod 2 × ZMod 2) :
    penroseStabToPerm t ht ⟨penroseV4Elt t ht x, penroseV4Elt_mem_stab t ht x⟩ = v4Perm x := by
  refine Equiv.ext fun k ↦ ?_
  simp only [penroseStabToPerm, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.permCongr_apply,
    Equiv.symm_symm, Equiv.symm_apply_eq]
  exact Subtype.ext ((stabSetPGL.toPerm_apply_coe _ _ _).trans (penroseV4Elt_smul_X t ht x k))

/-- Injective group homomorphism `Multiplicative (ZMod 2 × ZMod 2) →* stabSetPGL (penroseXSet t ht)`
realizing the Klein four subgroup $V_4$. -/
noncomputable def penroseV4Hom (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Multiplicative (ZMod 2 × ZMod 2) →* stabSetPGL (penroseXSet t ht) where
  toFun x := ⟨penroseV4Elt t ht x.toAdd, penroseV4Elt_mem_stab t ht x.toAdd⟩
  map_one' := penroseStabToPerm_injective t ht (by
    rw [MonoidHom.map_one]
    change penroseStabToPerm t ht ⟨penroseV4Elt t ht (0, 0), _⟩ = 1
    rw [penroseStabToPerm_v4]
    exact Equiv.ext fun k ↦ by change v4PermFun (0, 0) k = k; revert k; decide)
  map_mul' x y := penroseStabToPerm_injective t ht (by
    rw [MonoidHom.map_mul]; change penroseStabToPerm t ht ⟨penroseV4Elt t ht (x * y).toAdd, _⟩ =
      penroseStabToPerm t ht ⟨penroseV4Elt t ht x.toAdd, _⟩ *
        penroseStabToPerm t ht ⟨penroseV4Elt t ht y.toAdd, _⟩
    rw [toAdd_mul, penroseStabToPerm_v4, penroseStabToPerm_v4, penroseStabToPerm_v4, v4Perm_add])

/-- `penroseV4Hom t ht` is injective. -/
theorem penroseV4Hom_injective (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Function.Injective (penroseV4Hom t ht) := fun x y hxy ↦ by
  have h := congrArg (penroseStabToPerm t ht) hxy
  dsimp [penroseV4Hom] at h; rw [penroseStabToPerm_v4, penroseStabToPerm_v4] at h
  exact Multiplicative.toAdd.injective (v4Perm_injective h)

/-- The Klein four subgroup $V_4 \le \mathrm{stabSetPGL}(X)$. -/
noncomputable def penroseV4Subgroup (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Subgroup (stabSetPGL (penroseXSet t ht)) := (penroseV4Hom t ht).range

/-- The Klein four subgroup $V_4 \le \mathrm{PGL}(2, \mathbb{C})$ inside
$\mathrm{stabSetPGL}(X)$. -/
noncomputable def penroseV4PGLSubgroup (t : ℂ) (ht : t ^ 2 + t + 1 = 0) : Subgroup PGL(2, ℂ) :=
  (penroseV4Subgroup t ht).map (stabSetPGL (penroseXSet t ht)).subtype

private def v4AltHom : Multiplicative (ZMod 2 × ZMod 2) →* alternatingGroup (Fin 4) where
  toFun x := ⟨v4Perm x.toAdd, Equiv.Perm.mem_alternatingGroup.mpr (v4Perm_sign x.toAdd)⟩
  map_one' := Subtype.ext (Equiv.ext fun k ↦ by change v4PermFun (0, 0) k = k; revert k; decide)
  map_mul' x y := Subtype.ext (v4Perm_add x.toAdd y.toAdd)

private lemma v4AltHom_injective : Function.Injective v4AltHom := fun _ _ h ↦
  Multiplicative.toAdd.injective (v4Perm_injective (congrArg Subtype.val h))

private def order3MatE : Matrix (Fin 2) (Fin 2) EisensteinInt :=
  !![(QuadraticAlgebra.omega : EisensteinInt), 1;
    0, (QuadraticAlgebra.omega : EisensteinInt) ^ 2]

private lemma order3MatE_det : order3MatE.det = 1 :=
  ePair_injective (by rw [ePair_det_fin_two]; decide)

private lemma order3_action_pair :
    ∀ k : Fin 4,
      let uv := penroseXPair k; let xy := penroseXPair (![0, 2, 3, 1] k)
      eMul (eAdd (eMul (ePair (QuadraticAlgebra.omega : EisensteinInt)) uv.1)
          (eMul (1, 0) uv.2)) xy.2 =
        eMul xy.1 (eAdd (eMul (0, 0) uv.1)
          (eMul (ePair ((QuadraticAlgebra.omega : EisensteinInt) ^ 2)) uv.2)) := by
  decide

private noncomputable def penroseOrder3Elt (t : ℂ) (ht : t ^ 2 + t + 1 = 0) : PGL(2, ℂ) :=
  RingHom.mapPGL (eisensteinToComplex t ht) order3MatE (by
    rw [order3MatE_det, map_one]; exact one_ne_zero)

private lemma penroseOrder3Elt_smul_X (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (k : Fin 4) :
    penroseOrder3Elt t ht • penroseXPt t ht k = penroseXPt t ht (![0, 2, 3, 1] k) :=
  eisensteinPGL_smul_X t ht order3MatE (order3MatE_det ▸ one_ne_zero) k (![0, 2, 3, 1] k)
    (by simpa [order3MatE, ePair, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] using
      order3_action_pair k)

private lemma penroseOrder3Elt_mem_stab (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    penroseOrder3Elt t ht ∈ stabSetPGL (penroseXSet t ht) :=
  mem_stabSetPGL_of_finite (penroseXSet_finite t ht) fun z hz ↦ by
    obtain ⟨k, rfl⟩ := (mem_penroseXSet_iff t ht z).mp hz
    exact (mem_penroseXSet_iff t ht _).mpr
      ⟨![0, 2, 3, 1] k, (penroseOrder3Elt_smul_X t ht k).symm⟩

private lemma penroseOrder3Elt_sq_ne_one (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    penroseOrder3Elt t ht ^ 2 ≠ 1 := fun hsq ↦ by
  have h0 : (penroseOrder3Elt t ht ^ 2) • penroseXPt t ht 1 = penroseXPt t ht 1 := by
    rw [hsq, one_smul]
  have hsq' : (penroseOrder3Elt t ht ^ 2) • penroseXPt t ht 1 = penroseXPt t ht 3 := by
    rw [pow_two, mul_smul, penroseOrder3Elt_smul_X, penroseOrder3Elt_smul_X]; rfl
  exact absurd (penroseXPt_injective t ht (h0.symm.trans hsq')) (by decide)

/-- For any primitive cube root of unity $t$ ($t^2 + t + 1 = 0$), `penroseV4Subgroup t ht` is a
nontrivial proper subgroup of `stabSetPGL (penroseXSet t ht)` isomorphic to
`Multiplicative (ZMod 2 × ZMod 2)` and to a nontrivial proper subgroup of
`alternatingGroup (Fin 4)` (not isomorphic to $C_2$ or $C_3$), refuting `main.tex` L817. -/
theorem penroseV4Subgroup_refutes_hpa4_gap.{u} (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    penroseV4Subgroup t ht ≠ ⊥ ∧ penroseV4Subgroup t ht < ⊤ ∧
      Nonempty (penroseV4Subgroup t ht ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
      (∃ K : Subgroup (alternatingGroup (Fin 4)), K ≠ ⊥ ∧ K < ⊤ ∧
        Nonempty (penroseV4PGLSubgroup t ht ≃* K)) ∧
      Nat.card (penroseV4PGLSubgroup t ht) = 4 ∧
      (∀ (G : Type u) [Group G], Nat.card G = 2 ∨ Nat.card G = 3 →
        ¬ Nonempty (penroseV4PGLSubgroup t ht ≃* G)) := by
  have hV4_iso : Nonempty (penroseV4Subgroup t ht ≃* Multiplicative (ZMod 2 × ZMod 2)) :=
    ⟨(MulEquiv.ofBijective (penroseV4Hom t ht).rangeRestrict
      ⟨fun _ _ h ↦ penroseV4Hom_injective t ht (congrArg Subtype.val h),
       MonoidHom.rangeRestrict_surjective _⟩).symm⟩
  have hPGL_iso : Nonempty (penroseV4PGLSubgroup t ht ≃* Multiplicative (ZMod 2 × ZMod 2)) :=
    hV4_iso.map fun e ↦ (Subgroup.equivMapOfInjective (penroseV4Subgroup t ht)
      (stabSetPGL (penroseXSet t ht)).subtype
      (stabSetPGL (penroseXSet t ht)).subtype_injective).symm.trans e
  have hcard : Nat.card (penroseV4PGLSubgroup t ht) = 4 := by
    obtain ⟨e⟩ := hPGL_iso
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd]; simp
  have hne_bot : penroseV4Subgroup t ht ≠ ⊥ := fun hbot ↦ by
    obtain ⟨e⟩ := hV4_iso
    have hc := Nat.card_congr e.toEquiv; rw [hbot, Subgroup.card_bot] at hc; simp at hc
  have hsq1 : ∀ g ∈ penroseV4Subgroup t ht, g ^ 2 = 1 := by
    rintro _ ⟨x, rfl⟩
    have hx2 : x ^ 2 = 1 := Multiplicative.toAdd.injective (by
      rcases x with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide)
    rw [← map_pow, hx2, map_one]
  have hlt_top : penroseV4Subgroup t ht < ⊤ := by
    rw [lt_top_iff_ne_top]; intro htop
    have hmem : (⟨penroseOrder3Elt t ht, penroseOrder3Elt_mem_stab t ht⟩ :
        stabSetPGL (penroseXSet t ht)) ∈ penroseV4Subgroup t ht := htop ▸ trivial
    exact penroseOrder3Elt_sq_ne_one t ht (congrArg Subtype.val (hsq1 _ hmem))
  have hK_iso : ∃ K : Subgroup (alternatingGroup (Fin 4)), K ≠ ⊥ ∧ K < ⊤ ∧
      Nonempty (penroseV4PGLSubgroup t ht ≃* K) := by
    obtain ⟨e⟩ := hPGL_iso
    let isoK : penroseV4PGLSubgroup t ht ≃* v4AltHom.range := e.trans (MulEquiv.ofBijective
      v4AltHom.rangeRestrict ⟨fun _ _ h ↦ v4AltHom_injective (congrArg Subtype.val h),
        MonoidHom.rangeRestrict_surjective _⟩)
    refine ⟨v4AltHom.range, fun hbot ↦ ?_, ?_, ⟨isoK⟩⟩
    · have hc := Nat.card_congr isoK.toEquiv; rw [hcard, hbot, Subgroup.card_bot] at hc; omega
    · rw [lt_top_iff_ne_top]; intro htop
      let c₃ : Equiv.Perm (Fin 4) := ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩
      have hc₃ : c₃ ∈ alternatingGroup (Fin 4) := Equiv.Perm.mem_alternatingGroup.mpr (by decide)
      obtain ⟨x, hx⟩ := show (⟨c₃, hc₃⟩ : alternatingGroup (Fin 4)) ∈ v4AltHom.range from
        htop ▸ trivial
      have hx2 : x ^ 2 = 1 := Multiplicative.toAdd.injective (by
        rcases x with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide)
      have hsq : c₃ ^ 2 = 1 := congrArg Subtype.val (show
        (⟨c₃, hc₃⟩ : alternatingGroup (Fin 4)) ^ 2 = 1 by rw [← hx, ← map_pow, hx2, map_one])
      have h1 : (c₃ ^ 2) 1 = 1 := DFunLike.congr_fun hsq 1
      revert h1; decide
  refine ⟨hne_bot, hlt_top, hV4_iso, hK_iso, hcard, fun G _ hG ⟨e⟩ ↦ ?_⟩
  have hcg := Nat.card_congr e.toEquiv; rw [hcard] at hcg; omega

/-- Concrete unconditional instantiation in `PGL(2, ℂ)` refuting `main.tex` L817. -/
theorem hpa4_exists_kleinFour_subgroup_pgl.{u} :
    ∃ H : Subgroup PGL(2, ℂ), H ≠ ⊥ ∧
      (∃ K : Subgroup (alternatingGroup (Fin 4)), K ≠ ⊥ ∧ K < ⊤ ∧ Nonempty (H ≃* K)) ∧
      Nat.card H = 4 ∧
      (∀ (G : Type u) [Group G], Nat.card G = 2 ∨ Nat.card G = 3 → ¬ Nonempty (H ≃* G)) := by
  let t₀ : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
  have ht₀ : t₀ ^ 2 + t₀ + 1 = 0 := by
    have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    dsimp only [t₀]; ring_nf; rw [Complex.I_sq, hsq]; norm_num
  obtain ⟨_, _, _, hK, hcard, hnot⟩ := penroseV4Subgroup_refutes_hpa4_gap.{u} t₀ ht₀
  have hne_bot : penroseV4PGLSubgroup t₀ ht₀ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Subgroup.card_bot] at hcard; omega
  exact ⟨penroseV4PGLSubgroup t₀ ht₀, hne_bot, hK, hcard, hnot⟩

end HPA4KleinFourNote

/-! ### Characteristic Boundary Note: Example 1 Over $\mathbb{F}_2$ (`ZMod 2`) -/

section Ex1Char2Note

/-- Over `ZMod 2` ($\mathrm{char}(K) = 2$), the lines $c$ and $d$ of Example 1 (`main.tex`
L248–250) coincide. -/
theorem ex1_char2_c_eq_d : ex1Line (ZMod 2) 2 = ex1Line (ZMod 2) 3 := by
  refine congrArg ParamLine.line (ParamLine.ext ?_ ?_) <;> ext r
  · rw [congrFun (ex1ParamLine_p₀_val (ZMod 2)).2.2.1 r,
      congrFun (ex1ParamLine_p₀_val (ZMod 2)).2.2.2 r]; fin_cases r <;> decide
  · rw [congrFun (ex1ParamLine_p₁_val (ZMod 2)).2.2.1 r,
      congrFun (ex1ParamLine_p₁_val (ZMod 2)).2.2.2 r]; fin_cases r <;> decide

/-- Over `ZMod 2`, the four lines of Example 1 are not pairwise skew. -/
theorem ex1_char2_not_pairwise_skew :
    ¬ AreSkew (ex1Line (ZMod 2) 2) (ex1Line (ZMod 2) 3) := fun h ↦
  h.ne ex1_char2_c_eq_d

end Ex1Char2Note

/-! ### Source Discrepancy 4: Example 2 (`main.tex` L261) Parabolic Jordan Block Counterexample -/

section Ex2ParabolicNote

private lemma linearIndependent_ex2Counterex :
    LinearIndependent ℂ ![(![-1, -1, 0, 1] : Fin 4 → ℂ), ![(1 : ℂ), 0, -1, 0]] := by
  rw [Fintype.linearIndependent_iff]; intro c hc m
  have h1 : c 0 * (-1 : ℂ) + c 1 * 0 = 0 := by simpa [Fin.sum_univ_two] using congrFun hc 1
  have h2 : c 0 * 0 + c 1 * (-1 : ℂ) = 0 := by simpa [Fin.sum_univ_two] using congrFun hc 2
  have hc0 : c 0 = 0 := by linear_combination -h1
  have hc1 : c 1 = 0 := by linear_combination -h2
  fin_cases m <;> [exact hc0; exact hc1]

/-- Explicit line $d$ in $\mathbb{P}^3_{\mathbb{C}}$ skew to $a, b, c$ of Example 2 whose
composition matrix $\pi(c, d, a) \circ \pi(a, b, c)$ is the parabolic Jordan block
$\begin{pmatrix} 2 & 1 \\ 0 & 2 \end{pmatrix}$. -/
noncomputable def ex2CounterexParamLine : ParamLine ℂ where
  p₀ := ![-1, -1, 0, 1]
  p₁ := ![1, 0, -1, 0]
  linIndep := linearIndependent_ex2Counterex

/-- The projective line of `ex2CounterexParamLine` in $\mathbb{P}^3_{\mathbb{C}}$. -/
noncomputable abbrev ex2CounterexLine : ProjLine ℂ := ex2CounterexParamLine.line

private lemma ex2Counterex_skew (i : Fin 3) :
    AreSkew (ex1Line ℂ i.castSucc) ex2CounterexLine := by
  rw [areSkew_span_iff_det4_ne_zero (ex1ParamLine ℂ i.castSucc).line_submodule.symm
    ex2CounterexParamLine.line_submodule.symm]
  fin_cases i
  · change det4 (ex1ParamLine ℂ 0).p₀ (ex1ParamLine ℂ 0).p₁ _ _ ≠ 0
    rw [(ex1ParamLine_p₀_val ℂ).1, (ex1ParamLine_p₁_val ℂ).1]
    simp [det4_eq, ex2CounterexParamLine]
  · change det4 (ex1ParamLine ℂ 1).p₀ (ex1ParamLine ℂ 1).p₁ _ _ ≠ 0
    rw [(ex1ParamLine_p₀_val ℂ).2.1, (ex1ParamLine_p₁_val ℂ).2.1]
    simp [det4_eq, ex2CounterexParamLine]
  · change det4 (ex1ParamLine ℂ 2).p₀ (ex1ParamLine ℂ 2).p₁ _ _ ≠ 0
    rw [(ex1ParamLine_p₀_val ℂ).2.2.1, (ex1ParamLine_p₁_val ℂ).2.2.1]
    simp [det4_eq, ex2CounterexParamLine]

/-- For `d = ex2CounterexParamLine`, `ex2TargetMatrix d` equals the non-diagonalizable parabolic
Jordan block $\begin{pmatrix} 2 & 1 \\ 0 & 2 \end{pmatrix}$. -/
theorem ex2Counterex_targetMatrix_eq :
    ex2TargetMatrix ex2CounterexParamLine = !![(2 : ℂ), 1; 0, 2] := by
  rw [ex2TargetMatrix_def]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [ex2CounterexParamLine, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;> norm_num

/-- The characteristic polynomial of `ex2TargetMatrix ex2CounterexParamLine` is `(X - 2) ^ 2`. -/
theorem ex2Counterex_charpoly :
    (ex2TargetMatrix ex2CounterexParamLine).charpoly =
      (Polynomial.X - Polynomial.C (2 : ℂ)) ^ 2 := by
  rw [ex2Counterex_targetMatrix_eq, Matrix.charpoly_fin_two]
  have htr : (!![(2 : ℂ), 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 * 2 := by
    rw [Matrix.trace_fin_two]; norm_num
  have hdet : (!![(2 : ℂ), 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℂ).det = 2 ^ 2 := by
    rw [Matrix.det_fin_two_of]; norm_num
  rw [htr, hdet, map_mul, map_pow, map_ofNat]; ring

/-- Every eigenvalue of `ex2TargetMatrix ex2CounterexParamLine` equals `2`. -/
theorem ex2Counterex_isRoot_iff (μ : ℂ) :
    (ex2TargetMatrix ex2CounterexParamLine).charpoly.IsRoot μ ↔ μ = 2 := by
  rw [Polynomial.IsRoot.def, ex2Counterex_charpoly]
  simp [sub_eq_zero]

/-- Direct refutation of Example 2 (`main.tex` L261): `ex2CounterexParamLine` is skew to `a, b, c`,
its composition matrix `ex2TargetMatrix d` has unique eigenvalue `2` (quotient `1`, a root of
unity), yet $\pi(c, d, a) \circ \pi(a, b, c)$ does not have finite order in $\mathrm{PGL}(2,
\mathbb{C})$. -/
theorem ex2_finiteOrder_claim_refuted :
    ∃ (d : ParamLine ℂ) (h_ab : AreSkew (ex1Line ℂ 0) (ex1Line ℂ 1))
      (h_bc : AreSkew (ex1Line ℂ 1) (ex1Line ℂ 2)) (h_cd : AreSkew (ex1Line ℂ 2) d.line)
      (h_da : AreSkew d.line (ex1Line ℂ 0)),
      AreSkew d.line (ex1Line ℂ 1) ∧
      ex2TargetMatrix d = !![(2 : ℂ), 1; 0, 2] ∧
      (∀ μ₁ μ₂ : ℂ, (ex2TargetMatrix d).charpoly.IsRoot μ₁ →
        (ex2TargetMatrix d).charpoly.IsRoot μ₂ → ∃ n : ℕ, 0 < n ∧ (μ₁ / μ₂) ^ n = 1) ∧
      ¬ IsOfFinOrder (homToPGL (lineProjHom h_ab h_bc ≫ lineProjHom h_cd h_da)) := by
  have h_ab := ex1Lines_pairwise_skew ℂ 0 1 (by decide)
  have h_bc := ex1Lines_pairwise_skew ℂ 1 2 (by decide)
  refine ⟨ex2CounterexParamLine, h_ab, h_bc, ex2Counterex_skew 2, (ex2Counterex_skew 0).symm,
    (ex2Counterex_skew 1).symm, ex2Counterex_targetMatrix_eq, ?_, ?_⟩
  · intro μ₁ μ₂ h₁ h₂
    rw [ex2Counterex_isRoot_iff] at h₁ h₂; subst h₁; subst h₂; exact ⟨1, zero_lt_one, by norm_num⟩
  · rw [ex2_homToPGL_comp ex2CounterexParamLine h_ab h_bc _ _]
    have hM := ex2TargetMatrix_det_ne_zero ex2CounterexParamLine (ex2Counterex_skew 2)
      (ex2Counterex_skew 0).symm
    have hdisc : (ex2TargetMatrix ex2CounterexParamLine).trace ^ 2 =
        4 * (ex2TargetMatrix ex2CounterexParamLine).det := by
      rw [ex2Counterex_targetMatrix_eq, Matrix.trace_fin_two, Matrix.det_fin_two_of]; norm_num
    rw [pglOfMat_isOfFinOrder_iff_of_equal_eigenvalues _ hM hdisc, ex2Counterex_targetMatrix_eq]
    intro hsc; norm_num at hsc

end Ex2ParabolicNote

end Papers.arxiv_2511_05454
