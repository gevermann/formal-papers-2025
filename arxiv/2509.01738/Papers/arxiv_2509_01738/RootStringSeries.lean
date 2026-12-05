module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, "A Calogero Model with root
   string representatives of infinite order Coxeter orbits", arXiv:2509.01738,
   https://arxiv.org/abs/2509.01738, DOI: https://doi.org/10.1088/1742-6596/3152/1/012001.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01738.RootStrings
public import Papers.arxiv_2509_01738.TrigonometricPotential

/-!
# $\mathbf{A}_3^{(1)}$ Root-String Series Potential, Closed Trig Evaluation, and Infinite Limits

Infinite bilateral series Calogero–Moser–Sutherland potential $V(q) = \sum_{j=0}^5 V_j(q)$
summed along the six root string representatives $\gamma_0, \dots, \gamma_5$ of
`RootStrings.lean`, even/odd $\mathbb{Z}$-sum splitting and summability away from $q_6 = 0$,
closed-form Mittag-Leffler evaluations of all six partial potentials $V_0, \dots, V_5$, equivalence
with the closed trigonometric potential and Hamiltonian of `TrigonometricPotential.lean`, full
affine Weyl invariance (both via positive-root bijection and trigonometric laws), all $12$
transformation laws of `affineCoxeter` and agreement with `paperCoordCoxeter`, and $q_6 \to
\pm\infty$ limits to the rational $A_3$ Calogero potential with Erratum 5 series disproofs,
formalized under standard Lean axioms.

## Main declarations

- `rootStringPotential`, `calogeroPotentialSeries`, `calogeroHamiltonianSeries`: root-string
  series potentials $V_j(q)$, total series potential $V(q)$, and series Hamiltonian $H(p, q)$.
- `lorentzForm_rootString_ne_zero`, `lorentzForm_rootString_even`, `lorentzForm_rootString_odd`,
  `lorentzForm_rootString_two_mul_sub_one`, `lorentzForm_rootString_two`,
  `rootStringPotential_two_eq_tsum_four`, `rootStringPotential_eq_even_add_odd`,
  `rootStringPotential_eq_even_add_two_mul_sub_one`, `summable_rootStringTerm`: root-string
  Lorentzian pairings, worked $V_2(q)$ formula, even/odd splittings, and summability.
- `rootStringPotential_two_even_tsum`, `rootStringPotential_two_odd_tsum`,
  `rootStringPotential_zero_eq`, `rootStringPotential_one_eq`, `rootStringPotential_two_eq`,
  `rootStringPotential_three_eq`, `rootStringPotential_four_eq`, `rootStringPotential_five_eq`,
  `rootStringPotential_pos`, `calogeroPotentialSeries_pos`: closed trigonometric evaluations and
  positivity of all six partial potentials and the full series potential.
- `calogeroPotentialSeries_eq_calogeroPotentialTrig`,
  `calogeroHamiltonianSeries_eq_calogeroHamiltonianTrig`,
  `calogeroPotentialSeries_eq_tsum_affinePosRealRoots`,
  `calogeroPotentialSeries_apply_of_mem_affineWeylSubgroup`,
  `calogeroHamiltonianSeries_apply_of_mem_affineWeylSubgroup`: equivalence with the closed
  trigonometric model, positive-root series representation, and full `affineWeylSubgroup`
  invariance.
- `potSin_zero_one_affineCoxeter`, ..., `potCos_two_three_affineCoxeter`,
  `potSin_paperCoordCoxeter_eq_affineCoxeter`, `potCos_paperCoordCoxeter_eq_affineCoxeter`,
  `calogeroPotentialTrig_paperCoordCoxeter_eq_affineCoxeter`,
  `calogeroPotentialSeries_paperCoordCoxeter_eq_affineCoxeter`: the $12$ Coxeter generator
  transformation rules on `potSin`/`potCos` and agreement between `paperCoordCoxeter` and
  `affineCoxeter`.
- `tendsto_calogeroPotentialSeries_atTop`, `tendsto_calogeroPotentialSeries_atBot`,
  `not_tendsto_calogeroPotentialSeries_two_mul_atTop`,
  `not_tendsto_calogeroPotentialSeries_two_mul_atBot`: $q_6 \to \pm\infty$ limits to
  `a3CalogeroPotential` and disproofs of the printed $2g$ prefactor for the series potential.

## Source correspondence

- `AffineWeyl.tex` (`arXiv:2509.01738`, formalized under
  standard Lean axioms), Section 3 (lines 307–383): root-string series Hamiltonian
  `\label{calonew}` (line 310), worked $V_2(q)$ pairing and splitting (lines 341–349), closed
  trigonometric potential `\label{affinvpot}` (lines 351–359),
  Coxeter transformation table (lines 371–374), affine Weyl invariance (line 376), and
  $q_6 \to \pm\infty$ $A_3$ Calogero limit (lines 377–382).

## Formalization Notes

- **Erratum 5 (`AffineWeyl.tex`, lines 377–382)**: Line 378 prints prefactor $2g$ in
  $\lim_{q_6 \to \pm\infty} V(q)$, whereas the series potential converges to
  $g \sum_{i < j} (q_i - q_j)^{-2}$ (`tendsto_calogeroPotentialSeries_atTop`,
  `not_tendsto_calogeroPotentialSeries_two_mul_atTop`).
-/

public section

namespace Papers.arxiv_2509_01738

open scoped Matrix Topology

/-! ### Section 1: Root-String Series Potential and Hamiltonian -/

/-- The partial root-string Calogero series potential
$V_j(q) = \sum_{n \in \mathbb{Z}} g / [\gamma_j(n) \cdot q]^2$ along the `j`-th root string. -/
noncomputable def rootStringPotential (j : Fin 6) (g : ℝ) (q : Fin 6 → ℝ) : ℝ :=
  ∑' n : ℤ, g / lorentzForm (rootString j n) q ^ 2

/-- Definitional unfolding of `rootStringPotential`. -/
theorem rootStringPotential_def (j : Fin 6) (g : ℝ) (q : Fin 6 → ℝ) :
    rootStringPotential j g q = ∑' n : ℤ, g / lorentzForm (rootString j n) q ^ 2 := by rfl

/-- Total $\mathbf{A}_3^{(1)}$ root-string series Calogero potential
$V(q) = \sum_{j=0}^5 V_j(q)$. -/
noncomputable def calogeroPotentialSeries (g : ℝ) (q : Fin 6 → ℝ) : ℝ :=
  ∑ j : Fin 6, rootStringPotential j g q

/-- Definitional unfolding of `calogeroPotentialSeries`. -/
theorem calogeroPotentialSeries_def (g : ℝ) (q : Fin 6 → ℝ) :
    calogeroPotentialSeries g q = ∑ j : Fin 6, rootStringPotential j g q := by rfl

/-- Expansion of `calogeroPotentialSeries` as the explicit sum of the six partial potentials. -/
theorem calogeroPotentialSeries_eq_add (g : ℝ) (q : Fin 6 → ℝ) :
    calogeroPotentialSeries g q =
      rootStringPotential 0 g q + rootStringPotential 1 g q + rootStringPotential 2 g q +
        rootStringPotential 3 g q + rootStringPotential 4 g q + rootStringPotential 5 g q := by
  rw [calogeroPotentialSeries_def, Fin.sum_univ_six]

/-- Full $\mathbf{A}_3^{(1)}$ root-string series Calogero Hamiltonian on `Fin 6 → ℝ`. -/
noncomputable def calogeroHamiltonianSeries (g : ℝ) (p q : Fin 6 → ℝ) : ℝ :=
  kineticEnergy p + calogeroPotentialSeries g q

/-- Definitional unfolding of `calogeroHamiltonianSeries`. -/
theorem calogeroHamiltonianSeries_def (g : ℝ) (p q : Fin 6 → ℝ) :
    calogeroHamiltonianSeries g p q = kineticEnergy p + calogeroPotentialSeries g q := by rfl

/-! ### Section 2: Non-Vanishing, Root-String Pairings, Even/Odd Splitting, and Summability -/

/-- Off the affine real root hyperplanes, every root-string pairing
`lorentzForm (rootString j n) q` is nonzero. -/
theorem lorentzForm_rootString_ne_zero (j : Fin 6) (n : ℤ) {q : Fin 6 → ℝ}
    (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) :
    lorentzForm (rootString j n) q ≠ 0 :=
  hreg (rootString j n) (rootString_mem_affineRealRoots j n)

/-- Explicit Lorentzian pairing `lorentzForm (rootString j (2 * k)) q` at even indices `2 * k`
for every `j : Fin 6`. -/
theorem lorentzForm_rootString_even (j : Fin 6) (k : ℤ) (q : Fin 6 → ℝ) :
    lorentzForm (rootString j (2 * k)) q =
      match j with
      | 0 => q 3 - q 0 - (1 + 2 * (k : ℝ)) * q 5
      | 1 => q 0 - q 1 + 2 * (k : ℝ) * q 5
      | 2 => q 1 - q 2 - 2 * (k : ℝ) * q 5
      | 3 => q 2 - q 3 + 2 * (k : ℝ) * q 5
      | 4 => q 0 - q 2 + 2 * (k : ℝ) * q 5
      | 5 => q 1 - q 3 + 2 * (k : ℝ) * q 5 := by
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, rootString_even_eq_vec,
      lorentzForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

/-- Explicit Lorentzian pairing `lorentzForm (rootString j (2 * k + 1)) q` at odd indices
`2 * k + 1` for every `j : Fin 6`. -/
theorem lorentzForm_rootString_odd (j : Fin 6) (k : ℤ) (q : Fin 6 → ℝ) :
    lorentzForm (rootString j (2 * k + 1)) q =
      match j with
      | 0 => q 1 - q 2 - (2 * (k : ℝ) + 1) * q 5
      | 1 => q 2 - q 3 + (2 * (k : ℝ) + 1) * q 5
      | 2 => q 3 - q 0 - (2 * (k : ℝ) + 2) * q 5
      | 3 => q 0 - q 1 + (2 * (k : ℝ) + 1) * q 5
      | 4 => q 1 - q 3 + (2 * (k : ℝ) + 1) * q 5
      | 5 => q 0 - q 2 + (2 * (k : ℝ) + 1) * q 5 := by
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, rootString_odd_eq_vec,
      lorentzForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

/-- Explicit Lorentzian pairing `lorentzForm (rootString j (2 * k - 1)) q` at shifted odd
indices `2 * k - 1` for every `j : Fin 6`. -/
theorem lorentzForm_rootString_two_mul_sub_one (j : Fin 6) (k : ℤ) (q : Fin 6 → ℝ) :
    lorentzForm (rootString j (2 * k - 1)) q =
      match j with
      | 0 => q 1 - q 2 - (2 * (k : ℝ) - 1) * q 5
      | 1 => q 2 - q 3 + (2 * (k : ℝ) - 1) * q 5
      | 2 => q 3 - q 0 - 2 * (k : ℝ) * q 5
      | 3 => q 0 - q 1 + (2 * (k : ℝ) - 1) * q 5
      | 4 => q 1 - q 3 + (2 * (k : ℝ) - 1) * q 5
      | 5 => q 0 - q 2 + (2 * (k : ℝ) - 1) * q 5 := by
  rw [show 2 * k - 1 = 2 * (k - 1) + 1 by ring, lorentzForm_rootString_odd]
  fin_cases j <;> simp only [Int.cast_sub, Int.cast_one] <;> ring

/-- Worked closed formula for the Lorentzian pairing along the `j = 2` root string for all
`n : ℤ`. -/
theorem lorentzForm_rootString_two (n : ℤ) (q : Fin 6 → ℝ) :
    lorentzForm (rootString 2 n) q =
      (-q 0 + q 1 - q 2 + q 3 - q 5 - 2 * (n : ℝ) * q 5 +
        (-1 : ℝ) ^ n * (q 0 + q 1 - q 2 - q 3 + q 5)) / 2 := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by ring, lorentzForm_rootString_even,
      show (-1 : ℝ) ^ (2 * k) = 1 by rw [zpow_mul]; norm_num]
    push_cast; ring
  · rw [lorentzForm_rootString_odd,
      show (-1 : ℝ) ^ (2 * k + 1) = -1 by
        rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num]
    push_cast; ring

/-- Worked series representation of the `j = 2` partial potential `rootStringPotential 2 g q` with
explicit `4 * g` numerator. -/
theorem rootStringPotential_two_eq_tsum_four (g : ℝ) (q : Fin 6 → ℝ) :
    rootStringPotential 2 g q =
      ∑' n : ℤ, 4 * g / (-q 0 + q 1 - q 2 + q 3 - q 5 - 2 * (n : ℝ) * q 5 +
        (-1 : ℝ) ^ n * (q 0 + q 1 - q 2 - q 3 + q 5)) ^ 2 := by
  rw [rootStringPotential_def]
  refine tsum_congr fun n ↦ ?_
  rw [lorentzForm_rootString_two, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
    div_div_eq_mul_div, mul_comm g 4]

private def intEvenOddEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun := Sum.elim (fun k ↦ 2 * k) (fun k ↦ 2 * k + 1)
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr ((n - 1) / 2)
  left_inv x := by
    rcases x with k | k
    · change (if (2 * k) % 2 = 0 then Sum.inl ((2 * k) / 2)
        else Sum.inr ((2 * k - 1) / 2)) = Sum.inl k
      split_ifs
      · exact congrArg Sum.inl (by omega)
      · omega
    · change (if (2 * k + 1) % 2 = 0 then Sum.inl ((2 * k + 1) / 2)
        else Sum.inr ((2 * k + 1 - 1) / 2)) = Sum.inr k
      split_ifs
      · omega
      · exact congrArg Sum.inr (by omega)
  right_inv n := by
    dsimp only; split_ifs <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega

private def intEvenSubOneEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun := Sum.elim (fun k ↦ 2 * k) (fun k ↦ 2 * k - 1)
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr ((n + 1) / 2)
  left_inv x := by
    rcases x with k | k
    · change (if (2 * k) % 2 = 0 then Sum.inl ((2 * k) / 2)
        else Sum.inr ((2 * k + 1) / 2)) = Sum.inl k
      split_ifs
      · exact congrArg Sum.inl (by omega)
      · omega
    · change (if (2 * k - 1) % 2 = 0 then Sum.inl ((2 * k - 1) / 2)
        else Sum.inr ((2 * k - 1 + 1) / 2)) = Sum.inr k
      split_ifs
      · omega
      · exact congrArg Sum.inr (by omega)
  right_inv n := by
    dsimp only; split_ifs <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega

private lemma summable_and_tsum_even_odd {f : ℤ → ℝ}
    (heven : Summable fun k : ℤ ↦ f (2 * k)) (hodd : Summable fun k : ℤ ↦ f (2 * k + 1)) :
    Summable f ∧ ∑' n : ℤ, f n = (∑' k : ℤ, f (2 * k)) + (∑' k : ℤ, f (2 * k + 1)) := by
  have hsum : HasSum f ((∑' k : ℤ, f (2 * k)) + (∑' k : ℤ, f (2 * k + 1))) :=
    (Equiv.hasSum_iff intEvenOddEquiv).mp (HasSum.sum heven.hasSum hodd.hasSum)
  exact ⟨hsum.summable, hsum.tsum_eq⟩

private lemma tsum_even_sub_one {f : ℤ → ℝ}
    (heven : Summable fun k : ℤ ↦ f (2 * k)) (hodd : Summable fun k : ℤ ↦ f (2 * k - 1)) :
    ∑' n : ℤ, f n = (∑' k : ℤ, f (2 * k)) + (∑' k : ℤ, f (2 * k - 1)) :=
  ((Equiv.hasSum_iff intEvenSubOneEquiv).mp (HasSum.sum heven.hasSum hodd.hasSum)).tsum_eq

private lemma summable_g_div_linear_sq (g a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    Summable fun k : ℤ ↦ g / (a + b * (k : ℝ)) ^ 2 :=
  ((summable_one_div_linear_intCast_sq a hb).mul_left g).congr fun k ↦
    mul_one_div g ((a + b * (k : ℝ)) ^ 2)

private lemma summable_rootStringTerm_even (j : Fin 6) (g : ℝ) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    Summable fun k : ℤ ↦ g / lorentzForm (rootString j (2 * k)) q ^ 2 := by
  have hb_pos : 2 * q 5 ≠ 0 := mul_ne_zero two_ne_zero hq6
  have hb_neg : -(2 * q 5) ≠ 0 := neg_ne_zero.mpr hb_pos
  fin_cases j <;> dsimp only
  · exact (summable_g_div_linear_sq g (q 3 - q 0 - q 5) hb_neg).congr fun k ↦ by
      rw [lorentzForm_rootString_even]; dsimp only; congr 2; ring
  · exact (summable_g_div_linear_sq g (q 0 - q 1) hb_pos).congr fun k ↦ by
      rw [lorentzForm_rootString_even]; dsimp only; congr 2; ring
  · exact (summable_g_div_linear_sq g (q 1 - q 2) hb_neg).congr fun k ↦ by
      rw [lorentzForm_rootString_even]; dsimp only; congr 2; ring
  · exact (summable_g_div_linear_sq g (q 2 - q 3) hb_pos).congr fun k ↦ by
      rw [lorentzForm_rootString_even]; dsimp only; congr 2; ring
  · exact (summable_g_div_linear_sq g (q 0 - q 2) hb_pos).congr fun k ↦ by
      rw [lorentzForm_rootString_even]; dsimp only; congr 2; ring
  · exact (summable_g_div_linear_sq g (q 1 - q 3) hb_pos).congr fun k ↦ by
      rw [lorentzForm_rootString_even]; dsimp only; congr 2; ring

private lemma summable_rootStringTerm_odd (j : Fin 6) (g : ℝ) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    Summable fun k : ℤ ↦ g / lorentzForm (rootString j (2 * k + 1)) q ^ 2 := by
  have hb_pos : 2 * q 5 ≠ 0 := mul_ne_zero two_ne_zero hq6
  have hb_neg : -(2 * q 5) ≠ 0 := neg_ne_zero.mpr hb_pos
  fin_cases j <;> dsimp only
  · exact (summable_g_div_linear_sq g (q 1 - q 2 - q 5) hb_neg).congr fun k ↦ by
      rw [lorentzForm_rootString_odd]; dsimp only; congr 2; ring
  · exact (summable_g_div_linear_sq g (q 2 - q 3 + q 5) hb_pos).congr fun k ↦ by
      rw [lorentzForm_rootString_odd]; dsimp only; congr 2; ring
  · exact (summable_g_div_linear_sq g (q 3 - q 0 - 2 * q 5) hb_neg).congr fun k ↦ by
      rw [lorentzForm_rootString_odd]; dsimp only; congr 2; ring
  · exact (summable_g_div_linear_sq g (q 0 - q 1 + q 5) hb_pos).congr fun k ↦ by
      rw [lorentzForm_rootString_odd]; dsimp only; congr 2; ring
  · exact (summable_g_div_linear_sq g (q 1 - q 3 + q 5) hb_pos).congr fun k ↦ by
      rw [lorentzForm_rootString_odd]; dsimp only; congr 2; ring
  · exact (summable_g_div_linear_sq g (q 0 - q 2 + q 5) hb_pos).congr fun k ↦ by
      rw [lorentzForm_rootString_odd]; dsimp only; congr 2; ring

/-- Whenever `q 5 ≠ 0`, the bilateral series defining `rootStringPotential j g q` is summable
for every `j : Fin 6`. -/
theorem summable_rootStringTerm (j : Fin 6) (g : ℝ) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    Summable fun n : ℤ ↦ g / lorentzForm (rootString j n) q ^ 2 :=
  (summable_and_tsum_even_odd
    (f := fun n : ℤ ↦ g / lorentzForm (rootString j n) q ^ 2)
    (summable_rootStringTerm_even j g hq6)
    (summable_rootStringTerm_odd j g hq6)).1

/-- Even/odd splitting of `rootStringPotential j g q` into `2 * k` and `2 * k + 1` sums
whenever `q 5 ≠ 0`. -/
theorem rootStringPotential_eq_even_add_odd (j : Fin 6) (g : ℝ) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    rootStringPotential j g q =
      (∑' k : ℤ, g / lorentzForm (rootString j (2 * k)) q ^ 2) +
        (∑' k : ℤ, g / lorentzForm (rootString j (2 * k + 1)) q ^ 2) := by
  rw [rootStringPotential_def]
  exact (summable_and_tsum_even_odd
    (f := fun n : ℤ ↦ g / lorentzForm (rootString j n) q ^ 2)
    (summable_rootStringTerm_even j g hq6)
    (summable_rootStringTerm_odd j g hq6)).2

/-- Shifted even/odd splitting of `rootStringPotential j g q` into `2 * k` and `2 * k - 1` sums
whenever `q 5 ≠ 0`. -/
theorem rootStringPotential_eq_even_add_two_mul_sub_one
    (j : Fin 6) (g : ℝ) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    rootStringPotential j g q =
      (∑' k : ℤ, g / lorentzForm (rootString j (2 * k)) q ^ 2) +
        (∑' k : ℤ, g / lorentzForm (rootString j (2 * k - 1)) q ^ 2) := by
  have hodd : Summable fun k : ℤ ↦ g / lorentzForm (rootString j (2 * k - 1)) q ^ 2 := by
    have hshift : (fun k : ℤ ↦ g / lorentzForm (rootString j (2 * k - 1)) q ^ 2) =
        (fun k : ℤ ↦ g / lorentzForm (rootString j (2 * k + 1)) q ^ 2) ∘ Equiv.subRight 1 := by
      ext k; simp only [Function.comp_def, Equiv.subRight_apply]
      rw [show 2 * (k - 1) + 1 = 2 * k - 1 by ring]
    rw [hshift, Equiv.summable_iff]
    exact summable_rootStringTerm_odd j g hq6
  rw [rootStringPotential_def]
  exact tsum_even_sub_one (summable_rootStringTerm_even j g hq6) hodd

/-! ### Section 3: Closed Evaluations of $V_0, \dots, V_5$ and Positivity -/

private lemma diff_ne_int_mul_five' {a b : Fin 4} (hab : a ≠ b) {q : Fin 6 → ℝ}
    (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) (m : ℤ) :
    q a.castSucc.castSucc - q b.castSucc.castSucc ≠ (m : ℝ) * q 5 := by
  have hiff := (forall_mem_affineRealRoots_lorentzForm_ne_zero_iff q).mp hreg
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hiff a b hlt m
  · exact fun heq ↦ hiff b a hgt (-m) (by push_cast; linarith)

private lemma tsum_g_div_sq_potSin (g : ℝ) {a b : Fin 4} (hab : a ≠ b) {q : Fin 6 → ℝ}
    (hq6 : q 5 ≠ 0) (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0)
    {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) {L : ℤ → ℝ}
    (hL : ∀ k : ℤ, L k = s * (q a.castSucc.castSucc - q b.castSucc.castSucc) +
      t * (2 * q 5) * (k : ℝ)) :
    (∑' k : ℤ, g / L k ^ 2) = Real.pi ^ 2 * g / (4 * q 5 ^ 2) * potSin a b q := by
  set A : ℝ := s * (q a.castSucc.castSucc - q b.castSucc.castSucc)
  set B : ℝ := t * (2 * q 5)
  have ht_ne : t ≠ 0 := by rcases ht with rfl | rfl <;> norm_num
  have hB : B ≠ 0 := mul_ne_zero ht_ne (mul_ne_zero two_ne_zero hq6)
  have hBsq : B ^ 2 = 4 * q 5 ^ 2 := by
    rcases ht with rfl | rfl <;> simp only [B] <;> ring
  have hs_int : ∃ s' : ℤ, s = (s' : ℝ) := by
    rcases hs with rfl | rfl
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
  have ht_int : ∃ t' : ℤ, t = (t' : ℝ) := by
    rcases ht with rfl | rfl
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
  have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hab_lin : ∀ k : ℤ, A + B * (k : ℝ) ≠ 0 := fun k hk ↦ by
    obtain ⟨s', rfl⟩ := hs_int; obtain ⟨t', rfl⟩ := ht_int
    refine diff_ne_int_mul_five' hab hreg (-(2 * s' * t' * k)) ?_
    have h1 := congrArg (fun u ↦ (s' : ℝ) * u) hk
    have hss : (s' : ℝ) * (s' : ℝ) = 1 := hs_sq
    push_cast
    linear_combination h1 - (q a.castSucc.castSucc - q b.castSucc.castSucc) * hss
  have hsin_sq : Real.sin (Real.pi * A / B) ^ 2 =
      Real.sin (Real.pi / (2 * q 5) * (q a.castSucc.castSucc - q b.castSucc.castSucc)) ^ 2 := by
    have harg : Real.pi * A / B =
        (s * t) * (Real.pi / (2 * q 5) * (q a.castSucc.castSucc - q b.castSucc.castSucc)) := by
      rcases ht with rfl | rfl <;> simp only [A, B] <;> field_simp
    rw [harg]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp [Real.sin_neg]
  have hsum := (hasSum_one_div_linear_intCast_sq hB hab_lin).mul_left g
  have hcongr : (fun k : ℤ ↦ g / L k ^ 2) = fun k : ℤ ↦ g * (1 / (A + B * (k : ℝ)) ^ 2) := by
    ext k; rw [hL k, mul_one_div]
  rw [hcongr, hsum.tsum_eq, hsin_sq, hBsq, potSin_def]; ring

private lemma tsum_g_div_sq_potCos (g : ℝ) {a b : Fin 4} (hab : a ≠ b) {q : Fin 6 → ℝ}
    (hq6 : q 5 ≠ 0) (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0)
    {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) {L : ℤ → ℝ}
    (hL : ∀ k : ℤ, L k = t * (2 * q 5) *
      (s * (q a.castSucc.castSucc - q b.castSucc.castSucc) / (2 * q 5) + 1 / 2 + (k : ℝ))) :
    (∑' k : ℤ, g / L k ^ 2) = Real.pi ^ 2 * g / (4 * q 5 ^ 2) * potCos a b q := by
  set x : ℝ := s * (q a.castSucc.castSucc - q b.castSucc.castSucc) / (2 * q 5)
  have hs_int : ∃ s' : ℤ, s = (s' : ℝ) := by
    rcases hs with rfl | rfl
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
  have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hx_ne : ∀ k : ℤ, x + 1 / 2 + (k : ℝ) ≠ 0 := fun k hk ↦ by
    obtain ⟨s', rfl⟩ := hs_int
    refine diff_ne_int_mul_five' hab hreg (-(s' * (1 + 2 * k))) ?_
    have h1 := congrArg (fun u ↦ (s' : ℝ) * (2 * q 5 * u)) hk
    dsimp only [x] at h1
    have hss : (s' : ℝ) * (s' : ℝ) = 1 := hs_sq
    have hq2 : 2 * q 5 ≠ 0 := mul_ne_zero two_ne_zero hq6
    field_simp at h1; push_cast
    linear_combination h1 - (q a.castSucc.castSucc - q b.castSucc.castSucc) * hss
  have hcos_sq : Real.cos (Real.pi * x) ^ 2 =
      Real.cos (Real.pi / (2 * q 5) * (q a.castSucc.castSucc - q b.castSucc.castSucc)) ^ 2 := by
    rcases hs with rfl | rfl
    · simp only [x, one_mul]; ring_nf
    · simp only [x, neg_one_mul]
      rw [show Real.pi * (-(q a.castSucc.castSucc - q b.castSucc.castSucc) / (2 * q 5)) =
        -(Real.pi / (2 * q 5) * (q a.castSucc.castSucc - q b.castSucc.castSucc)) by ring,
        Real.cos_neg]
  have hsum := (hasSum_one_div_add_half_add_intCast_sq hx_ne).mul_left (g / (4 * q 5 ^ 2))
  have hLsq : ∀ k : ℤ, g / L k ^ 2 = g / (4 * q 5 ^ 2) * (1 / (x + 1 / 2 + (k : ℝ)) ^ 2) :=
    fun k ↦ by
      have htsq : t ^ 2 = 1 := by rcases ht with rfl | rfl <;> norm_num
      rw [hL k]
      change g / (t * (2 * q 5) * (x + 1 / 2 + (k : ℝ))) ^ 2 = _
      rw [mul_pow, mul_pow, htsq, one_mul, show (2 * q 5) ^ 2 = 4 * q 5 ^ 2 by ring,
        div_mul_div_comm, mul_one]
  have hcongr : (fun k : ℤ ↦ g / L k ^ 2) =
      fun k : ℤ ↦ g / (4 * q 5 ^ 2) * (1 / (x + 1 / 2 + (k : ℝ)) ^ 2) := funext hLsq
  rw [hcongr, hsum.tsum_eq, hcos_sq, potCos_def]; ring

private lemma castSucc_eq_0 : (0 : Fin 4).castSucc.castSucc = 0 := rfl
private lemma castSucc_eq_1 : (1 : Fin 4).castSucc.castSucc = 1 := rfl
private lemma castSucc_eq_2 : (2 : Fin 4).castSucc.castSucc = 2 := rfl
private lemma castSucc_eq_3 : (3 : Fin 4).castSucc.castSucc = 3 := rfl

/-- Closed sine-squared evaluation of the even-index sum in `rootStringPotential 2 g q`. -/
theorem rootStringPotential_two_even_tsum (g : ℝ) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0)
    (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) :
    (∑' k : ℤ, g / lorentzForm (rootString 2 (2 * k)) q ^ 2) =
      Real.pi ^ 2 * g / (4 * q 5 ^ 2) * potSin 1 2 q :=
  tsum_g_div_sq_potSin g (by decide : (1 : Fin 4) ≠ 2) hq6 hreg (Or.inl rfl) (Or.inr rfl)
    fun k ↦ by rw [lorentzForm_rootString_even, castSucc_eq_1, castSucc_eq_2]; dsimp only; ring

/-- Closed sine-squared evaluation of the shifted odd-index sum `2 * k - 1` in
`rootStringPotential 2 g q`. -/
theorem rootStringPotential_two_odd_tsum (g : ℝ) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0)
    (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) :
    (∑' k : ℤ, g / lorentzForm (rootString 2 (2 * k - 1)) q ^ 2) =
      Real.pi ^ 2 * g / (4 * q 5 ^ 2) * potSin 0 3 q :=
  tsum_g_div_sq_potSin g (by decide : (0 : Fin 4) ≠ 3) hq6 hreg (Or.inr rfl) (Or.inr rfl)
    fun k ↦ by
      rw [lorentzForm_rootString_two_mul_sub_one, castSucc_eq_0, castSucc_eq_3]; dsimp only; ring

/-- Closed trigonometric evaluation of `rootStringPotential 0 g q`. -/
theorem rootStringPotential_zero_eq (g : ℝ) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0)
    (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) :
    rootStringPotential 0 g q =
      Real.pi ^ 2 * g / (4 * q 5 ^ 2) * (potCos 0 3 q + potCos 1 2 q) := by
  rw [rootStringPotential_eq_even_add_odd 0 g hq6]
  have heven : (∑' k : ℤ, g / lorentzForm (rootString 0 (2 * k)) q ^ 2) =
      Real.pi ^ 2 * g / (4 * q 5 ^ 2) * potCos 0 3 q :=
    tsum_g_div_sq_potCos g (by decide : (0 : Fin 4) ≠ 3) hq6 hreg (Or.inl rfl) (Or.inr rfl)
      fun k ↦ by
        rw [lorentzForm_rootString_even, castSucc_eq_0, castSucc_eq_3]
        dsimp only; field_simp; ring
  have hodd : (∑' k : ℤ, g / lorentzForm (rootString 0 (2 * k + 1)) q ^ 2) =
      Real.pi ^ 2 * g / (4 * q 5 ^ 2) * potCos 1 2 q :=
    tsum_g_div_sq_potCos g (by decide : (1 : Fin 4) ≠ 2) hq6 hreg (Or.inr rfl) (Or.inr rfl)
      fun k ↦ by
        rw [lorentzForm_rootString_odd, castSucc_eq_1, castSucc_eq_2]
        dsimp only; field_simp; ring
  rw [heven, hodd, mul_add]

/-- Closed trigonometric evaluation of `rootStringPotential 1 g q`. -/
theorem rootStringPotential_one_eq (g : ℝ) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0)
    (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) :
    rootStringPotential 1 g q =
      Real.pi ^ 2 * g / (4 * q 5 ^ 2) * (potSin 0 1 q + potCos 2 3 q) := by
  rw [rootStringPotential_eq_even_add_odd 1 g hq6]
  have heven : (∑' k : ℤ, g / lorentzForm (rootString 1 (2 * k)) q ^ 2) =
      Real.pi ^ 2 * g / (4 * q 5 ^ 2) * potSin 0 1 q :=
    tsum_g_div_sq_potSin g (by decide : (0 : Fin 4) ≠ 1) hq6 hreg (Or.inl rfl) (Or.inl rfl)
      fun k ↦ by rw [lorentzForm_rootString_even, castSucc_eq_0, castSucc_eq_1]; dsimp only; ring
  have hodd : (∑' k : ℤ, g / lorentzForm (rootString 1 (2 * k + 1)) q ^ 2) =
      Real.pi ^ 2 * g / (4 * q 5 ^ 2) * potCos 2 3 q :=
    tsum_g_div_sq_potCos g (by decide : (2 : Fin 4) ≠ 3) hq6 hreg (Or.inl rfl) (Or.inl rfl)
      fun k ↦ by
        rw [lorentzForm_rootString_odd, castSucc_eq_2, castSucc_eq_3]
        dsimp only; field_simp; ring
  rw [heven, hodd, mul_add]

/-- Closed trigonometric evaluation of `rootStringPotential 2 g q`. -/
theorem rootStringPotential_two_eq (g : ℝ) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0)
    (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) :
    rootStringPotential 2 g q =
      Real.pi ^ 2 * g / (4 * q 5 ^ 2) * (potSin 1 2 q + potSin 0 3 q) := by
  rw [rootStringPotential_eq_even_add_two_mul_sub_one 2 g hq6,
    rootStringPotential_two_even_tsum g hq6 hreg,
    rootStringPotential_two_odd_tsum g hq6 hreg, mul_add]

/-- Closed trigonometric evaluation of `rootStringPotential 3 g q`. -/
theorem rootStringPotential_three_eq (g : ℝ) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0)
    (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) :
    rootStringPotential 3 g q =
      Real.pi ^ 2 * g / (4 * q 5 ^ 2) * (potSin 2 3 q + potCos 0 1 q) := by
  rw [rootStringPotential_eq_even_add_odd 3 g hq6]
  have heven : (∑' k : ℤ, g / lorentzForm (rootString 3 (2 * k)) q ^ 2) =
      Real.pi ^ 2 * g / (4 * q 5 ^ 2) * potSin 2 3 q :=
    tsum_g_div_sq_potSin g (by decide : (2 : Fin 4) ≠ 3) hq6 hreg (Or.inl rfl) (Or.inl rfl)
      fun k ↦ by rw [lorentzForm_rootString_even, castSucc_eq_2, castSucc_eq_3]; dsimp only; ring
  have hodd : (∑' k : ℤ, g / lorentzForm (rootString 3 (2 * k + 1)) q ^ 2) =
      Real.pi ^ 2 * g / (4 * q 5 ^ 2) * potCos 0 1 q :=
    tsum_g_div_sq_potCos g (by decide : (0 : Fin 4) ≠ 1) hq6 hreg (Or.inl rfl) (Or.inl rfl)
      fun k ↦ by
        rw [lorentzForm_rootString_odd, castSucc_eq_0, castSucc_eq_1]
        dsimp only; field_simp; ring
  rw [heven, hodd, mul_add]

/-- Closed trigonometric evaluation of `rootStringPotential 4 g q`. -/
theorem rootStringPotential_four_eq (g : ℝ) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0)
    (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) :
    rootStringPotential 4 g q =
      Real.pi ^ 2 * g / (4 * q 5 ^ 2) * (potSin 0 2 q + potCos 1 3 q) := by
  rw [rootStringPotential_eq_even_add_odd 4 g hq6]
  have heven : (∑' k : ℤ, g / lorentzForm (rootString 4 (2 * k)) q ^ 2) =
      Real.pi ^ 2 * g / (4 * q 5 ^ 2) * potSin 0 2 q :=
    tsum_g_div_sq_potSin g (by decide : (0 : Fin 4) ≠ 2) hq6 hreg (Or.inl rfl) (Or.inl rfl)
      fun k ↦ by rw [lorentzForm_rootString_even, castSucc_eq_0, castSucc_eq_2]; dsimp only; ring
  have hodd : (∑' k : ℤ, g / lorentzForm (rootString 4 (2 * k + 1)) q ^ 2) =
      Real.pi ^ 2 * g / (4 * q 5 ^ 2) * potCos 1 3 q :=
    tsum_g_div_sq_potCos g (by decide : (1 : Fin 4) ≠ 3) hq6 hreg (Or.inl rfl) (Or.inl rfl)
      fun k ↦ by
        rw [lorentzForm_rootString_odd, castSucc_eq_1, castSucc_eq_3]
        dsimp only; field_simp; ring
  rw [heven, hodd, mul_add]

/-- Closed trigonometric evaluation of `rootStringPotential 5 g q`. -/
theorem rootStringPotential_five_eq (g : ℝ) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0)
    (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) :
    rootStringPotential 5 g q =
      Real.pi ^ 2 * g / (4 * q 5 ^ 2) * (potSin 1 3 q + potCos 0 2 q) := by
  rw [rootStringPotential_eq_even_add_odd 5 g hq6]
  have heven : (∑' k : ℤ, g / lorentzForm (rootString 5 (2 * k)) q ^ 2) =
      Real.pi ^ 2 * g / (4 * q 5 ^ 2) * potSin 1 3 q :=
    tsum_g_div_sq_potSin g (by decide : (1 : Fin 4) ≠ 3) hq6 hreg (Or.inl rfl) (Or.inl rfl)
      fun k ↦ by rw [lorentzForm_rootString_even, castSucc_eq_1, castSucc_eq_3]; dsimp only; ring
  have hodd : (∑' k : ℤ, g / lorentzForm (rootString 5 (2 * k + 1)) q ^ 2) =
      Real.pi ^ 2 * g / (4 * q 5 ^ 2) * potCos 0 2 q :=
    tsum_g_div_sq_potCos g (by decide : (0 : Fin 4) ≠ 2) hq6 hreg (Or.inl rfl) (Or.inl rfl)
      fun k ↦ by
        rw [lorentzForm_rootString_odd, castSucc_eq_0, castSucc_eq_2]
        dsimp only; field_simp; ring
  rw [heven, hodd, mul_add]

/-- Strict positivity of every partial root-string potential `rootStringPotential j g q` for
`0 < g`, `q 5 ≠ 0`, and regular `q`. -/
theorem rootStringPotential_pos (j : Fin 6) {g : ℝ} (hg : 0 < g) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0)
    (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) : 0 < rootStringPotential j g q := by
  have hpi := Real.pi_pos
  have hpre : 0 < Real.pi ^ 2 * g / (4 * q 5 ^ 2) := by positivity
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [rootStringPotential_zero_eq g hq6 hreg]
    exact mul_pos hpre (add_pos (potCos_pos (by decide : (0 : Fin 4) ≠ 3) hq6 hreg)
      (potCos_pos (by decide : (1 : Fin 4) ≠ 2) hq6 hreg))
  · rw [rootStringPotential_one_eq g hq6 hreg]
    exact mul_pos hpre (add_pos (potSin_pos (by decide : (0 : Fin 4) ≠ 1) hq6 hreg)
      (potCos_pos (by decide : (2 : Fin 4) ≠ 3) hq6 hreg))
  · rw [rootStringPotential_two_eq g hq6 hreg]
    exact mul_pos hpre (add_pos (potSin_pos (by decide : (1 : Fin 4) ≠ 2) hq6 hreg)
      (potSin_pos (by decide : (0 : Fin 4) ≠ 3) hq6 hreg))
  · rw [rootStringPotential_three_eq g hq6 hreg]
    exact mul_pos hpre (add_pos (potSin_pos (by decide : (2 : Fin 4) ≠ 3) hq6 hreg)
      (potCos_pos (by decide : (0 : Fin 4) ≠ 1) hq6 hreg))
  · rw [rootStringPotential_four_eq g hq6 hreg]
    exact mul_pos hpre (add_pos (potSin_pos (by decide : (0 : Fin 4) ≠ 2) hq6 hreg)
      (potCos_pos (by decide : (1 : Fin 4) ≠ 3) hq6 hreg))
  · rw [rootStringPotential_five_eq g hq6 hreg]
    exact mul_pos hpre (add_pos (potSin_pos (by decide : (1 : Fin 4) ≠ 3) hq6 hreg)
      (potCos_pos (by decide : (0 : Fin 4) ≠ 2) hq6 hreg))

/-! ### Section 4: Equivalence with Closed Trig Potential, Weyl Invariance, and Coxeter Table -/

/-- Equivalence between the infinite root-string series potential `calogeroPotentialSeries` and
the closed trigonometric potential `calogeroPotentialTrig` for regular `q` with `q 5 ≠ 0`. -/
theorem calogeroPotentialSeries_eq_calogeroPotentialTrig (g : ℝ) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0)
    (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) :
    calogeroPotentialSeries g q = calogeroPotentialTrig g q := by
  rw [calogeroPotentialSeries_eq_add, rootStringPotential_zero_eq g hq6 hreg,
    rootStringPotential_one_eq g hq6 hreg, rootStringPotential_two_eq g hq6 hreg,
    rootStringPotential_three_eq g hq6 hreg, rootStringPotential_four_eq g hq6 hreg,
    rootStringPotential_five_eq g hq6 hreg, calogeroPotentialTrig_def, potPair_def, potPair_def,
    potPair_def, potPair_def, potPair_def, potPair_def]
  ring

/-- Equivalence between the series Hamiltonian `calogeroHamiltonianSeries` and the closed
trigonometric Hamiltonian `calogeroHamiltonianTrig` for regular `q` with `q 5 ≠ 0`. -/
theorem calogeroHamiltonianSeries_eq_calogeroHamiltonianTrig (g : ℝ) (p : Fin 6 → ℝ)
    {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) :
    calogeroHamiltonianSeries g p q = calogeroHamiltonianTrig g p q := by
  rw [calogeroHamiltonianSeries_def, calogeroHamiltonianTrig_def,
    calogeroPotentialSeries_eq_calogeroPotentialTrig g hq6 hreg]

/-- Strict positivity of `calogeroPotentialSeries g q` for `0 < g`, `q 5 ≠ 0`, and regular `q`. -/
theorem calogeroPotentialSeries_pos {g : ℝ} (hg : 0 < g) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0)
    (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) :
    0 < calogeroPotentialSeries g q := by
  rw [calogeroPotentialSeries_eq_calogeroPotentialTrig g hq6 hreg]
  exact calogeroPotentialTrig_pos hg hq6 hreg

private lemma hasSum_prod_fin_six {F : Fin 6 → ℤ → ℝ} (hF : ∀ j : Fin 6, Summable (F j)) :
    HasSum (fun p : Fin 6 × ℤ ↦ F p.1 p.2) (∑ j : Fin 6, ∑' n : ℤ, F j n) := by
  let G (j : Fin 6) (p : Fin 6 × ℤ) : ℝ := if p.1 = j then F j p.2 else 0
  have hG (j : Fin 6) : HasSum (G j) (∑' n : ℤ, F j n) := by
    have hGF : G j ∘ (fun n : ℤ ↦ (j, n)) = F j := by ext n; simp [G]
    refine (Function.Injective.hasSum_iff (g := fun n : ℤ ↦ (j, n))
      (fun _ _ h ↦ (Prod.ext_iff.mp h).2) ?_).mp (hGF ▸ (hF j).hasSum)
    rintro ⟨j', n'⟩ hmem
    simp only [Set.mem_range, Prod.mk.injEq, not_exists] at hmem
    simp [G, show j' ≠ j from fun h ↦ hmem n' ⟨h.symm, rfl⟩]
  have hadd := ((((hG 0).add (hG 1)).add (hG 2)).add (hG 3)).add (hG 4) |>.add (hG 5)
  rw [Fin.sum_univ_six]
  refine hadd.congr_fun fun ⟨j, n⟩ ↦ ?_
  fin_cases j <;> simp [G]

/-- Whenever `q 5 ≠ 0`, `calogeroPotentialSeries g q` equals the unordered series over the set
`affinePosRealRoots` of positive affine real roots. -/
theorem calogeroPotentialSeries_eq_tsum_affinePosRealRoots
    (g : ℝ) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    calogeroPotentialSeries g q =
      ∑' α : affinePosRealRoots, g / lorentzForm (α : Fin 6 → ℝ) q ^ 2 := by
  have hprod : HasSum (fun p : Fin 6 × ℤ ↦ g / lorentzForm (rootString p.1 p.2) q ^ 2)
      (calogeroPotentialSeries g q) := by
    rw [calogeroPotentialSeries_def]
    exact hasSum_prod_fin_six fun j ↦ summable_rootStringTerm j g hq6
  have hpos : HasSum (fun p : Fin 6 × ℤ ↦
        g / lorentzForm (posRootStringEquiv p : Fin 6 → ℝ) q ^ 2)
      (calogeroPotentialSeries g q) :=
    hprod.congr_fun fun p ↦ by rw [lorentzForm_posRootStringEquiv_sq]
  exact ((Equiv.hasSum_iff posRootStringEquiv
    (f := fun α : affinePosRealRoots ↦ g / lorentzForm (α : Fin 6 → ℝ) q ^ 2)).mp hpos).tsum_eq.symm

private lemma summable_affinePosRealRoots (g : ℝ) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    Summable fun α : affinePosRealRoots ↦ g / lorentzForm (α : Fin 6 → ℝ) q ^ 2 := by
  have hprod : HasSum (fun p : Fin 6 × ℤ ↦
        g / lorentzForm (posRootStringEquiv p : Fin 6 → ℝ) q ^ 2)
      (calogeroPotentialSeries g q) := by
    rw [calogeroPotentialSeries_def]
    exact (hasSum_prod_fin_six fun j ↦ summable_rootStringTerm j g hq6).congr_fun
      fun p ↦ by rw [lorentzForm_posRootStringEquiv_sq]
  exact ((Equiv.hasSum_iff posRootStringEquiv
    (f := fun α : affinePosRealRoots ↦ g / lorentzForm (α : Fin 6 → ℝ) q ^ 2)).mp hprod).summable

private lemma calogeroPotentialSeries_of_coord_five_eq_zero (g : ℝ) {q : Fin 6 → ℝ}
    (hq6 : q 5 = 0) : calogeroPotentialSeries g q = 0 := by
  have hpart (j : Fin 6) : rootStringPotential j g q = 0 := by
    rw [rootStringPotential_def]
    let f : ℤ → ℝ := fun n ↦ g / lorentzForm (rootString j n) q ^ 2
    change ∑' n : ℤ, f n = 0
    have hper : ∀ n : ℤ, f (n + 2) = f n := fun n ↦ by
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have heq : (k + k) + 2 = 2 * (k + 1) := by ring
        have heq0 : k + k = 2 * k := by ring
        dsimp only [f]
        rw [heq, heq0, lorentzForm_rootString_even, lorentzForm_rootString_even, hq6]
        fin_cases j <;> simp
      · have heq : (2 * k + 1) + 2 = 2 * (k + 1) + 1 := by ring
        dsimp only [f]; rw [heq, lorentzForm_rootString_odd, lorentzForm_rootString_odd, hq6]
        fin_cases j <;> simp
    by_cases hzero : ∀ n : ℤ, f n = 0
    · simp [hzero]
    · push Not at hzero
      rcases hzero with ⟨n₀, hn₀⟩
      have hnot : ¬ Summable f := fun hsum ↦ by
        have htend := hsum.tendsto_cofinite_zero
        have hinj : Function.Injective (fun k : ℕ ↦ n₀ + 2 * (k : ℤ)) := fun a b hab ↦ by
          dsimp only at hab; omega
        have hcomp : Filter.Tendsto (fun k : ℕ ↦ f (n₀ + 2 * (k : ℤ))) Filter.atTop (𝓝 0) :=
          Nat.cofinite_eq_atTop ▸ htend.comp hinj.tendsto_cofinite
        have hconst : ∀ k : ℕ, f (n₀ + 2 * (k : ℤ)) = f n₀ := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Nat.cast_succ, show n₀ + 2 * ((k : ℤ) + 1) = (n₀ + 2 * (k : ℤ)) + 2 by ring,
              hper, ih]
        have htend_c : Filter.Tendsto (fun k : ℕ ↦ f (n₀ + 2 * (k : ℤ))) Filter.atTop (𝓝 (f n₀)) :=
          tendsto_const_nhds.congr (fun k ↦ (hconst k).symm)
        exact hn₀ (tendsto_nhds_unique htend_c hcomp)
      exact tsum_eq_zero_of_not_summable hnot
  rw [calogeroPotentialSeries_def]
  exact Finset.sum_eq_zero fun j _ ↦ hpart j

private noncomputable def affinePosRootFun
    {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ affineWeylSubgroup)
    (α : affinePosRealRoots) : affinePosRealRoots := by
  classical
  have hmem : w α.1 ∈ affineRealRoots :=
    mem_affineRealRoots_of_mem_affineWeylSubgroup hw (affinePosRealRoots_subset_affineRealRoots α.2)
  exact if h : w α.1 ∈ affinePosRealRoots then ⟨w α.1, h⟩
  else ⟨-(w α.1), ((mem_affinePosRealRoots_xor_neg_mem _ hmem).resolve_left fun h' ↦ h h'.1).1⟩

private lemma affinePosRootFun_coe_eq_or_neg
    {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ affineWeylSubgroup)
    (α : affinePosRealRoots) :
    (affinePosRootFun hw α : Fin 6 → ℝ) = w α.1 ∨
      (affinePosRootFun hw α : Fin 6 → ℝ) = -(w α.1) := by
  classical
  dsimp only [affinePosRootFun]; split_ifs <;> simp

private lemma affinePosRootFun_left_inv
    {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ affineWeylSubgroup)
    (α : affinePosRealRoots) :
    affinePosRootFun (inv_mem hw) (affinePosRootFun hw α) = α := by
  have h1 := affinePosRootFun_coe_eq_or_neg hw α
  have h2 := affinePosRootFun_coe_eq_or_neg (inv_mem hw) (affinePosRootFun hw α)
  have hval : (affinePosRootFun (inv_mem hw) (affinePosRootFun hw α) : Fin 6 → ℝ) = α.1 ∨
      (affinePosRootFun (inv_mem hw) (affinePosRootFun hw α) : Fin 6 → ℝ) = -α.1 := by
    rcases h2 with h2' | h2' <;> rcases h1 with h1' | h1' <;> rw [h2', h1']
    · left; simp [LinearEquiv.coe_inv]
    · right; simp [LinearEquiv.coe_inv]
    · right; simp [LinearEquiv.coe_inv]
    · left; simp [LinearEquiv.coe_inv]
  rcases hval with hval | hval
  · exact Subtype.ext hval
  · exfalso
    have hnot := ((mem_affinePosRealRoots_xor_neg_mem α.1
      (affinePosRealRoots_subset_affineRealRoots α.2)).resolve_right fun h ↦ h.2 α.2).2
    exact hnot (hval ▸ (affinePosRootFun (inv_mem hw) (affinePosRootFun hw α)).2)

private noncomputable def affinePosRootEquiv
    {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ affineWeylSubgroup) :
    affinePosRealRoots ≃ affinePosRealRoots where
  toFun := affinePosRootFun hw
  invFun := affinePosRootFun (inv_mem hw)
  left_inv := affinePosRootFun_left_inv hw
  right_inv α := by simpa [inv_inv] using affinePosRootFun_left_inv (inv_mem hw) α

/-- The infinite root-string series potential `calogeroPotentialSeries g` is invariant under every
element of `affineWeylSubgroup`. -/
theorem calogeroPotentialSeries_apply_of_mem_affineWeylSubgroup
    (g : ℝ) {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ affineWeylSubgroup)
    (q : Fin 6 → ℝ) :
    calogeroPotentialSeries g (w q) = calogeroPotentialSeries g q := by
  by_cases hq6 : q 5 = 0
  · have h5 : (w q) 5 = 0 := (coord_five_apply_of_mem_affineWeylSubgroup hw q).trans hq6
    rw [calogeroPotentialSeries_of_coord_five_eq_zero g h5,
      calogeroPotentialSeries_of_coord_five_eq_zero g hq6]
  · have hwq5 : (w q) 5 ≠ 0 := (coord_five_apply_of_mem_affineWeylSubgroup hw q).trans_ne hq6
    rw [calogeroPotentialSeries_eq_tsum_affinePosRealRoots g hwq5,
      calogeroPotentialSeries_eq_tsum_affinePosRealRoots g hq6]
    have hterm (α : affinePosRealRoots) :
        lorentzForm (affinePosRootEquiv hw α : Fin 6 → ℝ) (w q) ^ 2 =
          lorentzForm (α : Fin 6 → ℝ) q ^ 2 := by
      have hsq : lorentzForm (affinePosRootEquiv hw α : Fin 6 → ℝ) (w q) ^ 2 =
          lorentzForm (w (α : Fin 6 → ℝ)) (w q) ^ 2 := by
        rcases affinePosRootFun_coe_eq_or_neg hw α with h | h
        · change lorentzForm (affinePosRootFun hw α : Fin 6 → ℝ) (w q) ^ 2 = _
          rw [h]
        · change lorentzForm (affinePosRootFun hw α : Fin 6 → ℝ) (w q) ^ 2 = _
          rw [h, lorentzForm_apply, lorentzForm_apply]; simp only [Pi.neg_apply]; ring
      rw [hsq, lorentzForm_apply_of_mem_hyperbolicWeylSubgroup
        (affineWeylSubgroup_le_hyperbolicWeylSubgroup hw) α.1 q]
    have hs := (summable_affinePosRealRoots g hwq5).hasSum
    have heq : HasSum (fun α : affinePosRealRoots ↦ g / lorentzForm (α : Fin 6 → ℝ) q ^ 2)
        (∑' α : affinePosRealRoots, g / lorentzForm (α : Fin 6 → ℝ) (w q) ^ 2) :=
      ((Equiv.hasSum_iff (affinePosRootEquiv hw)
        (f := fun β : affinePosRealRoots ↦ g / lorentzForm (β : Fin 6 → ℝ) (w q) ^ 2)).mpr
        hs).congr_fun fun α ↦ by simp only [Function.comp_def, hterm α]
    exact heq.tsum_eq.symm

/-- The full root-string series Hamiltonian `calogeroHamiltonianSeries g` is invariant under the
simultaneous action of `affineWeylSubgroup` on `(p, q)`. -/
theorem calogeroHamiltonianSeries_apply_of_mem_affineWeylSubgroup
    (g : ℝ) {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ affineWeylSubgroup)
    (p q : Fin 6 → ℝ) :
    calogeroHamiltonianSeries g (w p) (w q) = calogeroHamiltonianSeries g p q := by
  rw [calogeroHamiltonianSeries_def, calogeroHamiltonianSeries_def,
    kineticEnergy_apply_of_mem_affineWeylSubgroup hw p,
    calogeroPotentialSeries_apply_of_mem_affineWeylSubgroup g hw q]

private lemma potSin_congr_diff' {a b c d : Fin 4} {q' q : Fin 6 → ℝ} (h5 : q' 5 = q 5)
    (hd : q' a.castSucc.castSucc - q' b.castSucc.castSucc =
        q c.castSucc.castSucc - q d.castSucc.castSucc ∨
      q' a.castSucc.castSucc - q' b.castSucc.castSucc =
        -(q c.castSucc.castSucc - q d.castSucc.castSucc)) : potSin a b q' = potSin c d q := by
  rw [potSin_def, potSin_def, h5]; rcases hd with h | h <;> rw [h]
  rw [mul_neg, Real.sin_neg, neg_sq]

private lemma potCos_congr_diff' {a b c d : Fin 4} {q' q : Fin 6 → ℝ} (h5 : q' 5 = q 5)
    (hd : q' a.castSucc.castSucc - q' b.castSucc.castSucc =
        q c.castSucc.castSucc - q d.castSucc.castSucc ∨
      q' a.castSucc.castSucc - q' b.castSucc.castSucc =
        -(q c.castSucc.castSucc - q d.castSucc.castSucc)) : potCos a b q' = potCos c d q := by
  rw [potCos_def, potCos_def, h5]; rcases hd with h | h <;> rw [h]
  rw [mul_neg, Real.cos_neg]

private lemma sin_pm_pi_div_two_sq (s t : ℝ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (θ : ℝ) : Real.sin (s * θ + t * (Real.pi / 2)) ^ 2 = Real.cos θ ^ 2 := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · simp [Real.sin_add_pi_div_two]
  · rw [one_mul, neg_one_mul, ← sub_eq_add_neg, Real.sin_sub_pi_div_two, neg_sq]
  · rw [neg_one_mul, one_mul, show -θ + Real.pi / 2 = -(θ - Real.pi / 2) by ring,
      Real.sin_neg, Real.sin_sub_pi_div_two, neg_neg]
  · rw [neg_one_mul, neg_one_mul, show -θ + -(Real.pi / 2) = -(θ + Real.pi / 2) by ring,
      Real.sin_neg, Real.sin_add_pi_div_two, neg_sq]

private lemma cos_pm_pi_div_two_sq (s t : ℝ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (θ : ℝ) : Real.cos (s * θ + t * (Real.pi / 2)) ^ 2 = Real.sin θ ^ 2 := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · simp [Real.cos_add_pi_div_two]
  · rw [one_mul, neg_one_mul, ← sub_eq_add_neg, Real.cos_sub_pi_div_two]
  · rw [neg_one_mul, one_mul, show -θ + Real.pi / 2 = -(θ - Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_sub_pi_div_two]
  · rw [neg_one_mul, neg_one_mul, show -θ + -(Real.pi / 2) = -(θ + Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_add_pi_div_two, neg_sq]

private lemma sin_pm_pi_sq (s t : ℝ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (θ : ℝ) : Real.sin (s * θ + t * Real.pi) ^ 2 = Real.sin θ ^ 2 := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · simp [Real.sin_add_pi]
  · rw [one_mul, neg_one_mul, ← sub_eq_add_neg, Real.sin_sub_pi, neg_sq]
  · rw [neg_one_mul, one_mul, show -θ + Real.pi = -(θ - Real.pi) by ring,
      Real.sin_neg, Real.sin_sub_pi, neg_neg]
  · rw [neg_one_mul, neg_one_mul, show -θ + -Real.pi = -(θ + Real.pi) by ring,
      Real.sin_neg, Real.sin_add_pi, neg_neg]

private lemma cos_pm_pi_sq (s t : ℝ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (θ : ℝ) : Real.cos (s * θ + t * Real.pi) ^ 2 = Real.cos θ ^ 2 := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · simp [Real.cos_add_pi]
  · rw [one_mul, neg_one_mul, ← sub_eq_add_neg, Real.cos_sub_pi, neg_sq]
  · rw [neg_one_mul, one_mul, show -θ + Real.pi = -(θ - Real.pi) by ring,
      Real.cos_neg, Real.cos_sub_pi, neg_sq]
  · rw [neg_one_mul, neg_one_mul, show -θ + -Real.pi = -(θ + Real.pi) by ring,
      Real.cos_neg, Real.cos_add_pi, neg_sq]

private lemma potSin_shift_pi_div_two {a b c d : Fin 4} {q' q : Fin 6 → ℝ}
    (hq6 : q 5 ≠ 0) (h5 : q' 5 = q 5) (s t : ℝ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hd : q' a.castSucc.castSucc - q' b.castSucc.castSucc =
      s * (q c.castSucc.castSucc - q d.castSucc.castSucc) + t * q 5) :
    potSin a b q' = potCos c d q := by
  rw [potSin_def, potCos_def, h5, hd]
  rw [show Real.pi / (2 * q 5) * (s * (q c.castSucc.castSucc - q d.castSucc.castSucc) + t * q 5) =
      s * (Real.pi / (2 * q 5) * (q c.castSucc.castSucc - q d.castSucc.castSucc)) +
        t * (Real.pi / 2) by field_simp,
    sin_pm_pi_div_two_sq s t hs ht]

private lemma potCos_shift_pi_div_two {a b c d : Fin 4} {q' q : Fin 6 → ℝ}
    (hq6 : q 5 ≠ 0) (h5 : q' 5 = q 5) (s t : ℝ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hd : q' a.castSucc.castSucc - q' b.castSucc.castSucc =
      s * (q c.castSucc.castSucc - q d.castSucc.castSucc) + t * q 5) :
    potCos a b q' = potSin c d q := by
  rw [potCos_def, potSin_def, h5, hd]
  rw [show Real.pi / (2 * q 5) * (s * (q c.castSucc.castSucc - q d.castSucc.castSucc) + t * q 5) =
      s * (Real.pi / (2 * q 5) * (q c.castSucc.castSucc - q d.castSucc.castSucc)) +
        t * (Real.pi / 2) by field_simp,
    cos_pm_pi_div_two_sq s t hs ht]

private lemma potSin_shift_pi {a b c d : Fin 4} {q' q : Fin 6 → ℝ}
    (hq6 : q 5 ≠ 0) (h5 : q' 5 = q 5) (s t : ℝ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hd : q' a.castSucc.castSucc - q' b.castSucc.castSucc =
      s * (q c.castSucc.castSucc - q d.castSucc.castSucc) + t * (2 * q 5)) :
    potSin a b q' = potSin c d q := by
  rw [potSin_def, potSin_def, h5, hd]
  rw [show Real.pi / (2 * q 5) *
        (s * (q c.castSucc.castSucc - q d.castSucc.castSucc) + t * (2 * q 5)) =
      s * (Real.pi / (2 * q 5) * (q c.castSucc.castSucc - q d.castSucc.castSucc)) +
        t * Real.pi by field_simp,
    sin_pm_pi_sq s t hs ht]

private lemma potCos_shift_pi {a b c d : Fin 4} {q' q : Fin 6 → ℝ}
    (hq6 : q 5 ≠ 0) (h5 : q' 5 = q 5) (s t : ℝ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hd : q' a.castSucc.castSucc - q' b.castSucc.castSucc =
      s * (q c.castSucc.castSucc - q d.castSucc.castSucc) + t * (2 * q 5)) :
    potCos a b q' = potCos c d q := by
  rw [potCos_def, potCos_def, h5, hd]
  rw [show Real.pi / (2 * q 5) *
        (s * (q c.castSucc.castSucc - q d.castSucc.castSucc) + t * (2 * q 5)) =
      s * (Real.pi / (2 * q 5) * (q c.castSucc.castSucc - q d.castSucc.castSucc)) +
        t * Real.pi by field_simp,
    cos_pm_pi_sq s t hs ht]

private lemma affineCoxeter_five (q : Fin 6 → ℝ) : (affineCoxeter q) 5 = q 5 := by
  rw [affineCoxeter_coord]; rfl

/-- Coxeter action of `affineCoxeter` on `potSin 0 1` (`q 5 ≠ 0`): yields `potCos 2 3`. -/
theorem potSin_zero_one_affineCoxeter {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    potSin 0 1 (affineCoxeter q) = potCos 2 3 q :=
  potSin_shift_pi_div_two hq6 (affineCoxeter_five q) 1 (-1) (Or.inl rfl) (Or.inr rfl)
    (by
      rw [affineCoxeter_coord]
      simp only [castSucc_eq_0, castSucc_eq_1, castSucc_eq_2, castSucc_eq_3,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring)

/-- Coxeter action of `affineCoxeter` on `potCos 0 1` (`q 5 ≠ 0`): yields `potSin 2 3`. -/
theorem potCos_zero_one_affineCoxeter {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    potCos 0 1 (affineCoxeter q) = potSin 2 3 q :=
  potCos_shift_pi_div_two hq6 (affineCoxeter_five q) 1 (-1) (Or.inl rfl) (Or.inr rfl)
    (by
      rw [affineCoxeter_coord]
      simp only [castSucc_eq_0, castSucc_eq_1, castSucc_eq_2, castSucc_eq_3,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring)

/-- Coxeter action of `affineCoxeter` on `potSin 0 2` (`q 5 ≠ 0`): yields `potCos 0 2`. -/
theorem potSin_zero_two_affineCoxeter {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    potSin 0 2 (affineCoxeter q) = potCos 0 2 q :=
  potSin_shift_pi_div_two hq6 (affineCoxeter_five q) (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    (by
      rw [affineCoxeter_coord]
      simp only [castSucc_eq_0, castSucc_eq_2, Matrix.cons_val_zero, Matrix.cons_val]
      ring)

/-- Coxeter action of `affineCoxeter` on `potCos 0 2` (`q 5 ≠ 0`): yields `potSin 0 2`. -/
theorem potCos_zero_two_affineCoxeter {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    potCos 0 2 (affineCoxeter q) = potSin 0 2 q :=
  potCos_shift_pi_div_two hq6 (affineCoxeter_five q) (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    (by
      rw [affineCoxeter_coord]
      simp only [castSucc_eq_0, castSucc_eq_2, Matrix.cons_val_zero, Matrix.cons_val]
      ring)

/-- Coxeter action of `affineCoxeter` on `potSin 0 3` (`q 5 ≠ 0`): yields `potSin 1 2`. -/
theorem potSin_zero_three_affineCoxeter {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    potSin 0 3 (affineCoxeter q) = potSin 1 2 q :=
  potSin_shift_pi hq6 (affineCoxeter_five q) (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    (by
      rw [affineCoxeter_coord]
      simp only [castSucc_eq_0, castSucc_eq_1, castSucc_eq_2, castSucc_eq_3,
        Matrix.cons_val_zero, Matrix.cons_val]
      ring)

/-- Coxeter action of `affineCoxeter` on `potCos 0 3` (`q 5 ≠ 0`): yields `potCos 1 2`. -/
theorem potCos_zero_three_affineCoxeter {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    potCos 0 3 (affineCoxeter q) = potCos 1 2 q :=
  potCos_shift_pi hq6 (affineCoxeter_five q) (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    (by
      rw [affineCoxeter_coord]
      simp only [castSucc_eq_0, castSucc_eq_1, castSucc_eq_2, castSucc_eq_3,
        Matrix.cons_val_zero, Matrix.cons_val]
      ring)

/-- Coxeter action of `affineCoxeter` on `potSin 1 2`: yields `potSin 0 3`. -/
theorem potSin_one_two_affineCoxeter (q : Fin 6 → ℝ) :
    potSin 1 2 (affineCoxeter q) = potSin 0 3 q :=
  potSin_congr_diff' (affineCoxeter_five q) (Or.inr (by
    rw [affineCoxeter_coord]
    simp only [castSucc_eq_0, castSucc_eq_1, castSucc_eq_2, castSucc_eq_3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring))

/-- Coxeter action of `affineCoxeter` on `potCos 1 2`: yields `potCos 0 3`. -/
theorem potCos_one_two_affineCoxeter (q : Fin 6 → ℝ) :
    potCos 1 2 (affineCoxeter q) = potCos 0 3 q :=
  potCos_congr_diff' (affineCoxeter_five q) (Or.inr (by
    rw [affineCoxeter_coord]
    simp only [castSucc_eq_0, castSucc_eq_1, castSucc_eq_2, castSucc_eq_3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring))

/-- Coxeter action of `affineCoxeter` on `potSin 1 3` (`q 5 ≠ 0`): yields `potCos 1 3`. -/
theorem potSin_one_three_affineCoxeter {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    potSin 1 3 (affineCoxeter q) = potCos 1 3 q :=
  potSin_shift_pi_div_two hq6 (affineCoxeter_five q) (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    (by
      rw [affineCoxeter_coord]
      simp only [castSucc_eq_1, castSucc_eq_3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring)

/-- Coxeter action of `affineCoxeter` on `potCos 1 3` (`q 5 ≠ 0`): yields `potSin 1 3`. -/
theorem potCos_one_three_affineCoxeter {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    potCos 1 3 (affineCoxeter q) = potSin 1 3 q :=
  potCos_shift_pi_div_two hq6 (affineCoxeter_five q) (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    (by
      rw [affineCoxeter_coord]
      simp only [castSucc_eq_1, castSucc_eq_3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring)

/-- Coxeter action of `affineCoxeter` on `potSin 2 3` (`q 5 ≠ 0`): yields `potCos 0 1`. -/
theorem potSin_two_three_affineCoxeter {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    potSin 2 3 (affineCoxeter q) = potCos 0 1 q :=
  potSin_shift_pi_div_two hq6 (affineCoxeter_five q) 1 (-1) (Or.inl rfl) (Or.inr rfl)
    (by
      rw [affineCoxeter_coord]
      simp only [castSucc_eq_0, castSucc_eq_1, castSucc_eq_2, castSucc_eq_3, Matrix.cons_val]
      ring)

/-- Coxeter action of `affineCoxeter` on `potCos 2 3` (`q 5 ≠ 0`): yields `potSin 0 1`. -/
theorem potCos_two_three_affineCoxeter {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    potCos 2 3 (affineCoxeter q) = potSin 0 1 q :=
  potCos_shift_pi_div_two hq6 (affineCoxeter_five q) 1 (-1) (Or.inl rfl) (Or.inr rfl)
    (by
      rw [affineCoxeter_coord]
      simp only [castSucc_eq_0, castSucc_eq_1, castSucc_eq_2, castSucc_eq_3, Matrix.cons_val]
      ring)

private lemma potSin_paperCoordCoxeter_of_lt {a b : Fin 4} (hab : a < b)
    {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    potSin a b (paperCoordCoxeter q) = potSin a b (affineCoxeter q) := by
  have h5 : (paperCoordCoxeter q) 5 = q 5 := by simp [paperCoordCoxeter_def]
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals try exact absurd hab (by decide)
  · rw [potSin_zero_one_affineCoxeter hq6]
    exact potSin_shift_pi_div_two hq6 h5 1 1 (Or.inl rfl) (Or.inl rfl)
      (by simp [paperCoordCoxeter_def]; ring)
  · rw [potSin_zero_two_affineCoxeter hq6]
    exact potSin_shift_pi_div_two hq6 h5 (-1) (-1) (Or.inr rfl) (Or.inr rfl)
      (by simp [paperCoordCoxeter_def]; ring)
  · rw [potSin_zero_three_affineCoxeter hq6]
    exact potSin_congr_diff' h5 (Or.inr (by simp [paperCoordCoxeter_def]; ring))
  · rw [potSin_one_two_affineCoxeter]
    exact potSin_shift_pi hq6 h5 (-1) (-1) (Or.inr rfl) (Or.inr rfl)
      (by simp [paperCoordCoxeter_def]; ring)
  · rw [potSin_one_three_affineCoxeter hq6]
    exact potSin_shift_pi_div_two hq6 h5 (-1) (-1) (Or.inr rfl) (Or.inr rfl)
      (by simp [paperCoordCoxeter_def]; ring)
  · rw [potSin_two_three_affineCoxeter hq6]
    exact potSin_shift_pi_div_two hq6 h5 1 1 (Or.inl rfl) (Or.inl rfl)
      (by simp [paperCoordCoxeter_def]; ring)

private lemma potCos_paperCoordCoxeter_of_lt {a b : Fin 4} (hab : a < b)
    {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    potCos a b (paperCoordCoxeter q) = potCos a b (affineCoxeter q) := by
  have h5 : (paperCoordCoxeter q) 5 = q 5 := by simp [paperCoordCoxeter_def]
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals try exact absurd hab (by decide)
  · rw [potCos_zero_one_affineCoxeter hq6]
    exact potCos_shift_pi_div_two hq6 h5 1 1 (Or.inl rfl) (Or.inl rfl)
      (by simp [paperCoordCoxeter_def]; ring)
  · rw [potCos_zero_two_affineCoxeter hq6]
    exact potCos_shift_pi_div_two hq6 h5 (-1) (-1) (Or.inr rfl) (Or.inr rfl)
      (by simp [paperCoordCoxeter_def]; ring)
  · rw [potCos_zero_three_affineCoxeter hq6]
    exact potCos_congr_diff' h5 (Or.inr (by simp [paperCoordCoxeter_def]; ring))
  · rw [potCos_one_two_affineCoxeter]
    exact potCos_shift_pi hq6 h5 (-1) (-1) (Or.inr rfl) (Or.inr rfl)
      (by simp [paperCoordCoxeter_def]; ring)
  · rw [potCos_one_three_affineCoxeter hq6]
    exact potCos_shift_pi_div_two hq6 h5 (-1) (-1) (Or.inr rfl) (Or.inr rfl)
      (by simp [paperCoordCoxeter_def]; ring)
  · rw [potCos_two_three_affineCoxeter hq6]
    exact potCos_shift_pi_div_two hq6 h5 1 1 (Or.inl rfl) (Or.inl rfl)
      (by simp [paperCoordCoxeter_def]; ring)

/-- `paperCoordCoxeter` and `affineCoxeter` agree on every pairwise interaction `potSin a b`
whenever `q 5 ≠ 0`. -/
theorem potSin_paperCoordCoxeter_eq_affineCoxeter (a b : Fin 4) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    potSin a b (paperCoordCoxeter q) = potSin a b (affineCoxeter q) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact potSin_paperCoordCoxeter_of_lt hab hq6
  · rw [potSin_def, potSin_def, paperCoordCoxeter_def, affineCoxeter_five]; simp
  · rw [potSin_swap a b, potSin_swap a b]
    exact potSin_paperCoordCoxeter_of_lt hba hq6

/-- `paperCoordCoxeter` and `affineCoxeter` agree on every pairwise interaction `potCos a b`
whenever `q 5 ≠ 0`. -/
theorem potCos_paperCoordCoxeter_eq_affineCoxeter (a b : Fin 4) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    potCos a b (paperCoordCoxeter q) = potCos a b (affineCoxeter q) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact potCos_paperCoordCoxeter_of_lt hab hq6
  · rw [potCos_def, potCos_def, paperCoordCoxeter_def, affineCoxeter_five]; simp
  · rw [potCos_swap a b, potCos_swap a b]
    exact potCos_paperCoordCoxeter_of_lt hba hq6

/-- `paperCoordCoxeter` and `affineCoxeter` agree on `calogeroPotentialTrig g` whenever
`q 5 ≠ 0`. -/
theorem calogeroPotentialTrig_paperCoordCoxeter_eq_affineCoxeter (g : ℝ) {q : Fin 6 → ℝ}
    (hq6 : q 5 ≠ 0) :
    calogeroPotentialTrig g (paperCoordCoxeter q) = calogeroPotentialTrig g (affineCoxeter q) := by
  have h5p : (paperCoordCoxeter q) 5 = q 5 := by simp [paperCoordCoxeter_def]
  rw [calogeroPotentialTrig_def, calogeroPotentialTrig_def, h5p, affineCoxeter_five]
  simp only [potPair_def,
    potSin_paperCoordCoxeter_eq_affineCoxeter 0 1 hq6,
    potCos_paperCoordCoxeter_eq_affineCoxeter 0 1 hq6,
    potSin_paperCoordCoxeter_eq_affineCoxeter 0 2 hq6,
    potCos_paperCoordCoxeter_eq_affineCoxeter 0 2 hq6,
    potSin_paperCoordCoxeter_eq_affineCoxeter 0 3 hq6,
    potCos_paperCoordCoxeter_eq_affineCoxeter 0 3 hq6,
    potSin_paperCoordCoxeter_eq_affineCoxeter 1 2 hq6,
    potCos_paperCoordCoxeter_eq_affineCoxeter 1 2 hq6,
    potSin_paperCoordCoxeter_eq_affineCoxeter 1 3 hq6,
    potCos_paperCoordCoxeter_eq_affineCoxeter 1 3 hq6,
    potSin_paperCoordCoxeter_eq_affineCoxeter 2 3 hq6,
    potCos_paperCoordCoxeter_eq_affineCoxeter 2 3 hq6]

/-- On any affine root vector `affRootVec r l m n`, `paperCoordCoxeter` produces the same
Lorentzian pairing as `affineCoxeter.symm`. -/
theorem lorentzForm_affRootVec_paperCoordCoxeter (r l m n : ℤ) (q : Fin 6 → ℝ) :
    lorentzForm (affRootVec r l m n) (paperCoordCoxeter q) =
      lorentzForm (affRootVec r l m n) (affineCoxeter.symm q) := by
  simp only [lorentzForm_apply, affRootVec_apply, paperCoordCoxeter_def,
    affineCoxeter_symm_coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- `paperCoordCoxeter` and `affineCoxeter` agree on `calogeroPotentialSeries g` for every
`q : Fin 6 → ℝ`. -/
theorem calogeroPotentialSeries_paperCoordCoxeter_eq_affineCoxeter (g : ℝ) (q : Fin 6 → ℝ) :
    calogeroPotentialSeries g (paperCoordCoxeter q) =
      calogeroPotentialSeries g (affineCoxeter q) := by
  have hsymm : calogeroPotentialSeries g (paperCoordCoxeter q) =
      calogeroPotentialSeries g (affineCoxeter.symm q) := by
    rw [calogeroPotentialSeries_def, calogeroPotentialSeries_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rootStringPotential_def, rootStringPotential_def]
    refine tsum_congr fun k ↦ ?_
    rcases (mem_affineRealRoots _).mp (rootString_mem_affineRealRoots j k) with
      ⟨⟨r, l, m, n, heq⟩, _⟩
    rw [heq, lorentzForm_affRootVec_paperCoordCoxeter]
  have h1 : calogeroPotentialSeries g (affineCoxeter.symm q) = calogeroPotentialSeries g q := by
    simpa [LinearEquiv.coe_inv] using
      calogeroPotentialSeries_apply_of_mem_affineWeylSubgroup g
        (inv_mem affineCoxeter_mem_affineWeylSubgroup) q
  have h2 : calogeroPotentialSeries g (affineCoxeter q) = calogeroPotentialSeries g q :=
    calogeroPotentialSeries_apply_of_mem_affineWeylSubgroup g affineCoxeter_mem_affineWeylSubgroup q
  exact hsymm.trans (h1.trans h2.symm)

/-- Invariance of `calogeroPotentialSeries g` under `paperCoordCoxeter`. -/
theorem calogeroPotentialSeries_paperCoordCoxeter_eq (g : ℝ) (q : Fin 6 → ℝ) :
    calogeroPotentialSeries g (paperCoordCoxeter q) = calogeroPotentialSeries g q :=
  (calogeroPotentialSeries_paperCoordCoxeter_eq_affineCoxeter g q).trans
    (calogeroPotentialSeries_apply_of_mem_affineWeylSubgroup g
      affineCoxeter_mem_affineWeylSubgroup q)

/-! ### Section 5: Infinite-Coordinate Limits $q_6 \to \pm\infty$ and Erratum 5 Disproofs -/

private lemma eventually_calogeroPotentialSeries_eq_trig_atTop (g : ℝ) {q : Fin 6 → ℝ}
    (hq : Pairwise fun a b : Fin 4 ↦ q a.castSucc.castSucc ≠ q b.castSucc.castSucc) :
    ∀ᶠ q6 : ℝ in Filter.atTop,
      calogeroPotentialSeries g (Function.update q 5 q6) =
        calogeroPotentialTrig g (Function.update q 5 q6) := by
  have hreg := eventually_forall_mem_affineRealRoots_lorentzForm_update_ne_zero_atTop hq
  have hne : ∀ᶠ q6 : ℝ in Filter.atTop, q6 ≠ 0 := Filter.eventually_ne_atTop 0
  filter_upwards [hreg, hne] with q6 hreg6 hne6
  exact calogeroPotentialSeries_eq_calogeroPotentialTrig g
    (by simpa [Function.update_self] using hne6) hreg6

private lemma eventually_calogeroPotentialSeries_eq_trig_atBot (g : ℝ) {q : Fin 6 → ℝ}
    (hq : Pairwise fun a b : Fin 4 ↦ q a.castSucc.castSucc ≠ q b.castSucc.castSucc) :
    ∀ᶠ q6 : ℝ in Filter.atBot,
      calogeroPotentialSeries g (Function.update q 5 q6) =
        calogeroPotentialTrig g (Function.update q 5 q6) := by
  have hreg := eventually_forall_mem_affineRealRoots_lorentzForm_update_ne_zero_atBot hq
  have hne : ∀ᶠ q6 : ℝ in Filter.atBot, q6 ≠ 0 := Filter.eventually_ne_atBot 0
  filter_upwards [hreg, hne] with q6 hreg6 hne6
  exact calogeroPotentialSeries_eq_calogeroPotentialTrig g
    (by simpa [Function.update_self] using hne6) hreg6

/-- As $q_6 \to +\infty$, `calogeroPotentialSeries g` converges to `g * a3CalogeroPotential q`. -/
theorem tendsto_calogeroPotentialSeries_atTop (g : ℝ) {q : Fin 6 → ℝ}
    (hq : Pairwise fun a b : Fin 4 ↦ q a.castSucc.castSucc ≠ q b.castSucc.castSucc) :
    Filter.Tendsto (fun q6 : ℝ ↦ calogeroPotentialSeries g (Function.update q 5 q6))
      Filter.atTop (𝓝 (g * a3CalogeroPotential q)) :=
  (tendsto_calogeroPotentialTrig_atTop g hq).congr'
    ((eventually_calogeroPotentialSeries_eq_trig_atTop g hq).mono fun _ h ↦ h.symm)

/-- As $q_6 \to -\infty$, `calogeroPotentialSeries g` converges to `g * a3CalogeroPotential q`. -/
theorem tendsto_calogeroPotentialSeries_atBot (g : ℝ) {q : Fin 6 → ℝ}
    (hq : Pairwise fun a b : Fin 4 ↦ q a.castSucc.castSucc ≠ q b.castSucc.castSucc) :
    Filter.Tendsto (fun q6 : ℝ ↦ calogeroPotentialSeries g (Function.update q 5 q6))
      Filter.atBot (𝓝 (g * a3CalogeroPotential q)) :=
  (tendsto_calogeroPotentialTrig_atBot g hq).congr'
    ((eventually_calogeroPotentialSeries_eq_trig_atBot g hq).mono fun _ h ↦ h.symm)

/-- Disproof of the printed `2 * g` prefactor as `q6 → +∞` for the root-string series potential
(`g ≠ 0` and pairwise distinct first four coordinates). -/
theorem not_tendsto_calogeroPotentialSeries_two_mul_atTop {g : ℝ} (hg : g ≠ 0) {q : Fin 6 → ℝ}
    (hq : Pairwise fun a b : Fin 4 ↦ q a.castSucc.castSucc ≠ q b.castSucc.castSucc) :
    ¬ Filter.Tendsto (fun q6 : ℝ ↦ calogeroPotentialSeries g (Function.update q 5 q6))
      Filter.atTop (𝓝 (2 * g * a3CalogeroPotential q)) := fun h2 ↦
  mul_ne_zero hg (a3CalogeroPotential_pos hq).ne'
    (by linarith [tendsto_nhds_unique (tendsto_calogeroPotentialSeries_atTop g hq) h2])

/-- Disproof of the printed `2 * g` prefactor as `q6 → -∞` for the root-string series potential
(`g ≠ 0` and pairwise distinct first four coordinates). -/
theorem not_tendsto_calogeroPotentialSeries_two_mul_atBot {g : ℝ} (hg : g ≠ 0) {q : Fin 6 → ℝ}
    (hq : Pairwise fun a b : Fin 4 ↦ q a.castSucc.castSucc ≠ q b.castSucc.castSucc) :
    ¬ Filter.Tendsto (fun q6 : ℝ ↦ calogeroPotentialSeries g (Function.update q 5 q6))
      Filter.atBot (𝓝 (2 * g * a3CalogeroPotential q)) := fun h2 ↦
  mul_ne_zero hg (a3CalogeroPotential_pos hq).ne'
    (by linarith [tendsto_nhds_unique (tendsto_calogeroPotentialSeries_atBot g hq) h2])

/-- Series-potential identity on the regular configuration `regularConfigExample`. -/
theorem calogeroPotentialSeries_regularConfigExample_eq (g : ℝ) :
    calogeroPotentialSeries g regularConfigExample =
      calogeroPotentialTrig g regularConfigExample :=
  calogeroPotentialSeries_eq_calogeroPotentialTrig g regularConfigExample_five_ne_zero
    lorentzForm_ne_zero_regularConfigExample

/-- Strict positivity of `calogeroPotentialSeries g regularConfigExample` for `0 < g`. -/
theorem calogeroPotentialSeries_regularConfigExample_pos {g : ℝ} (hg : 0 < g) :
    0 < calogeroPotentialSeries g regularConfigExample :=
  calogeroPotentialSeries_pos hg regularConfigExample_five_ne_zero
    lorentzForm_ne_zero_regularConfigExample

/-- Concrete disproof of the printed `2` prefactor as `q6 → +∞` on `regularConfigExample` for
the root-string series potential. -/
theorem not_tendsto_calogeroPotentialSeries_regularConfigExample_atTop :
    ¬ Filter.Tendsto
        (fun q6 ↦ calogeroPotentialSeries 1 (Function.update regularConfigExample 5 q6))
      Filter.atTop (𝓝 (2 * a3CalogeroPotential regularConfigExample)) := by
  simpa using not_tendsto_calogeroPotentialSeries_two_mul_atTop one_ne_zero
    regularConfigExample_pairwise_ne

/-- Concrete disproof of the printed `2` prefactor as `q6 → -∞` on `regularConfigExample` for
the root-string series potential. -/
theorem not_tendsto_calogeroPotentialSeries_regularConfigExample_atBot :
    ¬ Filter.Tendsto
        (fun q6 ↦ calogeroPotentialSeries 1 (Function.update regularConfigExample 5 q6))
      Filter.atBot (𝓝 (2 * a3CalogeroPotential regularConfigExample)) := by
  simpa using not_tendsto_calogeroPotentialSeries_two_mul_atBot one_ne_zero
    regularConfigExample_pairwise_ne

end Papers.arxiv_2509_01738
