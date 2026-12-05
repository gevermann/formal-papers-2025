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

public import Papers.arxiv_2509_01738.AffineCoxeter

/-!
# Affine $\mathbf{A}_3^{(1)}$ Root String Representatives, Weyl Action Table, and Bijections

Six infinite root string representatives $\gamma_0(k), \dots, \gamma_5(k)$ of the affine
$\mathbf{A}_3^{(1)}$ root system, Coxeter orbit realizations for $\gamma_0, \dots, \gamma_3$ and
reflected-orbit non-single-orbit proofs for $\gamma_4, \gamma_5$, the complete $48$-entry affine
Weyl generator action table and worked four-step Coxeter reflection chain, invariance
$\sigma_i(\Delta) = \Delta$, and bundled bijections onto `affineRealRoots` and
`affinePosRealRoots`, formalized under standard Lean axioms.

## Main declarations

- `pCoeff`, `rootString`, `rootString_zero_eq_orbit`, `rootString_one_eq_orbit`,
  `rootString_two_eq_orbit`, `rootString_three_eq_orbit`, `rootString_four_eq_orbit`,
  `rootString_five_eq_orbit`, `rootString_mem_affineRealRoots`, `rootString_injective`,
  `infinite_range_rootString`, `not_exists_orbit_rootString_four`,
  `not_exists_orbit_rootString_five`: root string representatives $\gamma_0 \dots \gamma_5$,
  orbit realizations, injectivity, infinitude, and non-single-orbit proofs.
- `table1Sign`, `table1Idx`, `table1Arg`, `weylRefl_succ_rootString_two_mul`,
  `weylRefl_succ_rootString_two_mul_add_one`, `exists_signed_rootString_weylRefl_succ`,
  `affineCoxeter_rootString_two_even`, `signedRootStringSet`,
  `signedRootStringSet_eq_affineRealRoots`, `image_weylRefl_succ_affineRealRoots`,
  `signedRootStringEquiv`, `affinePosRealRoots`, `mem_affinePosRealRoots_xor_neg_mem`,
  `posRootStringEquiv`, `coe_posRootStringEquiv_eq_of_mem`,
  `coe_posRootStringEquiv_eq_neg_of_notMem`: complete $48$-entry generator action table, worked
  Coxeter chain, affine Weyl invariance $\sigma_i(\Delta) = \Delta$, and bijections onto all
  affine real roots and positive affine real roots.

## Source correspondence

- `AffineWeyl.tex` (`arXiv:2509.01738`, formalized under
  standard Lean axioms), Section 2
  (lines 164–212): root string representatives `\label{rootrep0}`–`\label{rootrep5}` and
  root-space spanning (lines 166–178), affine Weyl action table `\label{table1}` (lines 181–204),
  worked reflection chain (lines 207–210), and invariance $\sigma_i(\Delta) = \Delta$
  (line 211).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2509_01738

private lemma cast_negOnePow_real (k : ℤ) : ((k.negOnePow : ℤ) : ℝ) = (-1 : ℝ) ^ k := by
  rcases Int.even_or_odd k with hk | hk
  · rw [Int.negOnePow_even k hk, hk.neg_one_zpow]; simp
  · rw [Int.negOnePow_odd k hk, hk.neg_one_zpow]; simp

private lemma cast_ediv_eq_div {a b : ℤ} (hb : (b : ℝ) ≠ 0) (h : b ∣ a) :
    ((a / b : ℤ) : ℝ) = (a : ℝ) / (b : ℝ) := by
  obtain ⟨c, rfl⟩ := h
  rw [Int.mul_ediv_cancel_left c (by exact_mod_cast hb)]
  push_cast; exact (mul_div_cancel_left₀ (c : ℝ) hb).symm

/-! ### Section 4: Root Strings $\gamma_0 \dots \gamma_5$, Orbits, Table 1, and Bijections -/

/-- Integer root-string coefficient $p_{mn}^k = [1 + m(-1)^k + 2nk] / 2$ for sign units
$m, n \in \mathbb{Z}^\times$ and $k \in \mathbb{Z}$. -/
def pCoeff (m n : ℤˣ) (k : ℤ) : ℤ :=
  (1 + (m : ℤ) * (k.negOnePow : ℤ) + 2 * (n : ℤ) * k) / 2
/-- Definitional unfolding of `pCoeff`. -/
theorem pCoeff_def (m n : ℤˣ) (k : ℤ) :
    pCoeff m n k = (1 + (m : ℤ) * (k.negOnePow : ℤ) + 2 * (n : ℤ) * k) / 2 := rfl

/-- Exact divisibility by $2$ of the numerator $1 + m(-1)^k + 2nk$ of `pCoeff`. -/
theorem two_dvd_pCoeff_num (m n : ℤˣ) (k : ℤ) :
    2 ∣ (1 + (m : ℤ) * (k.negOnePow : ℤ) + 2 * (n : ℤ) * k) := by
  rcases Int.units_eq_one_or m with hm | hm <;>
    rcases Int.units_eq_one_or k.negOnePow with hk | hk <;>
    simp only [hm, hk, Units.val_one, Units.val_neg]
  · exact ⟨1 + (n : ℤ) * k, by ring⟩
  · exact ⟨(n : ℤ) * k, by ring⟩
  · exact ⟨(n : ℤ) * k, by ring⟩
  · exact ⟨1 + (n : ℤ) * k, by ring⟩

/-- Real cast identity `(pCoeff m n k : ℝ) = (1 + m * (-1) ^ k + 2 * n * k) / 2`. -/
theorem cast_pCoeff (m n : ℤˣ) (k : ℤ) :
    (pCoeff m n k : ℝ) =
      (1 + ((m : ℤ) : ℝ) * (-1 : ℝ) ^ k + 2 * ((n : ℤ) : ℝ) * (k : ℝ)) / 2 := by
  rw [pCoeff_def, cast_ediv_eq_div (by norm_num) (two_dvd_pCoeff_num m n k)]
  simp only [Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_ofNat, cast_negOnePow_real]

/-- Evaluation of `pCoeff` at even arguments $2k$. -/
@[simp] theorem pCoeff_two_mul (m n : ℤˣ) (k : ℤ) :
    pCoeff m n (2 * k) = (1 + (m : ℤ)) / 2 + 2 * (n : ℤ) * k := by
  rw [pCoeff_def, Int.negOnePow_two_mul, Units.val_one, mul_one,
    show 1 + (m : ℤ) + 2 * (n : ℤ) * (2 * k) = (1 + (m : ℤ)) + (2 * (n : ℤ) * k) * 2 by ring,
    Int.add_mul_ediv_right _ _ (by decide)]

/-- Evaluation of `pCoeff` at odd arguments $2k + 1$. -/
@[simp] theorem pCoeff_two_mul_add_one (m n : ℤˣ) (k : ℤ) :
    pCoeff m n (2 * k + 1) = (1 - (m : ℤ)) / 2 + (n : ℤ) * (2 * k + 1) := by
  rw [pCoeff_def, Int.negOnePow_two_mul_add_one, Units.val_neg, Units.val_one,
    show 1 + (m : ℤ) * (-1 : ℤ) + 2 * (n : ℤ) * (2 * k + 1) =
      (1 - (m : ℤ)) + ((n : ℤ) * (2 * k + 1)) * 2 by ring,
    Int.add_mul_ediv_right _ _ (by decide)]

/-- The six infinite affine root string representatives $\gamma_0(k), \dots, \gamma_5(k)$ in
`Fin 6 → ℝ` parameterized by $j \in \mathrm{Fin}\;6$ and $k \in \mathbb{Z}$. -/
def rootString (j : Fin 6) (k : ℤ) : Fin 6 → ℝ :=
  match j with
  | 0 => affRootVec (pCoeff 1 1 k) k (pCoeff (-1) 1 k) k
  | 1 => affRootVec (-k) (pCoeff 1 (-1) k) (-k) (pCoeff (-1) (-1) k)
  | 2 => affRootVec (pCoeff (-1) 1 k) k (pCoeff 1 1 k) k
  | 3 => affRootVec (-k) (pCoeff (-1) (-1) k) (-k) (pCoeff 1 (-1) k)
  | 4 => affRootVec (-k) (pCoeff 1 (-1) k) (1 - k) (pCoeff (-1) (-1) k)
  | 5 => affRootVec (-k) (pCoeff (-1) (-1) k) (1 - k) (pCoeff 1 (-1) k)
/-- Definitional unfolding of `rootString`. -/
theorem rootString_def (j : Fin 6) (k : ℤ) : rootString j k =
    match j with
    | 0 => affRootVec (pCoeff 1 1 k) k (pCoeff (-1) 1 k) k
    | 1 => affRootVec (-k) (pCoeff 1 (-1) k) (-k) (pCoeff (-1) (-1) k)
    | 2 => affRootVec (pCoeff (-1) 1 k) k (pCoeff 1 1 k) k
    | 3 => affRootVec (-k) (pCoeff (-1) (-1) k) (-k) (pCoeff 1 (-1) k)
    | 4 => affRootVec (-k) (pCoeff 1 (-1) k) (1 - k) (pCoeff (-1) (-1) k)
    | 5 => affRootVec (-k) (pCoeff (-1) (-1) k) (1 - k) (pCoeff 1 (-1) k) := rfl

@[simp, grind =] theorem rootString_zero (k : ℤ) :
    rootString 0 k = affRootVec (pCoeff 1 1 k) k (pCoeff (-1) 1 k) k := rfl
@[simp, grind =] theorem rootString_one (k : ℤ) :
    rootString 1 k = affRootVec (-k) (pCoeff 1 (-1) k) (-k) (pCoeff (-1) (-1) k) := rfl
@[simp, grind =] theorem rootString_two (k : ℤ) :
    rootString 2 k = affRootVec (pCoeff (-1) 1 k) k (pCoeff 1 1 k) k := rfl
@[simp, grind =] theorem rootString_three (k : ℤ) :
    rootString 3 k = affRootVec (-k) (pCoeff (-1) (-1) k) (-k) (pCoeff 1 (-1) k) := rfl
@[simp, grind =] theorem rootString_four (k : ℤ) :
    rootString 4 k = affRootVec (-k) (pCoeff 1 (-1) k) (1 - k) (pCoeff (-1) (-1) k) := rfl
@[simp, grind =] theorem rootString_five (k : ℤ) :
    rootString 5 k = affRootVec (-k) (pCoeff (-1) (-1) k) (1 - k) (pCoeff 1 (-1) k) := rfl

/-- Explicit `affRootVec` formulas for all six root strings at even arguments $2k$. -/
theorem rootString_even_eq_affRootVec (j : Fin 6) (k : ℤ) :
    rootString j (2 * k) =
      match j with
      | 0 => affRootVec (1 + 2 * k) (2 * k) (2 * k) (2 * k)
      | 1 => affRootVec (-2 * k) (1 - 2 * k) (-2 * k) (-2 * k)
      | 2 => affRootVec (2 * k) (2 * k) (1 + 2 * k) (2 * k)
      | 3 => affRootVec (-2 * k) (-2 * k) (-2 * k) (1 - 2 * k)
      | 4 => affRootVec (-2 * k) (1 - 2 * k) (1 - 2 * k) (-2 * k)
      | 5 => affRootVec (-2 * k) (-2 * k) (1 - 2 * k) (1 - 2 * k) := by
  fin_cases j <;> simp [affRootVec_inj] <;> omega

/-- Explicit `affRootVec` formulas for all six root strings at odd arguments $2k + 1$. -/
theorem rootString_odd_eq_affRootVec (j : Fin 6) (k : ℤ) :
    rootString j (2 * k + 1) =
      match j with
      | 0 => affRootVec (2 * k + 1) (2 * k + 1) (2 * k + 2) (2 * k + 1)
      | 1 => affRootVec (-2 * k - 1) (-2 * k - 1) (-2 * k - 1) (-2 * k)
      | 2 => affRootVec (2 * k + 2) (2 * k + 1) (2 * k + 1) (2 * k + 1)
      | 3 => affRootVec (-2 * k - 1) (-2 * k) (-2 * k - 1) (-2 * k - 1)
      | 4 => affRootVec (-2 * k - 1) (-2 * k - 1) (-2 * k) (-2 * k)
      | 5 => affRootVec (-2 * k - 1) (-2 * k) (-2 * k) (-2 * k - 1) := by
  fin_cases j <;> simp [affRootVec_inj] <;> omega

/-- Ambient `Fin 6 → ℝ` coordinate formulas for all six root strings at even arguments $2k$. -/
theorem rootString_even_eq_vec (j : Fin 6) (k : ℤ) :
    rootString j (2 * k) =
      match j with
      | 0 => ![-1, 0, 0, 1, 1 + 2 * (k : ℝ), 0]
      | 1 => ![1, -1, 0, 0, -2 * (k : ℝ), 0]
      | 2 => ![0, 1, -1, 0, 2 * (k : ℝ), 0]
      | 3 => ![0, 0, 1, -1, -2 * (k : ℝ), 0]
      | 4 => ![1, 0, -1, 0, -2 * (k : ℝ), 0]
      | 5 => ![0, 1, 0, -1, -2 * (k : ℝ), 0] := by
  rw [rootString_even_eq_affRootVec]
  fin_cases j <;> (ext c; fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, affRootVec_apply, Int.cast_add,
      Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> ring)

/-- Ambient `Fin 6 → ℝ` coordinate formulas for all six root strings at odd arguments $2k + 1$. -/
theorem rootString_odd_eq_vec (j : Fin 6) (k : ℤ) :
    rootString j (2 * k + 1) =
      match j with
      | 0 => ![0, 1, -1, 0, 2 * (k : ℝ) + 1, 0]
      | 1 => ![0, 0, 1, -1, -2 * (k : ℝ) - 1, 0]
      | 2 => ![-1, 0, 0, 1, 2 * (k : ℝ) + 2, 0]
      | 3 => ![1, -1, 0, 0, -2 * (k : ℝ) - 1, 0]
      | 4 => ![0, 1, 0, -1, -2 * (k : ℝ) - 1, 0]
      | 5 => ![1, 0, -1, 0, -2 * (k : ℝ) - 1, 0] := by
  rw [rootString_odd_eq_affRootVec]
  fin_cases j <;> (ext c; fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, affRootVec_apply, Int.cast_add,
      Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> ring)

/-- Coxeter orbit identity $\gamma_0(k) = \sigma^k(\alpha_0)$ for all $k \in \mathbb{Z}$. -/
theorem rootString_zero_eq_orbit (k : ℤ) :
    rootString 0 k = (affineCoxeter ^ k) (simpleRoot 1) := by
  rw [show simpleRoot 1 = rootVec 0 1 0 0 0 by simp [rootVec_eq_linear_comb],
    affineCoxeter_zpow_rootVec, rootString_zero, affRootVec_def, rootVec_inj]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
    (try rw [show t + t = 2 * t by ring]) <;> simp <;> omega

/-- Coxeter orbit identity $\gamma_1(k) = \sigma^k(\alpha_1)$ for all $k \in \mathbb{Z}$. -/
theorem rootString_one_eq_orbit (k : ℤ) :
    rootString 1 k = (affineCoxeter ^ k) (simpleRoot 2) := by
  rw [show simpleRoot 2 = rootVec 0 0 1 0 0 by simp [rootVec_eq_linear_comb],
    affineCoxeter_zpow_rootVec, rootString_one, affRootVec_def, rootVec_inj]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
    (try rw [show t + t = 2 * t by ring]) <;> simp <;> omega

/-- Coxeter orbit identity $\gamma_2(k) = \sigma^k(\alpha_2)$ for all $k \in \mathbb{Z}$. -/
theorem rootString_two_eq_orbit (k : ℤ) :
    rootString 2 k = (affineCoxeter ^ k) (simpleRoot 3) := by
  rw [show simpleRoot 3 = rootVec 0 0 0 1 0 by simp [rootVec_eq_linear_comb],
    affineCoxeter_zpow_rootVec, rootString_two, affRootVec_def, rootVec_inj]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
    (try rw [show t + t = 2 * t by ring]) <;> simp <;> omega

/-- Coxeter orbit identity $\gamma_3(k) = \sigma^k(\alpha_3)$ for all $k \in \mathbb{Z}$. -/
theorem rootString_three_eq_orbit (k : ℤ) :
    rootString 3 k = (affineCoxeter ^ k) (simpleRoot 4) := by
  rw [show simpleRoot 4 = rootVec 0 0 0 0 1 by simp [rootVec_eq_linear_comb],
    affineCoxeter_zpow_rootVec, rootString_three, affRootVec_def, rootVec_inj]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
    (try rw [show t + t = 2 * t by ring]) <;> simp <;> omega

/-- Reflected Coxeter orbit identity $\gamma_4(k) = \sigma_2 \sigma^k(\alpha_1)$. -/
theorem rootString_four_eq_orbit (k : ℤ) :
    rootString 4 k = weylRefl 3 ((affineCoxeter ^ k) (simpleRoot 2)) := by
  rw [← rootString_one_eq_orbit, rootString_one, rootString_four, weylRefl_three_affRootVec,
    affRootVec_inj]
  refine ⟨rfl, rfl, ?_, rfl⟩
  rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
    (try rw [show t + t = 2 * t by ring]) <;> simp; omega

/-- Reflected Coxeter orbit identity $\gamma_5(k) = \sigma_2 \sigma^k(\alpha_3)$. -/
theorem rootString_five_eq_orbit (k : ℤ) :
    rootString 5 k = weylRefl 3 ((affineCoxeter ^ k) (simpleRoot 4)) := by
  rw [← rootString_three_eq_orbit, rootString_three, rootString_five, weylRefl_three_affRootVec,
    affRootVec_inj]
  refine ⟨rfl, rfl, ?_, rfl⟩
  rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
    (try rw [show t + t = 2 * t by ring]) <;> simp; omega

/-- Every root string vector `rootString j k` lies in `affineRealRoots`. -/
theorem rootString_mem_affineRealRoots (j : Fin 6) (k : ℤ) :
    rootString j k ∈ affineRealRoots := by
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact rootString_zero_eq_orbit k ▸
      mem_affineRealRoots_affineCoxeter_zpow k (simpleRoot_succ_mem_affineRealRoots 0)
  · exact rootString_one_eq_orbit k ▸
      mem_affineRealRoots_affineCoxeter_zpow k (simpleRoot_succ_mem_affineRealRoots 1)
  · exact rootString_two_eq_orbit k ▸
      mem_affineRealRoots_affineCoxeter_zpow k (simpleRoot_succ_mem_affineRealRoots 2)
  · exact rootString_three_eq_orbit k ▸
      mem_affineRealRoots_affineCoxeter_zpow k (simpleRoot_succ_mem_affineRealRoots 3)
  · exact rootString_four_eq_orbit k ▸
      mem_affineRealRoots_of_mem_affineWeylSubgroup (weylRefl_succ_mem_affineWeylSubgroup 2)
        (mem_affineRealRoots_affineCoxeter_zpow k (simpleRoot_succ_mem_affineRealRoots 1))
  · exact rootString_five_eq_orbit k ▸
      mem_affineRealRoots_of_mem_affineWeylSubgroup (weylRefl_succ_mem_affineWeylSubgroup 2)
        (mem_affineRealRoots_affineCoxeter_zpow k (simpleRoot_succ_mem_affineRealRoots 3))

private def decodePosAffRoot (d₀ d₁ d₂ r : ℤ) : Fin 6 × ℤ :=
  if d₀ = -1 ∧ d₁ = 0 ∧ d₂ = 0 then (if r % 2 = 0 then 2 else 0, r - 1)
  else if d₀ = 0 ∧ d₁ = 1 ∧ d₂ = -1 then (if r % 2 = 0 then 2 else 0, r)
  else if d₀ = 1 ∧ d₁ = -1 ∧ d₂ = 0 then (if r % 2 = 0 then 1 else 3, -r)
  else if d₀ = 0 ∧ d₁ = 0 ∧ d₂ = 1 then (if r % 2 = 0 then 3 else 1, -r)
  else if d₀ = 1 ∧ d₁ = 0 ∧ d₂ = -1 then (if r % 2 = 0 then 4 else 5, -r)
  else (if r % 2 = 0 then 5 else 4, -r)

private def decodeAffRoot (d₀ d₁ d₂ r : ℤ) : Bool × Fin 6 × ℤ :=
  if (d₀ = -1 ∧ d₁ = 0 ∧ d₂ = 0) ∨ (d₀ = 0 ∧ d₁ = 1 ∧ d₂ = -1) ∨
      (d₀ = 1 ∧ d₁ = -1 ∧ d₂ = 0) ∨ (d₀ = 0 ∧ d₁ = 0 ∧ d₂ = 1) ∨
      (d₀ = 1 ∧ d₁ = 0 ∧ d₂ = -1) ∨ (d₀ = 0 ∧ d₁ = 1 ∧ d₂ = 0) then
    (true, decodePosAffRoot d₀ d₁ d₂ r)
  else (false, decodePosAffRoot (-d₀) (-d₁) (-d₂) (-r))

private lemma zsmul_affRootVec (s r l m n : ℤ) :
    s • affRootVec r l m n = affRootVec (s * r) (s * l) (s * m) (s * n) := by
  ext c; fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, zsmul_eq_mul,
      affRootVec_apply, Int.cast_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> ring

private lemma neg_affRootVec (r l m n : ℤ) :
    -affRootVec r l m n = affRootVec (-r) (-l) (-m) (-n) := by
  simpa using zsmul_affRootVec (-1) r l m n

private lemma signed_rootString_affRootVec_decode (b : Bool) (j : Fin 6) (k : ℤ) :
    ∃ r l m n : ℤ,
      (if b then rootString j k else -rootString j k) = affRootVec r l m n ∧
      decodeAffRoot (l - r) (m - l) (n - m) r = (b, j, k) := by
  have hm0 (s : ℤ) : (s * 2) % 2 = 0 := by omega
  have hm1 (s : ℤ) : (1 + s * 2) % 2 = 1 := by omega
  have hm4 (s : ℤ) : (2 + s * 2) % 2 = 0 := by omega
  rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [show t + t = 2 * t by ring, rootString_even_eq_affRootVec]; cases b
    · fin_cases j <;> dsimp only [Bool.false_eq_true, reduceIte] <;> rw [neg_affRootVec] <;>
        refine ⟨_, _, _, _, rfl, ?_⟩ <;> ring_nf <;> simp [decodeAffRoot, decodePosAffRoot, hm0]
    · fin_cases j <;> dsimp only [reduceIte] <;> refine ⟨_, _, _, _, rfl, ?_⟩ <;>
        ring_nf <;> simp [decodeAffRoot, decodePosAffRoot, hm0, hm1]
  · rw [rootString_odd_eq_affRootVec]; cases b
    · fin_cases j <;> dsimp only [Bool.false_eq_true, reduceIte] <;> rw [neg_affRootVec] <;>
        refine ⟨_, _, _, _, rfl, ?_⟩ <;>
        ring_nf <;> simp [decodeAffRoot, decodePosAffRoot] <;> omega
    · fin_cases j <;> dsimp only [reduceIte] <;> refine ⟨_, _, _, _, rfl, ?_⟩ <;>
        ring_nf <;> simp [decodeAffRoot, decodePosAffRoot, hm1, hm4] <;> omega

private lemma signed_rootString_injective :
    Function.Injective (fun p : Bool × Fin 6 × ℤ ↦
      if p.1 then rootString p.2.1 p.2.2 else -rootString p.2.1 p.2.2) := by
  rintro ⟨b₁, j₁, k₁⟩ ⟨b₂, j₂, k₂⟩ h; dsimp only at h
  obtain ⟨r₁, l₁, m₁, n₁, hv₁, hd₁⟩ := signed_rootString_affRootVec_decode b₁ j₁ k₁
  obtain ⟨r₂, l₂, m₂, n₂, hv₂, hd₂⟩ := signed_rootString_affRootVec_decode b₂ j₂ k₂
  rw [hv₁, hv₂, affRootVec_inj] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact hd₁.symm.trans hd₂

/-- `rootString` is jointly injective in `(j, k) : Fin 6 × ℤ`. -/
theorem rootString_injective : Function.Injective (Function.uncurry rootString) := by
  rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h
  simpa using @signed_rootString_injective (true, j₁, k₁) (true, j₂, k₂) h

/-- No root string representative equals the negation of any root string representative. -/
theorem rootString_ne_neg_rootString (j₁ j₂ : Fin 6) (k₁ k₂ : ℤ) :
    rootString j₁ k₁ ≠ -rootString j₂ k₂ := by
  intro h; have hinj := @signed_rootString_injective (true, j₁, k₁) (false, j₂, k₂) h; simp at hinj

/-- Each root string `{rootString j k | k : ℤ}` is an infinite open string in `Fin 6 → ℝ`. -/
theorem infinite_range_rootString (j : Fin 6) : (Set.range (rootString j)).Infinite :=
  Set.infinite_range_of_injective fun k₁ k₂ h ↦ by
    simpa using @rootString_injective (j, k₁) (j, k₂) h

/-- The putative representative $\sigma^{-k}\sigma_2\sigma^k(\alpha_1)$ depends on $k$. -/
theorem conjugate_weylRefl_three_simpleRoot_two_ne :
    (affineCoxeter ^ (-(0 : ℤ))) (weylRefl 3 ((affineCoxeter ^ (0 : ℤ)) (simpleRoot 2))) ≠
      (affineCoxeter ^ (-(1 : ℤ))) (weylRefl 3 ((affineCoxeter ^ (1 : ℤ)) (simpleRoot 2))) := by
  rw [← rootString_four_eq_orbit 0, ← rootString_four_eq_orbit 1, neg_zero, zpow_zero, zpow_neg_one]
  intro h; have h1 := congrArg affineCoxeter h
  rw [show (1 : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)) (rootString 4 0) = rootString 4 0 from rfl,
    show affineCoxeter⁻¹ = affineCoxeter.symm from rfl, LinearEquiv.apply_symm_apply,
    show rootString 4 0 = affRootVec 0 1 1 0 by simpa using rootString_even_eq_affRootVec 4 0,
    show rootString 4 1 = affRootVec (-1) (-1) 0 0 by simpa using rootString_odd_eq_affRootVec 4 0,
    affineCoxeter_affRootVec, affRootVec_inj] at h1; omega

/-- The putative representative $\sigma^{-k}\sigma_2\sigma^k(\alpha_3)$ depends on $k$. -/
theorem conjugate_weylRefl_three_simpleRoot_four_ne :
    (affineCoxeter ^ (-(0 : ℤ))) (weylRefl 3 ((affineCoxeter ^ (0 : ℤ)) (simpleRoot 4))) ≠
      (affineCoxeter ^ (-(1 : ℤ))) (weylRefl 3 ((affineCoxeter ^ (1 : ℤ)) (simpleRoot 4))) := by
  rw [← rootString_five_eq_orbit 0, ← rootString_five_eq_orbit 1, neg_zero, zpow_zero, zpow_neg_one]
  intro h; have h1 := congrArg affineCoxeter h
  rw [show (1 : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)) (rootString 5 0) = rootString 5 0 from rfl,
    show affineCoxeter⁻¹ = affineCoxeter.symm from rfl, LinearEquiv.apply_symm_apply,
    show rootString 5 0 = affRootVec 0 0 1 1 by simpa using rootString_even_eq_affRootVec 5 0,
    show rootString 5 1 = affRootVec (-1) 0 0 (-1) by simpa using rootString_odd_eq_affRootVec 5 0,
    affineCoxeter_affRootVec, affRootVec_inj] at h1; omega

/-- $\gamma_4$ is not a single `affineCoxeter`-orbit of any fixed vector $v \in \mathbb{R}^6$. -/
theorem not_exists_orbit_rootString_four :
    ¬ ∃ v : Fin 6 → ℝ, ∀ k : ℤ, rootString 4 k = (affineCoxeter ^ k) v := by
  rintro ⟨v, hv⟩
  have hv1 : rootString 4 1 = affineCoxeter (rootString 4 0) := by
    rw [show rootString 4 0 = v by simpa using hv 0]; simpa using hv 1
  rw [show rootString 4 0 = affRootVec 0 1 1 0 by simpa using rootString_even_eq_affRootVec 4 0,
    show rootString 4 1 = affRootVec (-1) (-1) 0 0 by simpa using rootString_odd_eq_affRootVec 4 0,
    affineCoxeter_affRootVec, affRootVec_inj] at hv1; omega

/-- $\gamma_5$ is not a single `affineCoxeter`-orbit of any fixed vector $v \in \mathbb{R}^6$. -/
theorem not_exists_orbit_rootString_five :
    ¬ ∃ v : Fin 6 → ℝ, ∀ k : ℤ, rootString 5 k = (affineCoxeter ^ k) v := by
  rintro ⟨v, hv⟩
  have hv1 : rootString 5 1 = affineCoxeter (rootString 5 0) := by
    rw [show rootString 5 0 = v by simpa using hv 0]; simpa using hv 1
  rw [show rootString 5 0 = affRootVec 0 0 1 1 by simpa using rootString_even_eq_affRootVec 5 0,
    show rootString 5 1 = affRootVec (-1) 0 0 (-1) by simpa using rootString_odd_eq_affRootVec 5 0,
    affineCoxeter_affRootVec, affRootVec_inj] at hv1; omega

/-! ### Section 5: Affine Generator Action Table, Worked Chain, and Root-Space Bijections -/

/-- Sign unit $\pm 1 \in \mathbb{Z}^\times$ in the $48$-entry affine reflection table for
`weylRefl i.succ (rootString j (2 * k))` (`odd = false`) and `2 * k + 1` (`odd = true`). -/
def table1Sign (i : Fin 4) (j : Fin 6) (odd : Bool) : ℤˣ :=
  match j with
  | 0 => if odd then ![1, 1, -1, 1] i else ![-1, -1, 1, -1] i
  | 1 => if odd then ![-1, 1, 1, -1] i else ![-1, -1, 1, 1] i
  | 2 => if odd then ![-1, -1, 1, -1] i else ![1, 1, -1, 1] i
  | 3 => if odd then ![-1, -1, 1, 1] i else ![-1, 1, 1, -1] i
  | 4 => if odd then ![-1, -1, 1, 1] i else ![-1, 1, 1, -1] i
  | 5 => if odd then ![-1, 1, 1, -1] i else ![-1, -1, 1, 1] i
/-- Definitional unfolding of `table1Sign`. -/
theorem table1Sign_def (i : Fin 4) (j : Fin 6) (odd : Bool) : table1Sign i j odd =
    match j with
    | 0 => if odd then ![1, 1, -1, 1] i else ![-1, -1, 1, -1] i
    | 1 => if odd then ![-1, 1, 1, -1] i else ![-1, -1, 1, 1] i
    | 2 => if odd then ![-1, -1, 1, -1] i else ![1, 1, -1, 1] i
    | 3 => if odd then ![-1, -1, 1, 1] i else ![-1, 1, 1, -1] i
    | 4 => if odd then ![-1, -1, 1, 1] i else ![-1, 1, 1, -1] i
    | 5 => if odd then ![-1, 1, 1, -1] i else ![-1, -1, 1, 1] i := rfl

/-- Target root-string index $j' \in \mathrm{Fin}\;6$ in the $48$-entry affine reflection table. -/
def table1Idx (i : Fin 4) (j : Fin 6) (odd : Bool) : Fin 6 :=
  match j with
  | 0 => if odd then ![0, 5, 0, 4] i else ![0, 4, 0, 5] i
  | 1 => ![4, 1, 4, 1] i
  | 2 => if odd then ![2, 5, 2, 4] i else ![2, 4, 2, 5] i
  | 3 => ![5, 3, 5, 3] i
  | 4 => if odd then ![1, 0, 1, 0] i else ![1, 2, 1, 2] i
  | 5 => if odd then ![3, 0, 3, 0] i else ![3, 2, 3, 2] i
/-- Definitional unfolding of `table1Idx`. -/
theorem table1Idx_def (i : Fin 4) (j : Fin 6) (odd : Bool) : table1Idx i j odd =
    match j with
    | 0 => if odd then ![0, 5, 0, 4] i else ![0, 4, 0, 5] i
    | 1 => ![4, 1, 4, 1] i
    | 2 => if odd then ![2, 5, 2, 4] i else ![2, 4, 2, 5] i
    | 3 => ![5, 3, 5, 3] i
    | 4 => if odd then ![1, 0, 1, 0] i else ![1, 2, 1, 2] i
    | 5 => if odd then ![3, 0, 3, 0] i else ![3, 2, 3, 2] i := rfl

/-- Target integer argument $n'(k) \in \mathbb{Z}$ in the $48$-entry affine reflection table. -/
def table1Arg (i : Fin 4) (j : Fin 6) (odd : Bool) (k : ℤ) : ℤ :=
  match j with
  | 0 => if odd then ![2 * k + 1, -2 * k - 1, -2 * k - 1, -2 * k - 1] i
         else ![-2 * k, 2 * k + 1, 2 * k, 2 * k + 1] i
  | 1 => if odd then ![-2 * k, 2 * k + 1, 2 * k + 1, -2 * k - 1] i
         else ![-2 * k + 1, -2 * k, 2 * k, 2 * k] i
  | 2 => if odd then ![-2 * k - 1, 2 * k + 2, 2 * k + 1, 2 * k + 2] i
         else ![2 * k, -2 * k, -2 * k, -2 * k] i
  | 3 => if odd then ![-2 * k, -2 * k - 1, 2 * k + 1, 2 * k + 1] i
         else ![-2 * k + 1, 2 * k, 2 * k, -2 * k] i
  | 4 => if odd then ![-2 * k, 2 * k, 2 * k + 1, -2 * k - 1] i
         else ![-2 * k + 1, -2 * k, 2 * k, 2 * k - 1] i
  | 5 => if odd then ![-2 * k, -2 * k - 1, 2 * k + 1, 2 * k] i
         else ![-2 * k + 1, 2 * k - 1, 2 * k, -2 * k] i
/-- Definitional unfolding of `table1Arg`. -/
theorem table1Arg_def (i : Fin 4) (j : Fin 6) (odd : Bool) (k : ℤ) : table1Arg i j odd k =
    match j with
    | 0 => if odd then ![2 * k + 1, -2 * k - 1, -2 * k - 1, -2 * k - 1] i
           else ![-2 * k, 2 * k + 1, 2 * k, 2 * k + 1] i
    | 1 => if odd then ![-2 * k, 2 * k + 1, 2 * k + 1, -2 * k - 1] i
           else ![-2 * k + 1, -2 * k, 2 * k, 2 * k] i
    | 2 => if odd then ![-2 * k - 1, 2 * k + 2, 2 * k + 1, 2 * k + 2] i
           else ![2 * k, -2 * k, -2 * k, -2 * k] i
    | 3 => if odd then ![-2 * k, -2 * k - 1, 2 * k + 1, 2 * k + 1] i
           else ![-2 * k + 1, 2 * k, 2 * k, -2 * k] i
    | 4 => if odd then ![-2 * k, 2 * k, 2 * k + 1, -2 * k - 1] i
           else ![-2 * k + 1, -2 * k, 2 * k, 2 * k - 1] i
    | 5 => if odd then ![-2 * k, -2 * k - 1, 2 * k + 1, 2 * k] i
           else ![-2 * k + 1, 2 * k - 1, 2 * k, -2 * k] i := rfl

/-- Complete even-parity rows ($24$ entries) of the affine Weyl reflection action table for
`weylRefl i.succ (rootString j (2 * k))` over all $i \in \mathrm{Fin}\;4$, $j \in \mathrm{Fin}\;6$,
and $k \in \mathbb{Z}$. -/
theorem weylRefl_succ_rootString_two_mul (i : Fin 4) (j : Fin 6) (k : ℤ) :
    weylRefl i.succ (rootString j (2 * k)) =
      (table1Sign i j false : ℤ) •
        rootString (table1Idx i j false) (table1Arg i j false k) := by
  rw [rootString_even_eq_affRootVec]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, show (2 : Fin 4).succ = 3 from rfl,
      show (3 : Fin 4).succ = 4 from rfl, table1Sign_def, table1Idx_def, table1Arg_def,
      Bool.false_eq_true, reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      weylRefl_one_affRootVec, weylRefl_two_affRootVec, weylRefl_three_affRootVec,
      weylRefl_four_affRootVec] <;>
    (try rw [show -2 * k + 1 = 2 * (-k) + 1 by ring]) <;>
    (try rw [show 2 * k - 1 = 2 * (k - 1) + 1 by ring]) <;>
    (try rw [show -2 * k = 2 * (-k) by ring]) <;>
    (try rw [rootString_even_eq_affRootVec]) <;>
    (try rw [rootString_odd_eq_affRootVec]) <;>
    simp only [zsmul_affRootVec, affRootVec_inj, Units.val_one, Units.val_neg] <;> omega

/-- Complete odd-parity rows ($24$ entries) of the affine Weyl reflection action table for
`weylRefl i.succ (rootString j (2 * k + 1))` over all $i \in \mathrm{Fin}\;4$,
$j \in \mathrm{Fin}\;6$, and $k \in \mathbb{Z}$. -/
theorem weylRefl_succ_rootString_two_mul_add_one (i : Fin 4) (j : Fin 6) (k : ℤ) :
    weylRefl i.succ (rootString j (2 * k + 1)) =
      (table1Sign i j true : ℤ) •
        rootString (table1Idx i j true) (table1Arg i j true k) := by
  rw [rootString_odd_eq_affRootVec]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, show (2 : Fin 4).succ = 3 from rfl,
      show (3 : Fin 4).succ = 4 from rfl, table1Sign_def, table1Idx_def, table1Arg_def,
      reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      weylRefl_one_affRootVec, weylRefl_two_affRootVec, weylRefl_three_affRootVec,
      weylRefl_four_affRootVec] <;>
    (try rw [show -2 * k - 1 = 2 * (-k - 1) + 1 by ring]) <;>
    (try rw [show 2 * k + 2 = 2 * (k + 1) by ring]) <;>
    (try rw [show -2 * k = 2 * (-k) by ring]) <;>
    (try rw [rootString_even_eq_affRootVec]) <;>
    (try rw [rootString_odd_eq_affRootVec]) <;>
    simp only [zsmul_affRootVec, affRootVec_inj, Units.val_one, Units.val_neg] <;> omega

/-- Every affine simple reflection `weylRefl i.succ` maps every root string element
`rootString j n` to a signed root string element `(s : ℤ) • rootString j' n'`. -/
theorem exists_signed_rootString_weylRefl_succ (i : Fin 4) (j : Fin 6) (n : ℤ) :
    ∃ (s : ℤˣ) (j' : Fin 6) (n' : ℤ),
      weylRefl i.succ (rootString j n) = (s : ℤ) • rootString j' n' := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨table1Sign i j false, table1Idx i j false, table1Arg i j false k,
      by simpa [two_mul] using weylRefl_succ_rootString_two_mul i j k⟩
  · exact ⟨table1Sign i j true, table1Idx i j true, table1Arg i j true k,
      weylRefl_succ_rootString_two_mul_add_one i j k⟩

/-- First step of the worked Coxeter reflection chain: $\sigma_3[\gamma_2(2k)] = \gamma_5(-2k)$. -/
theorem weylRefl_four_rootString_two_even (k : ℤ) :
    weylRefl 4 (rootString 2 (2 * k)) = rootString 5 (-2 * k) := by
  simpa [table1Sign_def, table1Idx_def, table1Arg_def] using
    weylRefl_succ_rootString_two_mul 3 2 k

/-- Second step of the worked Coxeter chain: $\sigma_1[\gamma_5(-2k)] = -\gamma_2(-2k - 1)$. -/
theorem weylRefl_two_rootString_five_neg_even (k : ℤ) :
    weylRefl 2 (rootString 5 (-2 * k)) = -rootString 2 (-2 * k - 1) := by
  simpa [table1Sign_def, table1Idx_def, table1Arg_def, show 2 * (-k) = -2 * k by ring] using
    weylRefl_succ_rootString_two_mul 1 5 (-k)

/-- Third step of the worked Coxeter chain: $\sigma_0[-\gamma_2(-2k - 1)] = \gamma_2(2k + 1)$. -/
theorem weylRefl_one_neg_rootString_two_neg_odd (k : ℤ) :
    weylRefl 1 (-rootString 2 (-2 * k - 1)) = rootString 2 (2 * k + 1) := by
  rw [map_neg, show -2 * k - 1 = 2 * (-k - 1) + 1 by ring,
    show (1 : Fin 5) = (0 : Fin 4).succ from rfl,
    weylRefl_succ_rootString_two_mul_add_one 0 2 (-k - 1)]
  simp only [table1Sign_def, table1Idx_def, table1Arg_def, reduceIte, Matrix.cons_val_zero,
    Units.val_neg, Units.val_one, neg_one_zsmul, neg_neg]
  congr 1; ring

/-- Fourth step of the worked Coxeter chain: $\sigma_2[\gamma_2(2k + 1)] = \gamma_2(2k + 1)$. -/
theorem weylRefl_three_rootString_two_odd (k : ℤ) :
    weylRefl 3 (rootString 2 (2 * k + 1)) = rootString 2 (2 * k + 1) := by
  simpa [table1Sign_def, table1Idx_def, table1Arg_def] using
    weylRefl_succ_rootString_two_mul_add_one 2 2 k

/-- Full worked Coxeter chain identity $\sigma[\gamma_2(2k)] = \gamma_2(2k + 1)$. -/
theorem affineCoxeter_rootString_two_even (k : ℤ) :
    affineCoxeter (rootString 2 (2 * k)) = rootString 2 (2 * k + 1) := by
  rw [affineCoxeter_apply, weylRefl_four_rootString_two_even, weylRefl_two_rootString_five_neg_even,
    weylRefl_one_neg_rootString_two_neg_odd, weylRefl_three_rootString_two_odd]

/-- Set $\Delta = \{\pm \gamma_j(k) \mid j \in \mathrm{Fin}\;6,\; k \in \mathbb{Z}\}$ of all signed
root string representatives in `Fin 6 → ℝ`. -/
def signedRootStringSet : Set (Fin 6 → ℝ) :=
  {v | ∃ (b : Bool) (j : Fin 6) (k : ℤ), v = (if b then (1 : ℝ) else -1) • rootString j k}
/-- Definitional unfolding of `signedRootStringSet`. -/
theorem signedRootStringSet_def : signedRootStringSet =
    {v | ∃ (b : Bool) (j : Fin 6) (k : ℤ),
      v = (if b then (1 : ℝ) else -1) • rootString j k} := rfl

private lemma mem_signedRootStringSet_iff_ite (v : Fin 6 → ℝ) :
    v ∈ signedRootStringSet ↔
      ∃ (b : Bool) (j : Fin 6) (k : ℤ), v = if b then rootString j k else -rootString j k := by
  rw [signedRootStringSet_def, Set.mem_ofPred]
  exact ⟨fun ⟨b, j, k, h⟩ ↦ ⟨b, j, k, by cases b <;> simpa using h⟩,
    fun ⟨b, j, k, h⟩ ↦ ⟨b, j, k, by cases b <;> simpa using h⟩⟩

private lemma sq_le_two_cases {x : ℤ} (hx : x ^ 2 ≤ 2) : x = -1 ∨ x = 0 ∨ x = 1 := by
  have h1 : -1 ≤ x := by nlinarith
  have h2 : x ≤ 1 := by nlinarith
  omega

private lemma affRoot_twelve_cases {r l m n : ℤ} (h : affRootVec r l m n ∈ affineRealRoots) :
    (l - r, m - l, n - m) ∈
      ([(-1, 0, 0), (1, 0, 0), (0, 1, -1), (0, -1, 1), (1, -1, 0), (-1, 1, 0),
        (0, 0, 1), (0, 0, -1), (1, 0, -1), (-1, 0, 1), (0, 1, 0), (0, -1, 0)] :
        List (ℤ × ℤ × ℤ)) := by
  have hq : diophantineQuad 0 r l m n = 1 := (affRootVec_mem_affineRealRoots_iff r l m n).mp h
  set d₀ : ℤ := l - r; set d₁ : ℤ := m - l; set d₂ : ℤ := n - m
  have hsq : d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2 + (-(d₀ + d₁ + d₂)) ^ 2 = 2 := by
    dsimp only [d₀, d₁, d₂]; rw [diophantineQuad_def] at hq; linear_combination 2 * hq
  have hd0 := sq_le_two_cases (x := d₀)
    (by nlinarith [sq_nonneg d₁, sq_nonneg d₂, sq_nonneg (-(d₀ + d₁ + d₂))])
  have hd1 := sq_le_two_cases (x := d₁)
    (by nlinarith [sq_nonneg d₀, sq_nonneg d₂, sq_nonneg (-(d₀ + d₁ + d₂))])
  have hd2 := sq_le_two_cases (x := d₂)
    (by nlinarith [sq_nonneg d₀, sq_nonneg d₁, sq_nonneg (-(d₀ + d₁ + d₂))])
  rcases hd0 with h0 | h0 | h0 <;> rcases hd1 with h1 | h1 | h1 <;>
    rcases hd2 with h2 | h2 | h2 <;> rw [h0, h1, h2] at hsq ⊢ <;> norm_num at hsq <;> decide

private lemma exists_signed_rootString_of_mem_affineRealRoots {α : Fin 6 → ℝ}
    (hα : α ∈ affineRealRoots) :
    ∃ (b : Bool) (j : Fin 6) (k : ℤ), α = if b then rootString j k else -rootString j k := by
  obtain ⟨⟨r, l, m, n, rfl⟩, hnorm⟩ := hα
  have hcases := affRoot_twelve_cases ⟨⟨r, l, m, n, rfl⟩, hnorm⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hcases
  have mkT (j : Fin 6) (k : ℤ) (hk : affRootVec r l m n = rootString j k) :
      ∃ (b' : Bool) (j' : Fin 6) (k' : ℤ),
        affRootVec r l m n = if b' then rootString j' k' else -rootString j' k' := ⟨true, j, k, hk⟩
  have mkF (j : Fin 6) (k : ℤ) (hk : affRootVec r l m n = -rootString j k) :
      ∃ (b' : Bool) (j' : Fin 6) (k' : ℤ),
        affRootVec r l m n = if b' then rootString j' k' else -rootString j' k' := ⟨false, j, k, hk⟩
  let hE := rootString_even_eq_affRootVec
  let hO := rootString_odd_eq_affRootVec
  rcases Int.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h
    · exact mkT 2 (2 * (t - 1) + 1) (by rw [hO]; dsimp; rw [affRootVec_inj]; omega)
    · exact mkF 2 (2 * (-t - 1) + 1) (by rw [hO]; dsimp; rw [neg_affRootVec, affRootVec_inj]; omega)
    · exact mkT 2 (2 * t) (by rw [hE]; dsimp; rw [affRootVec_inj]; omega)
    · exact mkF 2 (2 * (-t)) (by rw [hE]; dsimp; rw [neg_affRootVec, affRootVec_inj]; omega)
    · exact mkT 1 (2 * (-t)) (by rw [hE]; dsimp; rw [affRootVec_inj]; omega)
    · exact mkF 1 (2 * t) (by rw [hE]; dsimp; rw [neg_affRootVec, affRootVec_inj]; omega)
    · exact mkT 3 (2 * (-t)) (by rw [hE]; dsimp; rw [affRootVec_inj]; omega)
    · exact mkF 3 (2 * t) (by rw [hE]; dsimp; rw [neg_affRootVec, affRootVec_inj]; omega)
    · exact mkT 4 (2 * (-t)) (by rw [hE]; dsimp; rw [affRootVec_inj]; omega)
    · exact mkF 4 (2 * t) (by rw [hE]; dsimp; rw [neg_affRootVec, affRootVec_inj]; omega)
    · exact mkT 5 (2 * (-t)) (by rw [hE]; dsimp; rw [affRootVec_inj]; omega)
    · exact mkF 5 (2 * t) (by rw [hE]; dsimp; rw [neg_affRootVec, affRootVec_inj]; omega)
  · rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h
    · exact mkT 0 (2 * t) (by rw [hE]; dsimp; rw [affRootVec_inj]; omega)
    · exact mkF 0 (2 * (-t - 1)) (by rw [hE]; dsimp; rw [neg_affRootVec, affRootVec_inj]; omega)
    · exact mkT 0 (2 * t + 1) (by rw [hO]; dsimp; rw [affRootVec_inj]; omega)
    · exact mkF 0 (2 * (-t - 1) + 1) (by rw [hO]; dsimp; rw [neg_affRootVec, affRootVec_inj]; omega)
    · exact mkT 3 (2 * (-t - 1) + 1) (by rw [hO]; dsimp; rw [affRootVec_inj]; omega)
    · exact mkF 3 (2 * t + 1) (by rw [hO]; dsimp; rw [neg_affRootVec, affRootVec_inj]; omega)
    · exact mkT 1 (2 * (-t - 1) + 1) (by rw [hO]; dsimp; rw [affRootVec_inj]; omega)
    · exact mkF 1 (2 * t + 1) (by rw [hO]; dsimp; rw [neg_affRootVec, affRootVec_inj]; omega)
    · exact mkT 5 (2 * (-t - 1) + 1) (by rw [hO]; dsimp; rw [affRootVec_inj]; omega)
    · exact mkF 5 (2 * t + 1) (by rw [hO]; dsimp; rw [neg_affRootVec, affRootVec_inj]; omega)
    · exact mkT 4 (2 * (-t - 1) + 1) (by rw [hO]; dsimp; rw [affRootVec_inj]; omega)
    · exact mkF 4 (2 * t + 1) (by rw [hO]; dsimp; rw [neg_affRootVec, affRootVec_inj]; omega)

/-- `affineRealRoots` is closed under negation. -/
theorem neg_mem_affineRealRoots {α : Fin 6 → ℝ} (hα : α ∈ affineRealRoots) :
    -α ∈ affineRealRoots := by
  obtain ⟨⟨r, l, m, n, rfl⟩, hnorm⟩ := hα
  refine ⟨⟨-r, -l, -m, -n, neg_affRootVec r l m n⟩, ?_⟩
  rw [lorentzForm_apply] at hnorm ⊢
  simp only [Pi.neg_apply]; linarith

/-- The signed root string set $\Delta = \{\pm \gamma_j(k)\}$ equals the entire affine real root
set `affineRealRoots`. -/
theorem signedRootStringSet_eq_affineRealRoots : signedRootStringSet = affineRealRoots := by
  ext α; rw [mem_signedRootStringSet_iff_ite]
  refine ⟨fun ⟨b, j, k, h⟩ ↦ ?_, exists_signed_rootString_of_mem_affineRealRoots⟩
  subst h; cases b
  · exact neg_mem_affineRealRoots (rootString_mem_affineRealRoots j k)
  · exact rootString_mem_affineRealRoots j k

/-- Invariance $\sigma_i(\Delta) = \Delta$ of `signedRootStringSet` under every
affine Weyl generator `weylRefl i.succ` (`i : Fin 4`). -/
theorem image_weylRefl_succ_signedRootStringSet (i : Fin 4) :
    weylRefl i.succ '' signedRootStringSet = signedRootStringSet := by
  have hmaps : ∀ v ∈ signedRootStringSet, weylRefl i.succ v ∈ signedRootStringSet := by
    intro v hv; rw [mem_signedRootStringSet_iff_ite] at hv ⊢
    obtain ⟨b, j, k, rfl⟩ := hv
    obtain ⟨s, j', n', hs⟩ := exists_signed_rootString_weylRefl_succ i j k
    rcases Int.units_eq_one_or s with hs1 | hs1 <;> cases b
    · exact ⟨false, j', n', by simp [hs, hs1]⟩
    · exact ⟨true, j', n', by simp [hs, hs1]⟩
    · exact ⟨true, j', n', by simp [hs, hs1]⟩
    · exact ⟨false, j', n', by simp [hs, hs1]⟩
  ext v; refine ⟨fun ⟨w, hw, hwv⟩ ↦ hwv ▸ hmaps w hw, fun hv ↦ ?_⟩
  exact ⟨weylRefl i.succ v, hmaps v hv, weylRefl_apply_weylRefl i.succ v⟩

/-- Invariance `weylRefl i.succ '' affineRealRoots = affineRealRoots` under every affine Weyl
generator `weylRefl i.succ` (`i : Fin 4`). -/
theorem image_weylRefl_succ_affineRealRoots (i : Fin 4) :
    weylRefl i.succ '' affineRealRoots = affineRealRoots := by
  rw [← signedRootStringSet_eq_affineRealRoots, image_weylRefl_succ_signedRootStringSet]

/-- Underlying signed root-string map `Bool × Fin 6 × ℤ → affineRealRoots`. -/
def signedRootStringFun (p : Bool × Fin 6 × ℤ) : affineRealRoots :=
  ⟨if p.1 then rootString p.2.1 p.2.2 else -rootString p.2.1 p.2.2, by
    cases p.1
    · exact neg_mem_affineRealRoots (rootString_mem_affineRealRoots p.2.1 p.2.2)
    · exact rootString_mem_affineRealRoots p.2.1 p.2.2⟩

/-- `signedRootStringFun` is bijective onto `affineRealRoots`. -/
theorem signedRootStringFun_bijective : Function.Bijective signedRootStringFun := by
  refine ⟨fun p₁ p₂ h ↦ signed_rootString_injective (congrArg Subtype.val h), fun ⟨α, hα⟩ ↦ ?_⟩
  obtain ⟨b, j, k, rfl⟩ := exists_signed_rootString_of_mem_affineRealRoots hα
  exact ⟨(b, j, k), rfl⟩

/-- Bundled bijection `Bool × Fin 6 × ℤ ≃ affineRealRoots` sending `(b, j, k)` to `rootString j k`
when `b = true` and `-rootString j k` when `b = false`. -/
noncomputable def signedRootStringEquiv : Bool × Fin 6 × ℤ ≃ affineRealRoots :=
  Equiv.ofBijective signedRootStringFun signedRootStringFun_bijective
/-- Definitional unfolding of `signedRootStringEquiv`. -/
theorem signedRootStringEquiv_def :
    signedRootStringEquiv = Equiv.ofBijective signedRootStringFun signedRootStringFun_bijective :=
  rfl

/-- Ambient-vector evaluation of `signedRootStringEquiv`. -/
@[simp] theorem coe_signedRootStringEquiv_apply (b : Bool) (j : Fin 6) (k : ℤ) :
    (signedRootStringEquiv (b, j, k) : Fin 6 → ℝ) =
      if b then rootString j k else -rootString j k := by
  rw [signedRootStringEquiv_def, Equiv.ofBijective_apply]; rfl

/-- Set of positive affine real roots in `Fin 6 → ℝ`: norm-squared-$2$ integer combinations
`affRootVec r l m n` with nonnegative coordinates `0 ≤ r, l, m, n`. -/
def affinePosRealRoots : Set (Fin 6 → ℝ) :=
  {α | (∃ r l m n : ℤ, 0 ≤ r ∧ 0 ≤ l ∧ 0 ≤ m ∧ 0 ≤ n ∧ α = affRootVec r l m n) ∧
    lorentzForm α α = 2}
/-- Definitional unfolding of `affinePosRealRoots`. -/
theorem affinePosRealRoots_def : affinePosRealRoots =
    {α | (∃ r l m n : ℤ, 0 ≤ r ∧ 0 ≤ l ∧ 0 ≤ m ∧ 0 ≤ n ∧ α = affRootVec r l m n) ∧
      lorentzForm α α = 2} := rfl

/-- Membership characterization for `affinePosRealRoots`. -/
@[simp, grind =] theorem mem_affinePosRealRoots (α : Fin 6 → ℝ) :
    α ∈ affinePosRealRoots ↔
      (∃ r l m n : ℤ, 0 ≤ r ∧ 0 ≤ l ∧ 0 ≤ m ∧ 0 ≤ n ∧ α = affRootVec r l m n) ∧
        lorentzForm α α = 2 := Iff.rfl

/-- Every positive affine real root belongs to `affineRealRoots`. -/
theorem affinePosRealRoots_subset_affineRealRoots : affinePosRealRoots ⊆ affineRealRoots := by
  rintro α ⟨⟨r, l, m, n, _, _, _, _, rfl⟩, hnorm⟩; exact ⟨⟨r, l, m, n, rfl⟩, hnorm⟩

private lemma affRootVec_mem_affinePosRealRoots_iff (r l m n : ℤ) :
    affRootVec r l m n ∈ affinePosRealRoots ↔
      affRootVec r l m n ∈ affineRealRoots ∧ 0 ≤ r ∧ 0 ≤ l ∧ 0 ≤ m ∧ 0 ≤ n := by
  refine ⟨fun ⟨⟨r', l', m', n', hr, hl, hm, hn, heq⟩, hnorm⟩ ↦ ?_,
    fun ⟨⟨_, hnorm⟩, hr, hl, hm, hn⟩ ↦ ⟨⟨r, l, m, n, hr, hl, hm, hn, rfl⟩, hnorm⟩⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := affRootVec_inj.mp heq
  exact ⟨⟨⟨_, _, _, _, rfl⟩, hnorm⟩, hr, hl, hm, hn⟩

/-- Strict positive/negative root dichotomy: for every `α ∈ affineRealRoots`, either
`α ∈ affinePosRealRoots` and `-α ∉ affinePosRealRoots`, or `-α ∈ affinePosRealRoots` and
`α ∉ affinePosRealRoots`. -/
theorem mem_affinePosRealRoots_xor_neg_mem :
    ∀ α ∈ affineRealRoots,
      (α ∈ affinePosRealRoots ∧ -α ∉ affinePosRealRoots) ∨
        (-α ∈ affinePosRealRoots ∧ α ∉ affinePosRealRoots) := by
  intro α hα
  have hneg : -α ∈ affineRealRoots := neg_mem_affineRealRoots hα
  obtain ⟨⟨r, l, m, n, rfl⟩, hnorm⟩ := hα
  have hmem : affRootVec r l m n ∈ affineRealRoots := ⟨⟨r, l, m, n, rfl⟩, hnorm⟩
  rw [neg_affRootVec] at hneg ⊢
  rw [affRootVec_mem_affinePosRealRoots_iff, affRootVec_mem_affinePosRealRoots_iff]
  have hcases := affRoot_twelve_cases hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hcases
  have hsign : (0 ≤ r ∧ 0 ≤ l ∧ 0 ≤ m ∧ 0 ≤ n ∧ ¬(0 ≤ -r ∧ 0 ≤ -l ∧ 0 ≤ -m ∧ 0 ≤ -n)) ∨
      (0 ≤ -r ∧ 0 ≤ -l ∧ 0 ≤ -m ∧ 0 ≤ -n ∧ ¬(0 ≤ r ∧ 0 ≤ l ∧ 0 ≤ m ∧ 0 ≤ n)) := by
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  rcases hsign with ⟨hr, hl, hm, hn, hnot⟩ | ⟨hr, hl, hm, hn, hnot⟩
  · exact Or.inl ⟨⟨hmem, hr, hl, hm, hn⟩, fun ⟨_, hr', hl', hm', hn'⟩ ↦ hnot ⟨hr', hl', hm', hn'⟩⟩
  · exact Or.inr ⟨⟨hneg, hr, hl, hm, hn⟩, fun ⟨_, hr', hl', hm', hn'⟩ ↦ hnot ⟨hr', hl', hm', hn'⟩⟩

/-- Underlying positive root-string map `Fin 6 × ℤ → affinePosRealRoots`. -/
noncomputable def posRootStringFun (p : Fin 6 × ℤ) : affinePosRealRoots := by
  classical
  exact if h : rootString p.1 p.2 ∈ affinePosRealRoots then ⟨rootString p.1 p.2, h⟩
  else ⟨-rootString p.1 p.2,
    ((mem_affinePosRealRoots_xor_neg_mem _ (rootString_mem_affineRealRoots p.1 p.2)).resolve_left
      fun h' ↦ h h'.1).1⟩

/-- `posRootStringFun` is bijective onto `affinePosRealRoots`. -/
theorem posRootStringFun_bijective : Function.Bijective posRootStringFun := by
  classical
  refine ⟨fun p₁ p₂ h ↦ ?_, fun ⟨α, hα⟩ ↦ ?_⟩
  · have hval : (posRootStringFun p₁ : Fin 6 → ℝ) = posRootStringFun p₂ := congrArg Subtype.val h
    dsimp only [posRootStringFun] at hval; split_ifs at hval
    · exact rootString_injective hval
    · exact (rootString_ne_neg_rootString _ _ _ _ hval).elim
    · exact (rootString_ne_neg_rootString _ _ _ _ hval.symm).elim
    · exact rootString_injective (neg_inj.mp hval)
  · obtain ⟨b, j, k, rfl⟩ :=
      exists_signed_rootString_of_mem_affineRealRoots (affinePosRealRoots_subset_affineRealRoots hα)
    cases b
    · change (-rootString j k) ∈ affinePosRealRoots at hα
      refine ⟨(j, k), Subtype.ext ?_⟩
      change (posRootStringFun (j, k) : Fin 6 → ℝ) = -rootString j k
      dsimp only [posRootStringFun]; split_ifs with hpos
      · rcases mem_affinePosRealRoots_xor_neg_mem _ (rootString_mem_affineRealRoots j k) with
          ⟨_, hn⟩ | ⟨_, hn⟩
        · exact (hn hα).elim
        · exact (hn hpos).elim
      · rfl
    · change rootString j k ∈ affinePosRealRoots at hα
      refine ⟨(j, k), Subtype.ext ?_⟩
      change (posRootStringFun (j, k) : Fin 6 → ℝ) = rootString j k
      dsimp only [posRootStringFun]; split_ifs; rfl

/-- Bundled bijection `Fin 6 × ℤ ≃ affinePosRealRoots` selecting for each `(j, k)` the unique
positive root in `{rootString j k, -rootString j k}`. -/
noncomputable def posRootStringEquiv : Fin 6 × ℤ ≃ affinePosRealRoots :=
  Equiv.ofBijective posRootStringFun posRootStringFun_bijective
/-- Definitional unfolding of `posRootStringEquiv`. -/
theorem posRootStringEquiv_def :
    posRootStringEquiv = Equiv.ofBijective posRootStringFun posRootStringFun_bijective := rfl

/-- Each `(posRootStringEquiv p : Fin 6 → ℝ)` is `rootString p.1 p.2` or `-rootString p.1 p.2`. -/
theorem coe_posRootStringEquiv_eq_or_neg (p : Fin 6 × ℤ) :
    (posRootStringEquiv p : Fin 6 → ℝ) = rootString p.1 p.2 ∨
      (posRootStringEquiv p : Fin 6 → ℝ) = -rootString p.1 p.2 := by
  classical
  rw [posRootStringEquiv_def, Equiv.ofBijective_apply]; dsimp only [posRootStringFun]
  split_ifs <;> simp

/-- Squared Lorentzian pairing with `posRootStringEquiv p` agrees with `rootString p.1 p.2`. -/
theorem lorentzForm_posRootStringEquiv_sq (p : Fin 6 × ℤ) (q : Fin 6 → ℝ) :
    lorentzForm (posRootStringEquiv p : Fin 6 → ℝ) q ^ 2 =
      lorentzForm (rootString p.1 p.2) q ^ 2 := by
  rcases coe_posRootStringEquiv_eq_or_neg p with h | h
  · rw [h]
  · rw [h, lorentzForm_apply, lorentzForm_apply]; simp only [Pi.neg_apply]; ring

/-- Positive-branch evaluation of `posRootStringEquiv (j, k)` when
`rootString j k ∈ affinePosRealRoots`. -/
theorem coe_posRootStringEquiv_eq_of_mem {j : Fin 6} {k : ℤ}
    (h : rootString j k ∈ affinePosRealRoots) :
    (posRootStringEquiv (j, k) : Fin 6 → ℝ) = rootString j k := by
  classical
  rw [posRootStringEquiv_def, Equiv.ofBijective_apply]
  dsimp only [posRootStringFun]
  split_ifs; rfl

/-- Negated-branch evaluation of `posRootStringEquiv (j, k)` when
`rootString j k ∉ affinePosRealRoots`. -/
theorem coe_posRootStringEquiv_eq_neg_of_notMem {j : Fin 6} {k : ℤ}
    (h : rootString j k ∉ affinePosRealRoots) :
    (posRootStringEquiv (j, k) : Fin 6 → ℝ) = -rootString j k := by
  classical
  rw [posRootStringEquiv_def, Equiv.ofBijective_apply]
  dsimp only [posRootStringFun]
  split_ifs; rfl

end Papers.arxiv_2509_01738
