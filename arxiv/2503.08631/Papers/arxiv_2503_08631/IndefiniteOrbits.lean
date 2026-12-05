module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Wolfdieter Lang, "On Positive Integer Descartes-Steiner Curvature Quintuplets",
   arXiv:2503.08631 (v1), https://arxiv.org/abs/2503.08631. Original paper copyright (c) 2025
   Wolfdieter Lang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2503_08631.CongruenceRoots
public import Papers.arxiv_2503_08631.IndefiniteForms
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Indefinite Representative Parallel Forms, Orbits, and Fundamental Solutions

This module formalizes Lemma 7, Equation (39), Example 6, Section 4A (Lemma 18 and Corollary 5),
and the general orbit structure of Conjugate Family Pairs I and II (Lemmata 11–14, Corollary 3,
and Examples 5 and 9) for the generalized Pell equation $X^2 - 2 Y^2 = -a$ ($a \ge 1$) from
Wolfdieter Lang, *On Positive Integer Descartes-Steiner Curvature Quintuplets*
(`arXiv:2503.08631v1`), under standard Lean axioms.

## Main declarations

* `indefRpaf`, `indefRpafs`, `indefRpapfs`, `indefRpapfs_two_neg_eq_image`:
  representative parallel forms $[k, 2 j, (j^2 - D) / k]$ (`rpaf`s and primitive `rpapf`s), and
  exact bijection with `sqCongruenceRoots 2 a` for $D = 2$, $k = -a$.
* `eq39Vector`, `eq39Vector_coprime`, `eq39Vector_eval_eq`, `eq39Vector_two_eq_matrixAutoPrimeSL`:
  Equation (39) solution vectors $\mathbf{B} \mathbf{A}^i \mathbf{R}^{-1} (1, 0)^\top$,
  coprimality, quadratic-form transport, and $(\mathbf{Auto}')^i$ orbit shift.
* `example_6_rpapfs_2737`:
  explicit verification of the $8$ congruence roots and `rpapf`s for $D = 2$, $k = -2737$.
* `fundProperIndefSolutions`, `posFundProperIndefSolutions`, `indefSolutionToRoot`,
  `indefSolutionToRoot_matrixAutoPrimeSL_zpow`, `existsUnique_zpow_fundProperIndefSolutions`,
  `card_fundProperIndefSolutions_eq_card_sqCongruenceRoots`:
  fundamental domain $|X| < Y$, $\mathbf{Auto}'$-orbit invariance, unique orbit reduction, and
  bijection onto `sqCongruenceRoots 2 a`.
* `exists_properIndef_iff`, `card_fundProperIndefSolutions`, `fundProperIndefSolutions_two`,
  `card_posFundProperIndefSolutions`:
  Lemma 18, Corollary 5, and the $a = 2$ counterexample `(0, 1)`.
* `familyIOrbit`, `familyIIOrbit`, `familyIIOrbit_eq_neg_fst_familyIOrbit`,
  `familyIOrbit_regions`, `familyIIOrbit_regions`, `familyIOrbit_strictMono_fst`,
  `familyIIOrbit_strictMono_fst`, `pellNeg_snd_ge_ceil_div_sqrt`, `example_5_pell_2737`,
  `example_9_pell_238`:
  general Family I / II orbit structure (Lemmata 12–14, Corollary 3) and Examples 5 and 9.

## Source correspondence

`arXiv:2503.08631v1` (`DescartesSteiner.tex`):

* Section 4, Lemma 7, Equation (39), Example 6 (lines 550–576):
  `indefRpaf`, `indefRpafs`, `indefRpapfs`, `indefRpapfs_two_neg_eq_image`, `eq39Vector`,
  `eq39Vector_coprime`, `eq39Vector_eval_eq`, `eq39Vector_two_eq_matrixAutoPrimeSL`,
  `example_6_rpapfs_2737`.
* Section 4, Example 5 (lines 506–508) and Lemmata 11–14, Corollary 3 (lines 635–747):
  `pellNeg_ratio_lt_sqrt_two`, `familyIOrbit`, `familyIIOrbit`,
  `familyIIOrbit_eq_neg_fst_familyIOrbit`, `familyIOrbit_regions`, `familyIIOrbit_regions`,
  `familyIOrbit_strictMono_fst`, `familyIIOrbit_strictMono_fst`, `pellNeg_snd_ge_ceil_div_sqrt`,
  `example_5_pell_2737`.
* Section 4A, Lemma 18, Example 9, Corollary 5 (lines 839–895):
  `fundProperIndefSolutions`, `posFundProperIndefSolutions`, `indefSolutionToRoot`,
  `indefSolutionToRoot_matrixAutoPrimeSL_zpow`, `existsUnique_zpow_fundProperIndefSolutions`,
  `card_fundProperIndefSolutions_eq_card_sqCongruenceRoots`, `exists_properIndef_iff`,
  `exists_properIndef_unrestricted_iff`, `card_fundProperIndefSolutions`,
  `sq_sub_two_mul_sq_eq_neg_one_no_ordered`, `fundProperIndefSolutions_lt_sqrt`,
  `fundProperIndefSolutions_two`, `card_posFundProperIndefSolutions`, `example_9_pell_238`.

## Formalization Notes

* Section 4A, Corollary 5 b) (`DescartesSteiner.tex`, lines 883–886) asserts
  $0 < X' < \widehat{Y}'$ for every $a \ge 1$ (or $a$ from Lemma 18 a), which includes $a = 2$):
  for $a = 2$, the unique fundamental proper solution in $|X| < Y$ is $(0, 1)$
  (`fundProperIndefSolutions_two`), so `posFundProperIndefSolutions 2 = ∅`. The strict positivity
  $0 < X'$ holds for all solvable $a \ge 3$ (`card_posFundProperIndefSolutions`).
-/

public section

namespace Papers.arxiv_2503_08631

open Matrix TauCeti TauCeti.BinaryQuadraticForm
open scoped MatrixGroups

/-! ### Lemma 7, Equation (39), and Example 6: Representative Parallel Indefinite Forms -/

/-- Indefinite representative parallel form $[k, 2 j, (j^2 - D) / k]$ of discriminant $4 D$. -/
def indefRpaf (D k : ℤ) (j : ℕ) : BinaryQuadraticForm ℤ :=
  ⟨k, 2 * (j : ℤ), ((j : ℤ) ^ 2 - D) / k⟩

theorem indefRpaf_def (D k : ℤ) (j : ℕ) :
    indefRpaf D k j = ⟨k, 2 * (j : ℤ), ((j : ℤ) ^ 2 - D) / k⟩ := by rfl

theorem indefRpaf_eq (D k : ℤ) :
    indefRpaf D k = fun j ↦ ⟨k, 2 * (j : ℤ), ((j : ℤ) ^ 2 - D) / k⟩ := by rfl

@[simp, grind =] theorem indefRpaf_a (D k : ℤ) (j : ℕ) : (indefRpaf D k j).a = k := by rfl

@[simp, grind =] theorem indefRpaf_b (D k : ℤ) (j : ℕ) :
    (indefRpaf D k j).b = 2 * (j : ℤ) := by rfl

@[simp, grind =] theorem indefRpaf_c (D k : ℤ) (j : ℕ) :
    (indefRpaf D k j).c = ((j : ℤ) ^ 2 - D) / k := by rfl

theorem discrim_indefRpaf {D k : ℤ} {j : ℕ} (hdvd : k ∣ ((j : ℤ) ^ 2 - D)) :
    (indefRpaf D k j).discrim = 4 * D := by
  have hkc := Int.mul_ediv_cancel' hdvd
  rw [indefRpaf_def, discrim_def, _root_.discrim]; dsimp only; linear_combination -4 * hkc

theorem indefRpaf_two_neg_eq_mk {a j : ℕ} (hdvd : (a : ℤ) ∣ ((j : ℤ) ^ 2 - 2)) :
    indefRpaf 2 (-(a : ℤ)) j = ⟨-(a : ℤ), 2 * (j : ℤ), (2 - (j : ℤ) ^ 2) / (a : ℤ)⟩ := by
  ext <;> simp only [indefRpaf_a, indefRpaf_b, indefRpaf_c]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have ha0 : (a : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr ha
    obtain ⟨q, hq⟩ := hdvd
    rw [show (j : ℤ) ^ 2 - 2 = -(a : ℤ) * -q by linarith,
      Int.mul_ediv_cancel_left _ (neg_ne_zero.mpr ha0),
      show (2 : ℤ) - (j : ℤ) ^ 2 = (a : ℤ) * -q by linarith,
      Int.mul_ediv_cancel_left _ ha0]

private theorem indefRpaf_eq_mk {D k : ℤ} {j : ℕ} (c : ℤ) (hk : k ≠ 0)
    (hc : (j : ℤ) ^ 2 - D = k * c) : indefRpaf D k j = ⟨k, 2 * (j : ℤ), c⟩ := by
  ext <;> simp only [indefRpaf_def]; rw [hc, Int.mul_ediv_cancel_left _ hk]

/-- Finite set of indefinite representative parallel forms (`rpaf`s) for $D$ and $k$. -/
def indefRpafs (D k : ℤ) : Finset (BinaryQuadraticForm ℤ) :=
  ((Finset.range k.natAbs).filter (fun (j : ℕ) ↦ k ∣ ((j : ℤ) ^ 2 - D))).image
    (indefRpaf D k)

theorem indefRpafs_def (D k : ℤ) :
    indefRpafs D k =
      ((Finset.range k.natAbs).filter (fun (j : ℕ) ↦ k ∣ ((j : ℤ) ^ 2 - D))).image
        (indefRpaf D k) := by rfl

@[simp, grind =]
theorem mem_indefRpafs {D k : ℤ} {f : BinaryQuadraticForm ℤ} :
    f ∈ indefRpafs D k ↔
      ∃ j < k.natAbs, k ∣ ((j : ℤ) ^ 2 - D) ∧ indefRpaf D k j = f := by
  rw [indefRpafs_def, Finset.mem_image]
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨j, ⟨hj, hdvd⟩, heq⟩ ↦ ⟨j, hj, hdvd, heq⟩,
    fun ⟨j, hj, hdvd, heq⟩ ↦ ⟨j, ⟨hj, hdvd⟩, heq⟩⟩

/-- Finite set of indefinite representative parallel primitive forms (`rpapf`s) for $D$ and $k$.
-/
def indefRpapfs (D k : ℤ) : Finset (BinaryQuadraticForm ℤ) :=
  ((Finset.range k.natAbs).filter (fun (j : ℕ) ↦
    k ∣ ((j : ℤ) ^ 2 - D) ∧ (indefRpaf D k j).content = 1)).image (indefRpaf D k)

theorem indefRpapfs_def (D k : ℤ) :
    indefRpapfs D k =
      ((Finset.range k.natAbs).filter (fun (j : ℕ) ↦
        k ∣ ((j : ℤ) ^ 2 - D) ∧ (indefRpaf D k j).content = 1)).image (indefRpaf D k) := by rfl

@[simp, grind =]
theorem mem_indefRpapfs {D k : ℤ} {f : BinaryQuadraticForm ℤ} :
    f ∈ indefRpapfs D k ↔
      ∃ j < k.natAbs, k ∣ ((j : ℤ) ^ 2 - D) ∧ (indefRpaf D k j).IsPrimitive ∧
        indefRpaf D k j = f := by
  rw [indefRpapfs_def, Finset.mem_image]
  simp only [Finset.mem_filter, Finset.mem_range, isPrimitive_iff]
  exact ⟨fun ⟨j, ⟨hj, hdvd, hprim⟩, heq⟩ ↦ ⟨j, hj, hdvd, hprim, heq⟩,
    fun ⟨j, hj, hdvd, hprim, heq⟩ ↦ ⟨j, ⟨hj, hdvd, hprim⟩, heq⟩⟩

/-- For $D = 2$ and $k = -a$, every root $j \in \mathrm{sqCongruenceRoots}\ 2\ a$
automatically yields a primitive form in `indefRpapfs 2 (-a)`. -/
theorem indefRpapfs_two_neg_eq_image {a : ℕ} :
    indefRpapfs 2 (-(a : ℤ)) = (sqCongruenceRoots 2 a).image (indefRpaf 2 (-(a : ℤ))) ∧
      (indefRpapfs 2 (-(a : ℤ))).card = (sqCongruenceRoots 2 a).card := by
  have heq : indefRpapfs 2 (-(a : ℤ)) =
      (sqCongruenceRoots 2 a).image (indefRpaf 2 (-(a : ℤ))) := by
    rw [indefRpapfs_def]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_range, Int.natAbs_neg, Int.natAbs_natCast,
      neg_dvd, mem_sqCongruenceRoots]
    refine ⟨fun ⟨hj, hdvd, _⟩ ↦ ⟨hj, hdvd⟩, fun ⟨hj, hdvd⟩ ↦ ⟨hj, hdvd, ?_⟩⟩
    rw [indefRpaf_two_neg_eq_mk hdvd]
    exact (isPrimitive_iff _).mp
      (discrim_and_isPrimitive_indef_of_mem_sqCongruenceRoots_two
        (mem_sqCongruenceRoots.mpr ⟨hj, hdvd⟩)).2
  refine ⟨heq, heq ▸ Finset.card_image_of_injOn fun j₁ _ j₂ _ h ↦ ?_⟩
  have hb := congrArg BinaryQuadraticForm.b h
  simp only [indefRpaf_b] at hb; omega

/-- Equation (39) vector $\mathbf{B} \mathbf{A}^i \mathbf{R}^{-1} (1, 0)^\top$. -/
def eq39Vector (B A R : SL(2, ℤ)) (i : ℤ) : Fin 2 → ℤ :=
  ((B * A ^ i * R⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0]

theorem eq39Vector_def (B A R : SL(2, ℤ)) (i : ℤ) :
    eq39Vector B A R i =
      ((B * A ^ i * R⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] := by rfl

@[simp, grind =]
theorem eq39Vector_zero (B A R : SL(2, ℤ)) :
    eq39Vector B A R 0 =
      ((B * R⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] := by
  rw [eq39Vector_def, zpow_zero, mul_one]

@[simp]
theorem eq39Vector_coprime (B A R : SL(2, ℤ)) (i : ℤ) :
    IsCoprime (eq39Vector B A R i 0) (eq39Vector B A R i 1) := by
  set M : SL(2, ℤ) := B * A ^ i * R⁻¹
  have hv0 : eq39Vector B A R i 0 = M 0 0 := by
    rw [eq39Vector_def]; simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv1 : eq39Vector B A R i 1 = M 1 0 := by
    rw [eq39Vector_def]; simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hv0, hv1]
  have hdet := (Matrix.det_fin_two (M : Matrix (Fin 2) (Fin 2) ℤ)).symm.trans M.prop
  exact ⟨M 1 1, -M 0 1, by linear_combination hdet⟩

/-- Equation (39) quadratic-form evaluation: if $\mathbf{B}^{-1} \bullet F_{\mathrm{Pell}} = F_p$,
$\mathbf{A} \bullet F_p = F_p$, and $\mathbf{Rpa}(\vec{t})$ reduces `indefRpaf D k j` to $F_p$,
then $F_{\mathrm{Pell}}(\mathrm{eq39Vector}\ \mathbf{B}\ \mathbf{A}\ \mathbf{R}(\vec{t})\ i) = k$.
-/
theorem eq39Vector_eval_eq {F_Pell F_p : BinaryQuadraticForm ℤ} {B A : SL(2, ℤ)} {D k : ℤ}
    {j : ℕ} {ts : List ℤ} (hB : B⁻¹ • F_Pell = F_p) (hA : A • F_p = F_p)
    (hchain : rightNeighborChain (indefRpaf D k j) ts = F_p) (i : ℤ) :
    F_Pell.eval (eq39Vector B A (rightNeighborProdSL ts) i 0)
      (eq39Vector B A (rightNeighborProdSL ts) i 1) = k := by
  set R : SL(2, ℤ) := rightNeighborProdSL ts
  set M : SL(2, ℤ) := B * A ^ i * R⁻¹
  have hAinv : A⁻¹ • F_p = F_p := by simpa using (congrArg (A⁻¹ • ·) hA).symm
  have hAzpow : A ^ (-i) • F_p = F_p := by
    induction (-i) using Int.induction_on with
    | zero => simp
    | succ m ih => rw [zpow_add_one, mul_smul, hA, ih]
    | pred m ih => rw [show -(m : ℤ) - 1 = -(m : ℤ) + (-1) by ring, zpow_add, zpow_neg_one,
        mul_smul, hAinv, ih]
  have hR : R • F_p = indefRpaf D k j := by
    rw [← hchain, rightNeighborChain_eq_inv_smul, smul_smul, mul_inv_cancel, one_smul]
  have hMinv : M⁻¹ • F_Pell = indefRpaf D k j := by
    rw [show M⁻¹ = R * A ^ (-i) * B⁻¹ by simp [M, mul_assoc, zpow_neg],
      mul_smul, mul_smul, hB, hAzpow, hR]
  have hcoe : ((M⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.adjugate M :=
    SpecialLinearGroup.coe_inv M
  have h11 : M⁻¹ 1 1 = eq39Vector B A R i 0 := by
    rw [eq39Vector_def]
    simpa [M, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congrFun (congrFun hcoe 1) 1
  have h10 : -M⁻¹ 1 0 = eq39Vector B A R i 1 := by
    rw [eq39Vector_def]
    simpa [M, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congrArg Neg.neg (congrFun (congrFun hcoe 1) 0)
  calc F_Pell.eval (eq39Vector B A R i 0) (eq39Vector B A R i 1)
      = F_Pell.eval (M⁻¹ 1 1) (-M⁻¹ 1 0) := by rw [h11, h10]
    _ = (M⁻¹ • F_Pell).eval 1 0 := by rw [eval_smul]; simp
    _ = k := by rw [hMinv, eval_one_zero, indefRpaf_a]

/-- Orbit transport for $D = 2$:
$\mathrm{eq39Vector}\ \mathbf{B}\ (-\mathbf{Auto})\ \mathbf{R}\ i =
(\mathbf{Auto}')^i \cdot \mathrm{eq39Vector}\ \mathbf{B}\ (-\mathbf{Auto})\ \mathbf{R}\ 0$
whenever $\mathbf{B} (-\mathbf{Auto}) \mathbf{B}^{-1} = \mathbf{Auto}'$. -/
theorem eq39Vector_two_eq_matrixAutoPrimeSL {B : SL(2, ℤ)}
    (hB : B * (-matrixAutoSL) * B⁻¹ = matrixAutoPrimeSL) (R : SL(2, ℤ)) (i : ℤ) :
    eq39Vector B (-matrixAutoSL) R i =
      ((matrixAutoPrimeSL ^ i : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
        eq39Vector B (-matrixAutoSL) R 0 := by
  have hconj := conj_zpow_mulVec_eq B matrixAutoSL
    (((R⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0]) i
  rw [hB] at hconj
  simpa [eq39Vector_def, mul_assoc, SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec] using hconj

private theorem sqCongruenceRoots_two_2737 :
    sqCongruenceRoots 2 2737 = {74, 465, 1145, 1201, 1536, 1592, 2272, 2663} := by
  have h7 : ∀ m ∈ Finset.range 7, ((m : ℤ) ^ 2 - 2) % 7 = 0 → m = 3 ∨ m = 4 := by decide
  have h17 : ∀ m ∈ Finset.range 17, ((m : ℤ) ^ 2 - 2) % 17 = 0 → m = 6 ∨ m = 11 := by decide
  have h23 : ∀ m ∈ Finset.range 23, ((m : ℤ) ^ 2 - 2) % 23 = 0 → m = 5 ∨ m = 18 := by decide
  ext j; rw [mem_sqCongruenceRoots]; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hj, hd⟩ ↦ ?_, fun h ↦ by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num⟩
  have hmod (p : ℕ) (hp : (p : ℤ) ∣ 2737) : (((j % p : ℕ) : ℤ) ^ 2 - 2) % p = 0 := by
    have hpj : (p : ℤ) ∣ ((j : ℤ) ^ 2 - 2) := dvd_trans hp hd
    have hdiv : (j : ℤ) = (p : ℤ) * (j / p : ℕ) + (j % p : ℕ) := by
      exact_mod_cast (Nat.div_add_mod j p).symm
    have hdiff : ((j : ℤ) ^ 2 - 2) - (((j % p : ℕ) : ℤ) ^ 2 - 2) =
        (p : ℤ) * ((j / p : ℕ) * ((j : ℤ) + (j % p : ℕ))) := by
      rw [hdiv]; ring
    exact Int.emod_eq_zero_of_dvd (by
      simpa using dvd_sub hpj ⟨(j / p : ℕ) * ((j : ℤ) + (j % p : ℕ)), hdiff⟩)
  have h7' := h7 (j % 7) (Finset.mem_range.mpr (Nat.mod_lt j (by decide)))
    (hmod 7 ⟨391, by norm_num⟩)
  have h17' := h17 (j % 17) (Finset.mem_range.mpr (Nat.mod_lt j (by decide)))
    (hmod 17 ⟨161, by norm_num⟩)
  have h23' := h23 (j % 23) (Finset.mem_range.mpr (Nat.mod_lt j (by decide)))
    (hmod 23 ⟨119, by norm_num⟩)
  have h119 : j % 119 = 11 ∨ j % 119 = 45 ∨ j % 119 = 74 ∨ j % 119 = 108 := by
    rcases h7' with h7' | h7' <;> rcases h17' with h17' | h17' <;> omega
  rcases h119 with h1 | h1 | h1 | h1 <;> rcases h23' with h2 | h2
  · have : j = 1201 := by omega
    simp [this]
  · have : j = 2272 := by omega
    simp [this]
  · have : j = 1592 := by omega
    simp [this]
  · have : j = 2663 := by omega
    simp [this]
  · have : j = 74 := by omega
    simp [this]
  · have : j = 1145 := by omega
    simp [this]
  · have : j = 465 := by omega
    simp [this]
  · have : j = 1536 := by omega
    simp [this]

/-- **Example 6** (`DescartesSteiner.tex`, line 565): for $D = 2$ and $k = -2737$, there are $8$
congruence roots and $8$ `rpapf`s, all reducing via half-reduced right-neighbor transformations to
the principal form $F_p = [1, 2, -1]$. -/
theorem example_6_rpapfs_2737 :
    sqCongruenceRoots 2 2737 = {74, 465, 1145, 1201, 1536, 1592, 2272, 2663} ∧
      indefRpapfs 2 (-2737) =
        {⟨-2737, 148, -2⟩, ⟨-2737, 930, -79⟩, ⟨-2737, 2290, -479⟩, ⟨-2737, 2402, -527⟩,
          ⟨-2737, 3072, -862⟩, ⟨-2737, 3184, -926⟩, ⟨-2737, 4544, -1886⟩,
          ⟨-2737, 5326, -2591⟩} ∧
      (indefRpapfs 2 (-2737)).card = 8 ∧
      ∀ f ∈ indefRpapfs 2 (-2737),
        ∃ ts : List ℤ, rightNeighborChain f ts = principalIndefForm2 := by
  have himg := indefRpapfs_two_neg_eq_image (a := 2737)
  norm_num at himg
  have hrp : indefRpapfs 2 (-2737) =
      {⟨-2737, 148, -2⟩, ⟨-2737, 930, -79⟩, ⟨-2737, 2290, -479⟩, ⟨-2737, 2402, -527⟩,
        ⟨-2737, 3072, -862⟩, ⟨-2737, 3184, -926⟩, ⟨-2737, 4544, -1886⟩,
        ⟨-2737, 5326, -2591⟩} := by
    rw [himg.1, sqCongruenceRoots_two_2737]
    simp only [Finset.image_insert, Finset.image_singleton]
    rw [indefRpaf_eq_mk (-2) (by norm_num) (by norm_num),
      indefRpaf_eq_mk (-79) (by norm_num) (by norm_num),
      indefRpaf_eq_mk (-479) (by norm_num) (by norm_num),
      indefRpaf_eq_mk (-527) (by norm_num) (by norm_num),
      indefRpaf_eq_mk (-862) (by norm_num) (by norm_num),
      indefRpaf_eq_mk (-926) (by norm_num) (by norm_num),
      indefRpaf_eq_mk (-1886) (by norm_num) (by norm_num),
      indefRpaf_eq_mk (-2591) (by norm_num) (by norm_num)]
    norm_num
  have hcard : (indefRpapfs 2 (-2737)).card = 8 := by
    rw [himg.2, sqCongruenceRoots_two_2737]; decide
  refine ⟨sqCongruenceRoots_two_2737, hrp, hcard, fun f hf ↦ ?_⟩
  obtain ⟨j, hj, hdvd, _, rfl⟩ := mem_indefRpapfs.mp hf
  obtain ⟨ts, hts, _⟩ := exists_rightNeighborChain_principalIndefForm2 (discrim_indefRpaf hdvd)
  exact ⟨ts, hts⟩

/-! ### Fundamental Domain $|X| < Y$, $\mathbf{Auto}'$-Orbits, Lemma 18, and Corollary 5 -/

/-- Finite set of fundamental proper solutions $(X, Y) \in \mathbb{Z}^2$ of $X^2 - 2 Y^2 = -a$
with $\gcd(X, Y) = 1$, $|X| < Y$, and $Y > 0$. -/
def fundProperIndefSolutions (a : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(a : ℤ)) (a : ℤ)) ×ˢ (Finset.Icc 1 (a : ℤ))).filter
    (fun p ↦ Int.gcd p.1 p.2 = 1 ∧ |p.1| < p.2 ∧ p.1 ^ 2 - 2 * p.2 ^ 2 = -(a : ℤ))

theorem fundProperIndefSolutions_def (a : ℕ) : fundProperIndefSolutions a =
    ((Finset.Icc (-(a : ℤ)) (a : ℤ)) ×ˢ (Finset.Icc 1 (a : ℤ))).filter
      (fun p ↦ Int.gcd p.1 p.2 = 1 ∧ |p.1| < p.2 ∧ p.1 ^ 2 - 2 * p.2 ^ 2 = -(a : ℤ)) := by rfl

@[simp, grind =]
theorem mem_fundProperIndefSolutions {a : ℕ} {p : ℤ × ℤ} :
    p ∈ fundProperIndefSolutions a ↔
      IsCoprime p.1 p.2 ∧ |p.1| < p.2 ∧ 0 < p.2 ∧ p.1 ^ 2 - 2 * p.2 ^ 2 = -(a : ℤ) := by
  rw [fundProperIndefSolutions_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc, Int.isCoprime_iff_gcd_eq_one]
  refine ⟨fun ⟨⟨_, hp2⟩, hcop, hlt, heq⟩ ↦ ⟨hcop, hlt, by omega, heq⟩,
    fun ⟨hcop, hlt, hp2, heq⟩ ↦ ?_⟩
  have hp1_sq : p.1 ^ 2 < p.2 ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hp2])
  have hy_lt_a : p.2 ≤ (a : ℤ) := by nlinarith [show p.2 ≤ p.2 ^ 2 by nlinarith]
  have hx_le : |p.1| ≤ (a : ℤ) := (hlt.le).trans hy_lt_a
  exact ⟨⟨abs_le.mp hx_le, ⟨by omega, hy_lt_a⟩⟩, hcop, hlt, heq⟩

/-- Finite set of strictly positive ordered proper solutions $(X, Y) \in \mathbb{N}^2$ of
$X^2 - 2 Y^2 = -a$ with $0 < X < Y$ and $\gcd(X, Y) = 1$. -/
def posFundProperIndefSolutions (a : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 a) ×ˢ (Finset.Icc 1 a)).filter
    (fun p ↦ p.1 < p.2 ∧ p.1.Coprime p.2 ∧ (p.1 : ℤ) ^ 2 - 2 * (p.2 : ℤ) ^ 2 = -(a : ℤ))

theorem posFundProperIndefSolutions_def (a : ℕ) : posFundProperIndefSolutions a =
    ((Finset.Icc 1 a) ×ˢ (Finset.Icc 1 a)).filter
      (fun p ↦ p.1 < p.2 ∧ p.1.Coprime p.2 ∧ (p.1 : ℤ) ^ 2 - 2 * (p.2 : ℤ) ^ 2 = -(a : ℤ)) := by
  rfl

@[simp, grind =]
theorem mem_posFundProperIndefSolutions {a : ℕ} {p : ℕ × ℕ} :
    p ∈ posFundProperIndefSolutions a ↔
      0 < p.1 ∧ p.1 < p.2 ∧ p.1.Coprime p.2 ∧
        (p.1 : ℤ) ^ 2 - 2 * (p.2 : ℤ) ^ 2 = -(a : ℤ) := by
  rw [posFundProperIndefSolutions_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc]
  refine ⟨fun ⟨⟨hp1, _⟩, hlt, hcop, heq⟩ ↦ ⟨by omega, hlt, hcop, heq⟩,
    fun ⟨hp1, hlt, hcop, heq⟩ ↦ ?_⟩
  have hy_lt : (p.2 : ℤ) ^ 2 < (a : ℤ) := by
    have : (p.1 : ℤ) ^ 2 < (p.2 : ℤ) ^ 2 := by
      nlinarith [show (0 : ℤ) ≤ p.1 by omega, show (p.1 : ℤ) < p.2 by omega]
    linarith
  have hy_le : p.2 ≤ a := by zify; nlinarith [show (1 : ℤ) ≤ p.2 by omega]
  exact ⟨⟨⟨hp1, hlt.le.trans hy_le⟩, ⟨by omega, hy_le⟩⟩, hlt, hcop, heq⟩

/-- Map sending a proper solution $(X, Y)$ of $X^2 - 2 Y^2 = -a$ to
$j = (X Y^{-1} \bmod a) \in \{0, \dots, a - 1\}$. -/
def indefSolutionToRoot (a : ℕ) (X Y : ℤ) : ℕ :=
  ((X : ZMod a) * (Y : ZMod a)⁻¹).val

theorem indefSolutionToRoot_def (a : ℕ) (X Y : ℤ) :
    indefSolutionToRoot a X Y = ((X : ZMod a) * (Y : ZMod a)⁻¹).val := by rfl

/-- Conjugate sign flip $(X, Y) \mapsto (-X, Y)$ corresponds under `indefSolutionToRoot` to
$j \mapsto (a - j) \% a$. -/
theorem indefSolutionToRoot_neg_fst {a : ℕ} (ha : 1 ≤ a) (X Y : ℤ) :
    indefSolutionToRoot a (-X) Y = (a - indefSolutionToRoot a X Y) % a := by
  have : NeZero a := ⟨by omega⟩
  rw [indefSolutionToRoot_def, indefSolutionToRoot_def, Int.cast_neg, neg_mul]
  set z : ZMod a := (X : ZMod a) * (Y : ZMod a)⁻¹
  rcases Nat.eq_zero_or_pos z.val with hz0 | hz_pos
  · have hz : z = 0 := by rw [← ZMod.natCast_zmod_val z, hz0, Nat.cast_zero]
    rw [hz, neg_zero, ZMod.val_zero, Nat.sub_zero, Nat.mod_self]
  · have hlt : a - z.val < a := by omega
    have hcast : ((a - z.val : ℕ) : ZMod a) = -z := by
      rw [Nat.cast_sub (ZMod.val_lt z).le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
    rw [← hcast, ZMod.val_natCast_of_lt hlt, Nat.mod_eq_of_lt hlt]

private theorem coprime_snd_natAbs_of_indef {a : ℕ} {X Y : ℤ}
    (hcop : IsCoprime X Y) (heq : X ^ 2 - 2 * Y ^ 2 = -(a : ℤ)) : Nat.Coprime Y.natAbs a := by
  rw [← Nat.isCoprime_iff_coprime, Int.isCoprime_iff_gcd_eq_one]
  by_contra hne1
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
  have hqY : (q : ℤ) ∣ Y := Int.dvd_natAbs.mp <| Int.natCast_dvd_natCast.mpr <|
    dvd_trans hq_dvd (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (Y.natAbs : ℤ) a))
  have hqa : (q : ℤ) ∣ (a : ℤ) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hq_dvd) (Int.gcd_dvd_right (Y.natAbs : ℤ) a)
  have hqX2 : (q : ℤ) ∣ X ^ 2 := by
    rw [show X ^ 2 = 2 * Y ^ 2 - (a : ℤ) by linarith]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow hqY two_ne_zero) 2) hqa
  have hq_nat : q ∣ X.natAbs ^ 2 :=
    Int.natCast_dvd_natCast.mp (by simpa [Int.natAbs_sq] using hqX2)
  have hqX : (q : ℤ) ∣ X := Int.dvd_natAbs.mp <| Int.natCast_dvd_natCast.mpr <|
    hq_prime.dvd_of_dvd_pow hq_nat
  have hq1 : (q : ℤ) ∣ 1 := by
    obtain ⟨u, v, huv⟩ := hcop
    rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hqX u) (dvd_mul_of_dvd_right hqY v)
  have := Int.le_of_dvd zero_lt_one hq1; have := hq_prime.two_le; omega

private theorem matrixAutoPrimeSL_zpow_entries (n : ℤ) :
    ∃ u v : ℤ, u ^ 2 - 2 * v ^ 2 = 1 ∧
      ((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        pellAutoPrimeMatrix 2 u v := by
  refine ⟨chebyshevS6 n - 3 * chebyshevS6 (n - 1), 2 * chebyshevS6 (n - 1), ?_, ?_⟩
  · have hdet := (matrixAutoPrimeSL ^ n).prop
    rw [coe_matrixAutoPrimeSL_zpow, Matrix.det_fin_two] at hdet
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hdet
    linarith
  · rw [coe_matrixAutoPrimeSL_zpow, pellAutoPrimeMatrix_def]
    (ext i j; fin_cases i <;> fin_cases j <;> simp); ring

private theorem mulVec_pellAutoPrimeMatrix (u v X Y : ℤ) :
    pellAutoPrimeMatrix 2 u v *ᵥ ![X, Y] = ![u * X + 2 * v * Y, v * X + u * Y] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Invariance of `indefSolutionToRoot` along the entire $(\mathbf{Auto}')^n$-orbit. -/
theorem indefSolutionToRoot_matrixAutoPrimeSL_zpow {a : ℕ} (ha : 1 ≤ a) {X Y : ℤ}
    (hcop : IsCoprime X Y) (heq : X ^ 2 - 2 * Y ^ 2 = -(a : ℤ)) (n : ℤ) :
    let w := ((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y]
    indefSolutionToRoot a (w 0) (w 1) = indefSolutionToRoot a X Y := by
  dsimp only
  have : NeZero a := ⟨by omega⟩
  obtain ⟨u, v, huv, hmat⟩ := matrixAutoPrimeSL_zpow_entries n
  set w := ((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y]
  have hw0 : w 0 = u * X + 2 * v * Y := by
    dsimp [w]; rw [hmat, mulVec_pellAutoPrimeMatrix]; simp
  have hw1 : w 1 = v * X + u * Y := by
    dsimp [w]; rw [hmat, mulVec_pellAutoPrimeMatrix]; simp
  have hunit_of (X' Y' : ℤ) (hc' : IsCoprime X' Y')
      (he' : X' ^ 2 - 2 * Y' ^ 2 = -(a : ℤ)) : IsUnit (Y' : ZMod a) := by
    have hcopN := coprime_snd_natAbs_of_indef hc' he'
    have hu : IsUnit ((Y'.natAbs : ℕ) : ZMod a) :=
      (ZMod.isUnit_iff_coprime Y'.natAbs a).mpr hcopN
    rcases Int.natAbs_eq Y' with h | h
    · rw [h, Int.cast_natCast]; exact hu
    · rw [h, Int.cast_neg, Int.cast_natCast]; exact hu.neg
  have hcop_w : IsCoprime (w 0) (w 1) := by
    have ⟨r, s, hrs⟩ := hcop
    refine ⟨u * r - v * s, -2 * v * r + u * s, ?_⟩
    rw [hw0, hw1]; linear_combination (r * X + s * Y) * huv + hrs
  have heq_w : (w 0) ^ 2 - 2 * (w 1) ^ 2 = -(a : ℤ) := by
    rw [hw0, hw1]; linear_combination pellAutoPrime_quad_invariant huv X Y + heq
  have hY : IsUnit (Y : ZMod a) := hunit_of X Y hcop heq
  have hYw : IsUnit (w 1 : ZMod a) := hunit_of (w 0) (w 1) hcop_w heq_w
  have hcross : (w 0) * Y - (w 1) * X = v * (a : ℤ) := by
    rw [hw0, hw1]; linear_combination -v * heq
  have hmod0 : (((w 0) * Y - (w 1) * X : ℤ) : ZMod a) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ a).mpr ⟨v, by linarith⟩
  push_cast at hmod0
  have hzeq : (w 0 : ZMod a) * (w 1 : ZMod a)⁻¹ = (X : ZMod a) * (Y : ZMod a)⁻¹ := by
    calc (w 0 : ZMod a) * (w 1 : ZMod a)⁻¹
        = ((w 0 : ZMod a) * (Y : ZMod a)) * (Y : ZMod a)⁻¹ * (w 1 : ZMod a)⁻¹ := by
          rw [mul_assoc (w 0 : ZMod a), ZMod.mul_inv_of_unit _ hY, mul_one]
      _ = ((w 1 : ZMod a) * (X : ZMod a)) * (Y : ZMod a)⁻¹ * (w 1 : ZMod a)⁻¹ := by
          rw [sub_eq_zero.mp hmod0]
      _ = (X : ZMod a) * (Y : ZMod a)⁻¹ := by
          rw [mul_assoc (w 1 : ZMod a), mul_assoc (w 1 : ZMod a), mul_comm _ (w 1 : ZMod a)⁻¹,
            ← mul_assoc (w 1 : ZMod a), ZMod.mul_inv_of_unit _ hYw, one_mul]
  rw [indefSolutionToRoot_def, indefSolutionToRoot_def, hzeq]

theorem matrixAutoPrimeSL_mulVec_vec (v : Fin 2 → ℤ) :
    (matrixAutoPrimeSL : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v =
      ![3 * v 0 + 4 * v 1, 2 * v 0 + 3 * v 1] := by
  rw [coe_matrixAutoPrimeSL]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem matrixAutoPrimeSL_inv_mulVec_vec (v : Fin 2 → ℤ) :
    ((matrixAutoPrimeSL⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v =
      ![3 * v 0 - 4 * v 1, -2 * v 0 + 3 * v 1] := by
  rw [coe_matrixAutoPrimeSL_inv]
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem matrixAutoPrimeSL_mulVec (X Y : ℤ) :
    (matrixAutoPrimeSL : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y] =
      ![3 * X + 4 * Y, 2 * X + 3 * Y] :=
  matrixAutoPrimeSL_mulVec_vec ![X, Y]

theorem matrixAutoPrimeSL_inv_mulVec (X Y : ℤ) :
    ((matrixAutoPrimeSL⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y] =
      ![3 * X - 4 * Y, -2 * X + 3 * Y] :=
  matrixAutoPrimeSL_inv_mulVec_vec ![X, Y]

private theorem matrixAutoPrimeSL_zpow_add_one_mulVec (v : Fin 2 → ℤ) (n : ℤ) :
    ((matrixAutoPrimeSL ^ (n + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v =
      ![3 * ((((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 0) +
          4 * ((((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 1),
        2 * ((((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 0) +
          3 * ((((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 1)] := by
  have hpow : matrixAutoPrimeSL ^ (n + 1) = matrixAutoPrimeSL * matrixAutoPrimeSL ^ n := by
    rw [add_comm, zpow_add, zpow_one]
  have hmul : ((matrixAutoPrimeSL * matrixAutoPrimeSL ^ n : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ) =
      (matrixAutoPrimeSL : Matrix (Fin 2) (Fin 2) ℤ) *
        ((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) :=
    SpecialLinearGroup.coe_mul _ _
  rw [hpow, hmul, ← Matrix.mulVec_mulVec, matrixAutoPrimeSL_mulVec_vec]

private theorem matrixAutoPrimeSL_zpow_sub_one_mulVec (v : Fin 2 → ℤ) (n : ℤ) :
    ((matrixAutoPrimeSL ^ (n - 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v =
      ![3 * ((((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 0) -
          4 * ((((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 1),
        -2 * ((((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 0) +
          3 * ((((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 1)] := by
  have hpow : matrixAutoPrimeSL ^ (n - 1) = matrixAutoPrimeSL⁻¹ * matrixAutoPrimeSL ^ n := by
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one]
  have hmul : ((matrixAutoPrimeSL⁻¹ * matrixAutoPrimeSL ^ n : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ) =
      ((matrixAutoPrimeSL⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        ((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) :=
    SpecialLinearGroup.coe_mul _ _
  rw [hpow, hmul, ← Matrix.mulVec_mulVec, matrixAutoPrimeSL_inv_mulVec_vec]

/-- Along any $(\mathbf{Auto}')^n$-orbit with $Y > 0$ and $X^2 - 2 Y^2 < 0$, every iterate
satisfies $Y_n > 0$ and $X_n^2 - 2 Y_n^2 = X^2 - 2 Y^2 < 0$. -/
theorem matrixAutoPrimeSL_zpow_snd_pos {X Y : ℤ} (hY : 0 < Y) (hneg : X ^ 2 - 2 * Y ^ 2 < 0)
    (n : ℤ) :
    0 < (((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y]) 1 ∧
      ((((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y]) 0) ^ 2 -
        2 * ((((matrixAutoPrimeSL ^ n : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y]) 1) ^ 2 = X ^ 2 - 2 * Y ^ 2 := by
  induction n using Int.induction_on with
  | zero => simp [hY]
  | succ k ih =>
    rw [matrixAutoPrimeSL_zpow_add_one_mulVec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h2 : (2 * (((matrixAutoPrimeSL ^ (k : ℤ) : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y]) 0) ^ 2 <
        (3 * (((matrixAutoPrimeSL ^ (k : ℤ) : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y]) 1) ^ 2 := by nlinarith [ih.1, ih.2]
    refine ⟨by nlinarith [ih.1], by rw [← ih.2]; ring⟩
  | pred k ih =>
    rw [matrixAutoPrimeSL_zpow_sub_one_mulVec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h2 : (2 * (((matrixAutoPrimeSL ^ (-(k : ℤ)) : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y]) 0) ^ 2 <
        (3 * (((matrixAutoPrimeSL ^ (-(k : ℤ)) : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y]) 1) ^ 2 := by nlinarith [ih.1, ih.2]
    refine ⟨by nlinarith [ih.1], by rw [← ih.2]; ring⟩

/-- Strict monotonicity of the first coordinate $n \mapsto X_n$ along any
$(\mathbf{Auto}')^n$-orbit with $Y > 0$ and $X^2 - 2 Y^2 < 0$. -/
theorem matrixAutoPrimeSL_zpow_fst_strictMono {X Y : ℤ} (hY : 0 < Y)
    (hneg : X ^ 2 - 2 * Y ^ 2 < 0) :
    StrictMono (fun n : ℤ ↦
      (((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y]) 0) := by
  refine strictMono_int_of_lt_succ fun n ↦ ?_
  obtain ⟨hwY, hweq⟩ := matrixAutoPrimeSL_zpow_snd_pos hY hneg n
  rw [matrixAutoPrimeSL_zpow_add_one_mulVec]
  simp only [Matrix.cons_val_zero]
  set w := ((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y]
  have hlt : w 0 ^ 2 < (2 * w 1) ^ 2 := by nlinarith
  nlinarith

private theorem orbit_pos_region_of_abs_lt {X Y : ℤ} (hlt : |X| < Y)
    (n : ℤ) (hn : 0 < n) :
    0 < (((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y]) 1 ∧
      (((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y]) 1 <
        (((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y]) 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, zpow_one, matrixAutoPrimeSL_mulVec,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have habs := abs_lt.mp hlt; exact ⟨by omega, by omega⟩
  | succ k ih =>
    obtain ⟨hwY, hwXY⟩ := ih (by omega)
    rw [show (((k + 1 : ℕ) : ℤ) + 1) = ((k : ℤ) + 1) + 1 by push_cast; ring,
      matrixAutoPrimeSL_zpow_add_one_mulVec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by omega, by omega⟩

private theorem orbit_neg_region_of_abs_lt {X Y : ℤ} (hlt : |X| < Y)
    (n : ℤ) (hn : n < 0) :
    (((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y]) 0 < 0 ∧
      0 < (((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y]) 1 ∧
      (((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y]) 1 <
        |(((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y]) 0| := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, zpow_neg_one, matrixAutoPrimeSL_inv_mulVec,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have habs := abs_lt.mp hlt
    exact ⟨by omega, by omega, by rw [abs_of_neg (by omega)]; omega⟩
  | succ k ih =>
    obtain ⟨hw0, hw1, hwabs⟩ := ih (by omega)
    rw [show -(((k + 1 : ℕ) : ℤ) + 1) = -((k : ℤ) + 1) - 1 by push_cast; ring,
      matrixAutoPrimeSL_zpow_sub_one_mulVec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hw' : (((matrixAutoPrimeSL ^ (-((k : ℤ) + 1)) : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y]) 1 <
        -(((matrixAutoPrimeSL ^ (-((k : ℤ) + 1)) : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y]) 0 := by rwa [abs_of_neg hw0] at hwabs
    exact ⟨by omega, by omega, by rw [abs_of_neg (by omega)]; omega⟩

private theorem exists_zpow_fundProperIndefSolutions_aux {a : ℕ} (ha : 2 ≤ a) (m : ℕ) :
    ∀ X Y : ℤ, Y.toNat ≤ m → IsCoprime X Y → 0 < Y → X ^ 2 - 2 * Y ^ 2 = -(a : ℤ) →
      ∃ n : ℤ, ∃ p ∈ fundProperIndefSolutions a,
        ![X, Y] =
          ((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![p.1, p.2] := by
  induction m with
  | zero => intro X Y hm _ hY _; omega
  | succ m ih =>
    intro X Y hm hcop hY heq
    by_cases habs : |X| < Y
    · exact ⟨0, (X, Y), mem_fundProperIndefSolutions.mpr ⟨hcop, habs, hY, heq⟩, by simp⟩
    · have hne_abs : |X| ≠ Y := fun he ↦ by
        have hsq : X ^ 2 = Y ^ 2 := by rw [← sq_abs, he]
        have hY2 : Y ^ 2 = (a : ℤ) := by linarith
        have hcop_self : IsCoprime Y Y := by
          rcases abs_choice X with h | h
          · have hXY : X = Y := h.symm.trans he
            rw [hXY] at hcop; exact hcop
          · have hXY : X = -Y := by linarith
            rw [hXY] at hcop
            simpa using hcop.neg_left
        have hY1 : Y = 1 := by
          obtain ⟨u, v, huv⟩ := hcop_self
          have : Y ∣ 1 := ⟨u + v, by linarith⟩
          exact Int.eq_one_of_dvd_one hY.le this
        rw [hY1] at hY2; omega
      have hY_lt_abs : Y < |X| := lt_of_le_of_ne (not_lt.mp habs) hne_abs.symm
      have hneg : X ^ 2 - 2 * Y ^ 2 < 0 := by omega
      have hcop_step (M : SL(2, ℤ)) (X₀ Y₀ : ℤ) (hc : IsCoprime X₀ Y₀) :
          let w := (M : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X₀, Y₀]
          IsCoprime (w 0) (w 1) := by
        dsimp only
        have ⟨r, s, hrs⟩ := hc
        refine ⟨M 1 1 * r - M 1 0 * s, -M 0 1 * r + M 0 0 * s, ?_⟩
        have hdet := (Matrix.det_fin_two (M : Matrix (Fin 2) (Fin 2) ℤ)).symm.trans M.prop
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linear_combination (r * X₀ + s * Y₀) * hdet + hrs
      have hX_ne : X ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hY_lt_abs; omega
      rcases lt_or_gt_of_ne hX_ne with hXneg | hXpos
      · have hXY : X < -Y := by rwa [abs_of_neg hXneg, lt_neg] at hY_lt_abs
        obtain ⟨hY', heq'⟩ := matrixAutoPrimeSL_zpow_snd_pos hY hneg 1
        simp only [zpow_one, matrixAutoPrimeSL_mulVec, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hY' heq'
        have hcop' := hcop_step matrixAutoPrimeSL X Y hcop
        dsimp only at hcop'; rw [matrixAutoPrimeSL_mulVec] at hcop'
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hcop'
        have hlt_Y : 2 * X + 3 * Y < Y := by omega
        obtain ⟨n, p, hp, hvec⟩ := ih (3 * X + 4 * Y) (2 * X + 3 * Y) (by omega)
          hcop' hY' (heq'.trans heq)
        refine ⟨n - 1, p, hp, ?_⟩
        have hstep : ![X, Y] = ((matrixAutoPrimeSL⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
            ![3 * X + 4 * Y, 2 * X + 3 * Y] := by
          rw [matrixAutoPrimeSL_inv_mulVec]; ext i; fin_cases i <;> simp <;> ring
        rw [hstep, hvec, Matrix.mulVec_mulVec]
        have hmul : ((matrixAutoPrimeSL⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
            ((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
            ((matrixAutoPrimeSL ^ (n - 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
          rw [← SpecialLinearGroup.coe_mul, sub_eq_neg_add, zpow_add, zpow_neg_one]
        rw [hmul]
      · have hXY : Y < X := by rwa [abs_of_pos hXpos] at hY_lt_abs
        obtain ⟨hY', heq'⟩ := matrixAutoPrimeSL_zpow_snd_pos hY hneg (-1)
        simp only [zpow_neg_one, matrixAutoPrimeSL_inv_mulVec, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hY' heq'
        have hcop' := hcop_step matrixAutoPrimeSL⁻¹ X Y hcop
        dsimp only at hcop'; rw [matrixAutoPrimeSL_inv_mulVec] at hcop'
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hcop'
        have hlt_Y : -2 * X + 3 * Y < Y := by omega
        obtain ⟨n, p, hp, hvec⟩ := ih (3 * X - 4 * Y) (-2 * X + 3 * Y) (by omega)
          hcop' hY' (heq'.trans heq)
        refine ⟨n + 1, p, hp, ?_⟩
        have hstep : ![X, Y] = (matrixAutoPrimeSL : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
            ![3 * X - 4 * Y, -2 * X + 3 * Y] := by
          rw [matrixAutoPrimeSL_mulVec]; ext i; fin_cases i <;> simp <;> ring
        rw [hstep, hvec, Matrix.mulVec_mulVec]
        have hmul : (matrixAutoPrimeSL : Matrix (Fin 2) (Fin 2) ℤ) *
            ((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
            ((matrixAutoPrimeSL ^ (n + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
          rw [← SpecialLinearGroup.coe_mul, add_comm, zpow_add, zpow_one]
        rw [hmul]

/-- Unique orbit reduction ($a \ge 2$): every proper solution $(X, Y)$ with $Y > 0$ of
$X^2 - 2 Y^2 = -a$ lies in the $(\mathbf{Auto}')^n$-orbit of a unique fundamental solution
$(X_0, Y_0) \in \mathrm{fundProperIndefSolutions}\ a$. -/
theorem existsUnique_zpow_fundProperIndefSolutions {a : ℕ} (ha : 2 ≤ a) {X Y : ℤ}
    (hcop : IsCoprime X Y) (hY : 0 < Y) (heq : X ^ 2 - 2 * Y ^ 2 = -(a : ℤ)) :
    ∃! pair : ℤ × (ℤ × ℤ), pair.2 ∈ fundProperIndefSolutions a ∧
      ![X, Y] = ((matrixAutoPrimeSL ^ pair.1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
        ![pair.2.1, pair.2.2] := by
  obtain ⟨n, p, hp, hvec⟩ := exists_zpow_fundProperIndefSolutions_aux ha Y.toNat X Y le_rfl
    hcop hY heq
  refine ⟨(n, p), ⟨hp, hvec⟩, ?_⟩
  rintro ⟨n', p'⟩ ⟨hp', hvec'⟩
  dsimp only at hp' hvec'
  obtain ⟨_, hp_lt, _, _⟩ := mem_fundProperIndefSolutions.mp hp
  obtain ⟨_, hp'_lt, _, _⟩ := mem_fundProperIndefSolutions.mp hp'
  have hrel : ![p'.1, p'.2] =
      ((matrixAutoPrimeSL ^ (n - n') : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![p.1, p.2] := by
    have heq_vec : ((matrixAutoPrimeSL ^ n' : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
        ![p'.1, p'.2] = ((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
        ![p.1, p.2] := hvec'.symm.trans hvec
    have hmul := congrArg
      (((matrixAutoPrimeSL ^ (-n') : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ·) heq_vec
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← SpecialLinearGroup.coe_mul,
      ← SpecialLinearGroup.coe_mul, ← zpow_add, ← zpow_add, neg_add_cancel, zpow_zero,
      SpecialLinearGroup.coe_one, Matrix.one_mulVec, neg_add_eq_sub] at hmul
    exact hmul
  have hnn : n - n' = 0 := by
    by_contra hne
    have hp'0 : p'.1 = (((matrixAutoPrimeSL ^ (n - n') : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![p.1, p.2]) 0 := congrFun hrel 0
    have hp'1 : p'.2 = (((matrixAutoPrimeSL ^ (n - n') : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![p.1, p.2]) 1 := congrFun hrel 1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hreg := orbit_neg_region_of_abs_lt hp_lt (n - n') hlt
      rw [← hp'0, ← hp'1] at hreg
      have := abs_lt.mp hp'_lt; rw [abs_of_neg hreg.1] at hreg; omega
    · have hreg := orbit_pos_region_of_abs_lt hp_lt (n - n') hgt
      rw [← hp'0, ← hp'1] at hreg
      have := abs_lt.mp hp'_lt; omega
  have hneq : n' = n := by omega
  subst hneq
  rw [sub_self, zpow_zero, SpecialLinearGroup.coe_one, Matrix.one_mulVec] at hrel
  exact Prod.ext rfl (Prod.ext (congrFun hrel 0) (congrFun hrel 1))

private theorem isUnit_zmod_of_pos_indef {a : ℕ} {X Y : ℤ}
    (hcop : IsCoprime X Y) (hY : 0 ≤ Y) (heq : X ^ 2 - 2 * Y ^ 2 = -(a : ℤ)) :
    IsUnit (Y : ZMod a) := by
  have hcopN := coprime_snd_natAbs_of_indef hcop heq
  have hu0 : IsUnit ((Y.natAbs : ℕ) : ZMod a) := (ZMod.isUnit_iff_coprime Y.natAbs a).mpr hcopN
  rwa [← Int.cast_natCast, Int.natAbs_of_nonneg hY] at hu0

private theorem exists_properIndef_of_mem_sqCongruenceRoots {a j : ℕ} (ha : 2 ≤ a)
    (hj : j ∈ sqCongruenceRoots 2 a) :
    ∃ p ∈ fundProperIndefSolutions a, (a : ℤ) ∣ (p.2 * (j : ℤ) - p.1) := by
  set g := indefRpaf 2 (-(a : ℤ)) j
  have hdvd : (a : ℤ) ∣ ((j : ℤ) ^ 2 - 2) := (mem_sqCongruenceRoots.mp hj).2
  have hg_disc : g.discrim = 8 := by simpa using discrim_indefRpaf (neg_dvd.mpr hdvd)
  obtain ⟨ts, hts, _⟩ := exists_rightNeighborChain_principalIndefForm2 hg_disc
  set R : SL(2, ℤ) := rightNeighborProdSL ts
  set M : SL(2, ℤ) := matrixBSL * R⁻¹
  have hMinv : M⁻¹ • pellForm2 = g := by
    have hR : R • principalIndefForm2 = g := by
      rw [← hts, rightNeighborChain_eq_inv_smul, smul_smul, mul_inv_cancel, one_smul]
    rw [show M⁻¹ = R * matrixBSL⁻¹ by simp [M, mul_inv_rev], mul_smul,
      matrixBSL_inv_smul_pellForm2, hR]
  set x₀ : ℤ := M 0 0; set y₀ : ℤ := M 1 0
  have hdet₀ : x₀ * M 1 1 - M 0 1 * y₀ = 1 :=
    (Matrix.det_fin_two (M : Matrix (Fin 2) (Fin 2) ℤ)).symm.trans M.prop
  have hcop₀ : IsCoprime x₀ y₀ := ⟨M 1 1, -M 0 1, by linear_combination hdet₀⟩
  have hcoe : ((M⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.adjugate M :=
    SpecialLinearGroup.coe_inv M
  have h00 : M⁻¹ 0 0 = M 1 1 := by rw [hcoe, Matrix.adjugate_fin_two]; rfl
  have h01 : M⁻¹ 0 1 = -M 0 1 := by rw [hcoe, Matrix.adjugate_fin_two]; rfl
  have h10 : M⁻¹ 1 0 = -M 1 0 := by rw [hcoe, Matrix.adjugate_fin_two]; rfl
  have h11 : M⁻¹ 1 1 = M 0 0 := by rw [hcoe, Matrix.adjugate_fin_two]; rfl
  have heval₀ : x₀ ^ 2 - 2 * y₀ ^ 2 = -(a : ℤ) := by
    rw [← pellForm2_eval, show x₀ = M⁻¹ 1 1 from h11.symm,
      show y₀ = -M⁻¹ 1 0 from by rw [h10]; ring]
    calc pellForm2.eval (M⁻¹ 1 1) (-M⁻¹ 1 0)
        = (M⁻¹ • pellForm2).eval 1 0 := by rw [eval_smul]; simp
      _ = -(a : ℤ) := by rw [hMinv, eval_one_zero, indefRpaf_a]
  have hb_eq : M 0 1 * x₀ - 2 * M 1 1 * y₀ = (j : ℤ) := by
    have hb := congrArg BinaryQuadraticForm.b hMinv
    rw [smul_b, pellForm2_a, pellForm2_b, pellForm2_c, indefRpaf_b, h00, h01, h10, h11] at hb
    dsimp [x₀, y₀] at hb ⊢; linarith
  have hcong₀ : y₀ * (j : ℤ) + x₀ = -M 1 1 * (a : ℤ) := by
    calc y₀ * (j : ℤ) + x₀
        = y₀ * (M 0 1 * x₀ - 2 * M 1 1 * y₀) + x₀ * (x₀ * M 1 1 - M 0 1 * y₀) := by
            rw [hb_eq, hdet₀, mul_one]
      _ = M 1 1 * (x₀ ^ 2 - 2 * y₀ ^ 2) := by ring
      _ = -M 1 1 * (a : ℤ) := by rw [heval₀]; ring
  have hy₀_ne : y₀ ≠ 0 := fun hy0 ↦ by
    rw [hy0] at hcop₀ heval₀
    rcases Int.isUnit_iff.mp (isCoprime_zero_right.mp hcop₀) with h1 | h1 <;>
      (rw [h1] at heval₀; omega)
  have ⟨X', Y', hc', hY', heq', hdiv'⟩ : ∃ X' Y' : ℤ,
      IsCoprime X' Y' ∧ 0 < Y' ∧ X' ^ 2 - 2 * Y' ^ 2 = -(a : ℤ) ∧ (a : ℤ) ∣ (Y' * j - X') := by
    rcases lt_or_gt_of_ne hy₀_ne with hy_neg | hy_pos
    · exact ⟨x₀, -y₀, hcop₀.neg_right, by omega, by linear_combination heval₀,
        ⟨M 1 1, by linear_combination -hcong₀⟩⟩
    · exact ⟨-x₀, y₀, hcop₀.neg_left, hy_pos, by linear_combination heval₀,
        ⟨-M 1 1, by linear_combination hcong₀⟩⟩
  obtain ⟨⟨n, p⟩, ⟨hp, hvec⟩, _⟩ := existsUnique_zpow_fundProperIndefSolutions ha hc' hY' heq'
  have ⟨hpc, _, hpY, hpeq⟩ := mem_fundProperIndefSolutions.mp hp
  have : NeZero a := ⟨by omega⟩
  have hj_root : indefSolutionToRoot a X' Y' = j := by
    have hu : IsUnit (Y' : ZMod a) := isUnit_zmod_of_pos_indef hc' hY'.le heq'
    have hmod0 : ((Y' * (j : ℤ) - X' : ℤ) : ZMod a) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ a).mpr hdiv'
    push_cast at hmod0
    have hj_eq : (j : ZMod a) = (X' : ZMod a) * (Y' : ZMod a)⁻¹ := calc
      (j : ZMod a) = (Y' : ZMod a) * (j : ZMod a) * (Y' : ZMod a)⁻¹ := by
          rw [mul_right_comm, ZMod.mul_inv_of_unit _ hu, one_mul]
      _ = (X' : ZMod a) * (Y' : ZMod a)⁻¹ := by rw [sub_eq_zero.mp hmod0]
    rw [indefSolutionToRoot_def, ← hj_eq,
      ZMod.val_natCast_of_lt (mem_sqCongruenceRoots.mp hj).1]
  have hinv_root := indefSolutionToRoot_matrixAutoPrimeSL_zpow (by omega : 1 ≤ a) hpc hpeq n
  dsimp only at hinv_root
  have hX' : X' = (((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
      ![p.1, p.2]) 0 := congrFun hvec 0
  have hY'_eq : Y' = (((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
      ![p.1, p.2]) 1 := congrFun hvec 1
  rw [← hX', ← hY'_eq, hj_root] at hinv_root
  refine ⟨p, hp, ?_⟩
  have hup : IsUnit (p.2 : ZMod a) := isUnit_zmod_of_pos_indef hpc hpY.le hpeq
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
  rw [hinv_root, indefSolutionToRoot_def, ZMod.natCast_zmod_val, mul_left_comm,
    ZMod.mul_inv_of_unit _ hup, mul_one, sub_self]

/-- Bijection between `fundProperIndefSolutions a` and `sqCongruenceRoots 2 a` (and hence
`indefRpapfs 2 (-a)`) for $a \ge 2$, via `indefSolutionToRoot a`. -/
theorem card_fundProperIndefSolutions_eq_card_sqCongruenceRoots {a : ℕ} (ha : 2 ≤ a) :
    (fundProperIndefSolutions a).card = (sqCongruenceRoots 2 a).card ∧
      (fundProperIndefSolutions a).card = (indefRpapfs 2 (-(a : ℤ))).card := by
  have : NeZero a := ⟨by omega⟩
  have hmul_inv : ∀ p ∈ fundProperIndefSolutions a, (p.2 : ZMod a) * (p.2 : ZMod a)⁻¹ = 1 :=
      fun p hp ↦ by
    obtain ⟨hcop, _, hk_pos, heq⟩ := mem_fundProperIndefSolutions.mp hp
    exact ZMod.mul_inv_of_unit _ (isUnit_zmod_of_pos_indef hcop hk_pos.le heq)
  have hcong : ∀ p ∈ fundProperIndefSolutions a,
      (a : ℤ) ∣ (p.2 * (indefSolutionToRoot a p.1 p.2 : ℤ) - p.1) := fun p hp ↦ by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [indefSolutionToRoot_def, ZMod.natCast_zmod_val, mul_left_comm, hmul_inv p hp, mul_one,
      sub_self]
  have hcard : (fundProperIndefSolutions a).card = (sqCongruenceRoots 2 a).card := by
    refine Finset.card_bij (fun p _ ↦ indefSolutionToRoot a p.1 p.2) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hcop, _, hk_pos, heq⟩ := mem_fundProperIndefSolutions.mp hp
      set j := indefSolutionToRoot a p.1 p.2
      obtain ⟨q, hq⟩ := hcong p hp
      rw [mem_sqCongruenceRoots]
      refine ⟨ZMod.val_lt _, ?_⟩
      have hk_mul : p.2 ^ 2 * ((j : ℤ) ^ 2 - 2) =
          (a : ℤ) * (-1 + 2 * p.1 * q + (a : ℤ) * q ^ 2) := by
        linear_combination (p.2 * (j : ℤ) + p.1 + (a : ℤ) * q) * hq + heq
      have hcop_k2 : IsCoprime (a : ℤ) (p.2 ^ 2) := by
        have hc := Nat.isCoprime_iff_coprime.mpr (coprime_snd_natAbs_of_indef hcop heq)
        have hcZ : IsCoprime (p.2 : ℤ) (a : ℤ) := by
          simpa [Int.natAbs_of_nonneg hk_pos.le] using hc
        exact hcZ.symm.pow_right
      exact hcop_k2.dvd_of_dvd_mul_left ⟨_, hk_mul⟩
    · intro p₁ hp₁ p₂ hp₂ heq_j
      set j := indefSolutionToRoot a p₁.1 p₁.2
      have hc1 := hcong p₁ hp₁
      have hc2 : (a : ℤ) ∣ (p₂.2 * (j : ℤ) - p₂.1) := heq_j ▸ hcong p₂ hp₂
      obtain ⟨hcop1, hlt1, hk1, heq1⟩ := mem_fundProperIndefSolutions.mp hp₁
      obtain ⟨hcop2, hlt2, hk2, heq2⟩ := mem_fundProperIndefSolutions.mp hp₂
      have hbrah : (p₁.1 * p₂.1 - 2 * p₁.2 * p₂.2) ^ 2 -
          2 * (p₁.1 * p₂.2 - p₂.1 * p₁.2) ^ 2 = (a : ℤ) ^ 2 := by
        linear_combination (p₂.1 ^ 2 - 2 * p₂.2 ^ 2) * heq1 + (-(a : ℤ)) * heq2
      obtain ⟨v, hv⟩ : (a : ℤ) ∣ (p₁.1 * p₂.2 - p₂.1 * p₁.2) := by
        rw [show p₁.1 * p₂.2 - p₂.1 * p₁.2 =
            p₁.2 * (p₂.2 * (j : ℤ) - p₂.1) - p₂.2 * (p₁.2 * (j : ℤ) - p₁.1) by ring]
        exact dvd_sub (dvd_mul_of_dvd_right hc2 _) (dvd_mul_of_dvd_right hc1 _)
      have hy1_sq : p₁.2 ^ 2 < (a : ℤ) := by
        have : p₁.1 ^ 2 < p₁.2 ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hk1])
        linarith
      have hy2_sq : p₂.2 ^ 2 < (a : ℤ) := by
        have : p₂.1 ^ 2 < p₂.2 ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hk2])
        linarith
      have hy12 : p₁.2 * p₂.2 < (a : ℤ) := by
        have hsq : (p₁.2 * p₂.2) ^ 2 < (a : ℤ) ^ 2 := by nlinarith
        nlinarith
      have hv_abs_lt : |p₁.1 * p₂.2 - p₂.1 * p₁.2| < 2 * (a : ℤ) := by
        have h1 : |p₁.1| * p₂.2 < p₁.2 * p₂.2 := mul_lt_mul_of_pos_right hlt1 hk2
        have h2 : |p₂.1| * p₁.2 < p₂.2 * p₁.2 := mul_lt_mul_of_pos_right hlt2 hk1
        calc |p₁.1 * p₂.2 - p₂.1 * p₁.2|
            ≤ |p₁.1 * p₂.2| + |p₂.1 * p₁.2| := abs_sub _ _
          _ = |p₁.1| * p₂.2 + |p₂.1| * p₁.2 := by
              rw [abs_mul, abs_mul, abs_of_pos hk2, abs_of_pos hk1]
          _ < 2 * (p₁.2 * p₂.2) := by linarith
          _ < 2 * (a : ℤ) := by linarith
      have hv_abs : |v| < 2 := by
        have hmul_abs : (a : ℤ) * |v| < 2 * (a : ℤ) := by
          have ha_pos : (0 : ℤ) < a := by positivity
          calc (a : ℤ) * |v| = |((a : ℤ) * v)| := by rw [abs_mul, abs_of_pos ha_pos]
            _ = |p₁.1 * p₂.2 - p₂.1 * p₁.2| := by rw [hv]
            _ < 2 * (a : ℤ) := hv_abs_lt
        nlinarith
      have hv_ne_sq1 : v ^ 2 ≠ 1 := fun hv1 ↦ by
        have hsq3 : (p₁.1 * p₂.1 - 2 * p₁.2 * p₂.2) ^ 2 = 3 * (a : ℤ) ^ 2 := by
          rw [hv] at hbrah; linear_combination hbrah + 2 * (a : ℤ) ^ 2 * hv1
        have hdvd2 : ((a : ℤ)) ^ 2 ∣ (p₁.1 * p₂.1 - 2 * p₁.2 * p₂.2) ^ 2 := ⟨3, by linarith⟩
        obtain ⟨u, hu⟩ : (a : ℤ) ∣ (p₁.1 * p₂.1 - 2 * p₁.2 * p₂.2) :=
          (Int.pow_dvd_pow_iff two_ne_zero).mp hdvd2
        have hu2 : u ^ 2 = 3 := by
          have hmul3 : (a : ℤ) ^ 2 * u ^ 2 = 3 * (a : ℤ) ^ 2 := by
            rw [← hsq3, hu]; ring
          nlinarith [show (0 : ℤ) < (a : ℤ) ^ 2 by positivity]
        rcases le_or_gt 0 u with hu_nn | hu_neg
        · have : u ≤ 1 := by nlinarith
          rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl <;> norm_num at hu2
        · have : -1 ≤ u := by nlinarith
          have : u = -1 := by omega
          subst this; norm_num at hu2
      have hv0 : v = 0 := by
        rcases (show v = -1 ∨ v = 0 ∨ v = 1 by rw [abs_lt] at hv_abs; omega) with
          rfl | rfl | rfl
        · exact absurd (by norm_num) hv_ne_sq1
        · rfl
        · exact absurd (by norm_num) hv_ne_sq1
      have hprop : p₁.1 * p₂.2 = p₂.1 * p₁.2 := sub_eq_zero.mp (by rwa [hv0, mul_zero] at hv)
      have hk_eq : p₁.2 = p₂.2 := Int.eq_of_associated_of_nonneg
        (associated_of_dvd_dvd (hcop1.symm.dvd_of_dvd_mul_left ⟨p₂.1, by linarith⟩)
          (hcop2.symm.dvd_of_dvd_mul_left ⟨p₁.1, by linarith⟩)) hk1.le hk2.le
      exact Prod.ext (mul_right_cancel₀ hk1.ne' (by rw [← hk_eq] at hprop; exact hprop)) hk_eq
    · intro j hj
      obtain ⟨p, hp, hc⟩ := exists_properIndef_of_mem_sqCongruenceRoots ha hj
      refine ⟨p, hp, ?_⟩
      have hmod0 : ((p.2 * (j : ℤ) - p.1 : ℤ) : ZMod a) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ a).mpr hc
      push_cast at hmod0
      have hj_eq : (j : ZMod a) = (p.1 : ZMod a) * (p.2 : ZMod a)⁻¹ := calc
        (j : ZMod a) = (p.2 : ZMod a) * (j : ZMod a) * (p.2 : ZMod a)⁻¹ := by
            rw [mul_right_comm, hmul_inv p hp, one_mul]
        _ = (p.1 : ZMod a) * (p.2 : ZMod a)⁻¹ := by rw [sub_eq_zero.mp hmod0]
      rw [indefSolutionToRoot_def, ← hj_eq,
        ZMod.val_natCast_of_lt (mem_sqCongruenceRoots.mp hj).1]
  exact ⟨hcard, hcard.trans indefRpapfs_two_neg_eq_image.2.symm⟩

/-- **Lemma 18a** (`DescartesSteiner.tex`, lines 842–846): for $a \ge 2$, $X^2 - 2 Y^2 = -a$ has a
proper solution with $Y > 0$ iff $4 \nmid a$ and every odd prime factor of $a$ is $\equiv 1, 7
\pmod 8$. -/
theorem exists_properIndef_iff {a : ℕ} (ha : 2 ≤ a) :
    (∃ X Y : ℤ, IsCoprime X Y ∧ 0 < Y ∧ X ^ 2 - 2 * Y ^ 2 = -(a : ℤ)) ↔
      ¬ (4 ∣ a) ∧ ∀ p ∈ a.primeFactors, p ≠ 2 → (p % 8 = 1 ∨ p % 8 = 7) := by
  have heq_nonempty :
      (∃ X Y : ℤ, IsCoprime X Y ∧ 0 < Y ∧ X ^ 2 - 2 * Y ^ 2 = -(a : ℤ)) ↔
        (fundProperIndefSolutions a).Nonempty := by
    refine ⟨fun ⟨X, Y, hc, hY, heq⟩ ↦ ?_, fun ⟨⟨X, Y⟩, hp⟩ ↦ ?_⟩
    · obtain ⟨_, p, hp, _⟩ := exists_zpow_fundProperIndefSolutions_aux ha Y.toNat X Y le_rfl
        hc hY heq
      exact ⟨p, hp⟩
    · obtain ⟨hc, _, hY, heq⟩ := mem_fundProperIndefSolutions.mp hp
      exact ⟨X, Y, hc, hY, heq⟩
  rw [heq_nonempty, ← Finset.card_pos,
    (card_fundProperIndefSolutions_eq_card_sqCongruenceRoots ha).1, Finset.card_pos,
    sqCongruenceRoots_two_nonempty_iff (by omega)]

/-- Unrestricted variant of Lemma 18a without $Y > 0$ ($a \ge 2$). -/
theorem exists_properIndef_unrestricted_iff {a : ℕ} (ha : 2 ≤ a) :
    (∃ X Y : ℤ, IsCoprime X Y ∧ X ^ 2 - 2 * Y ^ 2 = -(a : ℤ)) ↔
      ¬ (4 ∣ a) ∧ ∀ p ∈ a.primeFactors, p ≠ 2 → (p % 8 = 1 ∨ p % 8 = 7) := by
  rw [← exists_properIndef_iff ha]
  refine ⟨fun ⟨X, Y, hcop, heq⟩ ↦ ?_, fun ⟨X, Y, hcop, _, heq⟩ ↦ ⟨X, Y, hcop, heq⟩⟩
  have hY_ne : Y ≠ 0 := fun hY0 ↦ by
    rw [hY0] at hcop heq
    rcases Int.isUnit_iff.mp (isCoprime_zero_right.mp hcop) with rfl | rfl <;> omega
  rcases lt_or_gt_of_ne hY_ne with hneg | hpos
  · exact ⟨X, -Y, hcop.neg_right, by omega, by linear_combination heq⟩
  · exact ⟨X, Y, hcop, hpos, heq⟩

/-- **Lemma 18b** (`DescartesSteiner.tex`, line 849): for solvable $a \ge 2$,
$|\mathrm{fundProperIndefSolutions}\ a| = 2^{P_1(a) + P_7(a)}$. -/
theorem card_fundProperIndefSolutions {a : ℕ} (ha : 2 ≤ a)
    (hsol : (fundProperIndefSolutions a).Nonempty) :
    (fundProperIndefSolutions a).card =
      2 ^ (primeFactorsMod8Count 1 a + primeFactorsMod8Count 7 a) := by
  have hc := (card_fundProperIndefSolutions_eq_card_sqCongruenceRoots ha).1; rw [hc]
  exact card_sqCongruenceRoots_two_of_nonempty (by omega)
    (Finset.card_pos.mp (hc ▸ Finset.card_pos.mpr hsol))

/-- Edge case $a = 1$ (Lemma 18a remark, line 847): $(1, 1)$ is a proper solution of
$X^2 - 2 Y^2 = -1$, and no ordered solution $0 < X < Y$ exists. -/
theorem sq_sub_two_mul_sq_eq_neg_one_no_ordered :
    ((1 : ℤ) ^ 2 - 2 * 1 ^ 2 = -1 ∧ IsCoprime (1 : ℤ) 1) ∧
      ∀ X Y : ℤ, 0 < X → X < Y → X ^ 2 - 2 * Y ^ 2 ≠ -1 :=
  ⟨⟨by norm_num, isCoprime_one_left⟩, fun X Y hX hXY ↦ by nlinarith⟩

/-- **Corollary 5a** (`DescartesSteiner.tex`, line 881): for any real solution of
$X^2 - 2 Y^2 = -a$ with $a > 0$ and $Y > 0$,
$|X| / Y = \sqrt{2} \sqrt{1 - a / (2 Y^2)} < \sqrt{2}$
and (when $X \ne 0$) $|X| / Y = \sqrt{2} / \sqrt{1 + a / X^2}$. -/
theorem pellNeg_ratio_lt_sqrt_two {X Y a : ℝ} (ha : 0 < a) (hY : 0 < Y)
    (heq : X ^ 2 - 2 * Y ^ 2 = -a) :
    |X| / Y = Real.sqrt 2 * Real.sqrt (1 - a / (2 * Y ^ 2)) ∧
      |X| / Y < Real.sqrt 2 ∧
      (X ≠ 0 → |X| / Y = Real.sqrt 2 / Real.sqrt (1 + a / X ^ 2)) := by
  have hY2 : 0 < Y ^ 2 := sq_pos_of_pos hY
  have h1 : (|X| / Y) ^ 2 = 2 * (1 - a / (2 * Y ^ 2)) := by
    rw [div_pow, sq_abs]; field_simp [hY.ne']; linarith
  have hnn : 0 ≤ 1 - a / (2 * Y ^ 2) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith [sq_nonneg X]
  have hsqrt1 : |X| / Y = Real.sqrt 2 * Real.sqrt (1 - a / (2 * Y ^ 2)) := by
    rw [← Real.sqrt_mul (by norm_num), ← h1, Real.sqrt_sq (by positivity)]
  have hlt : |X| / Y < Real.sqrt 2 := by
    have hsq_lt : (|X| / Y) ^ 2 < (Real.sqrt 2) ^ 2 := by
      rw [h1, Real.sq_sqrt (by norm_num)]
      have : 0 < a / (2 * Y ^ 2) := by positivity
      linarith
    nlinarith [Real.sqrt_nonneg 2, show (0 : ℝ) ≤ |X| / Y by positivity]
  refine ⟨hsqrt1, hlt, fun hX ↦ ?_⟩
  have hX2 : 0 < X ^ 2 := sq_pos_of_ne_zero hX
  have h2 : (|X| / Y) ^ 2 = 2 / (1 + a / X ^ 2) := by
    rw [div_pow, sq_abs]; field_simp [hY.ne', hX]; linarith
  rw [← Real.sqrt_div (by norm_num), ← h2, Real.sqrt_sq (by positivity)]

/-- **Corollary 5b upper bound** (`DescartesSteiner.tex`, line 885): every solution $(X, Y)$ of
$X^2 - 2 Y^2 = -a$ with $|X| < Y$ and $Y > 0$ satisfies $Y < \sqrt{a}$. -/
theorem fundProperIndefSolutions_lt_sqrt {a : ℕ} {X Y : ℤ} (hlt : |X| < Y)
    (heq : X ^ 2 - 2 * Y ^ 2 = -(a : ℤ)) (hY : 0 < Y) : (Y : ℝ) < Real.sqrt (a : ℝ) := by
  have hX2 : X ^ 2 < Y ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hY])
  have hY2 : (Y : ℝ) ^ 2 < (a : ℝ) := by exact_mod_cast (by linarith : Y ^ 2 < (a : ℤ))
  exact Real.lt_sqrt_of_sq_lt hY2

/-- Edge case $a = 2$ (counterexample to strict positivity $0 < X'$ in Corollary 5b):
`fundProperIndefSolutions 2 = {(0, 1)}` and `posFundProperIndefSolutions 2 = ∅`. -/
theorem fundProperIndefSolutions_two :
    fundProperIndefSolutions 2 = {(0, 1)} ∧ posFundProperIndefSolutions 2 = ∅ := by
  simp only [fundProperIndefSolutions_def, posFundProperIndefSolutions_def]; decide

/-- For solvable $a \ge 3$, every $(X, Y) \in \mathrm{fundProperIndefSolutions}\ a$ has $X \ne 0$,
$P_1(a) + P_7(a) \ge 1$, and
$|\mathrm{posFundProperIndefSolutions}\ a| = 2^{P_1(a) + P_7(a) - 1}$. -/
theorem card_posFundProperIndefSolutions {a : ℕ} (ha : 3 ≤ a)
    (hsol : (fundProperIndefSolutions a).Nonempty) :
    (∀ p ∈ fundProperIndefSolutions a, p.1 ≠ 0) ∧
      1 ≤ primeFactorsMod8Count 1 a + primeFactorsMod8Count 7 a ∧
      (posFundProperIndefSolutions a).card =
        2 ^ (primeFactorsMod8Count 1 a + primeFactorsMod8Count 7 a - 1) := by
  have hx_ne : ∀ p ∈ fundProperIndefSolutions a, p.1 ≠ 0 := fun p hp hx0 ↦ by
    obtain ⟨hcop, _, hY, heq⟩ := mem_fundProperIndefSolutions.mp hp
    rw [hx0] at hcop heq
    rcases Int.isUnit_iff.mp (isCoprime_zero_left.mp hcop) with h | h <;> (rw [h] at heq; omega)
  have hP_pos : 1 ≤ primeFactorsMod8Count 1 a + primeFactorsMod8Count 7 a := by
    have hc := (card_fundProperIndefSolutions_eq_card_sqCongruenceRoots (a := a) (by omega)).1
    obtain ⟨h4, hfac⟩ := (sqCongruenceRoots_two_nonempty_iff (m := a) (by omega)).mp
      (Finset.card_pos.mp (hc ▸ Finset.card_pos.mpr hsol))
    have hodd : ∃ p ∈ a.primeFactors, p ≠ 2 := by
      by_contra! hall2
      obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
      have hp2 : p = 2 := hall2 p (Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩)
      subst hp2; obtain ⟨b, rfl⟩ := hpa
      obtain ⟨q, hq, hqb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
      have hq2 : q = 2 :=
        hall2 q (Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_of_dvd_right hqb 2, by omega⟩)
      subst hq2; obtain ⟨c, rfl⟩ := hqb; exact h4 ⟨c, by ring⟩
    obtain ⟨p, hp_mem, hp2⟩ := hodd
    have hcnt (r : ℕ) (hr : p % 8 = r) : 0 < primeFactorsMod8Count r a := by
      rw [primeFactorsMod8Count_def, Finset.card_pos]
      exact ⟨p, Finset.mem_filter.mpr ⟨hp_mem, hr⟩⟩
    rcases hfac p hp_mem hp2 with h1 | h7
    · exact Nat.le_add_right_of_le (hcnt 1 h1)
    · exact Nat.le_add_left_of_le (hcnt 7 h7)
  refine ⟨hx_ne, hP_pos, ?_⟩
  let Spos : Finset (ℤ × ℤ) := (fundProperIndefSolutions a).filter (fun p ↦ 0 < p.1)
  let Sneg : Finset (ℤ × ℤ) := (fundProperIndefSolutions a).filter (fun p ↦ p.1 < 0)
  have hdisj : Disjoint Spos Sneg := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [Spos, Sneg, Finset.mem_filter] at h1 h2; omega
  have hunion : Spos ∪ Sneg = fundProperIndefSolutions a := by
    ext p; simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hp ↦
      (lt_or_gt_of_ne (hx_ne p hp)).elim (fun hn ↦ Or.inr ⟨hp, hn⟩) (fun hp0 ↦ Or.inl ⟨hp, hp0⟩)⟩
  have hbij_sign : Spos.card = Sneg.card := Finset.card_bij (fun p _ ↦ (-p.1, p.2))
    (fun p hp ↦ by
      simp only [Spos, Sneg, Finset.mem_filter, mem_fundProperIndefSolutions] at hp ⊢
      exact ⟨⟨hp.1.1.neg_left, by simpa using hp.1.2.1, hp.1.2.2.1,
        by linear_combination hp.1.2.2.2⟩, by linarith [hp.2]⟩)
    (fun _ _ _ _ h ↦ Prod.ext (neg_inj.mp (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    (fun q hq ↦ ⟨(-q.1, q.2), by
      simp only [Spos, Sneg, Finset.mem_filter, mem_fundProperIndefSolutions] at hq ⊢
      exact ⟨⟨hq.1.1.neg_left, by simpa using hq.1.2.1, hq.1.2.2.1,
        by linear_combination hq.1.2.2.2⟩, by linarith [hq.2]⟩, by simp⟩)
  have hbij_nat : (posFundProperIndefSolutions a).card = Spos.card := Finset.card_bij
    (fun p _ ↦ ((p.1 : ℤ), (p.2 : ℤ)))
    (fun p hp ↦ by
      obtain ⟨hp1, hlt, hcop, heq⟩ := mem_posFundProperIndefSolutions.mp hp
      simp only [Spos, Finset.mem_filter, mem_fundProperIndefSolutions]
      exact ⟨⟨Nat.isCoprime_iff_coprime.mpr hcop,
        by rw [abs_of_nonneg (by omega)]; exact_mod_cast hlt, by omega,
        by exact_mod_cast heq⟩, by omega⟩)
    (fun _ _ _ _ h ↦
      Prod.ext (Int.ofNat.inj (Prod.mk.inj h).1) (Int.ofNat.inj (Prod.mk.inj h).2))
    (fun q hq ↦ by
      simp only [Spos, Finset.mem_filter, mem_fundProperIndefSolutions] at hq
      obtain ⟨⟨hcop, hlt, hY, heq⟩, hX⟩ := hq
      rw [abs_of_pos hX] at hlt
      refine ⟨(q.1.toNat, q.2.toNat),
        mem_posFundProperIndefSolutions.mpr ⟨by omega, by omega, ?_, ?_⟩,
        Prod.ext (Int.toNat_of_nonneg hX.le) (Int.toNat_of_nonneg hY.le)⟩
      · rwa [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg hX.le, Int.toNat_of_nonneg hY.le]
      · zify; rw [Int.toNat_of_nonneg hX.le, Int.toNat_of_nonneg hY.le]; exact heq)
  have htot : 2 ^ (primeFactorsMod8Count 1 a + primeFactorsMod8Count 7 a) =
      2 * (posFundProperIndefSolutions a).card := by
    rw [← card_fundProperIndefSolutions (by omega) hsol, ← hunion,
      Finset.card_union_of_disjoint hdisj, ← hbij_sign, ← hbij_nat]; ring
  rw [show primeFactorsMod8Count 1 a + primeFactorsMod8Count 7 a =
    (primeFactorsMod8Count 1 a + primeFactorsMod8Count 7 a - 1) + 1 by omega, pow_succ'] at htot
  omega

/-! ### General Family I and Family II Orbits (Lemmata 12–14, Corollary 3, Examples 5 & 9) -/

/-- Family I orbit $(\mathbf{Auto}')^i (X', Y')^\top$ generated from a fundamental solution
$(X', Y')$. -/
def familyIOrbit (X' Y' i : ℤ) : Fin 2 → ℤ :=
  ((matrixAutoPrimeSL ^ i : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X', Y']

theorem familyIOrbit_def (X' Y' i : ℤ) :
    familyIOrbit X' Y' i =
      ((matrixAutoPrimeSL ^ i : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X', Y'] := by rfl

@[simp, grind =]
theorem familyIOrbit_zero (X' Y' : ℤ) : familyIOrbit X' Y' 0 = ![X', Y'] := by
  rw [familyIOrbit_def, zpow_zero, SpecialLinearGroup.coe_one, Matrix.one_mulVec]

theorem familyIOrbit_zero_fst (X' Y' : ℤ) : familyIOrbit X' Y' 0 0 = X' := by simp

theorem familyIOrbit_zero_snd (X' Y' : ℤ) : familyIOrbit X' Y' 0 1 = Y' := by simp

@[simp, grind =]
theorem familyIOrbit_one (X' Y' : ℤ) :
    familyIOrbit X' Y' 1 = ![3 * X' + 4 * Y', 2 * X' + 3 * Y'] := by
  rw [familyIOrbit_def, zpow_one, matrixAutoPrimeSL_mulVec]

/-- Conjugate Family II orbit $(\mathbf{Auto}')^i (-X', Y')^\top$. -/
def familyIIOrbit (X' Y' i : ℤ) : Fin 2 → ℤ :=
  ((matrixAutoPrimeSL ^ i : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![-X', Y']

theorem familyIIOrbit_def (X' Y' i : ℤ) :
    familyIIOrbit X' Y' i =
      ((matrixAutoPrimeSL ^ i : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![-X', Y'] := by rfl

@[simp, grind =]
theorem familyIIOrbit_zero (X' Y' : ℤ) : familyIIOrbit X' Y' 0 = ![-X', Y'] := by
  rw [familyIIOrbit_def, zpow_zero, SpecialLinearGroup.coe_one, Matrix.one_mulVec]

theorem familyIIOrbit_zero_fst (X' Y' : ℤ) : familyIIOrbit X' Y' 0 0 = -X' := by simp

theorem familyIIOrbit_zero_snd (X' Y' : ℤ) : familyIIOrbit X' Y' 0 1 = Y' := by simp

@[simp, grind =]
theorem familyIIOrbit_one (X' Y' : ℤ) :
    familyIIOrbit X' Y' 1 = ![-3 * X' + 4 * Y', -2 * X' + 3 * Y'] := by
  rw [familyIIOrbit_def, zpow_one, matrixAutoPrimeSL_mulVec,
    show 3 * (-X') + 4 * Y' = -3 * X' + 4 * Y' by ring,
    show 2 * (-X') + 3 * Y' = -2 * X' + 3 * Y' by ring]

/-- **Lemma 12** (`DescartesSteiner.tex`, lines 673–681): conjugate symmetry between Family II
at index $i$ and Family I at index $-i$. -/
theorem familyIIOrbit_eq_neg_fst_familyIOrbit (X' Y' i : ℤ) :
    familyIIOrbit X' Y' i 0 = -familyIOrbit X' Y' (-i) 0 ∧
      familyIIOrbit X' Y' i 1 = familyIOrbit X' Y' (-i) 1 := by
  rw [familyIIOrbit_def, familyIOrbit_def]
  set u := chebyshevS6 i - 3 * chebyshevS6 (i - 1)
  set v := 2 * chebyshevS6 (i - 1)
  have hi : ((matrixAutoPrimeSL ^ i : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      pellAutoPrimeMatrix 2 u v := by
    rw [coe_matrixAutoPrimeSL_zpow, pellAutoPrimeMatrix_def]
    (ext r c; fin_cases r <;> fin_cases c <;> simp [u, v]); ring
  have hneg : ((matrixAutoPrimeSL ^ (-i) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      pellAutoPrimeMatrix 2 u (-v) := by
    rw [zpow_neg, SpecialLinearGroup.coe_inv, hi, pellAutoPrimeMatrix_def,
      pellAutoPrimeMatrix_def, Matrix.adjugate_fin_two]
    ext r c; fin_cases r <;> fin_cases c <;> simp
  rw [hi, hneg, mulVec_pellAutoPrimeMatrix, mulVec_pellAutoPrimeMatrix]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨by ring, by ring⟩

/-- **Lemma 13a** (`DescartesSteiner.tex`, lines 686–690): sign and ordering regions along
Family I generated from $0 < X' < Y'$. -/
theorem familyIOrbit_regions {X' Y' : ℤ} (hX : 0 < X') (hXY : X' < Y') (i : ℤ) :
    (i = 0 → 0 < familyIOrbit X' Y' i 0 ∧ familyIOrbit X' Y' i 0 < familyIOrbit X' Y' i 1) ∧
      (0 < i → 0 < familyIOrbit X' Y' i 1 ∧
        familyIOrbit X' Y' i 1 < familyIOrbit X' Y' i 0) ∧
      (i < 0 → familyIOrbit X' Y' i 0 < 0 ∧ 0 < familyIOrbit X' Y' i 1 ∧
        familyIOrbit X' Y' i 1 < |familyIOrbit X' Y' i 0|) := by
  have habs : |X'| < Y' := by rwa [abs_of_pos hX]
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_, fun hi ↦ ?_⟩
  · subst hi; simp [hX, hXY]
  · simpa only [familyIOrbit_def] using orbit_pos_region_of_abs_lt habs i hi
  · simpa only [familyIOrbit_def] using orbit_neg_region_of_abs_lt habs i hi

/-- **Lemma 13b** (`DescartesSteiner.tex`, lines 692–696): sign and ordering regions along
conjugate Family II generated from $0 < X' < Y'$. -/
theorem familyIIOrbit_regions {X' Y' : ℤ} (hX : 0 < X') (hXY : X' < Y') (i : ℤ) :
    (i = 0 → familyIIOrbit X' Y' i 0 < 0 ∧ 0 < |familyIIOrbit X' Y' i 0| ∧
        |familyIIOrbit X' Y' i 0| < familyIIOrbit X' Y' i 1) ∧
      (0 < i → 0 < familyIIOrbit X' Y' i 1 ∧
        familyIIOrbit X' Y' i 1 < familyIIOrbit X' Y' i 0) ∧
      (i < 0 → familyIIOrbit X' Y' i 0 < 0 ∧ 0 < familyIIOrbit X' Y' i 1 ∧
        familyIIOrbit X' Y' i 1 < |familyIIOrbit X' Y' i 0|) := by
  have habs : |-X'| < Y' := by rwa [abs_neg, abs_of_pos hX]
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_, fun hi ↦ ?_⟩
  · subst hi; simp [hX, abs_of_pos hX, hXY]
  · simpa only [familyIIOrbit_def] using orbit_pos_region_of_abs_lt habs i hi
  · simpa only [familyIIOrbit_def] using orbit_neg_region_of_abs_lt habs i hi

/-- **Lemma 14a** (`DescartesSteiner.tex`, lines 733–746): $X_i$ increases strictly with $i$
(equivalently decreases with decreasing $i$) along Family I. -/
theorem familyIOrbit_strictMono_fst {X' Y' : ℤ} (hY : 0 < Y') (hneg : X' ^ 2 - 2 * Y' ^ 2 < 0) :
    StrictMono (fun i : ℤ ↦ familyIOrbit X' Y' i 0) :=
  matrixAutoPrimeSL_zpow_fst_strictMono hY hneg

/-- **Lemma 14b** (`DescartesSteiner.tex`, lines 733–746): $X_i$ increases strictly with $i$
along conjugate Family II. -/
theorem familyIIOrbit_strictMono_fst {X' Y' : ℤ} (hY : 0 < Y') (hneg : X' ^ 2 - 2 * Y' ^ 2 < 0) :
    StrictMono (fun i : ℤ ↦ familyIIOrbit X' Y' i 0) :=
  matrixAutoPrimeSL_zpow_fst_strictMono hY (by simpa only [neg_sq] using hneg)

/-- **Corollary 3** (`DescartesSteiner.tex`, lines 724–731), generalized to arbitrary $a \ge 1$:
any integer solution of $X^2 - 2 Y^2 = -a$ with $X \ne 0$ and $Y > 0$ satisfies
$\lceil \sqrt{a} / \sqrt{2} \rceil \le Y$. -/
theorem pellNeg_snd_ge_ceil_div_sqrt {X Y : ℤ} {a : ℕ} (hX : X ≠ 0) (hY : 0 < Y)
    (heq : X ^ 2 - 2 * Y ^ 2 = -(a : ℤ)) :
    ⌈Real.sqrt (a : ℝ) / Real.sqrt 2⌉ ≤ Y := by
  have hX2 : (1 : ℤ) ≤ X ^ 2 := sq_pos_of_ne_zero hX
  have ha_lt : (a : ℝ) < 2 * (Y : ℝ) ^ 2 := by exact_mod_cast (by linarith : (a : ℤ) < 2 * Y ^ 2)
  have hsqrt_lt : Real.sqrt (a : ℝ) < Real.sqrt 2 * (Y : ℝ) := by
    rw [← Real.sqrt_sq (by exact_mod_cast hY.le : (0 : ℝ) ≤ Y), ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hdiv_lt : Real.sqrt (a : ℝ) / Real.sqrt 2 < (Y : ℝ) :=
    (div_lt_iff₀' (Real.sqrt_pos.mpr (by norm_num))).mpr hsqrt_lt
  exact Int.ceil_le.mpr hdiv_lt.le

/-- Corollary 3 specialized to $a = s^2$: $\lceil s / \sqrt{2} \rceil \le Y$. -/
theorem pellNegSq_snd_ge_ceil_div_sqrt {X Y : ℤ} {s : ℕ} (hX : X ≠ 0) (hY : 0 < Y)
    (heq : X ^ 2 - 2 * Y ^ 2 = -(s : ℤ) ^ 2) :
    ⌈(s : ℝ) / Real.sqrt 2⌉ ≤ Y := by
  have h := pellNeg_snd_ge_ceil_div_sqrt hX hY (a := s ^ 2) (by push_cast; exact heq)
  simpa [Nat.cast_pow, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ s)] using h

private theorem nat_pos_pell_2737 {X Y : ℕ} (hX : 0 < X) (hXY : X < Y)
    (heq : (X : ℤ) ^ 2 - 2 * (Y : ℤ) ^ 2 = -2737) :
    (X = 1 ∧ Y = 37) ∨ (X = 25 ∧ Y = 41) ∨ (X = 31 ∧ Y = 43) ∨ (X = 41 ∧ Y = 47) := by
  have heqN : 2 * Y ^ 2 = 2737 + X ^ 2 := by zify; linarith
  have hX2 : 1 ≤ X ^ 2 := Nat.one_le_pow 2 X hX
  have hY_lo : 37 ≤ Y := by nlinarith
  have hY_hi : Y ≤ 52 := by
    have : X ^ 2 < Y ^ 2 := Nat.pow_lt_pow_left hXY (by decide)
    nlinarith
  have hbad {P : Prop} (m : ℕ) (h1 : m ^ 2 < X ^ 2) (h2 : X ^ 2 < (m + 1) ^ 2) : P := by
    exfalso; rcases le_or_gt X m with h | h <;> nlinarith
  have hsq (n : ℕ) (hn : X ^ 2 = n ^ 2) : X = n := by
    rcases le_or_gt X n with h | h <;> nlinarith
  interval_cases Y
  · obtain rfl := hsq 1 (by linarith); exact Or.inl ⟨rfl, rfl⟩
  · exact hbad 12 (by linarith) (by linarith)
  · exact hbad 17 (by linarith) (by linarith)
  · exact hbad 21 (by linarith) (by linarith)
  · obtain rfl := hsq 25 (by linarith); exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact hbad 28 (by linarith) (by linarith)
  · obtain rfl := hsq 31 (by linarith); exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact hbad 33 (by linarith) (by linarith)
  · exact hbad 36 (by linarith) (by linarith)
  · exact hbad 38 (by linarith) (by linarith)
  · obtain rfl := hsq 41 (by linarith); exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · exact hbad 43 (by linarith) (by linarith)
  · exact hbad 45 (by linarith) (by linarith)
  · exact hbad 47 (by linarith) (by linarith)
  · exact hbad 49 (by linarith) (by linarith)
  · exact hbad 51 (by linarith) (by linarith)

/-- **Example 5** (`DescartesSteiner.tex`, lines 506–508): for $a = 7 \cdot 17 \cdot 23 = 2737$,
there are $4 = 2^{1 + 2 - 1}$ positive proper fundamental solutions
`{(1, 37), (25, 41), (31, 43), (41, 47)}` with $0 < X < Y$, and their conjugate Family II
$i = 1$ partners are `(145, 109)`, `(89, 73)`, `(79, 67)`, and `(65, 59)`. -/
theorem example_5_pell_2737 :
    posFundProperIndefSolutions 2737 = {(1, 37), (25, 41), (31, 43), (41, 47)} ∧
      primeFactorsMod8Count 1 2737 = 1 ∧ primeFactorsMod8Count 7 2737 = 2 ∧
      (posFundProperIndefSolutions 2737).card = 4 ∧
      familyIIOrbit 1 37 1 = ![145, 109] ∧
      familyIIOrbit 25 41 1 = ![89, 73] ∧
      familyIIOrbit 31 43 1 = ![79, 67] ∧
      familyIIOrbit 41 47 1 = ![65, 59] := by
  have hsol : posFundProperIndefSolutions 2737 = {(1, 37), (25, 41), (31, 43), (41, 47)} := by
    ext ⟨X, Y⟩
    rw [mem_posFundProperIndefSolutions]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun ⟨hX, hXY, _, heq⟩ ↦ nat_pos_pell_2737 hX hXY heq, fun h ↦ ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨by decide, by decide, by decide, by norm_num⟩
  have hP1 : primeFactorsMod8Count 1 2737 = 1 := by
    rw [show (2737 : ℕ) = 7 * (17 * 23) by decide,
      primeFactorsMod8Count_mul_of_coprime (by decide),
      primeFactorsMod8Count_mul_of_coprime (by decide),
      primeFactorsMod8Count_prime_of_ne (by decide) (by decide),
      primeFactorsMod8Count_prime_of_eq (by decide) (by decide),
      primeFactorsMod8Count_prime_of_ne (by decide) (by decide)]
  have hP7 : primeFactorsMod8Count 7 2737 = 2 := by
    rw [show (2737 : ℕ) = 7 * (17 * 23) by decide,
      primeFactorsMod8Count_mul_of_coprime (by decide),
      primeFactorsMod8Count_mul_of_coprime (by decide),
      primeFactorsMod8Count_prime_of_eq (by decide) (by decide),
      primeFactorsMod8Count_prime_of_ne (by decide) (by decide),
      primeFactorsMod8Count_prime_of_eq (by decide) (by decide)]
  refine ⟨hsol, hP1, hP7, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsol]; decide
  all_goals (rw [familyIIOrbit_one]; norm_num)

private theorem sqCongruenceRoots_two_238 :
    sqCongruenceRoots 2 238 = {74, 108, 130, 164} := by
  have h2 : ∀ m ∈ Finset.range 2, ((m : ℤ) ^ 2 - 2) % 2 = 0 → m = 0 := by decide
  have h7 : ∀ m ∈ Finset.range 7, ((m : ℤ) ^ 2 - 2) % 7 = 0 → m = 3 ∨ m = 4 := by decide
  have h17 : ∀ m ∈ Finset.range 17, ((m : ℤ) ^ 2 - 2) % 17 = 0 → m = 6 ∨ m = 11 := by decide
  ext j; rw [mem_sqCongruenceRoots]; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hj, hd⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> norm_num⟩
  have hmod (p : ℕ) (hp : (p : ℤ) ∣ 238) : (((j % p : ℕ) : ℤ) ^ 2 - 2) % p = 0 := by
    have hpj : (p : ℤ) ∣ ((j : ℤ) ^ 2 - 2) := dvd_trans hp hd
    have hdiv : (j : ℤ) = (p : ℤ) * (j / p : ℕ) + (j % p : ℕ) := by
      exact_mod_cast (Nat.div_add_mod j p).symm
    have hdiff : ((j : ℤ) ^ 2 - 2) - (((j % p : ℕ) : ℤ) ^ 2 - 2) =
        (p : ℤ) * ((j / p : ℕ) * ((j : ℤ) + (j % p : ℕ))) := by rw [hdiv]; ring
    exact Int.emod_eq_zero_of_dvd (by
      simpa using dvd_sub hpj ⟨(j / p : ℕ) * ((j : ℤ) + (j % p : ℕ)), hdiff⟩)
  have h2' := h2 (j % 2) (Finset.mem_range.mpr (Nat.mod_lt j (by decide)))
    (hmod 2 ⟨119, by norm_num⟩)
  have h7' := h7 (j % 7) (Finset.mem_range.mpr (Nat.mod_lt j (by decide)))
    (hmod 7 ⟨34, by norm_num⟩)
  have h17' := h17 (j % 17) (Finset.mem_range.mpr (Nat.mod_lt j (by decide)))
    (hmod 17 ⟨14, by norm_num⟩)
  have h14 : j % 14 = 4 ∨ j % 14 = 10 := by rcases h7' with h7' | h7' <;> omega
  rcases h14 with h1 | h1 <;> rcases h17' with h2 | h2
  · have : j = 74 := by omega
    simp [this]
  · have : j = 130 := by omega
    simp [this]
  · have : j = 108 := by omega
    simp [this]
  · have : j = 164 := by omega
    simp [this]

private theorem nat_pos_pell_238 {X Y : ℕ} (hX : 0 < X) (hXY : X < Y)
    (heq : (X : ℤ) ^ 2 - 2 * (Y : ℤ) ^ 2 = -238) : (X = 2 ∧ Y = 11) ∨ (X = 10 ∧ Y = 13) := by
  have heqN : 2 * Y ^ 2 = 238 + X ^ 2 := by zify; linarith
  have hX2 : 1 ≤ X ^ 2 := Nat.one_le_pow 2 X hX
  have hY_lo : 11 ≤ Y := by nlinarith
  have hY_hi : Y ≤ 15 := by
    have : X ^ 2 < Y ^ 2 := Nat.pow_lt_pow_left hXY (by decide)
    nlinarith
  have hbad {P : Prop} (m : ℕ) (h1 : m ^ 2 < X ^ 2) (h2 : X ^ 2 < (m + 1) ^ 2) : P := by
    exfalso; rcases le_or_gt X m with h | h <;> nlinarith
  have hsq (n : ℕ) (hn : X ^ 2 = n ^ 2) : X = n := by
    rcases le_or_gt X n with h | h <;> nlinarith
  interval_cases Y
  · obtain rfl := hsq 2 (by linarith); exact Or.inl ⟨rfl, rfl⟩
  · exact hbad 7 (by linarith) (by linarith)
  · obtain rfl := hsq 10 (by linarith); exact Or.inr ⟨rfl, rfl⟩
  · exact hbad 12 (by linarith) (by linarith)
  · exact hbad 14 (by linarith) (by linarith)

/-- **Example 9** (`DescartesSteiner.tex`, lines 871–874): for $a = 2 \cdot 7 \cdot 17 = 238$,
there are $4$ congruence roots `{74, 108, 130, 164}`, explicit `rpapf`s reducing via
`[-3, 4, 2]`, `[-2, 5, 1]`, `[-1, 2, 2, 2, 2, 2, 2]`, and `[-1, 3, 2, 2, 2, 1]` to $[1, 2, -1]$,
corresponding Equation (39) vectors `(-10, 13)`, `(2, 11)`, `(-2, 11)`, and `(10, 13)`, and
`posFundProperIndefSolutions 238 = {(2, 11), (10, 13)}`. -/
theorem example_9_pell_238 :
    sqCongruenceRoots 2 238 = {74, 108, 130, 164} ∧
      indefRpapfs 2 (-238) =
        {⟨-238, 148, -23⟩, ⟨-238, 216, -49⟩, ⟨-238, 260, -71⟩, ⟨-238, 328, -113⟩} ∧
      rightNeighborChain (indefRpaf 2 (-238) 74) [-3, 4, 2] = principalIndefForm2 ∧
      rightNeighborChain (indefRpaf 2 (-238) 108) [-2, 5, 1] = principalIndefForm2 ∧
      rightNeighborChain (indefRpaf 2 (-238) 130) [-1, 2, 2, 2, 2, 2, 2] =
        principalIndefForm2 ∧
      rightNeighborChain (indefRpaf 2 (-238) 164) [-1, 3, 2, 2, 2, 1] = principalIndefForm2 ∧
      ((-matrixBSL : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
        (((rightNeighborProdSL [-3, 4, 2] : SL(2, ℤ))⁻¹ : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] = ![-10, 13] ∧
      ((-matrixBSL : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
        (((rightNeighborProdSL [-2, 5, 1] : SL(2, ℤ))⁻¹ : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] = ![2, 11] ∧
      ((-matrixBSL : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
        (((rightNeighborProdSL [-1, 2, 2, 2, 2, 2, 2] : SL(2, ℤ))⁻¹ : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] = ![-2, 11] ∧
      ((-matrixBSL : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
        (((rightNeighborProdSL [-1, 3, 2, 2, 2, 1] : SL(2, ℤ))⁻¹ : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] = ![10, 13] ∧
      posFundProperIndefSolutions 238 = {(2, 11), (10, 13)} := by
  have st (a b c t b' c' : ℤ) (hb : -b + 2 * c * t = b')
      (hc : a - b * t + c * t ^ 2 = c') :
      rightNeighborForm ⟨a, b, c⟩ t = ⟨c, b', c'⟩ := by subst hb hc; rw [rightNeighborForm_eq_mk]
  have hstep (t : ℤ) (ts : List ℤ) (x y x' y' : ℤ) (hx : t * x + y = x') (hy : -x = y') :
      (((rightNeighborProdSL (t :: ts) : SL(2, ℤ))⁻¹ : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![x, y] =
        (((rightNeighborProdSL ts : SL(2, ℤ))⁻¹ : SL(2, ℤ)) :
            Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![x', y'] := by
    have hmul : (((rightNeighborProdSL (t :: ts) : SL(2, ℤ))⁻¹ : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ) =
        (((rightNeighborProdSL ts : SL(2, ℤ))⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
          (((rightNeighborSL t : SL(2, ℤ))⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [rightNeighborProdSL_cons, mul_inv_rev, SpecialLinearGroup.coe_mul]
    rw [hmul, ← Matrix.mulVec_mulVec]; congr 1; rw [coe_rightNeighborSL_inv]; subst hx hy
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hB (x y x' : ℤ) (hx : x + y = x') :
      ((-matrixBSL : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
        (((rightNeighborProdSL ([] : List ℤ) : SL(2, ℤ))⁻¹ : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![x, y] = ![x', y] := by
    rw [rightNeighborProdSL_nil, inv_one, SpecialLinearGroup.coe_one, Matrix.one_mulVec,
      coe_neg_matrixBSL]
    subst hx; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have himg := indefRpapfs_two_neg_eq_image (a := 238)
  norm_num at himg
  have hrp : indefRpapfs 2 (-238) =
      {⟨-238, 148, -23⟩, ⟨-238, 216, -49⟩, ⟨-238, 260, -71⟩, ⟨-238, 328, -113⟩} := by
    rw [himg.1, sqCongruenceRoots_two_238]
    simp only [Finset.image_insert, Finset.image_singleton]
    rw [indefRpaf_eq_mk (-23) (by norm_num) (by norm_num),
      indefRpaf_eq_mk (-49) (by norm_num) (by norm_num),
      indefRpaf_eq_mk (-71) (by norm_num) (by norm_num),
      indefRpaf_eq_mk (-113) (by norm_num) (by norm_num)]
    norm_num
  refine ⟨sqCongruenceRoots_two_238, hrp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [indefRpaf_eq_mk (-23) (by norm_num) (by norm_num), rightNeighborChain_cons,
      st _ _ _ _ (-10) (-1) rfl rfl, rightNeighborChain_cons, st _ _ _ _ 2 1 rfl rfl,
      rightNeighborChain_cons, st _ _ _ _ 2 (-1) rfl rfl, rightNeighborChain_nil,
      principalIndefForm2_def]
  · rw [indefRpaf_eq_mk (-49) (by norm_num) (by norm_num), rightNeighborChain_cons,
      st _ _ _ _ (-20) (-2) rfl rfl, rightNeighborChain_cons, st _ _ _ _ 0 1 rfl rfl,
      rightNeighborChain_cons, st _ _ _ _ 2 (-1) rfl rfl, rightNeighborChain_nil,
      principalIndefForm2_def]
  · rw [indefRpaf_eq_mk (-71) (by norm_num) (by norm_num), rightNeighborChain_cons,
      st _ _ _ _ (-118) (-49) rfl rfl, rightNeighborChain_cons, st _ _ _ _ (-78) (-31) rfl rfl,
      rightNeighborChain_cons, st _ _ _ _ (-46) (-17) rfl rfl, rightNeighborChain_cons,
      st _ _ _ _ (-22) (-7) rfl rfl, rightNeighborChain_cons, st _ _ _ _ (-6) (-1) rfl rfl,
      rightNeighborChain_cons, st _ _ _ _ 2 1 rfl rfl, rightNeighborChain_cons,
      st _ _ _ _ 2 (-1) rfl rfl, rightNeighborChain_nil, principalIndefForm2_def]
  · rw [indefRpaf_eq_mk (-113) (by norm_num) (by norm_num), rightNeighborChain_cons,
      st _ _ _ _ (-102) (-23) rfl rfl, rightNeighborChain_cons, st _ _ _ _ (-36) (-14) rfl rfl,
      rightNeighborChain_cons, st _ _ _ _ (-20) (-7) rfl rfl, rightNeighborChain_cons,
      st _ _ _ _ (-8) (-2) rfl rfl, rightNeighborChain_cons, st _ _ _ _ 0 1 rfl rfl,
      rightNeighborChain_cons, st _ _ _ _ 2 (-1) rfl rfl, rightNeighborChain_nil,
      principalIndefForm2_def]
  · rw [hstep (-3) [4, 2] 1 0 (-3) (-1) rfl rfl, hstep 4 [2] (-3) (-1) (-13) 3 rfl rfl,
      hstep 2 [] (-13) 3 (-23) 13 rfl rfl, hB (-23) 13 (-10) rfl]
  · rw [hstep (-2) [5, 1] 1 0 (-2) (-1) rfl rfl, hstep 5 [1] (-2) (-1) (-11) 2 rfl rfl,
      hstep 1 [] (-11) 2 (-9) 11 rfl rfl, hB (-9) 11 2 rfl]
  · rw [hstep (-1) [2, 2, 2, 2, 2, 2] 1 0 (-1) (-1) rfl rfl,
      hstep 2 [2, 2, 2, 2, 2] (-1) (-1) (-3) 1 rfl rfl,
      hstep 2 [2, 2, 2, 2] (-3) 1 (-5) 3 rfl rfl,
      hstep 2 [2, 2, 2] (-5) 3 (-7) 5 rfl rfl,
      hstep 2 [2, 2] (-7) 5 (-9) 7 rfl rfl,
      hstep 2 [2] (-9) 7 (-11) 9 rfl rfl,
      hstep 2 [] (-11) 9 (-13) 11 rfl rfl, hB (-13) 11 (-2) rfl]
  · rw [hstep (-1) [3, 2, 2, 2, 1] 1 0 (-1) (-1) rfl rfl,
      hstep 3 [2, 2, 2, 1] (-1) (-1) (-4) 1 rfl rfl,
      hstep 2 [2, 2, 1] (-4) 1 (-7) 4 rfl rfl,
      hstep 2 [2, 1] (-7) 4 (-10) 7 rfl rfl,
      hstep 2 [1] (-10) 7 (-13) 10 rfl rfl,
      hstep 1 [] (-13) 10 (-3) 13 rfl rfl, hB (-3) 13 10 rfl]
  · ext ⟨X, Y⟩; rw [mem_posFundProperIndefSolutions]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun ⟨hX, hXY, _, heq⟩ ↦ nat_pos_pell_238 hX hXY heq, fun h ↦ ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by decide, by decide, by decide, by norm_num⟩

end Papers.arxiv_2503_08631

end
