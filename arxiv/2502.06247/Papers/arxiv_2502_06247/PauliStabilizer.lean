module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamoru Shibata, "Advance sharing for
   stabilizer-based quantum secret sharing schemes", arXiv:2502.06247 (v1),
   https://arxiv.org/abs/2502.06247v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06247.PauliOperators

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Multi-Qudit Pauli Group and Quantum Stabilizer Codes

This module formalizes the $n$-qudit Pauli group $E_n$, the symplectic projection
$f : E_n \to \mathbb{F}_p^{2n}$, commutative stabilizer subgroups $S \le E_n$, their
isotropic linear codes $f(S) \le f(S)^\perp$, and their simultaneous eigenspaces $Q(S, \chi)$
of complex dimension $p^{n - \dim f(S)}$.

## Main declarations

- `Papers.arxiv_2502_06247.pauliGroup`, `Papers.arxiv_2502_06247.pauliGroupElem`,
  `Papers.arxiv_2502_06247.pauliScalar`: the $n$-qudit Pauli group $E_n$, element
  constructor, cardinality `natCard_pauliGroup`, and non-commutativity
  `pauliGroup_noncommutative`.
- `Papers.arxiv_2502_06247.pauliToSymplectic`: the symplectic quotient map
  $f : E_n \to \mathbb{F}_p^{2n}$ and commutation equivalence `commute_iff_symplecticForm_eq_zero`.
- `Papers.arxiv_2502_06247.IsStabilizer`, `Papers.arxiv_2502_06247.stabilizerCode`,
  `Papers.arxiv_2502_06247.stabilizerCode_le_symplecticDual`: commutative stabilizers and the
  isotropic $\mathbb{F}_p$-subspace $f(S)$.
- `Papers.arxiv_2502_06247.IsCompatibleChar`, `Papers.arxiv_2502_06247.exists_isCompatibleChar`,
  `Papers.arxiv_2502_06247.stabilizerCodespace`,
  `Papers.arxiv_2502_06247.stabilizerProjector`,
  `Papers.arxiv_2502_06247.finrank_stabilizerCodespace`: simultaneous eigenspaces $Q(S, \chi)$,
  existence of compatible characters, orthogonal projector, and the exact dimension formula
  $\dim_{\mathbb{C}} Q(S, \chi) = p^{|\iota| - \dim_{\mathbb{F}_p} f(S)}$.

## Source correspondence

- `arXiv.tex` (`arXiv:2502.06247v1`), Section 2.1
  (`arXiv.tex:105-128`):
  - $E_n$ as a finite non-commutative group (`arXiv.tex:105-106`): `pauliGroup`,
    `natCard_pauliGroup`, `pauliGroup_noncommutative`.
  - Stabilizers and $[[n, k]]_p$ codespaces $Q(S)$ (`arXiv.tex:111-116`): `IsStabilizer`,
    `stabilizerCodespace`, `exists_isCompatibleChar`, `finrank_stabilizerCodespace`.
  - Mapping $f$ and $\mathbb{F}_p$-linearity of $f(S)$ (`arXiv.tex:126-128`):
    `pauliToSymplectic`, `stabilizerCode`, `stabilizerCode_le_symplecticDual`.

## Formalization Notes

None in this module (`pauliGroup_noncommutative` makes explicit the standing hypothesis
`[Nonempty ι]`, corresponding to $n \ge 1$).
-/

public section

namespace Papers.arxiv_2502_06247

open Complex Matrix
open scoped BigOperators

section RootPowHelpers

private lemma pow_val_add' {p : ℕ} [NeZero p] {ω : ℂ} (hω : ω ^ p = 1) (a b : ZMod p) :
    ω ^ (a + b).val = ω ^ a.val * ω ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  have hdiv := Nat.div_add_mod (a.val + b.val) p
  have hpow : ω ^ (p * ((a.val + b.val) / p) + (a.val + b.val) % p) =
      ω ^ ((a.val + b.val) % p) := by
    rw [pow_add, pow_mul, hω, one_pow, one_mul]
  rw [hdiv] at hpow
  exact hpow.symm

private lemma norm_eq_one' {p : ℕ} [NeZero p] {ω : ℂ} (hω : ω ^ p = 1) : ‖ω‖ = 1 := by
  have hp : p ≠ 0 := NeZero.ne p
  have hpow : ‖ω‖ ^ p = 1 := by rw [← norm_pow, hω, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg ω) hp).mp hpow

private lemma star_pow_val' {p : ℕ} [NeZero p] {ω : ℂ} (hω : ω ^ p = 1) (a : ZMod p) :
    star (ω ^ a.val) = ω ^ (-a).val := by
  have h1 : star ω * ω = 1 := by
    rw [Complex.star_def, Complex.conj_mul', norm_eq_one' hω]
    norm_num
  have hstar_mul : star (ω ^ a.val) * ω ^ a.val = 1 := by
    rw [star_pow, ← mul_pow, h1, one_pow]
  have hmul : ω ^ (-a).val * ω ^ a.val = 1 := by
    rw [← pow_val_add' hω, neg_add_cancel, ZMod.val_zero, pow_zero]
  have hne : ω ^ a.val ≠ 0 := fun h0 ↦ one_ne_zero (by
    rw [h0, mul_zero] at hstar_mul
    exact hstar_mul.symm)
  exact mul_right_cancel₀ hne (hstar_mul.trans hmul.symm)

end RootPowHelpers

section PauliGroupDef

private lemma scalar_pauliWord_mem_unitaryGroup {p : ℕ} [NeZero p] {ω : ℂ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hω : ω ^ p = 1) (i : ZMod p)
    (a b : ι → ZMod p) :
    ω ^ i.val • pauliWord p ω a b ∈ Matrix.unitaryGroup (ι → ZMod p) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    smul_mul_smul_comm, pauliWord_mul_conjTranspose_self hω, star_pow_val' hω,
    ← pow_val_add' hω, add_neg_cancel, ZMod.val_zero, pow_zero, one_smul]

/-- The `ι`-qudit Pauli group `E_n = { ω^i M(a | b) } ≤ unitaryGroup (ι → ZMod p) ℂ`. -/
def pauliGroup (p : ℕ) [Fact p.Prime] (ω : ℂ) (hω : IsPrimitiveRoot ω p) (ι : Type*)
    [Fintype ι] [DecidableEq ι] :
    Subgroup (Matrix.unitaryGroup (ι → ZMod p) ℂ) where
  carrier := {U | ∃ (i : ZMod p) (a b : ι → ZMod p),
    (U : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) = ω ^ i.val • pauliWord p ω a b}
  one_mem' := ⟨0, 0, 0, by simp⟩
  mul_mem' := by
    rintro U V ⟨i, a, b, hU⟩ ⟨j, c, d, hV⟩
    refine ⟨i + j + b ⬝ᵥ c, a + c, b + d, ?_⟩
    rw [Submonoid.coe_mul, hU, hV, smul_mul_smul_comm, pauliWord_mul hω.pow_eq_one, smul_smul,
      ← pow_val_add' hω.pow_eq_one, ← pow_val_add' hω.pow_eq_one]
  inv_mem' := by
    rintro U ⟨i, a, b, hU⟩
    refine ⟨-i + a ⬝ᵥ b, -a, -b, ?_⟩
    rw [Matrix.UnitaryGroup.inv_apply, Matrix.star_eq_conjTranspose, hU, Matrix.conjTranspose_smul,
      pauliWord_conjTranspose hω.pow_eq_one, smul_smul, star_pow_val' hω.pow_eq_one,
      ← pow_val_add' hω.pow_eq_one]

variable {p : ℕ} [Fact p.Prime] {ω : ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Membership characterization for `pauliGroup`. -/
@[simp, grind =]
theorem mem_pauliGroup_iff (hω : IsPrimitiveRoot ω p)
    {U : Matrix.unitaryGroup (ι → ZMod p) ℂ} :
    U ∈ pauliGroup p ω hω ι ↔
      ∃ (i : ZMod p) (a b : ι → ZMod p),
        (U : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) = ω ^ i.val • pauliWord p ω a b := by
  rfl

/-- Constructor for elements of `pauliGroup`. -/
def pauliGroupElem (hω : IsPrimitiveRoot ω p) (i : ZMod p) (a b : ι → ZMod p) :
    pauliGroup p ω hω ι :=
  ⟨⟨ω ^ i.val • pauliWord p ω a b, scalar_pauliWord_mem_unitaryGroup hω.pow_eq_one i a b⟩,
    ⟨i, a, b, rfl⟩⟩

/-- Matrix representation of an element of `pauliGroup`. -/
def pauliMat {hω : IsPrimitiveRoot ω p} (g : pauliGroup p ω hω ι) :
    Matrix (ι → ZMod p) (ι → ZMod p) ℂ :=
  (g.1 : Matrix (ι → ZMod p) (ι → ZMod p) ℂ)

/-- Definitional expansion of `pauliMat`. -/
theorem pauliMat_def {hω : IsPrimitiveRoot ω p} (g : pauliGroup p ω hω ι) :
    pauliMat g = (g.1 : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) := by rfl

@[simp]
theorem pauliMat_one {hω : IsPrimitiveRoot ω p} :
    pauliMat (1 : pauliGroup p ω hω ι) = 1 := by rfl

@[simp]
theorem pauliMat_mul {hω : IsPrimitiveRoot ω p} (g h : pauliGroup p ω hω ι) :
    pauliMat (g * h) = pauliMat g * pauliMat h := by rfl

@[simp]
theorem pauliMat_inv {hω : IsPrimitiveRoot ω p} (g : pauliGroup p ω hω ι) :
    pauliMat g⁻¹ = (pauliMat g)ᴴ := by
  rw [pauliMat_def]
  change ((g.1⁻¹ : Matrix.unitaryGroup (ι → ZMod p) ℂ) : Matrix _ _ ℂ) = (pauliMat g)ᴴ
  rw [Matrix.UnitaryGroup.inv_apply]
  rfl

@[simp]
theorem pauliMat_pow {hω : IsPrimitiveRoot ω p} (g : pauliGroup p ω hω ι) (k : ℕ) :
    pauliMat (g ^ k) = pauliMat g ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pauliMat_mul, ih, pow_succ]

@[simp]
theorem pauliMat_pauliGroupElem {hω : IsPrimitiveRoot ω p} (i : ZMod p) (a b : ι → ZMod p) :
    pauliMat (pauliGroupElem hω i a b) = ω ^ i.val • pauliWord p ω a b := by rfl

theorem pauliMat_injective {hω : IsPrimitiveRoot ω p} :
    Function.Injective (pauliMat (p := p) (ω := ω) (hω := hω) (ι := ι)) :=
  fun _ _ h ↦ Subtype.ext (Subtype.ext h)

/-- Central scalar element `ω ^ i • 1` in `pauliGroup`. -/
def pauliScalar (hω : IsPrimitiveRoot ω p) (i : ZMod p) : pauliGroup p ω hω ι :=
  pauliGroupElem hω i 0 0

/-- Matrix coercion of `pauliScalar`. -/
@[simp, grind =]
theorem pauliMat_pauliScalar (hω : IsPrimitiveRoot ω p) (i : ZMod p) :
    pauliMat (pauliScalar (ι := ι) hω i) = ω ^ i.val • 1 := by
  simp [pauliScalar]

/-- Product of central scalars. -/
@[simp]
theorem pauliScalar_mul (hω : IsPrimitiveRoot ω p) (i j : ZMod p) :
    pauliScalar (ι := ι) hω i * pauliScalar hω j = pauliScalar hω (i + j) := by
  apply pauliMat_injective
  rw [pauliMat_mul, pauliMat_pauliScalar, pauliMat_pauliScalar, pauliMat_pauliScalar,
    smul_mul_smul_comm, one_mul, ← pow_val_add' hω.pow_eq_one]

/-- Zero scalar equals `1`. -/
@[simp]
theorem pauliScalar_zero (hω : IsPrimitiveRoot ω p) :
    pauliScalar (ι := ι) hω 0 = 1 := by
  apply pauliMat_injective; simp

/-- Power of a central scalar. -/
@[simp]
theorem pauliScalar_pow (hω : IsPrimitiveRoot ω p) (i : ZMod p) (k : ℕ) :
    pauliScalar (ι := ι) hω i ^ k = pauliScalar hω ((k : ZMod p) * i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pauliScalar_mul]
    congr 1; push_cast; ring

/-- Uniqueness of coordinates `(i, a, b)` for elements of `pauliGroup`. -/
theorem pauliGroupElem_injective (hω : IsPrimitiveRoot ω p) :
    Function.Injective (fun x : ZMod p × (ι → ZMod p) × (ι → ZMod p) ↦
      pauliGroupElem (ι := ι) hω x.1 x.2.1 x.2.2) := by
  rintro ⟨i, a, b⟩ ⟨j, c, d⟩ heq
  have hmat : ω ^ i.val • pauliWord p ω a b = ω ^ j.val • pauliWord p ω c d :=
    congrArg pauliMat heq
  have htr := congrArg (fun M ↦ ((pauliWord p ω a b)ᴴ * M).trace) hmat
  simp only [mul_smul_comm, Matrix.trace_smul,
    pauliWord_conjTranspose_mul_self hω.pow_eq_one, Matrix.trace_one, Fintype.card_fun,
    ZMod.card p, trace_conjTranspose_pauliWord_mul hω, smul_eq_mul] at htr
  have hpow_ne : ω ^ i.val ≠ 0 := pow_ne_zero _ (hω.ne_zero (Fact.out : p.Prime).ne_zero)
  have hdim_ne : ((p ^ Fintype.card ι : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  by_cases hab : a = c ∧ b = d
  · rcases hab with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte] at htr
    have hω_eq : ω ^ i.val = ω ^ j.val := mul_right_cancel₀ hdim_ne htr
    have hi : i = j := ZMod.val_injective p (hω.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) hω_eq)
    exact Prod.ext hi (Prod.ext rfl rfl)
  · simp only [hab, ↓reduceIte, mul_zero] at htr
    exact absurd (mul_eq_zero.mp htr) (by push Not; exact ⟨hpow_ne, hdim_ne⟩)

/-- Exact order `Nat.card (pauliGroup p ω hω ι) = p ^ (2 * |ι| + 1)`. -/
theorem natCard_pauliGroup (hω : IsPrimitiveRoot ω p) :
    Nat.card (pauliGroup p ω hω ι) = p ^ (2 * Fintype.card ι + 1) := by
  have hbij : Function.Bijective (fun x : ZMod p × (ι → ZMod p) × (ι → ZMod p) ↦
      pauliGroupElem (ι := ι) hω x.1 x.2.1 x.2.2) := by
    refine ⟨pauliGroupElem_injective hω, fun g ↦ ?_⟩
    obtain ⟨i, a, b, hg⟩ := g.2
    refine ⟨(i, a, b), pauliMat_injective ?_⟩
    rw [pauliMat_pauliGroupElem, pauliMat_def]
    exact hg.symm
  rw [Nat.card_congr (Equiv.ofBijective _ hbij).symm, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, ZMod.card p]
  ring

/-- For `[Nonempty ι]`, `pauliGroup` is non-commutative. -/
theorem pauliGroup_noncommutative (hω : IsPrimitiveRoot ω p) [Nonempty ι] :
    ∃ g h : pauliGroup p ω hω ι, g * h ≠ h * g := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  let g := pauliGroupElem (ι := ι) hω 0 (Pi.single j₀ 1) 0
  let h := pauliGroupElem (ι := ι) hω 0 0 (Pi.single j₀ 1)
  refine ⟨g, h, fun heq ↦ ?_⟩
  have hmat := congrArg pauliMat heq
  have hcomm : pauliWord p ω (Pi.single j₀ 1) 0 * pauliWord p ω 0 (Pi.single j₀ 1) =
      pauliWord p ω 0 (Pi.single j₀ 1) * pauliWord p ω (Pi.single j₀ 1) 0 := by
    simpa [g, h] using hmat
  rw [pauliWord_mul_comm hω.pow_eq_one] at hcomm
  have hsymp : -TauCeti.symplecticForm ((Pi.single j₀ (1 : ZMod p)), (0 : ι → ZMod p))
      (0, Pi.single j₀ 1) = -1 := by
    simp [TauCeti.symplecticForm_apply]
  rw [hsymp] at hcomm
  have hne : pauliWord p ω 0 (Pi.single j₀ 1) * pauliWord p ω (Pi.single j₀ 1) 0 ≠ 0 := by
    intro hz
    have hmul := congrArg (fun M ↦ M * (pauliWord p ω (Pi.single j₀ 1) 0)ᴴ *
      (pauliWord p ω 0 (Pi.single j₀ 1))ᴴ) hz
    simp only [mul_assoc, pauliWord_mul_conjTranspose_self hω.pow_eq_one, mul_one,
      zero_mul] at hmul
    have h10 : (1 : ℂ) = 0 := by
      simpa using congr_fun₂ hmul (0 : ι → ZMod p) (0 : ι → ZMod p)
    exact one_ne_zero h10
  have hω1 : ω ^ (-1 : ZMod p).val = 1 := smul_left_injective ℂ hne (by simpa using hcomm)
  have hpos : (-1 : ZMod p).val ≠ 0 := fun hz ↦ by
    have hneg1 : (-1 : ZMod p) = 0 := (ZMod.val_eq_zero _).mp hz
    have h01 : (1 : ZMod p) = 0 := by linear_combination -hneg1
    exact one_ne_zero h01
  exact hω.pow_ne_one_of_pos_of_lt hpos (ZMod.val_lt (-1)) hω1

/-- The canonical projection `f : E_n → F_p^{2n}` mapping `ω^i M(a | b) ↦ (a, b)`. -/
noncomputable def pauliToSymplectic (hω : IsPrimitiveRoot ω p) :
    pauliGroup p ω hω ι → (ι → ZMod p) × (ι → ZMod p) :=
  fun g ↦ (Classical.choose (Classical.choose_spec g.2),
    Classical.choose (Classical.choose_spec (Classical.choose_spec g.2)))

/-- `pauliToSymplectic` recovers `(a, b)` on `pauliGroupElem hω i a b`. -/
@[simp, grind =]
theorem pauliToSymplectic_elem (hω : IsPrimitiveRoot ω p) (i : ZMod p) (a b : ι → ZMod p) :
    pauliToSymplectic hω (pauliGroupElem hω i a b) = (a, b) := by
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (pauliGroupElem (ι := ι) hω i a b).2))
  let i' := Classical.choose (pauliGroupElem (ι := ι) hω i a b).2
  let a' := Classical.choose (Classical.choose_spec
    (pauliGroupElem (ι := ι) hω i a b).2)
  let b' := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (pauliGroupElem (ι := ι) hω i a b).2))
  have heq : pauliGroupElem (ι := ι) hω i' a' b' = pauliGroupElem hω i a b := by
    apply pauliMat_injective
    rw [pauliMat_pauliGroupElem, pauliMat_pauliGroupElem]
    exact hspec.symm
  have hinj := pauliGroupElem_injective hω (show (fun x : ZMod p × (ι → ZMod p) × (ι → ZMod p) ↦
    pauliGroupElem (ι := ι) hω x.1 x.2.1 x.2.2) (i', a', b') =
      (fun x : ZMod p × (ι → ZMod p) × (ι → ZMod p) ↦
    pauliGroupElem (ι := ι) hω x.1 x.2.1 x.2.2) (i, a, b) from heq)
  exact Prod.ext (congrArg (fun x ↦ x.2.1) hinj) (congrArg (fun x ↦ x.2.2) hinj)

/-- Every element `g ∈ E_n` equals `ω^i • M(f(g).1 | f(g).2)` for some `i : ZMod p`. -/
theorem eq_pauliGroupElem_pauliToSymplectic (hω : IsPrimitiveRoot ω p)
    (g : pauliGroup p ω hω ι) :
    ∃ i : ZMod p,
      g = pauliGroupElem hω i (pauliToSymplectic hω g).1 (pauliToSymplectic hω g).2 := by
  obtain ⟨i, a, b, hg⟩ := g.2
  have hg_eq : g = pauliGroupElem hω i a b := by
    apply pauliMat_injective
    rw [pauliMat_def, pauliMat_pauliGroupElem]
    exact hg
  subst hg_eq
  exact ⟨i, by simp⟩

/-- `pauliToSymplectic` sends `1` to `0`. -/
@[simp]
theorem pauliToSymplectic_one (hω : IsPrimitiveRoot ω p) :
    pauliToSymplectic hω (1 : pauliGroup p ω hω ι) = 0 := by
  have h1 : (1 : pauliGroup p ω hω ι) = pauliGroupElem hω 0 0 0 := pauliMat_injective (by simp)
  rw [h1, pauliToSymplectic_elem]; rfl

/-- `pauliToSymplectic` sends `pauliScalar` to `0`. -/
@[simp]
theorem pauliToSymplectic_pauliScalar (hω : IsPrimitiveRoot ω p) (i : ZMod p) :
    pauliToSymplectic hω (pauliScalar (ι := ι) hω i) = 0 :=
  pauliToSymplectic_elem hω i 0 0

/-- `pauliToSymplectic` is an additive group homomorphism `E_n → F_p^{2n}`. -/
@[simp]
theorem pauliToSymplectic_mul (hω : IsPrimitiveRoot ω p) (g h : pauliGroup p ω hω ι) :
    pauliToSymplectic hω (g * h) = pauliToSymplectic hω g + pauliToSymplectic hω h := by
  obtain ⟨i, hg⟩ := eq_pauliGroupElem_pauliToSymplectic hω g
  obtain ⟨j, hh⟩ := eq_pauliGroupElem_pauliToSymplectic hω h
  set a := (pauliToSymplectic hω g).1
  set b := (pauliToSymplectic hω g).2
  set c := (pauliToSymplectic hω h).1
  set d := (pauliToSymplectic hω h).2
  have hprod : g * h = pauliGroupElem hω (i + j + b ⬝ᵥ c) (a + c) (b + d) := by
    apply pauliMat_injective
    rw [pauliMat_mul, hg, hh]
    simp only [pauliMat_pauliGroupElem, smul_mul_smul_comm, pauliWord_mul hω.pow_eq_one,
      smul_smul, ← pow_val_add' hω.pow_eq_one]
  rw [hprod, pauliToSymplectic_elem]; rfl

/-- `pauliToSymplectic` negates inverses. -/
@[simp]
theorem pauliToSymplectic_inv (hω : IsPrimitiveRoot ω p) (g : pauliGroup p ω hω ι) :
    pauliToSymplectic hω g⁻¹ = -pauliToSymplectic hω g := by
  apply eq_neg_of_add_eq_zero_left
  rw [← pauliToSymplectic_mul, inv_mul_cancel, pauliToSymplectic_one]

/-- `pauliToSymplectic` scales powers by `(k : ZMod p)`. -/
@[simp]
theorem pauliToSymplectic_pow (hω : IsPrimitiveRoot ω p) (g : pauliGroup p ω hω ι) (k : ℕ) :
    pauliToSymplectic hω (g ^ k) = (k : ZMod p) • pauliToSymplectic hω g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pauliToSymplectic_mul, ih]
    ext j <;> simp [add_mul]

/-- `pauliToSymplectic` is surjective onto `F_p^{2n}`. -/
theorem pauliToSymplectic_surjective (hω : IsPrimitiveRoot ω p) :
    Function.Surjective (pauliToSymplectic (ι := ι) hω) := fun ⟨a, b⟩ ↦
  ⟨pauliGroupElem hω 0 a b, pauliToSymplectic_elem hω 0 a b⟩

/-- Two elements of `pauliGroup` commute iff their symplectic images are orthogonal. -/
theorem commute_iff_symplecticForm_eq_zero (hω : IsPrimitiveRoot ω p)
    (g h : pauliGroup p ω hω ι) :
    g * h = h * g ↔
      TauCeti.symplecticForm (pauliToSymplectic hω g) (pauliToSymplectic hω h) = 0 := by
  obtain ⟨i, hg⟩ := eq_pauliGroupElem_pauliToSymplectic hω g
  obtain ⟨j, hh⟩ := eq_pauliGroupElem_pauliToSymplectic hω h
  set a := (pauliToSymplectic hω g).1
  set b := (pauliToSymplectic hω g).2
  set c := (pauliToSymplectic hω h).1
  set d := (pauliToSymplectic hω h).2
  have h1 : g * h = pauliGroupElem hω (i + j + b ⬝ᵥ c) (a + c) (b + d) := by
    apply pauliMat_injective
    rw [pauliMat_mul, hg, hh]
    simp only [pauliMat_pauliGroupElem, smul_mul_smul_comm, pauliWord_mul hω.pow_eq_one,
      smul_smul, ← pow_val_add' hω.pow_eq_one]
  have h2 : h * g = pauliGroupElem hω (j + i + d ⬝ᵥ a) (c + a) (d + b) := by
    apply pauliMat_injective
    rw [pauliMat_mul, hh, hg]
    simp only [pauliMat_pauliGroupElem, smul_mul_smul_comm, pauliWord_mul hω.pow_eq_one,
      smul_smul, ← pow_val_add' hω.pow_eq_one]
  rw [h1, h2]
  constructor
  · intro heq
    have hinj := pauliGroupElem_injective hω (show (fun x : ZMod p × (ι → ZMod p) × (ι → ZMod p) ↦
      pauliGroupElem (ι := ι) hω x.1 x.2.1 x.2.2) (i + j + b ⬝ᵥ c, a + c, b + d) =
        (fun x : ZMod p × (ι → ZMod p) × (ι → ZMod p) ↦
      pauliGroupElem (ι := ι) hω x.1 x.2.1 x.2.2) (j + i + d ⬝ᵥ a, c + a, d + b) from heq)
    have hi : i + j + b ⬝ᵥ c = j + i + d ⬝ᵥ a := congrArg Prod.fst hinj
    rw [TauCeti.symplecticForm_apply]
    rw [dotProduct_comm a d]
    linear_combination -hi
  · intro hs
    rw [TauCeti.symplecticForm_apply] at hs
    rw [dotProduct_comm a d] at hs
    have hi : i + j + b ⬝ᵥ c = j + i + d ⬝ᵥ a := by linear_combination -hs
    rw [hi, add_comm a c, add_comm b d]

/-- The kernel of `pauliToSymplectic` consists of the central scalars `pauliScalar`. -/
theorem pauliToSymplectic_eq_zero_iff (hω : IsPrimitiveRoot ω p)
    {g : pauliGroup p ω hω ι} :
    pauliToSymplectic hω g = 0 ↔ ∃ i : ZMod p, g = pauliScalar hω i := by
  constructor
  · intro hz
    obtain ⟨i, hg⟩ := eq_pauliGroupElem_pauliToSymplectic hω g
    rw [hz] at hg
    exact ⟨i, hg⟩
  · rintro ⟨i, rfl⟩
    exact pauliToSymplectic_pauliScalar hω i

end PauliGroupDef

section StabilizerCodes
variable {p : ℕ} [Fact p.Prime] {ω : ℂ} {hω : IsPrimitiveRoot ω p} {ι : Type*}
  [Fintype ι] [DecidableEq ι]

/-- A stabilizer of `E_n` is a commutative subgroup `S ≤ pauliGroup`. -/
def IsStabilizer (S : Subgroup (pauliGroup p ω hω ι)) : Prop :=
  ∀ g ∈ S, ∀ h ∈ S, g * h = h * g

/-- Definitional expansion of `IsStabilizer`. -/
theorem isStabilizer_def (S : Subgroup (pauliGroup p ω hω ι)) :
    IsStabilizer S ↔ ∀ g ∈ S, ∀ h ∈ S, g * h = h * g := Iff.rfl

/-- The `F_p`-linear subspace `f(S) ≤ F_p^{2n}` associated to a subgroup `S ≤ E_n`. -/
noncomputable def stabilizerCode (hω : IsPrimitiveRoot ω p) (S : Subgroup (pauliGroup p ω hω ι)) :
    Submodule (ZMod p) ((ι → ZMod p) × (ι → ZMod p)) where
  carrier := pauliToSymplectic hω '' (S : Set (pauliGroup p ω hω ι))
  add_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g * h, S.mul_mem hg hh, pauliToSymplectic_mul hω g h⟩
  zero_mem' := ⟨1, S.one_mem, pauliToSymplectic_one hω⟩
  smul_mem' := by
    rintro c _ ⟨g, hg, rfl⟩
    refine ⟨g ^ c.val, S.pow_mem hg c.val, ?_⟩
    rw [pauliToSymplectic_pow hω, ZMod.natCast_zmod_val]

/-- Membership in `stabilizerCode`. -/
@[simp, grind =]
theorem mem_stabilizerCode_iff (S : Subgroup (pauliGroup p ω hω ι))
    {v : (ι → ZMod p) × (ι → ZMod p)} :
    v ∈ stabilizerCode hω S ↔ ∃ g ∈ S, pauliToSymplectic hω g = v := Iff.rfl

/-- For any stabilizer `S`, `f(S)` is symplectically isotropic (`f(S) ≤ f(S)^⊥`). -/
theorem stabilizerCode_le_symplecticDual
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) :
    stabilizerCode hω S ≤ TauCeti.symplecticDual (stabilizerCode hω S) := by
  rintro v ⟨h, hh, rfl⟩
  rw [TauCeti.mem_symplecticDual]
  rintro u ⟨g, hg, rfl⟩
  exact (commute_iff_symplecticForm_eq_zero hω g h).mp (hS g hg h hh)

/-- Dimension of `stabilizerCode S` is at most `|ι|`. -/
theorem finrank_stabilizerCode_le
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) :
    Module.finrank (ZMod p) (stabilizerCode hω S) ≤ Fintype.card ι := by
  have hle := Submodule.finrank_mono (stabilizerCode_le_symplecticDual hS)
  have hdual_eq : TauCeti.symplecticDual (stabilizerCode hω S) =
      TauCeti.symplecticForm.orthogonal (stabilizerCode hω S) := by
    ext v
    rw [TauCeti.mem_symplecticDual, LinearMap.BilinForm.mem_orthogonal_iff]
  have hsum := LinearMap.BilinForm.finrank_add_finrank_orthogonal
    (TauCeti.isRefl_symplecticForm (F := ZMod p) (ι := ι)) (stabilizerCode hω S)
  have hbot : stabilizerCode hω S ⊓ TauCeti.symplecticForm.orthogonal ⊤ = ⊥ := by
    rw [LinearMap.BilinForm.orthogonal_top_eq_bot TauCeti.nondegenerate_symplecticForm,
      inf_bot_eq]
  have htot : Module.finrank (ZMod p) ((ι → ZMod p) × (ι → ZMod p)) = 2 * Fintype.card ι := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, two_mul]
  rw [hbot, finrank_bot, add_zero, htot, ← hdual_eq] at hsum
  omega

/-- A multiplicative character `χ : S →* ℂˣ` is compatible with scalars if it restricts to
`ω^i • 1 ↦ ω^i` on `S ∩ Z(E_n)`. -/
def IsCompatibleChar (S : Subgroup (pauliGroup p ω hω ι)) (χ : S →* ℂˣ) : Prop :=
  ∀ (g : S) (i : ZMod p), g.1 = pauliScalar hω i → (χ g : ℂ) = ω ^ i.val

/-- Definitional expansion of `IsCompatibleChar`. -/
theorem isCompatibleChar_def (S : Subgroup (pauliGroup p ω hω ι)) (χ : S →* ℂˣ) :
    IsCompatibleChar S χ ↔
      ∀ (g : S) (i : ZMod p), g.1 = pauliScalar hω i → (χ g : ℂ) = ω ^ i.val :=
  Iff.rfl

/-- Every element of a compatible character takes values of unit modulus, so
`star (χ g : ℂ) = (χ g : ℂ)⁻¹`. -/
theorem IsCompatibleChar.star_coe {S : Subgroup (pauliGroup p ω hω ι)}
    {χ : S →* ℂˣ} (hχ : IsCompatibleChar S χ) (g : S) :
    star (χ g : ℂ) = (χ g : ℂ)⁻¹ := by
  have hgp : g.1 ^ p ∈ S := S.pow_mem g.2 p
  have hsym : pauliToSymplectic hω (g.1 ^ p) = 0 := by
    rw [pauliToSymplectic_pow, CharP.cast_eq_zero, zero_smul]
  obtain ⟨i, hi⟩ := (pauliToSymplectic_eq_zero_iff hω).mp hsym
  have hpow : (χ g : ℂ) ^ p = ω ^ i.val := by
    have hmem := hχ ⟨g.1 ^ p, hgp⟩ i hi
    have hpow_g : (⟨g.1 ^ p, hgp⟩ : S) = g ^ p := Subtype.ext (by simp)
    rw [hpow_g, map_pow, Units.val_pow_eq_pow_val] at hmem
    exact hmem
  have h2p : (χ g : ℂ) ^ (p ^ 2) = 1 := by
    rw [sq, pow_mul, hpow, ← pow_mul, mul_comm i.val p, pow_mul, hω.pow_eq_one, one_pow]
  have hNeZeroSq : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  have hnorm : ‖(χ g : ℂ)‖ = 1 := norm_eq_one' h2p
  have hmul : star (χ g : ℂ) * (χ g : ℂ) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hnorm]
    norm_num
  exact eq_inv_of_mul_eq_one_left hmul

/-- Simultaneous eigenspace `Q(S, χ) ⊆ EuclideanSpace ℂ (ι → ZMod p)` of a stabilizer `S`
with eigenvalue character `χ`. -/
noncomputable def stabilizerCodespace (S : Subgroup (pauliGroup p ω hω ι)) (χ : S →* ℂˣ) :
    Submodule ℂ (EuclideanSpace ℂ (ι → ZMod p)) :=
  ⨅ g : S, LinearMap.ker (Matrix.toEuclideanLin (pauliMat g.1) - (χ g : ℂ) • LinearMap.id)

/-- Membership in `stabilizerCodespace`. -/
@[simp, grind =]
theorem mem_stabilizerCodespace_iff {S : Subgroup (pauliGroup p ω hω ι)}
    {χ : S →* ℂˣ} {ψ : EuclideanSpace ℂ (ι → ZMod p)} :
    ψ ∈ stabilizerCodespace S χ ↔
      ∀ g : S, Matrix.toEuclideanLin (pauliMat g.1) ψ = (χ g : ℂ) • ψ := by
  simp [stabilizerCodespace, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

private noncomputable def stabilizerRep {S : Subgroup (pauliGroup p ω hω ι)}
    (v : stabilizerCode hω S) : S :=
  ⟨Classical.choose v.2, (Classical.choose_spec v.2).1⟩

private lemma pauliToSymplectic_stabilizerRep
    {S : Subgroup (pauliGroup p ω hω ι)} (v : stabilizerCode hω S) :
    pauliToSymplectic hω (stabilizerRep v).1 = v.1 :=
  (Classical.choose_spec v.2).2

private lemma stabilizerProjector_term_eq_of_pauliToSymplectic_eq
    {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ} (hχ : IsCompatibleChar S χ) {g h : S}
    (hgh : pauliToSymplectic hω g.1 = pauliToSymplectic hω h.1) :
    (χ g : ℂ)⁻¹ • pauliMat g.1 = (χ h : ℂ)⁻¹ • pauliMat h.1 := by
  have hzero : pauliToSymplectic hω (g.1 * h.1⁻¹) = 0 := by
    rw [pauliToSymplectic_mul, pauliToSymplectic_inv, hgh, add_neg_cancel]
  obtain ⟨i, hi⟩ := (pauliToSymplectic_eq_zero_iff hω).mp hzero
  have hmem : g.1 * h.1⁻¹ ∈ S := S.mul_mem g.2 (S.inv_mem h.2)
  have hχi : (χ ⟨g.1 * h.1⁻¹, hmem⟩ : ℂ) = ω ^ i.val := hχ _ i hi
  have hχ_rel : (χ g : ℂ) = ω ^ i.val * (χ h : ℂ) := by
    have hmul : (⟨g.1 * h.1⁻¹, hmem⟩ : S) * h = g := Subtype.ext (inv_mul_cancel_right _ _)
    rw [← hmul, map_mul, Units.val_mul, hχi]
  have hg_mat : pauliMat g.1 = ω ^ i.val • pauliMat h.1 := by
    have hg_eq : g.1 = pauliScalar hω i * h.1 := by
      rw [← hi]; exact (inv_mul_cancel_right g.1 h.1).symm
    rw [hg_eq, pauliMat_mul, pauliMat_pauliScalar, smul_mul_assoc, one_mul]
  have hω_ne : ω ^ i.val ≠ 0 := pow_ne_zero _ (hω.ne_zero (Fact.out : p.Prime).ne_zero)
  have hsc : (ω ^ i.val * (χ h : ℂ))⁻¹ * ω ^ i.val = (χ h : ℂ)⁻¹ := by
    field_simp [hω_ne]
  rw [hχ_rel, hg_mat, smul_smul, hsc]

/-- Orthogonal projection matrix onto `stabilizerCodespace S χ`. -/
noncomputable def stabilizerProjector
    (S : Subgroup (pauliGroup p ω hω ι)) (χ : S →* ℂˣ) :
    Matrix (ι → ZMod p) (ι → ZMod p) ℂ := by
  classical
  exact ((Fintype.card (stabilizerCode hω S) : ℂ))⁻¹ •
    ∑ v : stabilizerCode hω S, (χ (stabilizerRep v) : ℂ)⁻¹ • pauliMat (stabilizerRep v).1

private lemma stabilizerProjector_mul_left
    {S : Subgroup (pauliGroup p ω hω ι)}
    {χ : S →* ℂˣ} (hχ : IsCompatibleChar S χ) (g : S) :
    pauliMat g.1 * stabilizerProjector S χ = (χ g : ℂ) • stabilizerProjector S χ := by
  classical
  rw [stabilizerProjector, mul_smul_comm, Finset.mul_sum, smul_comm]
  congr 1
  let heqv : stabilizerCode hω S ≃ stabilizerCode hω S :=
    Equiv.addLeft ⟨pauliToSymplectic hω g.1, ⟨g.1, g.2, rfl⟩⟩
  calc ∑ v : stabilizerCode hω S,
        pauliMat g.1 * ((χ (stabilizerRep v) : ℂ)⁻¹ • pauliMat (stabilizerRep v).1)
      = ∑ v : stabilizerCode hω S,
          (χ g : ℂ) • ((χ (g * stabilizerRep v) : ℂ)⁻¹ •
            pauliMat (g * stabilizerRep v).1) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hsc : (χ (stabilizerRep v) : ℂ)⁻¹ =
              (χ g : ℂ) * (χ (g * stabilizerRep v) : ℂ)⁻¹ := by
            rw [map_mul, Units.val_mul]
            field_simp [Units.ne_zero _]
          rw [mul_smul_comm, ← pauliMat_mul, hsc, smul_smul]
          rfl
    _ = ∑ v : stabilizerCode hω S,
          (χ g : ℂ) • ((χ (stabilizerRep (heqv v)) : ℂ)⁻¹ •
            pauliMat (stabilizerRep (heqv v)).1) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          congr 1
          refine stabilizerProjector_term_eq_of_pauliToSymplectic_eq hχ ?_
          rw [pauliToSymplectic_stabilizerRep]
          change pauliToSymplectic hω (g.1 * (stabilizerRep v).1) = (heqv v).1
          rw [pauliToSymplectic_mul, pauliToSymplectic_stabilizerRep]
          rfl
    _ = (χ g : ℂ) • ∑ w : stabilizerCode hω S,
          (χ (stabilizerRep w) : ℂ)⁻¹ • pauliMat (stabilizerRep w).1 := by
          rw [← Finset.smul_sum]
          congr 1
          exact Fintype.sum_equiv heqv _ _ fun _ ↦ rfl

/-- `stabilizerProjector S χ` is idempotent. -/
theorem stabilizerProjector_mul_self
    {S : Subgroup (pauliGroup p ω hω ι)} (_hS : IsStabilizer S)
    {χ : S →* ℂˣ} (hχ : IsCompatibleChar S χ) :
    stabilizerProjector S χ * stabilizerProjector S χ = stabilizerProjector S χ := by
  classical
  have hterm : ∀ v : stabilizerCode hω S,
      ((χ (stabilizerRep v) : ℂ)⁻¹ • pauliMat (stabilizerRep v).1) *
        stabilizerProjector S χ = stabilizerProjector S χ := fun v ↦ by
    rw [smul_mul_assoc, stabilizerProjector_mul_left hχ, smul_smul,
      inv_mul_cancel₀ (Units.ne_zero _), one_smul]
  nth_rw 1 [stabilizerProjector]
  rw [smul_mul_assoc, Finset.sum_mul, Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := stabilizerCode hω S))),
    one_smul]

/-- `stabilizerProjector S χ` is Hermitian. -/
theorem stabilizerProjector_isHermitian
    {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ} (hχ : IsCompatibleChar S χ) :
    (stabilizerProjector S χ).IsHermitian := by
  classical
  rw [Matrix.IsHermitian, stabilizerProjector, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum, star_inv₀, star_natCast]
  congr 1
  let heqv : stabilizerCode hω S ≃ stabilizerCode hω S := Equiv.neg _
  calc ∑ v : stabilizerCode hω S,
        ((χ (stabilizerRep v) : ℂ)⁻¹ • pauliMat (stabilizerRep v).1)ᴴ
      = ∑ v : stabilizerCode hω S,
          (χ (stabilizerRep v)⁻¹ : ℂ)⁻¹ • pauliMat (stabilizerRep v)⁻¹.1 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Matrix.conjTranspose_smul, star_inv₀, hχ.star_coe, inv_inv, map_inv,
            Units.val_inv_eq_inv_val, inv_inv, ← pauliMat_inv]
          rfl
    _ = ∑ v : stabilizerCode hω S,
          (χ (stabilizerRep (heqv v)) : ℂ)⁻¹ • pauliMat (stabilizerRep (heqv v)).1 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          refine stabilizerProjector_term_eq_of_pauliToSymplectic_eq hχ ?_
          rw [pauliToSymplectic_stabilizerRep]
          change pauliToSymplectic hω (stabilizerRep v).1⁻¹ = (heqv v).1
          rw [pauliToSymplectic_inv, pauliToSymplectic_stabilizerRep]
          rfl
    _ = ∑ w : stabilizerCode hω S,
          (χ (stabilizerRep w) : ℂ)⁻¹ • pauliMat (stabilizerRep w).1 :=
          Fintype.sum_equiv heqv _ _ fun _ ↦ rfl

/-- The range of `(stabilizerProjector S χ).toEuclideanLin` equals `stabilizerCodespace S χ`. -/
theorem range_toEuclideanLin_stabilizerProjector
    {S : Subgroup (pauliGroup p ω hω ι)} (_hS : IsStabilizer S)
    {χ : S →* ℂˣ} (hχ : IsCompatibleChar S χ) :
    LinearMap.range (Matrix.toEuclideanLin (stabilizerProjector S χ)) =
      stabilizerCodespace S χ := by
  classical
  ext ψ
  rw [LinearMap.mem_range, mem_stabilizerCodespace_iff]
  constructor
  · rintro ⟨φ, rfl⟩ g
    have hl := stabilizerProjector_mul_left hχ g
    have hmap := congrArg (fun M ↦ Matrix.toEuclideanLin M φ) hl
    simpa [Matrix.toLpLin_mul] using hmap
  · intro hψ
    refine ⟨ψ, ?_⟩
    have hterm : ∀ v : stabilizerCode hω S,
        Matrix.toEuclideanLin ((χ (stabilizerRep v) : ℂ)⁻¹ • pauliMat (stabilizerRep v).1) ψ =
          ψ := fun v ↦ by
      rw [map_smul, LinearMap.smul_apply, hψ (stabilizerRep v), smul_smul,
        inv_mul_cancel₀ (Units.ne_zero _), one_smul]
    rw [stabilizerProjector, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
      Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := stabilizerCode hω S))),
      one_smul]

/-- Trace of `stabilizerProjector S χ` equals `p ^ (|ι| - finrank (stabilizerCode S))`. -/
theorem trace_stabilizerProjector
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S)
    {χ : S →* ℂˣ} (hχ : IsCompatibleChar S χ) :
    (stabilizerProjector S χ).trace =
      ((p ^ (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) : ℕ) : ℂ) := by
  classical
  rw [stabilizerProjector, Matrix.trace_smul, Matrix.trace_sum]
  have hterm : ∀ v : stabilizerCode hω S,
      ((χ (stabilizerRep v) : ℂ)⁻¹ • pauliMat (stabilizerRep v).1).trace =
      if v = 0 then ((p ^ Fintype.card ι : ℕ) : ℂ) else 0 := fun v ↦ by
    by_cases hv : v = 0
    · subst hv
      have hrep : (χ (stabilizerRep (0 : stabilizerCode hω S)) : ℂ)⁻¹ •
          pauliMat (stabilizerRep (0 : stabilizerCode hω S)).1 = 1 := by
        have h1 : (χ (1 : S) : ℂ)⁻¹ • pauliMat (1 : S).1 = 1 := by simp
        rw [← h1]
        refine stabilizerProjector_term_eq_of_pauliToSymplectic_eq hχ ?_
        rw [pauliToSymplectic_stabilizerRep]
        exact (pauliToSymplectic_one hω).symm
      rw [hrep, Matrix.trace_one, Fintype.card_fun, ZMod.card p]
      simp
    · obtain ⟨i, hi⟩ := eq_pauliGroupElem_pauliToSymplectic hω (stabilizerRep v).1
      rw [pauliToSymplectic_stabilizerRep] at hi
      have hmat : pauliMat (stabilizerRep v).1 = ω ^ i.val • pauliWord p ω v.1.1 v.1.2 := by
        simpa using congrArg pauliMat hi
      rw [Matrix.trace_smul, hmat, Matrix.trace_smul, trace_pauliWord hω]
      have hne : ¬ (v.1.1 = 0 ∧ v.1.2 = 0) := fun ⟨h1, h2⟩ ↦
        hv (Subtype.ext (Prod.ext h1 h2))
      simp [hv, hne]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hcard : (Fintype.card (stabilizerCode hω S) : ℂ) =
      (p : ℂ) ^ Module.finrank (ZMod p) (stabilizerCode hω S) := by
    exact_mod_cast (by
      rw [Module.card_eq_pow_finrank (K := ZMod p) (V := stabilizerCode hω S), ZMod.card p])
  have hle : Module.finrank (ZMod p) (stabilizerCode hω S) ≤ Fintype.card ι :=
    finrank_stabilizerCode_le hS
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  conv_lhs => rw [smul_eq_mul, hcard, ← Nat.sub_add_cancel hle, pow_add]
  push_cast
  rw [mul_comm ((p : ℂ) ^ _), ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hp_ne), one_mul]

/-- Exact complex dimension of `stabilizerCodespace S χ`: `p ^ (|ι| - dim f(S))`. -/
theorem finrank_stabilizerCodespace
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S)
    {χ : S →* ℂˣ} (hχ : IsCompatibleChar S χ) :
    Module.finrank ℂ (stabilizerCodespace S χ) =
      p ^ (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) := by
  let P := Matrix.toEuclideanLin (stabilizerProjector S χ)
  have hPP : P * P = P := by
    rw [Module.End.mul_eq_comp, ← Matrix.toLpLin_mul, stabilizerProjector_mul_self hS hχ]
  have hProj : LinearMap.IsProj (LinearMap.range P) P :=
    ⟨LinearMap.mem_range_self P, by
      rintro _ ⟨φ, rfl⟩
      have hPφ : (P * P) φ = P φ :=
        congrArg (fun f : EuclideanSpace ℂ (ι → ZMod p) →ₗ[ℂ] EuclideanSpace ℂ (ι → ZMod p) ↦ f φ)
          hPP
      simpa [Module.End.mul_eq_comp] using hPφ⟩
  have htr1 : LinearMap.trace ℂ (EuclideanSpace ℂ (ι → ZMod p)) P =
      (Module.finrank ℂ (LinearMap.range P) : ℂ) := hProj.trace
  have htr2 : LinearMap.trace ℂ (EuclideanSpace ℂ (ι → ZMod p)) P =
      (stabilizerProjector S χ).trace := by
    let b := (EuclideanSpace.basisFun (ι → ZMod p) ℂ).toBasis
    have hP : P = Matrix.toLin b b (stabilizerProjector S χ) := rfl
    rw [hP, LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_toLin]
  have heq : (Module.finrank ℂ (stabilizerCodespace S χ) : ℂ) =
      ((p ^ (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S)) : ℕ) : ℂ) := by
    rw [← range_toEuclideanLin_stabilizerProjector hS hχ, ← htr1, htr2,
      trace_stabilizerProjector hS hχ]
  exact Nat.cast_injective heq

private noncomputable def complexNthRoot (p : ℕ) (z : ℂ) : ℂˣ :=
  ⟨Complex.exp (Complex.log z / (p : ℂ)), Complex.exp (-Complex.log z / (p : ℂ)),
    by rw [← Complex.exp_add, show Complex.log z / (p : ℂ) + (-Complex.log z / (p : ℂ)) = 0 by
      ring, Complex.exp_zero],
    by rw [← Complex.exp_add, show -Complex.log z / (p : ℂ) + Complex.log z / (p : ℂ) = 0 by
      ring, Complex.exp_zero]⟩

private lemma complexNthRoot_pow {p : ℕ} [NeZero p] {z : ℂ} (hz : z ≠ 0) :
    (complexNthRoot p z : ℂ) ^ p = z := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  change Complex.exp (Complex.log z / (p : ℂ)) ^ p = z
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hp, Complex.exp_log hz]

/-- Every commutative stabilizer subgroup `S ≤ E_n` admits a compatible character `χ : S →* ℂˣ`,
so `stabilizerCodespace S χ` is nontrivial of dimension `p ^ (|ι| - dim f(S))`. -/
theorem exists_isCompatibleChar
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) :
    ∃ χ : S →* ℂˣ, IsCompatibleChar S χ := by
  classical
  let C := stabilizerCode hω S
  let b := Module.Basis.ofVectorSpace (ZMod p) C
  let κ := Module.Basis.ofVectorSpaceIndex (ZMod p) C
  let instFinK : Fintype κ := Fintype.ofFinite κ
  let gLift : κ → S := fun j ↦ ⟨Classical.choose (b j).2, (Classical.choose_spec (b j).2).1⟩
  have hgLift : ∀ j : κ, pauliToSymplectic hω (gLift j).1 = (b j).1 :=
    fun j ↦ (Classical.choose_spec (b j).2).2
  let cPow : κ → ZMod p := fun j ↦
    Classical.choose ((pauliToSymplectic_eq_zero_iff hω).mp
      (by rw [pauliToSymplectic_pow, CharP.cast_eq_zero, zero_smul] :
        pauliToSymplectic hω ((gLift j).1 ^ p) = 0))
  have hcPow : ∀ j : κ, (gLift j).1 ^ p = pauliScalar hω (cPow j) := fun j ↦
    Classical.choose_spec ((pauliToSymplectic_eq_zero_iff hω).mp
      (by rw [pauliToSymplectic_pow, CharP.cast_eq_zero, zero_smul]))
  let lam : κ → ℂˣ := fun j ↦ complexNthRoot p (ω ^ (cPow j).val)
  have hlam : ∀ j : κ, (lam j : ℂ) ^ p = ω ^ (cPow j).val := fun j ↦
    complexNthRoot_pow (pow_ne_zero _ (hω.ne_zero (Fact.out : p.Prime).ne_zero))
  have hS_comm : ∀ x y : S, x * y = y * x := fun x y ↦ Subtype.ext (hS x.1 x.2 y.1 y.2)
  let instCommS : CommGroup S := { (inferInstance : Group S) with mul_comm := hS_comm }
  let prodG : (κ → ZMod p) → S := fun x ↦ ∏ j : κ, gLift j ^ (x j).val
  have hprodG_symp : ∀ x : κ → ZMod p,
      pauliToSymplectic hω (prodG x).1 = (b.equivFun.symm x).1 := by
    intro x
    have hsum : ∀ s : Finset κ,
        pauliToSymplectic hω (∏ j ∈ s, gLift j ^ (x j).val).1 =
          ∑ j ∈ s, x j • (b j).1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Subgroup.coe_mul,
          pauliToSymplectic_mul, Subgroup.coe_pow, pauliToSymplectic_pow,
          ZMod.natCast_zmod_val, hgLift, ih]
    change pauliToSymplectic hω (∏ j ∈ (Finset.univ : Finset κ), gLift j ^ (x j).val).1 = _
    rw [hsum Finset.univ, Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
    exact Fintype.sum_equiv (Equiv.refl κ) _ _ fun _ ↦ rfl
  let coords : S → (κ → ZMod p) := fun s ↦ b.repr ⟨pauliToSymplectic hω s.1, ⟨s.1, s.2, rfl⟩⟩
  have hcoords_mul : ∀ s₁ s₂ : S, coords (s₁ * s₂) = coords s₁ + coords s₂ := fun s₁ s₂ ↦ by
    ext j
    have hmem : (⟨pauliToSymplectic hω (s₁ * s₂).1, ⟨(s₁ * s₂).1, (s₁ * s₂).2, rfl⟩⟩ : C) =
        ⟨pauliToSymplectic hω s₁.1, ⟨s₁.1, s₁.2, rfl⟩⟩ +
          ⟨pauliToSymplectic hω s₂.1, ⟨s₂.1, s₂.2, rfl⟩⟩ :=
      Subtype.ext (pauliToSymplectic_mul hω s₁.1 s₂.1)
    simp only [coords, hmem, map_add, Finsupp.coe_add, Pi.add_apply]
  have hcoords_one : coords 1 = 0 := by
    have hmem : (⟨pauliToSymplectic hω (1 : S).1, ⟨(1 : S).1, (1 : S).2, rfl⟩⟩ : C) = 0 :=
      Subtype.ext (pauliToSymplectic_one hω)
    ext j
    dsimp only [coords]
    rw [hmem, map_zero]
    rfl
  have hscalar_part : ∀ s : S, ∃ i : ZMod p, s.1 = pauliScalar hω i * (prodG (coords s)).1 :=
    fun s ↦ by
    have h0 : pauliToSymplectic hω (s.1 * (prodG (coords s)).1⁻¹) = 0 := by
      rw [pauliToSymplectic_mul, pauliToSymplectic_inv, hprodG_symp]
      have hsub : (b.equivFun.symm (coords s)).1 = pauliToSymplectic hω s.1 := by
        simp [coords]
      rw [hsub, add_neg_cancel]
    obtain ⟨i, hi⟩ := (pauliToSymplectic_eq_zero_iff hω).mp h0
    exact ⟨i, by rw [← hi]; exact (inv_mul_cancel_right _ _).symm⟩
  let scalarIdx : S → ZMod p := fun s ↦ Classical.choose (hscalar_part s)
  have hscalarIdx : ∀ s : S, s.1 = pauliScalar hω (scalarIdx s) * (prodG (coords s)).1 :=
    fun s ↦ Classical.choose_spec (hscalar_part s)
  have hscalar_inj : ∀ i j : ZMod p, pauliScalar (ι := ι) hω i = pauliScalar hω j → i = j :=
    fun i j hij ↦ congrArg Prod.fst
      (pauliGroupElem_injective hω (show (fun x : ZMod p × (ι → ZMod p) × (ι → ZMod p) ↦
        pauliGroupElem (ι := ι) hω x.1 x.2.1 x.2.2) (i, 0, 0) =
          (fun x : ZMod p × (ι → ZMod p) × (ι → ZMod p) ↦
        pauliGroupElem (ι := ι) hω x.1 x.2.1 x.2.2) (j, 0, 0) from hij))
  have hcarry : ∀ (a b : ZMod p) (g : S),
      g ^ a.val * g ^ b.val = g ^ (p * ((a.val + b.val) / p)) * g ^ (a + b).val := by
    intro a b g
    rw [← pow_add, ← pow_add, ZMod.val_add, Nat.div_add_mod]
  have hprod_mul : ∀ x y : κ → ZMod p,
      (prodG x).1 * (prodG y).1 =
        pauliScalar hω (∑ j : κ, (((x j).val + (y j).val) / p : ℕ) • cPow j) *
          (prodG (x + y)).1 := by
    intro x y
    have hS_prod : prodG x * prodG y =
        (∏ j : κ, (gLift j ^ p) ^ (((x j).val + (y j).val) / p)) * prodG (x + y) := by
      dsimp only [prodG]
      rw [← Finset.prod_mul_distrib]
      have hterm : ∀ j : κ, gLift j ^ (x j).val * gLift j ^ (y j).val =
          (gLift j ^ p) ^ (((x j).val + (y j).val) / p) * gLift j ^ (x j + y j).val :=
        fun j ↦ by rw [← pow_mul, hcarry]
      simp_rw [hterm, Finset.prod_mul_distrib]; rfl
    have hcoe := congrArg Subtype.val hS_prod
    rw [Subgroup.coe_mul, Subgroup.coe_mul] at hcoe
    rw [hcoe]; congr 1
    have hpow_prod : ∀ s : Finset κ,
        (∏ j ∈ s, (gLift j ^ p) ^ (((x j).val + (y j).val) / p) : S).1 =
          pauliScalar hω (∑ j ∈ s, (((x j).val + (y j).val) / p : ℕ) • cPow j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Subgroup.coe_mul, ih,
          ← pauliScalar_mul]
        congr 1
        rw [Subgroup.coe_pow, Subgroup.coe_pow, hcPow a, pauliScalar_pow, nsmul_eq_mul]
    exact hpow_prod Finset.univ
  have hscalarIdx_mul : ∀ s₁ s₂ : S,
      scalarIdx (s₁ * s₂) = scalarIdx s₁ + scalarIdx s₂ +
        ∑ j : κ, (((coords s₁ j).val + (coords s₂ j).val) / p : ℕ) • cPow j := by
    intro s₁ s₂
    have heq1 : (s₁ * s₂).1 = pauliScalar hω (scalarIdx (s₁ * s₂)) * (prodG (coords (s₁ * s₂))).1 :=
      hscalarIdx (s₁ * s₂)
    have heq2 : (s₁ * s₂).1 =
        pauliScalar hω (scalarIdx s₁ + scalarIdx s₂ +
          ∑ j : κ, (((coords s₁ j).val + (coords s₂ j).val) / p : ℕ) • cPow j) *
          (prodG (coords (s₁ * s₂))).1 := by
      rw [Subgroup.coe_mul, hscalarIdx s₁, hscalarIdx s₂]
      have hcomm : (prodG (coords s₁)).1 * pauliScalar hω (scalarIdx s₂) =
          pauliScalar hω (scalarIdx s₂) * (prodG (coords s₁)).1 := by
        apply pauliMat_injective; simp
      calc pauliScalar hω (scalarIdx s₁) * (prodG (coords s₁)).1 *
            (pauliScalar hω (scalarIdx s₂) * (prodG (coords s₂)).1)
          = pauliScalar hω (scalarIdx s₁) *
              ((prodG (coords s₁)).1 * pauliScalar hω (scalarIdx s₂)) * (prodG (coords s₂)).1 := by
              simp only [mul_assoc]
        _ = pauliScalar hω (scalarIdx s₁) * pauliScalar hω (scalarIdx s₂) *
              ((prodG (coords s₁)).1 * (prodG (coords s₂)).1) := by
              rw [hcomm]; simp only [mul_assoc]
        _ = pauliScalar hω (scalarIdx s₁ + scalarIdx s₂ +
              ∑ j : κ, (((coords s₁ j).val + (coords s₂ j).val) / p : ℕ) • cPow j) *
              (prodG (coords s₁ + coords s₂)).1 := by
              rw [pauliScalar_mul, hprod_mul, ← mul_assoc, pauliScalar_mul]
        _ = _ := by rw [hcoords_mul]
    exact hscalar_inj _ _ (mul_right_cancel (heq1.symm.trans heq2))
  let hωUnit : ℂˣ := ⟨ω, ω⁻¹, mul_inv_cancel₀ (hω.ne_zero (Fact.out : p.Prime).ne_zero),
    inv_mul_cancel₀ (hω.ne_zero (Fact.out : p.Prime).ne_zero)⟩
  let χFun : S → ℂˣ := fun s ↦
    hωUnit ^ (scalarIdx s).val * ∏ j : κ, lam j ^ (coords s j).val
  have hωUnit_pow : ∀ a b : ZMod p, hωUnit ^ (a + b).val = hωUnit ^ a.val * hωUnit ^ b.val :=
    fun a b ↦ Units.ext (by
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, hωUnit]
      exact pow_val_add' hω.pow_eq_one a b)
  have hωUnit_sum : ∀ s : Finset κ, ∀ f : κ → ZMod p,
      hωUnit ^ (∑ j ∈ s, f j).val = ∏ j ∈ s, hωUnit ^ (f j).val := by
    intro s f; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, hωUnit_pow, ih]
  refine ⟨{ toFun := χFun, map_one' := ?_, map_mul' := ?_ }, ?_⟩
  · have hidx1 : scalarIdx 1 = 0 := by
      have h1 : (1 : S).1 = pauliScalar hω (scalarIdx 1) * (prodG (coords 1)).1 := hscalarIdx 1
      rw [hcoords_one] at h1
      have hp0 : (prodG 0).1 = 1 := by simp [prodG]
      rw [hp0, mul_one, OneMemClass.coe_one, ← pauliScalar_zero hω] at h1
      exact (hscalar_inj _ _ h1).symm
    dsimp only [χFun]
    rw [hidx1, hcoords_one]
    simp
  · intro s₁ s₂
    dsimp only [χFun]
    rw [hscalarIdx_mul, hωUnit_pow, hωUnit_pow, hωUnit_sum, hcoords_mul]
    simp only [Pi.add_apply]
    have hlam_mul : ∀ j : κ,
        lam j ^ (coords s₁ j).val * lam j ^ (coords s₂ j).val =
          hωUnit ^ ((((coords s₁ j).val + (coords s₂ j).val) / p : ℕ) • cPow j).val *
            lam j ^ (coords s₁ j + coords s₂ j).val := by
      intro j
      apply Units.ext
      push_cast
      conv_lhs =>
        rw [← pow_add,
          show (coords s₁ j).val + (coords s₂ j).val =
            p * (((coords s₁ j).val + (coords s₂ j).val) / p) +
            ((coords s₁ j).val + (coords s₂ j).val) % p from
            (Nat.div_add_mod _ p).symm,
          ← ZMod.val_add, pow_add, pow_mul, hlam j]
      have hpow_lhs : (ω ^ (cPow j).val) ^ (((coords s₁ j).val + (coords s₂ j).val) / p) =
          ω ^ ((((coords s₁ j).val + (coords s₂ j).val) / p : ℕ) • cPow j).val := by
        generalize (((coords s₁ j).val + (coords s₂ j).val) / p) = hk
        induction hk with
        | zero => simp
        | succ k ih => rw [pow_succ, ih, succ_nsmul, pow_val_add' hω.pow_eq_one]
      rw [hpow_lhs]
    have hprod_split :
        (∏ j : κ, hωUnit ^ ((((coords s₁ j).val + (coords s₂ j).val) / p : ℕ) • cPow j).val) *
          (∏ j : κ, lam j ^ (coords s₁ j + coords s₂ j).val) =
          (∏ j : κ, lam j ^ (coords s₁ j).val) * (∏ j : κ, lam j ^ (coords s₂ j).val) := by
      rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ ↦ (hlam_mul j).symm,
        Finset.prod_mul_distrib]
    rw [mul_assoc (hωUnit ^ (scalarIdx s₁).val * hωUnit ^ (scalarIdx s₂).val), hprod_split]
    ac_rfl
  · intro g i hg
    have hcg : coords g = 0 := by
      have hmem : (⟨pauliToSymplectic hω g.1, ⟨g.1, g.2, rfl⟩⟩ : C) = 0 :=
        Subtype.ext (by dsimp only; rw [hg, pauliToSymplectic_pauliScalar]; rfl)
      ext j
      dsimp only [coords]
      rw [hmem, map_zero]
      rfl
    have hidx : scalarIdx g = i := by
      have hg1 := hscalarIdx g
      rw [hcg] at hg1
      have hp0 : (prodG 0).1 = 1 := by simp [prodG]
      rw [hp0, mul_one, hg] at hg1
      exact (hscalar_inj _ _ hg1).symm
    change ((hωUnit ^ (scalarIdx g).val * ∏ j : κ, lam j ^ (coords g j).val : ℂˣ) : ℂ) = _
    rw [hcg, hidx]
    simp [hωUnit]

end StabilizerCodes

end Papers.arxiv_2502_06247
