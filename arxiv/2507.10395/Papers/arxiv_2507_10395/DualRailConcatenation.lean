module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Yi Lai, Pei-Hao Liou, Yingkai Ouyang,
   "Fault-Tolerant Quantum Error Correction for Constant-Excitation Stabilizer Codes under
   Coherent Noise", arXiv:2507.10395 (v2), https://arxiv.org/abs/2507.10395v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.FixedWeightSubspace
public import Papers.arxiv_2507_10395.CircuitGates
public import Papers.arxiv_2507_10395.PauliGroup
public import Papers.arxiv_2507_10395.StabilizerCSSCodes

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Dual-Rail Concatenation and Constant-Excitation Stabilizer Codes

Formalization of dual-rail qubit indexing, the single-block dual-rail code and its logical
Pauli operators, the dual-rail Pauli concatenation homomorphism $\tau$, dual-rail stabilizer
codes, CSS preservation, and symplectic partners.

## Main declarations

- `evenIdx`, `oddIdx`, `sum_fin_two_mul`, `prod_fin_two_mul`: dual-rail qubit
  pair indexing and pair-wise sums and products over `Fin (2 * n)`.
- `c0notOp_dualRail_encode`, `dualRailX`, `dualRailY`, `dualRailZ`: single-block dual-rail
  Clifford encoder, logical Pauli operators, and their action on encoded basis states and the
  `2`-qubit `1`-CE subspace.
- `dualRailTau`: injective group homomorphism $\tau : \mathcal{G}_n \to^* \mathcal{G}_{2n}$
  preserving commutation and satisfying $w(g) \le w(\tau(g))$.
- `dualRailPairZ`, `dualRailPairZProd`, `dualRailStabilizer`: pair stabilizers
  $-Z_{2j} Z_{2j+1}$ and dual-rail concatenated stabilizer codes, with explicit normal-form
  subgroup and normalizer characterizations, $n$-CE property, subgroup cardinality, codespace
  dimension, and distance preservation.
- `dupVec`, `dualRailCSS`: dual-rail CSS code construction preserving CSS structure, code
  dimensions, and doubling the CSS $X$-distance while preserving the CSS $Z$-distance.
- `pauliX_oddIdx_mul_dualRailPairZ`, `commute_pauliX_oddIdx_dualRailPairZ_of_ne`,
  `commute_pauliX_oddIdx_dualRailTau`: symplectic partner properties of $X_{2j+1}$.

## Source correspondence

- `arXiv:2507.10395v2`, Section IV (Eqs. (2)–(3), and
  Theorem 3 `\label{thm:construction}`) and Appendix (`Proof of Theorem \ref{thm:construction}`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2507_10395

section DualRailIndexing

/-- Even-parity index $2j$ of the $j$-th dual-rail block in `Fin (2 * n)`. -/
def evenIdx {n : ℕ} (j : Fin n) : Fin (2 * n) := ⟨2 * j.1, by omega⟩

/-- Odd-parity index $2j + 1$ of the $j$-th dual-rail block in `Fin (2 * n)`. -/
def oddIdx {n : ℕ} (j : Fin n) : Fin (2 * n) := ⟨2 * j.1 + 1, by omega⟩

/-- Definitional expansion of `evenIdx`. -/
lemma evenIdx_def {n : ℕ} (j : Fin n) : evenIdx j = ⟨2 * j.1, by omega⟩ := by rfl

/-- Definitional expansion of `oddIdx`. -/
lemma oddIdx_def {n : ℕ} (j : Fin n) : oddIdx j = ⟨2 * j.1 + 1, by omega⟩ := by rfl

/-- Natural-number value of `evenIdx j`. -/
@[grind =] lemma evenIdx_val {n : ℕ} (j : Fin n) : (evenIdx j).1 = 2 * j.1 := by rfl

/-- Natural-number value of `oddIdx j`. -/
@[grind =] lemma oddIdx_val {n : ℕ} (j : Fin n) : (oddIdx j).1 = 2 * j.1 + 1 := by rfl

/-- Dividing `evenIdx j` by $2$ recovers $j$. -/
@[simp] lemma evenIdx_div_two {n : ℕ} (j : Fin n) :
    (⟨(evenIdx j).1 / 2, by omega⟩ : Fin n) = j := by
  ext; simp only [evenIdx_val]; omega

/-- Dividing `oddIdx j` by $2$ recovers $j$. -/
@[simp] lemma oddIdx_div_two {n : ℕ} (j : Fin n) :
    (⟨(oddIdx j).1 / 2, by omega⟩ : Fin n) = j := by
  ext; simp only [oddIdx_val]; omega

/-- Every `evenIdx j` has an even natural-number coordinate. -/
@[simp] lemma even_evenIdx {n : ℕ} (j : Fin n) : Even (evenIdx j).1 := by
  rw [evenIdx_val, Nat.even_iff]; omega

/-- Every `oddIdx j` has an odd natural-number coordinate. -/
@[simp] lemma not_even_oddIdx {n : ℕ} (j : Fin n) : ¬ Even (oddIdx j).1 := by
  rw [oddIdx_val, Nat.even_iff]; omega

/-- Even-indexed and odd-indexed dual-rail sites are always distinct. -/
lemma evenIdx_ne_oddIdx {n : ℕ} (i j : Fin n) : evenIdx i ≠ oddIdx j := by
  intro h; have hv := congrArg Fin.val h; rw [evenIdx_val, oddIdx_val] at hv; omega

/-- Odd-indexed and even-indexed dual-rail sites are always distinct. -/
lemma oddIdx_ne_evenIdx {n : ℕ} (i j : Fin n) : oddIdx i ≠ evenIdx j := by
  intro h; exact evenIdx_ne_oddIdx j i h.symm

/-- Injectivity of the even-site indexing map `evenIdx`. -/
lemma evenIdx_injective {n : ℕ} : Function.Injective (evenIdx (n := n)) := by
  intro i j h
  have hv := congrArg Fin.val h
  rw [evenIdx_val, evenIdx_val] at hv
  exact Fin.ext (by omega)

/-- Two even-site indices coincide iff their block indices coincide. -/
@[simp] lemma evenIdx_inj {n : ℕ} {i j : Fin n} : evenIdx i = evenIdx j ↔ i = j := by
  exact evenIdx_injective.eq_iff

/-- Injectivity of the odd-site indexing map `oddIdx`. -/
lemma oddIdx_injective {n : ℕ} : Function.Injective (oddIdx (n := n)) := by
  intro i j h
  have hv := congrArg Fin.val h
  rw [oddIdx_val, oddIdx_val] at hv
  exact Fin.ext (by omega)

/-- Two odd-site indices coincide iff their block indices coincide. -/
@[simp] lemma oddIdx_inj {n : ℕ} {i j : Fin n} : oddIdx i = oddIdx j ↔ i = j := by
  exact oddIdx_injective.eq_iff

private lemma eq_evenIdx_of_even {n : ℕ} {m : Fin (2 * n)} (hm : Even m.1) :
    m = evenIdx ⟨m.1 / 2, by omega⟩ := by
  rw [Nat.even_iff] at hm; exact Fin.ext (by simp only [evenIdx_val]; omega)

private lemma eq_oddIdx_of_not_even {n : ℕ} {m : Fin (2 * n)} (hm : ¬ Even m.1) :
    m = oddIdx ⟨m.1 / 2, by omega⟩ := by
  rw [Nat.even_iff] at hm; exact Fin.ext (by simp only [oddIdx_val]; omega)

private lemma div_two_eq_iff_evenIdx {n : ℕ} {m : Fin (2 * n)} (hm : Even m.1) (j : Fin n) :
    m.1 / 2 = j.1 ↔ m = evenIdx j := by
  rw [Nat.even_iff] at hm
  exact ⟨fun h ↦ Fin.ext (by rw [evenIdx_val]; omega),
    fun h ↦ by subst h; rw [evenIdx_val]; omega⟩

private lemma div_two_eq_iff_oddIdx {n : ℕ} {m : Fin (2 * n)} (hm : ¬ Even m.1) (j : Fin n) :
    m.1 / 2 = j.1 ↔ m = oddIdx j := by
  rw [Nat.even_iff] at hm
  exact ⟨fun h ↦ Fin.ext (by rw [oddIdx_val]; omega), fun h ↦ by subst h; rw [oddIdx_val]; omega⟩

private def twoMulEquiv (n : ℕ) : Fin n × Bool ≃ Fin (2 * n) where
  toFun p := if p.2 then oddIdx p.1 else evenIdx p.1
  invFun m := (⟨m.1 / 2, by omega⟩, !decide (Even m.1))
  left_inv p := by rcases p with ⟨j, b⟩; cases b <;> simp
  right_inv m := by
    by_cases hm : Even m.1
    · simpa [hm] using (eq_evenIdx_of_even hm).symm
    · simpa [hm] using (eq_oddIdx_of_not_even hm).symm

/-- Decompose a sum over `Fin (2 * n)` into a sum over dual-rail qubit pairs. -/
theorem sum_fin_two_mul {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin (2 * n) → M) :
    (∑ m : Fin (2 * n), f m) = ∑ j : Fin n, (f (evenIdx j) + f (oddIdx j)) := by
  rw [← (twoMulEquiv n).sum_comp f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]
  simp [twoMulEquiv]

/-- Decompose a product over `Fin (2 * n)` into a product over dual-rail qubit pairs. -/
theorem prod_fin_two_mul {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin (2 * n) → M) :
    (∏ m : Fin (2 * n), f m) = ∏ j : Fin n, (f (evenIdx j) * f (oddIdx j)) := by
  rw [← (twoMulEquiv n).prod_comp f, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.prod_bool, mul_comm]
  simp [twoMulEquiv]

end DualRailIndexing

section DualRailTauAndPairZ

private lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

/-- Dual-rail Pauli concatenation group homomorphism $\tau : \mathcal{G}_n \to^* \mathcal{G}_{2n}$
mapping single-qubit $X, Y, Z$ to $X \otimes X, Y \otimes X, Z \otimes I$ on each pair. -/
def dualRailTau (n : ℕ) : PauliOp n →* PauliOp (2 * n) where
  toFun g :=
    { phase := g.phase
      xVec := fun m ↦ g.xVec ⟨m.1 / 2, by omega⟩
      zVec := fun m ↦ decide (Even m.1) && g.zVec ⟨m.1 / 2, by omega⟩ }
  map_one' := by ext m <;> simp
  map_mul' g h := by
    ext m
    · have hcard :
          (Finset.univ.filter fun m : Fin (2 * n) ↦
            (decide (Even m.1) && g.zVec ⟨m.1 / 2, by omega⟩) &&
              h.xVec ⟨m.1 / 2, by omega⟩).card =
            (Finset.univ.filter fun j : Fin n ↦ g.zVec j && h.xVec j).card := by
        symm
        refine Finset.card_bij (fun j _ ↦ evenIdx j) ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ _, by simpa using hj.2⟩
        · intro i _ j _ hij; exact evenIdx_injective hij
        · intro m hm
          rw [Finset.mem_filter] at hm
          have hev : Even m.1 := by by_contra hno; simp [hno] at hm
          refine ⟨⟨m.1 / 2, by omega⟩, ?_, (eq_evenIdx_of_even hev).symm⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by simpa [hev] using hm.2⟩
      simp only [mul_phase, hcard]
    · simp
    · simp only [mul_zVec]; cases decide (Even m.1) <;> simp

/-- Definitional coordinate expansion of `dualRailTau`. -/
lemma dualRailTau_def {n : ℕ} (g : PauliOp n) :
    dualRailTau n g =
      { phase := g.phase
        xVec := fun m ↦ g.xVec ⟨m.1 / 2, by omega⟩
        zVec := fun m ↦ decide (Even m.1) && g.zVec ⟨m.1 / 2, by omega⟩ } := by rfl

/-- The phase exponent of `dualRailTau n g` equals `g.phase`. -/
@[simp, grind =] lemma dualRailTau_phase {n : ℕ} (g : PauliOp n) :
    (dualRailTau n g).phase = g.phase := by rfl

/-- The $X$-support vector of `dualRailTau n g` duplicates `g.xVec` across each pair. -/
@[simp, grind =] lemma dualRailTau_xVec {n : ℕ} (g : PauliOp n) (m : Fin (2 * n)) :
    (dualRailTau n g).xVec m = g.xVec ⟨m.1 / 2, by omega⟩ := by rfl

/-- The $Z$-support vector of `dualRailTau n g` places `g.zVec` on even-indexed qubits. -/
@[simp, grind =] lemma dualRailTau_zVec {n : ℕ} (g : PauliOp n) (m : Fin (2 * n)) :
    (dualRailTau n g).zVec m = (decide (Even m.1) && g.zVec ⟨m.1 / 2, by omega⟩) := by rfl

/-- Injectivity of the dual-rail concatenation homomorphism `dualRailTau n`. -/
theorem dualRailTau_injective {n : ℕ} : Function.Injective (dualRailTau n) := by
  intro g h hgh
  ext j
  · exact congrArg (fun op : PauliOp (2 * n) ↦ op.phase) hgh
  · have hx := congrArg (fun op : PauliOp (2 * n) ↦ op.xVec (evenIdx j)) hgh
    simpa using hx
  · have hz := congrArg (fun op : PauliOp (2 * n) ↦ op.zVec (evenIdx j)) hgh
    simpa using hz

/-- Scalar phases are preserved by `dualRailTau`. -/
@[simp] lemma dualRailTau_phasePow {n : ℕ} (α : ZMod 4) :
    dualRailTau n (phasePow α) = phasePow α := by ext m <;> simp

/-- Negated identity $-I^{\otimes n}$ maps to $-I^{\otimes 2n}$ under `dualRailTau`. -/
@[simp] lemma dualRailTau_negOne {n : ℕ} :
    dualRailTau n negOne = negOne := by ext m <;> simp [negOne_def]

/-- Action of `dualRailTau n` on a single-qubit Pauli-$X$ generator. -/
theorem dualRailTau_pauliX {n : ℕ} (j : Fin n) :
    dualRailTau n (pauliX j) = pauliX (evenIdx j) * pauliX (oddIdx j) := by
  ext m
  · simp
  · simp only [dualRailTau_xVec, pauliX_xVec, mul_xVec]
    by_cases hm : Even m.1
    · have hne : m ≠ oddIdx j := fun h ↦ (not_even_oddIdx j) (h ▸ hm)
      simp [Fin.ext_iff, div_two_eq_iff_evenIdx hm j, hne]
    · have hne : m ≠ evenIdx j := fun h ↦ hm (h ▸ even_evenIdx j)
      simp [Fin.ext_iff, div_two_eq_iff_oddIdx hm j, hne]
  · simp

/-- Action of `dualRailTau n` on a single-qubit Pauli-$Y$ generator. -/
theorem dualRailTau_pauliY {n : ℕ} (j : Fin n) :
    dualRailTau n (pauliY j) = pauliY (evenIdx j) * pauliX (oddIdx j) := by
  ext m
  · have h0 : (Finset.univ.filter fun k : Fin (2 * n) ↦
        (pauliY (evenIdx j)).zVec k && (pauliX (oddIdx j)).xVec k).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ ↦ by
        by_cases hk : k = evenIdx j
        · subst hk; simp [evenIdx_ne_oddIdx]
        · simp [hk])
    rw [mul_phase, h0]
    simp
  · simp only [dualRailTau_xVec, pauliY_xVec, mul_xVec, pauliX_xVec]
    by_cases hm : Even m.1
    · have hne : m ≠ oddIdx j := fun h ↦ (not_even_oddIdx j) (h ▸ hm)
      simp [Fin.ext_iff, div_two_eq_iff_evenIdx hm j, hne]
    · have hne : m ≠ evenIdx j := fun h ↦ hm (h ▸ even_evenIdx j)
      simp [Fin.ext_iff, div_two_eq_iff_oddIdx hm j, hne]
  · simp only [dualRailTau_zVec, pauliY_zVec, mul_zVec, pauliX_zVec, Bool.bne_false]
    by_cases hm : Even m.1
    · simp [hm, Fin.ext_iff, div_two_eq_iff_evenIdx hm j]
    · have hne : m ≠ evenIdx j := fun h ↦ hm (h ▸ even_evenIdx j)
      simp [hm, hne]

/-- Action of `dualRailTau n` on a single-qubit Pauli-$Z$ generator. -/
theorem dualRailTau_pauliZ {n : ℕ} (j : Fin n) :
    dualRailTau n (pauliZ j) = pauliZ (evenIdx j) := by
  ext m
  · simp
  · simp
  · simp only [dualRailTau_zVec, pauliZ_zVec]
    by_cases hm : Even m.1
    · simp [hm, Fin.ext_iff, div_two_eq_iff_evenIdx hm j]
    · have hne : m ≠ evenIdx j := fun h ↦ hm (h ▸ even_evenIdx j)
      simp [hm, hne]

/-- Dual-rail concatenation preserves and reflects Pauli commutation. -/
theorem commute_dualRailTau_iff {n : ℕ} (g h : PauliOp n) :
    Commute (dualRailTau n g) (dualRailTau n h) ↔ Commute g h := by
  simp only [Commute, SemiconjBy, ← map_mul, dualRailTau_injective.eq_iff]

/-- Exact Pauli weight formula for `dualRailTau n g`: $w(\tau(g)) = w(g) + c_{XY}(g)$. -/
theorem weight_dualRailTau {n : ℕ} (g : PauliOp n) :
    (dualRailTau n g).weight = g.weight + g.xyCount := by
  rw [PauliOp.weight_def, PauliOp.weight_def, PauliOp.xyCount_def,
    Finset.card_filter, Finset.card_filter, Finset.card_filter,
    sum_fin_two_mul, Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by simp

/-- Weight monotonicity under dual-rail concatenation: $w(g) \le w(\tau(g))$. -/
theorem weight_le_weight_dualRailTau {n : ℕ} (g : PauliOp n) :
    g.weight ≤ (dualRailTau n g).weight := by
  rw [weight_dualRailTau]; exact Nat.le_add_right _ _

/-- Dual-rail pair stabilizer $-Z_{2j} Z_{2j+1}$ on the $j$-th two-qubit block. -/
def dualRailPairZ {n : ℕ} (j : Fin n) : PauliOp (2 * n) :=
  negOne * (pauliZ (evenIdx j) * pauliZ (oddIdx j))

/-- Definitional expansion of `dualRailPairZ`. -/
lemma dualRailPairZ_def {n : ℕ} (j : Fin n) :
    dualRailPairZ j = negOne * (pauliZ (evenIdx j) * pauliZ (oddIdx j)) := by rfl

/-- Phase exponent of `dualRailPairZ j` equals $2$ (i.e. sign $-1$). -/
@[simp, grind =] lemma dualRailPairZ_phase {n : ℕ} (j : Fin n) :
    (dualRailPairZ j).phase = 2 := by simp [dualRailPairZ_def]

/-- `dualRailPairZ j` has no Pauli-$X$ components. -/
@[simp, grind =] lemma dualRailPairZ_xVec {n : ℕ} (j : Fin n) (m : Fin (2 * n)) :
    (dualRailPairZ j).xVec m = false := by simp [dualRailPairZ_def]

/-- `dualRailPairZ j` acts by $Z$ on both qubits of block $j$ and by $I$ elsewhere. -/
@[simp, grind =] lemma dualRailPairZ_zVec {n : ℕ} (j : Fin n) (m : Fin (2 * n)) :
    (dualRailPairZ j).zVec m = decide (m.1 / 2 = j.1) := by
  simp only [dualRailPairZ_def, mul_zVec, negOne_zVec, pauliZ_zVec, Bool.false_bne]
  by_cases hm : Even m.1
  · have hne : m ≠ oddIdx j := fun h ↦ (not_even_oddIdx j) (h ▸ hm)
    simp [hne, div_two_eq_iff_evenIdx hm j]
  · have hne : m ≠ evenIdx j := fun h ↦ hm (h ▸ even_evenIdx j)
    simp [hne, div_two_eq_iff_oddIdx hm j]

/-- Each pair stabilizer `dualRailPairZ j` squares to the identity. -/
@[simp] lemma dualRailPairZ_mul_self {n : ℕ} (j : Fin n) :
    dualRailPairZ j * dualRailPairZ j = 1 := by
  ext m
  · simp [show (2 : ZMod 4) + 2 = 0 by decide]
  · simp
  · simp

/-- Each pair stabilizer `dualRailPairZ j` is its own inverse. -/
@[simp] lemma dualRailPairZ_inv {n : ℕ} (j : Fin n) :
    (dualRailPairZ j)⁻¹ = dualRailPairZ j := by
  exact inv_eq_of_mul_eq_one_left (dualRailPairZ_mul_self j)

/-- Every concatenated operator $\tau(g)$ commutes with every pair stabilizer
$-Z_{2j} Z_{2j+1}$. -/
theorem commute_dualRailTau_dualRailPairZ {n : ℕ} (g : PauliOp n) (j : Fin n) :
    Commute (dualRailTau n g) (dualRailPairZ j) := by
  rw [PauliOp.commute_iff, sum_fin_two_mul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    have h1 : (evenIdx i).1 / 2 = i.1 := by rw [evenIdx_val]; omega
    have h2 : (oddIdx i).1 / 2 = i.1 := by rw [oddIdx_val]; omega
    simp only [dualRailTau_xVec, dualRailTau_zVec, dualRailPairZ_xVec, dualRailPairZ_zVec,
      h1, h2, decide_true, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero, mul_one]
    cases g.xVec i <;> decide
  · have hi1 : (evenIdx i).1 / 2 ≠ j.1 := by
      rw [evenIdx_val]; intro h; apply hij; exact Fin.ext (by omega)
    have hi2 : (oddIdx i).1 / 2 ≠ j.1 := by
      rw [oddIdx_val]; intro h; apply hij; exact Fin.ext (by omega)
    simp [hi1, hi2]

/-- Pair stabilizers on arbitrary blocks pairwise commute. -/
theorem commute_dualRailPairZ {n : ℕ} (i j : Fin n) :
    Commute (dualRailPairZ i) (dualRailPairZ j) := by
  rw [PauliOp.commute_iff]; simp

end DualRailTauAndPairZ

section SingleBlockDualRail

/-- Dual-rail logical Pauli-$X$ operator $\overline{X} = X \otimes X$ on `2` qubits. -/
def dualRailX : PauliOp 2 := pauliX (0 : Fin 2) * pauliX 1

/-- Dual-rail logical Pauli-$Y$ operator $\overline{Y} = Y \otimes X$ on `2` qubits. -/
def dualRailY : PauliOp 2 := pauliY (0 : Fin 2) * pauliX 1

/-- Dual-rail logical Pauli-$Z$ operator $\overline{Z} = Z \otimes I$ on `2` qubits. -/
def dualRailZ : PauliOp 2 := pauliZ (0 : Fin 2)

/-- Definitional expansion of `dualRailX`. -/
lemma dualRailX_def : dualRailX = pauliX (0 : Fin 2) * pauliX 1 := by rfl

/-- Definitional expansion of `dualRailY`. -/
lemma dualRailY_def : dualRailY = pauliY (0 : Fin 2) * pauliX 1 := by rfl

/-- Definitional expansion of `dualRailZ`. -/
lemma dualRailZ_def : dualRailZ = pauliZ (0 : Fin 2) := by rfl

/-- Dual-rail concatenation of single-qubit $X$ equals `dualRailX`. -/
lemma dualRailTau_one_pauliX : dualRailTau 1 (pauliX 0) = dualRailX := by
  rw [dualRailTau_pauliX, dualRailX_def]
  have he : evenIdx (0 : Fin 1) = (0 : Fin 2) := by decide
  have ho : oddIdx (0 : Fin 1) = (1 : Fin 2) := by decide
  rw [he, ho]

/-- Dual-rail concatenation of single-qubit $Y$ equals `dualRailY`. -/
lemma dualRailTau_one_pauliY : dualRailTau 1 (pauliY 0) = dualRailY := by
  rw [dualRailTau_pauliY, dualRailY_def]
  have he : evenIdx (0 : Fin 1) = (0 : Fin 2) := by decide
  have ho : oddIdx (0 : Fin 1) = (1 : Fin 2) := by decide
  rw [he, ho]

/-- Dual-rail concatenation of single-qubit $Z$ equals `dualRailZ`. -/
lemma dualRailTau_one_pauliZ : dualRailTau 1 (pauliZ 0) = dualRailZ := by
  rw [dualRailTau_pauliZ, dualRailZ_def]
  have he : evenIdx (0 : Fin 1) = (0 : Fin 2) := by decide
  rw [he]

/-- Zero-controlled NOT on $\ket{00}$ prepares the dual-rail logical zero $\ket{01}$. -/
theorem c0notOp_ket_false_false :
    c0notOp (0 : Fin 2) 1 (QuantumInformation.ket ![false, false]) =
      QuantumInformation.ket ![false, true] := by
  rw [c0notOp_ket]; congr 1; ext j
  fin_cases j <;> simp [c0notPerm_apply, QuantumInformation.bitFlip_eval]

/-- Zero-controlled NOT on $\ket{10}$ leaves the dual-rail logical one $\ket{10}$ fixed. -/
theorem c0notOp_ket_true_false :
    c0notOp (0 : Fin 2) 1 (QuantumInformation.ket ![true, false]) =
      QuantumInformation.ket ![true, false] := by
  rw [c0notOp_ket]; congr 1; ext j
  fin_cases j <;> simp [c0notPerm_apply]

/-- Dual-rail Clifford encoder $C_0 X_{0,1}$ maps $(a\ket{0} + b\ket{1})\ket{0}$ to
$a\ket{01} + b\ket{10}$. -/
theorem c0notOp_dualRail_encode (a b : ℂ) :
    c0notOp (0 : Fin 2) 1
        (a • QuantumInformation.ket ![false, false] +
          b • QuantumInformation.ket ![true, false]) =
      a • QuantumInformation.ket ![false, true] + b • QuantumInformation.ket ![true, false] := by
  rw [map_add, map_smul, map_smul, c0notOp_ket_false_false, c0notOp_ket_true_false]

/-- Any linear combination $a\ket{01} + b\ket{10}$ lies in the `2`-qubit `1`-CE subspace. -/
theorem dualRail_encoded_mem_fixedWeightSubspace (a b : ℂ) :
    a • QuantumInformation.ket ![false, true] + b • QuantumInformation.ket ![true, false] ∈
      QuantumInformation.fixedWeightSubspace 2 1 := by
  rw [QuantumInformation.mem_fixedWeightSubspace_iff]
  intro x hx
  have hne01 : x ≠ ![false, true] := fun h ↦
    hx (by subst h; rw [QuantumInformation.qubitBitWeight_def]; decide)
  have hne10 : x ≠ ![true, false] := fun h ↦
    hx (by subst h; rw [QuantumInformation.qubitBitWeight_def]; decide)
  simp [hne01, hne10]

/-- The image of $(a\ket{0} + b\ket{1})\ket{0}$ under $C_0 X_{0,1}$ lies in the `2`-qubit
`1`-CE subspace. -/
theorem c0notOp_dualRail_encode_mem_fixedWeightSubspace (a b : ℂ) :
    c0notOp (0 : Fin 2) 1
        (a • QuantumInformation.ket ![false, false] +
          b • QuantumInformation.ket ![true, false]) ∈
      QuantumInformation.fixedWeightSubspace 2 1 := by
  rw [c0notOp_dualRail_encode]
  exact dualRail_encoded_mem_fixedWeightSubspace a b

/-- Every encoded state $a\ket{01} + b\ket{10}$ is fixed by the pair stabilizer $-Z_0 Z_1$. -/
theorem dualRailPairZ_fix_dualRail_encoded (a b : ℂ) :
    (dualRailPairZ (0 : Fin 1)).toLinearMap
        (a • QuantumInformation.ket ![false, true] + b • QuantumInformation.ket ![true, false]) =
      a • QuantumInformation.ket ![false, true] + b • QuantumInformation.ket ![true, false] := by
  have h01 : (dualRailPairZ (0 : Fin 1)).toLinearMap (QuantumInformation.ket ![false, true]) =
      QuantumInformation.ket ![false, true] := by
    rw [PauliOp.toLinearMap_ket]
    have hcard : (Finset.univ.filter fun j : Fin 2 ↦
        (dualRailPairZ (0 : Fin 1)).zVec j && ![false, true] j).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_two]; simp
    have hx : (fun j : Fin 2 ↦ xor (![false, true] j) ((dualRailPairZ (0 : Fin 1)).xVec j)) =
        ![false, true] := by ext j; fin_cases j <;> simp
    rw [hcard, hx, dualRailPairZ_phase, phaseFactor_two]; simp
  have h10 : (dualRailPairZ (0 : Fin 1)).toLinearMap (QuantumInformation.ket ![true, false]) =
      QuantumInformation.ket ![true, false] := by
    rw [PauliOp.toLinearMap_ket]
    have hcard : (Finset.univ.filter fun j : Fin 2 ↦
        (dualRailPairZ (0 : Fin 1)).zVec j && ![true, false] j).card = 1 := by
      rw [Finset.card_filter, Fin.sum_univ_two]; simp
    have hx : (fun j : Fin 2 ↦ xor (![true, false] j) ((dualRailPairZ (0 : Fin 1)).xVec j)) =
        ![true, false] := by ext j; fin_cases j <;> simp
    rw [hcard, hx, dualRailPairZ_phase, phaseFactor_two]; simp
  rw [map_add, map_smul, map_smul, h01, h10]

/-- Action of `dualRailX` on the encoded basis state $\ket{0}_L = \ket{01}$. -/
theorem dualRailX_toLinearMap_ket_zero :
    dualRailX.toLinearMap (QuantumInformation.ket ![false, true]) =
      QuantumInformation.ket ![true, false] := by
  rw [PauliOp.toLinearMap_ket]
  have hp : dualRailX.phase = 0 := by decide
  have hcard : (Finset.univ.filter fun j : Fin 2 ↦
      dualRailX.zVec j && ![false, true] j).card = 0 := by decide
  have hx : (fun j : Fin 2 ↦ xor (![false, true] j) (dualRailX.xVec j)) = ![true, false] := by
    ext j; fin_cases j <;> decide
  rw [hp, hcard, hx, phaseFactor_zero, pow_zero, mul_one, one_smul]

/-- Action of `dualRailX` on the encoded basis state $\ket{1}_L = \ket{10}$. -/
theorem dualRailX_toLinearMap_ket_one :
    dualRailX.toLinearMap (QuantumInformation.ket ![true, false]) =
      QuantumInformation.ket ![false, true] := by
  rw [PauliOp.toLinearMap_ket]
  have hp : dualRailX.phase = 0 := by decide
  have hcard : (Finset.univ.filter fun j : Fin 2 ↦
      dualRailX.zVec j && ![true, false] j).card = 0 := by decide
  have hx : (fun j : Fin 2 ↦ xor (![true, false] j) (dualRailX.xVec j)) = ![false, true] := by
    ext j; fin_cases j <;> decide
  rw [hp, hcard, hx, phaseFactor_zero, pow_zero, mul_one, one_smul]

/-- Action of `dualRailY` on the encoded basis state $\ket{0}_L = \ket{01}$. -/
theorem dualRailY_toLinearMap_ket_zero :
    dualRailY.toLinearMap (QuantumInformation.ket ![false, true]) =
      Complex.I • QuantumInformation.ket ![true, false] := by
  rw [PauliOp.toLinearMap_ket]
  have hp : dualRailY.phase = 1 := by decide
  have hcard : (Finset.univ.filter fun j : Fin 2 ↦
      dualRailY.zVec j && ![false, true] j).card = 0 := by decide
  have hx : (fun j : Fin 2 ↦ xor (![false, true] j) (dualRailY.xVec j)) = ![true, false] := by
    ext j; fin_cases j <;> decide
  rw [hp, hcard, hx, phaseFactor_one, pow_zero, mul_one]

/-- Action of `dualRailY` on the encoded basis state $\ket{1}_L = \ket{10}$. -/
theorem dualRailY_toLinearMap_ket_one :
    dualRailY.toLinearMap (QuantumInformation.ket ![true, false]) =
      (-Complex.I) • QuantumInformation.ket ![false, true] := by
  rw [PauliOp.toLinearMap_ket]
  have hp : dualRailY.phase = 1 := by decide
  have hcard : (Finset.univ.filter fun j : Fin 2 ↦
      dualRailY.zVec j && ![true, false] j).card = 1 := by decide
  have hx : (fun j : Fin 2 ↦ xor (![true, false] j) (dualRailY.xVec j)) = ![false, true] := by
    ext j; fin_cases j <;> decide
  rw [hp, hcard, hx, phaseFactor_one, pow_one, mul_neg_one]

/-- Action of `dualRailZ` on the encoded basis state $\ket{0}_L = \ket{01}$. -/
theorem dualRailZ_toLinearMap_ket_zero :
    dualRailZ.toLinearMap (QuantumInformation.ket ![false, true]) =
      QuantumInformation.ket ![false, true] := by
  rw [PauliOp.toLinearMap_ket]
  have hp : dualRailZ.phase = 0 := by decide
  have hcard : (Finset.univ.filter fun j : Fin 2 ↦
      dualRailZ.zVec j && ![false, true] j).card = 0 := by decide
  have hx : (fun j : Fin 2 ↦ xor (![false, true] j) (dualRailZ.xVec j)) = ![false, true] := by
    ext j; fin_cases j <;> decide
  rw [hp, hcard, hx, phaseFactor_zero, pow_zero, mul_one, one_smul]

/-- Action of `dualRailZ` on the encoded basis state $\ket{1}_L = \ket{10}$. -/
theorem dualRailZ_toLinearMap_ket_one :
    dualRailZ.toLinearMap (QuantumInformation.ket ![true, false]) =
      (-1 : ℂ) • QuantumInformation.ket ![true, false] := by
  rw [PauliOp.toLinearMap_ket]
  have hp : dualRailZ.phase = 0 := by decide
  have hcard : (Finset.univ.filter fun j : Fin 2 ↦
      dualRailZ.zVec j && ![true, false] j).card = 1 := by decide
  have hx : (fun j : Fin 2 ↦ xor (![true, false] j) (dualRailZ.xVec j)) = ![true, false] := by
    ext j; fin_cases j <;> decide
  rw [hp, hcard, hx, phaseFactor_zero, pow_one, one_mul]

end SingleBlockDualRail

section DualRailStabilizerCode

/-- Ordered product of pair stabilizers $\prod_{j} (-Z_{2j} Z_{2j+1})^{b_j}$ parameterized by
$b : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
def dualRailPairZProd {n : ℕ} (b : Fin n → Bool) : PauliOp (2 * n) :=
  ((List.finRange n).map fun j : Fin n ↦ if b j then dualRailPairZ j else 1).prod

/-- Definitional expansion of `dualRailPairZProd`. -/
lemma dualRailPairZProd_def {n : ℕ} (b : Fin n → Bool) :
    dualRailPairZProd b =
      ((List.finRange n).map fun j : Fin n ↦ if b j then dualRailPairZ j else 1).prod := by
  rfl

private lemma list_prod_pairZ_props {n : ℕ} (b : Fin n → Bool) :
    ∀ l : List (Fin n), l.Nodup →
      let P := (l.map fun j : Fin n ↦ if b j then dualRailPairZ j else 1).prod
      P.phase = 2 * ((l.countP (fun j ↦ b j) : ℕ) : ZMod 4) ∧
        (∀ m : Fin (2 * n), P.xVec m = false) ∧
        (∀ m : Fin (2 * n),
          P.zVec m = (decide (⟨m.1 / 2, by omega⟩ ∈ l) && b ⟨m.1 / 2, by omega⟩))
  | [], _ => by simp
  | a :: l, hnd => by
    rw [List.nodup_cons] at hnd
    rcases list_prod_pairZ_props b l hnd.2 with ⟨ihp, ihx, ihz⟩
    simp only [List.map_cons, List.prod_cons]
    set Q := (l.map fun j : Fin n ↦ if b j then dualRailPairZ j else 1).prod
    set A := if b a then dualRailPairZ a else 1
    have hAx : ∀ m : Fin (2 * n), A.xVec m = false := fun m ↦ by
      dsimp [A]; split_ifs <;> simp
    have hAz : ∀ m : Fin (2 * n), A.zVec m = (b a && decide (m.1 / 2 = a.1)) := fun m ↦ by
      dsimp [A]; cases hb : b a <;> simp
    have hAp : A.phase = if b a then 2 else 0 := by
      dsimp [A]; cases hb : b a <;> simp
    refine ⟨?_, ?_, ?_⟩
    · have h0 : (Finset.univ.filter fun m : Fin (2 * n) ↦
          A.zVec m && Q.xVec m).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun m _ ↦ by
          simp [ihx m])
      rw [mul_phase, h0, Nat.cast_zero, mul_zero, add_zero, hAp, ihp, List.countP_cons]
      cases hb : b a <;> simp; ring
    · intro m; simp [hAx m, ihx m]
    · intro m
      rw [mul_zVec, hAz m, ihz m]
      by_cases hma : (⟨m.1 / 2, by omega⟩ : Fin n) = a
      · have h1 : m.1 / 2 = a.1 := congrArg Fin.val hma
        rw [hma, decide_eq_false hnd.1]
        simp [h1]
      · have h1 : m.1 / 2 ≠ a.1 := fun h ↦ hma (Fin.ext h)
        have hmem : (⟨m.1 / 2, by omega⟩ ∈ a :: l) ↔ (⟨m.1 / 2, by omega⟩ ∈ l) := by simp [hma]
        simp [h1, hmem]

/-- Phase exponent of `dualRailPairZProd b`. -/
@[simp, grind =] lemma dualRailPairZProd_phase {n : ℕ} (b : Fin n → Bool) :
    (dualRailPairZProd b).phase =
      2 * ((Finset.univ.filter fun j : Fin n ↦ b j).card : ZMod 4) := by
  have hp := (list_prod_pairZ_props b (List.finRange n) (List.nodup_finRange n)).1
  rw [← dualRailPairZProd_def] at hp
  rw [hp]
  congr 2
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext j; simp

/-- `dualRailPairZProd b` has no Pauli-$X$ components. -/
@[simp, grind =] lemma dualRailPairZProd_xVec {n : ℕ} (b : Fin n → Bool) (m : Fin (2 * n)) :
    (dualRailPairZProd b).xVec m = false := by
  exact (list_prod_pairZ_props b (List.finRange n) (List.nodup_finRange n)).2.1 m

/-- The $Z$-support vector of `dualRailPairZProd b` equals $b_{\lfloor m/2 \rfloor}$. -/
@[simp, grind =] lemma dualRailPairZProd_zVec {n : ℕ} (b : Fin n → Bool) (m : Fin (2 * n)) :
    (dualRailPairZProd b).zVec m = b ⟨m.1 / 2, by omega⟩ := by
  have hz := (list_prod_pairZ_props b (List.finRange n) (List.nodup_finRange n)).2.2 m
  rw [← dualRailPairZProd_def] at hz
  simpa using hz

/-- Multiplying two `dualRailPairZProd` factors XORs their Boolean support vectors. -/
lemma dualRailPairZProd_mul {n : ℕ} (b₁ b₂ : Fin n → Bool) :
    dualRailPairZProd b₁ * dualRailPairZProd b₂ =
      dualRailPairZProd (fun j ↦ xor (b₁ j) (b₂ j)) := by
  ext m
  · simp only [mul_phase, dualRailPairZProd_phase, dualRailPairZProd_xVec, Bool.and_false]
    have h0 : (Finset.univ.filter fun _ : Fin (2 * n) ↦ false = true).card = 0 := by simp
    rw [h0, Nat.cast_zero, mul_zero, add_zero, Finset.card_filter,
      Finset.card_filter, Finset.card_filter]
    simp only [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases b₁ j <;> cases b₂ j <;> decide
  · simp
  · simp

/-- `dualRailPairZProd` of the all-false mask is the identity operator. -/
@[simp] lemma dualRailPairZProd_false {n : ℕ} :
    dualRailPairZProd (fun _ : Fin n ↦ false) = 1 := by
  ext m <;> simp

/-- `dualRailPairZProd` of a singleton indicator mask equals `dualRailPairZ j`. -/
@[simp] lemma dualRailPairZProd_single {n : ℕ} (j : Fin n) :
    dualRailPairZProd (fun i : Fin n ↦ decide (i = j)) = dualRailPairZ j := by
  ext m
  · simp only [dualRailPairZProd_phase, dualRailPairZ_phase]
    simp_rw [decide_eq_true_eq]
    rw [Finset.filter_eq' _ j]; simp
  · simp
  · simp [Fin.ext_iff]

/-- Every `dualRailPairZProd b` squares to the identity. -/
@[simp] lemma dualRailPairZProd_mul_self {n : ℕ} (b : Fin n → Bool) :
    dualRailPairZProd b * dualRailPairZProd b = 1 := by
  rw [dualRailPairZProd_mul]; simp

/-- Every `dualRailPairZProd b` is its own inverse. -/
@[simp] lemma dualRailPairZProd_inv {n : ℕ} (b : Fin n → Bool) :
    (dualRailPairZProd b)⁻¹ = dualRailPairZProd b := by
  exact inv_eq_of_mul_eq_one_left (dualRailPairZProd_mul_self b)

/-- Every $\tau(g)$ commutes with every `dualRailPairZProd b`. -/
lemma commute_dualRailTau_dualRailPairZProd {n : ℕ} (g : PauliOp n) (b : Fin n → Bool) :
    Commute (dualRailTau n g) (dualRailPairZProd b) := by
  rw [PauliOp.commute_iff, sum_fin_two_mul]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h1 : (evenIdx j).1 / 2 = j.1 := by rw [evenIdx_val]; omega
  have h2 : (oddIdx j).1 / 2 = j.1 := by rw [oddIdx_val]; omega
  simp only [dualRailTau_xVec, dualRailTau_zVec, dualRailPairZProd_xVec, dualRailPairZProd_zVec,
    h1, h2, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
  cases g.xVec j <;> cases b j <;> decide

/-- Any two `dualRailPairZProd` operators pairwise commute. -/
lemma commute_dualRailPairZProd {n : ℕ} (b₁ b₂ : Fin n → Bool) :
    Commute (dualRailPairZProd b₁) (dualRailPairZProd b₂) := by
  rw [Commute, SemiconjBy, dualRailPairZProd_mul, dualRailPairZProd_mul]
  congr 1; ext j; exact Bool.xor_comm (b₁ j) (b₂ j)

private def dualRailSubgroupAux {n : ℕ} (S : StabilizerCode n) : Subgroup (PauliOp (2 * n)) where
  carrier := { f | ∃ g ∈ S.subgroup, ∃ b : Fin n → Bool,
    f = dualRailTau n g * dualRailPairZProd b }
  one_mem' := ⟨1, S.subgroup.one_mem, fun _ ↦ false, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨g₁, hg₁, b₁, rfl⟩ ⟨g₂, hg₂, b₂, rfl⟩
    refine ⟨g₁ * g₂, S.subgroup.mul_mem hg₁ hg₂, fun j ↦ xor (b₁ j) (b₂ j), ?_⟩
    have hcomm := (commute_dualRailTau_dualRailPairZProd g₂ b₁).symm
    calc (dualRailTau n g₁ * dualRailPairZProd b₁) * (dualRailTau n g₂ * dualRailPairZProd b₂)
        = dualRailTau n g₁ * (dualRailPairZProd b₁ * dualRailTau n g₂) *
            dualRailPairZProd b₂ := by group
      _ = dualRailTau n g₁ * (dualRailTau n g₂ * dualRailPairZProd b₁) *
            dualRailPairZProd b₂ := by rw [hcomm.eq]
      _ = (dualRailTau n g₁ * dualRailTau n g₂) *
            (dualRailPairZProd b₁ * dualRailPairZProd b₂) := by group
      _ = dualRailTau n (g₁ * g₂) * dualRailPairZProd (fun j ↦ xor (b₁ j) (b₂ j)) := by
          rw [← map_mul, dualRailPairZProd_mul]
  inv_mem' := by
    rintro _ ⟨g, hg, b, rfl⟩
    refine ⟨g⁻¹, S.subgroup.inv_mem hg, b, ?_⟩
    rw [mul_inv_rev, dualRailPairZProd_inv, ← map_inv]
    exact (commute_dualRailTau_dualRailPairZProd g⁻¹ b).symm.eq

private lemma dualRailSubgroupAux_eq_closure {n : ℕ} (S : StabilizerCode n) :
    dualRailSubgroupAux S =
      Subgroup.closure
        ((dualRailTau n) '' (S.subgroup : Set (PauliOp n)) ∪
          Set.range (dualRailPairZ (n := n))) := by
  apply le_antisymm
  · rintro _ ⟨g, hg, b, rfl⟩
    refine Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl ⟨g, hg, rfl⟩)) ?_
    rw [dualRailPairZProd_def]
    refine Subgroup.list_prod_mem _ fun x hx ↦ ?_
    rw [List.mem_map] at hx
    rcases hx with ⟨j, _, rfl⟩
    split_ifs
    · exact Subgroup.subset_closure (Or.inr ⟨j, rfl⟩)
    · exact Subgroup.one_mem _
  · rw [Subgroup.closure_le]
    rintro f (⟨g, hg, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨g, hg, fun _ ↦ false, by simp⟩
    · exact ⟨1, S.subgroup.one_mem, fun i ↦ decide (i = j), by simp⟩

/-- Uniqueness of the canonical decomposition $\tau(g) \cdot \mathrm{dualRailPairZProd}(b)$. -/
theorem dualRailTau_mul_prod_dualRailPairZ_inj {n : ℕ} {g₁ g₂ : PauliOp n}
    {b₁ b₂ : Fin n → Bool}
    (h : dualRailTau n g₁ * dualRailPairZProd b₁ = dualRailTau n g₂ * dualRailPairZProd b₂) :
    g₁ = g₂ ∧ b₁ = b₂ := by
  have hb : b₁ = b₂ := by
    ext j
    have hz := congrArg (fun op : PauliOp (2 * n) ↦ op.zVec (oddIdx j)) h
    simpa using hz
  subst hb
  have htau : dualRailTau n g₁ = dualRailTau n g₂ := mul_right_cancel h
  exact ⟨dualRailTau_injective htau, rfl⟩

/-- Dual-rail concatenated stabilizer code $\mathcal{S}'$ on $2n$ qubits associated with an
$n$-qubit stabilizer code $\mathcal{S}$. -/
def dualRailStabilizer {n : ℕ} (S : StabilizerCode n) : StabilizerCode (2 * n) where
  subgroup := Subgroup.closure
    ((dualRailTau n) '' (S.subgroup : Set (PauliOp n)) ∪ Set.range (dualRailPairZ (n := n)))
  comm := by
    intro f₁ hf₁ f₂ hf₂
    rw [← dualRailSubgroupAux_eq_closure] at hf₁ hf₂
    rcases hf₁ with ⟨g₁, hg₁, b₁, rfl⟩
    rcases hf₂ with ⟨g₂, hg₂, b₂, rfl⟩
    have hc12 := commute_dualRailTau_dualRailPairZProd g₁ b₂
    have hc21 := (commute_dualRailTau_dualRailPairZProd g₂ b₁).symm
    have hctau := (commute_dualRailTau_iff g₁ g₂).mpr (S.comm g₁ hg₁ g₂ hg₂)
    have hcpair := commute_dualRailPairZProd b₁ b₂
    exact (hctau.mul_right hc12).mul_left (hc21.mul_right hcpair)
  negOne_notMem := by
    intro hneg
    rw [← dualRailSubgroupAux_eq_closure] at hneg
    rcases hneg with ⟨g, hg, b, heq⟩
    have h1 : dualRailTau n negOne * dualRailPairZProd (fun _ : Fin n ↦ false) =
        dualRailTau n g * dualRailPairZProd b := by
      simpa [dualRailTau_negOne] using heq
    rcases dualRailTau_mul_prod_dualRailPairZ_inj h1 with ⟨hgn, _⟩
    exact S.negOne_notMem (hgn ▸ hg)

/-- Definitional characterization of `(dualRailStabilizer S).subgroup` as a closure. -/
lemma dualRailStabilizer_subgroup_def {n : ℕ} (S : StabilizerCode n) :
    (dualRailStabilizer S).subgroup = Subgroup.closure
      ((dualRailTau n) '' (S.subgroup : Set (PauliOp n)) ∪
        Set.range (dualRailPairZ (n := n))) := by
  rfl

/-- Every $\tau(g)$ for $g \in \mathcal{S}$ lies in `(dualRailStabilizer S).subgroup`. -/
lemma dualRailTau_mem_dualRailStabilizer {n : ℕ} (S : StabilizerCode n) {g : PauliOp n}
    (hg : g ∈ S.subgroup) : dualRailTau n g ∈ (dualRailStabilizer S).subgroup := by
  exact Subgroup.subset_closure (Or.inl ⟨g, hg, rfl⟩)

/-- Every pair stabilizer $-Z_{2j} Z_{2j+1}$ lies in `(dualRailStabilizer S).subgroup`. -/
lemma dualRailPairZ_mem_dualRailStabilizer {n : ℕ} (S : StabilizerCode n) (j : Fin n) :
    dualRailPairZ j ∈ (dualRailStabilizer S).subgroup := by
  exact Subgroup.subset_closure (Or.inr ⟨j, rfl⟩)

/-- Every product `dualRailPairZProd b` lies in `(dualRailStabilizer S).subgroup`. -/
lemma dualRailPairZProd_mem_dualRailStabilizer {n : ℕ} (S : StabilizerCode n)
    (b : Fin n → Bool) : dualRailPairZProd b ∈ (dualRailStabilizer S).subgroup := by
  rw [dualRailStabilizer_subgroup_def, ← dualRailSubgroupAux_eq_closure]
  exact ⟨1, S.subgroup.one_mem, b, by simp⟩

/-- Explicit normal-form membership characterization of `(dualRailStabilizer S).subgroup`. -/
theorem mem_dualRailStabilizer_iff {n : ℕ} (S : StabilizerCode n) (f : PauliOp (2 * n)) :
    f ∈ (dualRailStabilizer S).subgroup ↔
      ∃ g ∈ S.subgroup, ∃ b : Fin n → Bool, f = dualRailTau n g * dualRailPairZProd b := by
  rw [dualRailStabilizer_subgroup_def, ← dualRailSubgroupAux_eq_closure]
  exact Iff.rfl

/-- Dual-rail concatenation always produces an $n$-CE stabilizer code on $2n$ qubits. -/
theorem isCECode_dualRailStabilizer {n : ℕ} (S : StabilizerCode n) :
    IsCECode n (dualRailStabilizer S) := by
  intro ψ hψ
  rw [QuantumInformation.mem_fixedWeightSubspace_iff]
  intro x hx
  by_contra hnz
  have hpair : ∀ j : Fin n, x (evenIdx j) ≠ x (oddIdx j) := by
    intro j heq
    have hfix := hψ (dualRailPairZ j) (dualRailPairZ_mem_dualRailStabilizer S j)
    have hcoord := congrArg (fun φ : QuantumInformation.QubitSpace (2 * n) ↦ φ.ofLp x) hfix
    rw [PauliOp.toLinearMap_apply] at hcoord
    have h1 : (evenIdx j).1 / 2 = j.1 := by rw [evenIdx_val]; omega
    have h2 : (oddIdx j).1 / 2 = j.1 := by rw [oddIdx_val]; omega
    have hcard : (Finset.univ.filter fun m : Fin (2 * n) ↦
        (dualRailPairZ j).zVec m && xor (x m) ((dualRailPairZ j).xVec m)).card =
        (if x (evenIdx j) then 1 else 0) + (if x (oddIdx j) then 1 else 0) := by
      rw [Finset.card_filter, sum_fin_two_mul, Finset.sum_eq_single j]
      · simp [h1, h2]
      · intro i _ hij
        have hi1 : (evenIdx i).1 / 2 ≠ j.1 := by
          rw [evenIdx_val]; intro h; apply hij; exact Fin.ext (by omega)
        have hi2 : (oddIdx i).1 / 2 ≠ j.1 := by
          rw [oddIdx_val]; intro h; apply hij; exact Fin.ext (by omega)
        simp [hi1, hi2]
      · intro hbad; exact absurd (Finset.mem_univ j) hbad
    have hx' : (fun m : Fin (2 * n) ↦ xor (x m) ((dualRailPairZ j).xVec m)) = x := by
      ext m; simp
    rw [dualRailPairZ_phase, phaseFactor_two, hcard, hx', heq] at hcoord
    have hpow : (-1 : ℂ) ^ ((if x (oddIdx j) then 1 else 0) +
        (if x (oddIdx j) then 1 else 0)) = 1 := by
      cases x (oddIdx j) <;> norm_num
    rw [hpow, mul_one] at hcoord
    have h2 : (2 : ℂ) * ψ.ofLp x = 0 := by linear_combination -hcoord
    exact hnz ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  apply hx
  rw [QuantumInformation.qubitBitWeight_def, Finset.card_filter, sum_fin_two_mul]
  have hterm : ∀ j : Fin n,
      ((if x (evenIdx j) = true then 1 else 0) + (if x (oddIdx j) = true then 1 else 0)) = 1 := by
    intro j
    have hj := hpair j
    cases h1 : x (evenIdx j) <;> cases h2 : x (oddIdx j) <;> simp_all
  simp_rw [hterm]
  simp

/-- Subgroup cardinality of `dualRailStabilizer S` equals $2^n |\mathcal{S}|$. -/
theorem natCard_dualRailStabilizer {n : ℕ} (S : StabilizerCode n) :
    Nat.card (dualRailStabilizer S).subgroup = 2 ^ n * Nat.card S.subgroup := by
  let φ : S.subgroup × (Fin n → Bool) → (dualRailStabilizer S).subgroup := fun p ↦
    ⟨dualRailTau n p.1.1 * dualRailPairZProd p.2,
      (mem_dualRailStabilizer_iff S _).mpr ⟨p.1.1, p.1.2, p.2, rfl⟩⟩
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨⟨g₁, hg₁⟩, b₁⟩ ⟨⟨g₂, hg₂⟩, b₂⟩ h
      rcases dualRailTau_mul_prod_dualRailPairZ_inj (congrArg Subtype.val h) with ⟨rfl, rfl⟩
      rfl
    · rintro ⟨f, hf⟩
      rw [mem_dualRailStabilizer_iff] at hf
      rcases hf with ⟨g, hg, b, rfl⟩
      exact ⟨(⟨g, hg⟩, b), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_prod, mul_comm]
  congr 1
  rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_bool,
    Fintype.card_fin]

/-- Codespace dimension is preserved under dual-rail concatenation. -/
theorem finrank_codespace_dualRailStabilizer {n : ℕ} (S : StabilizerCode n) :
    Module.finrank ℂ (dualRailStabilizer S).codespace = Module.finrank ℂ S.codespace := by
  have hmul : Module.finrank ℂ (dualRailStabilizer S).codespace * (2 ^ n * Nat.card S.subgroup) =
      Module.finrank ℂ S.codespace * (2 ^ n * Nat.card S.subgroup) := by
    calc Module.finrank ℂ (dualRailStabilizer S).codespace * (2 ^ n * Nat.card S.subgroup)
        = Module.finrank ℂ (dualRailStabilizer S).codespace *
            Nat.card (dualRailStabilizer S).subgroup := by rw [natCard_dualRailStabilizer]
      _ = 2 ^ (2 * n) := (dualRailStabilizer S).finrank_codespace_mul_card
      _ = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
      _ = (Module.finrank ℂ S.codespace * Nat.card S.subgroup) * 2 ^ n := by
            rw [S.finrank_codespace_mul_card]
      _ = Module.finrank ℂ S.codespace * (2 ^ n * Nat.card S.subgroup) := by ring
  have hpos : 0 < Nat.card S.subgroup :=
    Nat.card_pos_iff.mpr ⟨⟨1, S.subgroup.one_mem⟩, Finite.of_fintype _⟩
  exact mul_right_cancel₀ (Nat.mul_ne_zero (pow_ne_zero n (by decide)) hpos.ne') hmul

private lemma mem_normalizer_iff_commute {n : ℕ} (S : StabilizerCode n) (g : PauliOp n) :
    g ∈ S.normalizer ↔ ∀ s ∈ S.subgroup, Commute g s := by
  rw [S.mem_normalizer_iff]
  constructor
  · intro h s hs
    rcases PauliOp.commute_or_anticommute g s with hcomm | hanti
    · exact hcomm
    · exfalso
      apply S.negOne_notMem
      have h1 : g * s * g⁻¹ = negOne * s := by
        rw [hanti, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
      have h2 : (negOne * s) * s⁻¹ = negOne := mul_inv_cancel_right negOne s
      rw [← h2]
      exact S.subgroup.mul_mem (h1 ▸ h s hs) (S.subgroup.inv_mem hs)
  · intro h s hs
    rw [(h s hs).eq, mul_inv_cancel_right]
    exact hs

/-- Explicit normal-form characterization of `(dualRailStabilizer S).normalizer`. -/
theorem mem_dualRailStabilizer_normalizer_iff {n : ℕ} (S : StabilizerCode n)
    (f : PauliOp (2 * n)) :
    f ∈ (dualRailStabilizer S).normalizer ↔
      ∃ g ∈ S.normalizer, ∃ b : Fin n → Bool, f = dualRailTau n g * dualRailPairZProd b := by
  constructor
  · intro hf
    rw [mem_normalizer_iff_commute] at hf
    have hxeq : ∀ j : Fin n, f.xVec (evenIdx j) = f.xVec (oddIdx j) := by
      intro j
      have hc : Commute f (dualRailPairZ j) :=
        hf (dualRailPairZ j) (dualRailPairZ_mem_dualRailStabilizer S j)
      rw [PauliOp.commute_iff, sum_fin_two_mul] at hc
      have hterm : ∀ i : Fin n, i ≠ j →
          ((if f.xVec (evenIdx i) then (1 : ZMod 2) else 0) *
              (if (dualRailPairZ j).zVec (evenIdx i) then 1 else 0) +
            (if f.zVec (evenIdx i) then 1 else 0) *
              (if (dualRailPairZ j).xVec (evenIdx i) then 1 else 0) +
          ((if f.xVec (oddIdx i) then 1 else 0) *
              (if (dualRailPairZ j).zVec (oddIdx i) then 1 else 0) +
            (if f.zVec (oddIdx i) then 1 else 0) *
              (if (dualRailPairZ j).xVec (oddIdx i) then 1 else 0))) = 0 := by
        intro i hij
        have hi1 : (evenIdx i).1 / 2 ≠ j.1 := by
          rw [evenIdx_val]; intro h; apply hij; exact Fin.ext (by omega)
        have hi2 : (oddIdx i).1 / 2 ≠ j.1 := by
          rw [oddIdx_val]; intro h; apply hij; exact Fin.ext (by omega)
        simp [hi1, hi2]
      rw [Finset.sum_eq_single j (fun i _ hij ↦ hterm i hij)
        (fun hbad ↦ absurd (Finset.mem_univ j) hbad)] at hc
      have h1 : (evenIdx j).1 / 2 = j.1 := by rw [evenIdx_val]; omega
      have h2 : (oddIdx j).1 / 2 = j.1 := by rw [oddIdx_val]; omega
      simp only [dualRailPairZ_zVec, dualRailPairZ_xVec, h1, h2, decide_true, ↓reduceIte,
        mul_one, Bool.false_eq_true, mul_zero, add_zero] at hc
      cases hfe : f.xVec (evenIdx j) <;> cases hfo : f.xVec (oddIdx j) <;>
        simp [hfe, hfo] at hc ⊢
    let b : Fin n → Bool := fun j ↦ f.zVec (oddIdx j)
    let g : PauliOp n :=
      { phase := f.phase - (dualRailPairZProd b).phase
        xVec := fun j ↦ f.xVec (evenIdx j)
        zVec := fun j ↦ xor (f.zVec (evenIdx j)) (b j) }
    have hdecomp : f = dualRailTau n g * dualRailPairZProd b := by
      ext m
      · simp only [mul_phase, dualRailTau_phase, dualRailPairZProd_xVec, Bool.and_false]
        have h0 : (Finset.univ.filter fun _ : Fin (2 * n) ↦ false = true).card = 0 := by
          simp
        rw [h0, Nat.cast_zero, mul_zero, add_zero]; dsimp [g]; ring
      · by_cases hm : Even m.1
        · rw [eq_evenIdx_of_even hm]; simp [g]
        · rw [eq_oddIdx_of_not_even hm, ← hxeq]; simp [g]
      · by_cases hm : Even m.1
        · rw [eq_evenIdx_of_even hm]; simp [g]
        · rw [eq_oddIdx_of_not_even hm]; simp [b]
    refine ⟨g, ?_, b, hdecomp⟩
    rw [mem_normalizer_iff_commute]
    intro s hs
    have hc : dualRailTau n s * (dualRailTau n g * dualRailPairZProd b) =
        (dualRailTau n g * dualRailPairZProd b) * dualRailTau n s := by
      rw [← hdecomp]
      exact (hf (dualRailTau n s) (dualRailTau_mem_dualRailStabilizer S hs)).symm.eq
    have hcsb := (commute_dualRailTau_dualRailPairZProd s b).eq
    have hc_tau : Commute (dualRailTau n s) (dualRailTau n g) := by
      calc dualRailTau n s * dualRailTau n g
          = (dualRailTau n s * dualRailTau n g) *
              (dualRailPairZProd b * (dualRailPairZProd b)⁻¹) := by simp
        _ = (dualRailTau n s * (dualRailTau n g * dualRailPairZProd b)) *
              (dualRailPairZProd b)⁻¹ := by group
        _ = ((dualRailTau n g * dualRailPairZProd b) * dualRailTau n s) *
              (dualRailPairZProd b)⁻¹ := by rw [hc]
        _ = dualRailTau n g * (dualRailPairZProd b * dualRailTau n s) *
              (dualRailPairZProd b)⁻¹ := by group
        _ = dualRailTau n g * (dualRailTau n s * dualRailPairZProd b) *
              (dualRailPairZProd b)⁻¹ := by rw [← hcsb]
        _ = dualRailTau n g * dualRailTau n s := by group
    exact ((commute_dualRailTau_iff s g).mp hc_tau).symm
  · rintro ⟨g, hg, b, rfl⟩
    rw [mem_normalizer_iff_commute] at hg ⊢
    intro s hs
    rw [mem_dualRailStabilizer_iff] at hs
    rcases hs with ⟨t, ht, c, rfl⟩
    have hct : Commute (dualRailTau n g) (dualRailTau n t) :=
      (commute_dualRailTau_iff g t).mpr (hg t ht)
    exact (hct.mul_right (commute_dualRailTau_dualRailPairZProd g c)).mul_left
      ((commute_dualRailTau_dualRailPairZProd t b).symm.mul_right
        (commute_dualRailPairZProd b c))

private lemma weight_le_weight_dualRailTau_mul_prod {n : ℕ} (g : PauliOp n) (b : Fin n → Bool) :
    g.weight ≤ (dualRailTau n g * dualRailPairZProd b).weight := by
  rw [PauliOp.weight_def, PauliOp.weight_def, Finset.card_filter,
    Finset.card_filter, sum_fin_two_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [mul_xVec, mul_zVec, dualRailTau_xVec, dualRailTau_zVec, dualRailPairZProd_xVec,
    dualRailPairZProd_zVec, Bool.bne_false, evenIdx_div_two, oddIdx_div_two, even_evenIdx,
    decide_true, Bool.true_and, not_even_oddIdx, decide_false, Bool.false_and, Bool.false_bne]
  cases g.xVec j <;> cases g.zVec j <;> cases b j <;> decide

private lemma exists_phasePow_mul_dualRailTau_mul_prod_iff {n : ℕ} (S : StabilizerCode n)
    (g : PauliOp n) (b : Fin n → Bool) :
    (∃ α : ZMod 4, phasePow α * (dualRailTau n g * dualRailPairZProd b) ∈
        (dualRailStabilizer S).subgroup) ↔
      (∃ α : ZMod 4, phasePow α * g ∈ S.subgroup) := by
  constructor
  · rintro ⟨α, hmem⟩
    rw [mem_dualRailStabilizer_iff] at hmem
    rcases hmem with ⟨h, hh, c, heq⟩
    have heq' : dualRailTau n (phasePow α * g) * dualRailPairZProd b =
        dualRailTau n h * dualRailPairZProd c := by
      simpa [map_mul, dualRailTau_phasePow, mul_assoc] using heq
    rcases dualRailTau_mul_prod_dualRailPairZ_inj heq' with ⟨rfl, _⟩
    exact ⟨α, hh⟩
  · rintro ⟨α, hmem⟩
    refine ⟨α, ?_⟩
    rw [← mul_assoc, ← dualRailTau_phasePow (n := n) α, ← map_mul]
    exact (mem_dualRailStabilizer_iff S _).mpr ⟨phasePow α * g, hmem, b, rfl⟩

/-- Dual-rail concatenation does not decrease stabilizer minimum distance: $d \le d'$. -/
theorem stabilizerDistance_le_dualRailStabilizer {n : ℕ} (S : StabilizerCode n) :
    S.stabilizerDistance ≤ (dualRailStabilizer S).stabilizerDistance := by
  rw [StabilizerCode.stabilizerDistance_def, StabilizerCode.stabilizerDistance_def]
  set A := { d | ∃ g ∈ S.normalizer, (∀ α : ZMod 4, phasePow α * g ∉ S.subgroup) ∧ g.weight = d }
  set B := { d | ∃ f ∈ (dualRailStabilizer S).normalizer,
    (∀ α : ZMod 4, phasePow α * f ∉ (dualRailStabilizer S).subgroup) ∧ f.weight = d }
  by_cases hB : B.Nonempty
  · refine le_csInf hB ?_
    rintro d ⟨f, hf, hnot, rfl⟩
    rw [mem_dualRailStabilizer_normalizer_iff] at hf
    rcases hf with ⟨g, hg, b, rfl⟩
    have hnotg : ∀ α : ZMod 4, phasePow α * g ∉ S.subgroup := fun α hmem ↦
      (exists_phasePow_mul_dualRailTau_mul_prod_iff S g b).mpr ⟨α, hmem⟩
        |>.elim fun β hβ ↦ hnot β hβ
    have hle : sInf A ≤ g.weight := Nat.sInf_le ⟨g, hg, hnotg, rfl⟩
    exact hle.trans (weight_le_weight_dualRailTau_mul_prod g b)
  · have hA : A = ∅ := by
      ext d
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨g, hg, hnot, rfl⟩
      apply hB
      refine ⟨(dualRailTau n g).weight, dualRailTau n g, ?_, ?_, rfl⟩
      · rw [mem_dualRailStabilizer_normalizer_iff]
        exact ⟨g, hg, fun _ ↦ false, by simp⟩
      · intro α hmem
        have hmem' : phasePow α * (dualRailTau n g * dualRailPairZProd (fun _ ↦ false)) ∈
            (dualRailStabilizer S).subgroup := by simpa using hmem
        obtain ⟨β, hβ⟩ := (exists_phasePow_mul_dualRailTau_mul_prod_iff S g _).mp ⟨α, hmem'⟩
        exact hnot β hβ
    rw [hA, Set.not_nonempty_iff_eq_empty.mp hB, Nat.sInf_empty]

/-- Parameter preservation corollary: any $[[n, k, d]]$ stabilizer code maps to a
$[[2n, k, d']]$ $n$-CE stabilizer code with $d' \ge d$. -/
theorem hasParams_dualRailStabilizer {n k d : ℕ} {S : StabilizerCode n}
    (hS : S.HasParams k d) :
    ∃ d' ≥ d, (dualRailStabilizer S).HasParams k d' := by
  rw [StabilizerCode.hasParams_iff] at hS
  refine ⟨(dualRailStabilizer S).stabilizerDistance,
    hS.2 ▸ stabilizerDistance_le_dualRailStabilizer S, ?_⟩
  rw [StabilizerCode.hasParams_iff, finrank_codespace_dualRailStabilizer]
  exact ⟨hS.1, rfl⟩

end DualRailStabilizerCode

section DualRailCSSCode

/-- Coordinate-duplicating $\mathbb{F}_2$-linear injection $\mathbb{F}_2^n \to \mathbb{F}_2^{2n}$
sending $v \mapsto (v_{\lfloor m/2 \rfloor})_{m=0}^{2n-1}$. -/
def dupVec {n : ℕ} : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (2 * n) → ZMod 2) where
  toFun v m := v ⟨m.1 / 2, by omega⟩
  map_add' _ _ := by ext m; rfl
  map_smul' _ _ := by ext m; rfl

/-- Definitional expansion of `dupVec`. -/
lemma dupVec_def {n : ℕ} (v : Fin n → ZMod 2) :
    dupVec v = fun m ↦ v ⟨m.1 / 2, by omega⟩ := by rfl

/-- Coordinate evaluation of `dupVec v`. -/
@[simp, grind =] lemma dupVec_apply {n : ℕ} (v : Fin n → ZMod 2) (m : Fin (2 * n)) :
    dupVec v m = v ⟨m.1 / 2, by omega⟩ := by rfl

/-- Injectivity of `dupVec`. -/
theorem dupVec_injective {n : ℕ} : Function.Injective (dupVec (n := n)) := by
  intro v w hvw; ext j; simpa using congrFun hvw (evenIdx j)

/-- `dupVec` doubles Hamming weights: $\mathrm{wt}(\mathrm{dupVec}(v)) = 2\,\mathrm{wt}(v)$. -/
@[simp] theorem hammingNorm_dupVec {n : ℕ} (v : Fin n → ZMod 2) :
    hammingNorm (dupVec v) = 2 * hammingNorm v := by
  rw [hammingNorm, hammingNorm, Finset.card_filter, Finset.card_filter,
    sum_fin_two_mul]
  simp only [dupVec_apply, evenIdx_div_two, oddIdx_div_two, ← two_mul, ← Finset.mul_sum]

/-- Dual-rail concatenated CSS code on $2n$ qubits associated with an $n$-qubit CSS code `C`. -/
def dualRailCSS {n : ℕ} (C : CSSCode n) : CSSCode (2 * n) where
  C₁ := C.C₁.map dupVec
  C₂ := C.C₂.map dupVec
  hsub := Submodule.map_mono C.hsub
  shift m := C.shift ⟨m.1 / 2, by omega⟩ + if Even m.1 then 0 else 1

/-- Outer code $C_1'$ of `dualRailCSS C`. -/
@[simp] lemma dualRailCSS_C1 {n : ℕ} (C : CSSCode n) :
    (dualRailCSS C).C₁ = C.C₁.map dupVec := by rfl

/-- Inner code $C_2'$ of `dualRailCSS C`. -/
@[simp] lemma dualRailCSS_C2 {n : ℕ} (C : CSSCode n) :
    (dualRailCSS C).C₂ = C.C₂.map dupVec := by rfl

/-- Shift vector $\mathbf{y}'$ of `dualRailCSS C`. -/
@[simp] lemma dualRailCSS_shift {n : ℕ} (C : CSSCode n) (m : Fin (2 * n)) :
    (dualRailCSS C).shift m = C.shift ⟨m.1 / 2, by omega⟩ + if Even m.1 then 0 else 1 := by rfl

private def foldVec {n : ℕ} : (Fin (2 * n) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun z j := z (evenIdx j) + z (oddIdx j)
  map_add' z₁ z₂ := by ext j; dsimp; ring
  map_smul' c z := by ext j; dsimp; ring

private def evenProjVec {n : ℕ} : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (2 * n) → ZMod 2) where
  toFun z m := if Even m.1 then z ⟨m.1 / 2, by omega⟩ else 0
  map_add' z₁ z₂ := by ext m; by_cases hm : Even m.1 <;> simp [hm]
  map_smul' c z := by ext m; by_cases hm : Even m.1 <;> simp [hm]

private lemma dupVec_dotProduct_eq {n : ℕ} (v : Fin n → ZMod 2) (z : Fin (2 * n) → ZMod 2) :
    dupVec v ⬝ᵥ z = v ⬝ᵥ foldVec z := by
  simp only [dotProduct, dupVec_apply, foldVec, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_fin_two_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_add]

private lemma mem_euclideanDual_map_dupVec_iff {n : ℕ} (D : TauCeti.LinearCode (ZMod 2) (Fin n))
    (z : Fin (2 * n) → ZMod 2) :
    z ∈ Submodule.euclideanDual (D.map dupVec) ↔ foldVec z ∈ Submodule.euclideanDual D := by
  simp only [Submodule.mem_euclideanDual, Submodule.mem_map]
  constructor
  · intro hz v hv
    have h1 := hz (dupVec v) ⟨v, hv, rfl⟩
    rwa [dupVec_dotProduct_eq] at h1
  · rintro hz _ ⟨v, hv, rfl⟩
    rw [dupVec_dotProduct_eq]
    exact hz v hv

private lemma pauliXVec_phase {n : ℕ} (a : Fin n → ZMod 2) : (pauliXVec a).phase = 0 := by rfl

private lemma pauliXVec_xVec {n : ℕ} (a : Fin n → ZMod 2) (j : Fin n) :
    (pauliXVec a).xVec j = zmod2ToBool n a j := by rfl

private lemma pauliXVec_zVec {n : ℕ} (a : Fin n → ZMod 2) (j : Fin n) :
    (pauliXVec a).zVec j = false := by rfl

private lemma shiftedPauliZVec_phase {n : ℕ} (y h : Fin n → ZMod 2) :
    (shiftedPauliZVec y h).phase = if h ⬝ᵥ y = 0 then 0 else 2 := by rfl

private lemma shiftedPauliZVec_xVec {n : ℕ} (y h : Fin n → ZMod 2) (j : Fin n) :
    (shiftedPauliZVec y h).xVec j = false := by rfl

private lemma shiftedPauliZVec_zVec {n : ℕ} (y h : Fin n → ZMod 2) (j : Fin n) :
    (shiftedPauliZVec y h).zVec j = zmod2ToBool n h j := by rfl

private lemma dualRailTau_pauliXVec {n : ℕ} (a : Fin n → ZMod 2) :
    dualRailTau n (pauliXVec a) = pauliXVec (dupVec a) := by
  ext m
  · simp [pauliXVec_phase]
  · simp [pauliXVec_xVec]
  · simp [pauliXVec_zVec]

private lemma dotProduct_dualRailCSS_shift {n : ℕ} (C : CSSCode n) (h' : Fin (2 * n) → ZMod 2) :
    h' ⬝ᵥ (dualRailCSS C).shift =
      foldVec h' ⬝ᵥ C.shift + ∑ j : Fin n, h' (oddIdx j) := by
  simp only [dotProduct, dualRailCSS_shift, foldVec, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_fin_two_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp; ring

private lemma two_mul_card_filter_zmod2 {n : ℕ} (v : Fin n → ZMod 2) :
    2 * ((Finset.univ.filter fun j : Fin n ↦ v j ≠ 0).card : ZMod 4) =
      if (∑ j : Fin n, v j) = 0 then 0 else 2 := by
  have hsum : ((Finset.univ.filter fun j : Fin n ↦ v j ≠ 0).card : ZMod 2) =
      ∑ j : Fin n, v j := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases zmod2_cases (v j) with h | h <;> simp [h]
  rw [two_mul_nat_zmod4]
  by_cases he : Even (Finset.univ.filter fun j : Fin n ↦ v j ≠ 0).card
  · have h0 : (∑ j : Fin n, v j) = 0 := by
      rw [← hsum, ZMod.natCast_eq_zero_iff_even]; exact he
    rw [ite_eq_left he, ite_eq_left h0]
  · have h1 : (∑ j : Fin n, v j) ≠ 0 := fun hz ↦
      he (ZMod.natCast_eq_zero_iff_even.mp (hsum.trans hz))
    rw [ite_eq_right he, ite_eq_right h1]

private lemma shiftedPauliZVec_dualRailCSS_eq {n : ℕ} (C : CSSCode n)
    (h' : Fin (2 * n) → ZMod 2) :
    shiftedPauliZVec (dualRailCSS C).shift h' =
      dualRailTau n (shiftedPauliZVec C.shift (foldVec h')) *
        dualRailPairZProd (fun j ↦ decide (h' (oddIdx j) ≠ 0)) := by
  ext m
  · simp only [shiftedPauliZVec_phase, mul_phase, dualRailTau_phase, dualRailPairZProd_phase,
      dualRailTau_zVec, dualRailPairZProd_xVec, Bool.and_false, dotProduct_dualRailCSS_shift]
    have h0 : (Finset.univ.filter fun _ : Fin (2 * n) ↦ false = true).card = 0 := by simp
    simp_rw [decide_eq_true_eq]
    rw [h0, Nat.cast_zero, mul_zero, add_zero, two_mul_card_filter_zmod2]
    rcases zmod2_cases (foldVec h' ⬝ᵥ C.shift) with h1 | h1 <;>
      rcases zmod2_cases (∑ j : Fin n, h' (oddIdx j)) with h2 | h2 <;>
      (rw [h1, h2]; decide)
  · simp [shiftedPauliZVec_xVec]
  · simp only [shiftedPauliZVec_zVec, mul_zVec, dualRailTau_zVec, dualRailPairZProd_zVec,
      zmod2ToBool_apply]
    by_cases hm : Even m.1
    · rw [eq_evenIdx_of_even hm]
      simp only [even_evenIdx, decide_true, Bool.true_and, evenIdx_div_two, foldVec,
        LinearMap.coe_mk, AddHom.coe_mk]
      rcases zmod2_cases (h' (evenIdx ⟨m.1 / 2, by omega⟩)) with h1 | h1 <;>
        rcases zmod2_cases (h' (oddIdx ⟨m.1 / 2, by omega⟩)) with h2 | h2 <;>
        (rw [h1, h2]; decide)
    · rw [eq_oddIdx_of_not_even hm]; simp

/-- The stabilizer code associated with `dualRailCSS C` equals `dualRailStabilizer` applied to
`C.toStabilizerCode`. -/
theorem dualRailCSS_toStabilizerCode {n : ℕ} (C : CSSCode n) :
    (dualRailCSS C).toStabilizerCode = dualRailStabilizer C.toStabilizerCode := by
  apply StabilizerCode.ext
  apply le_antisymm
  · intro f hf
    change f ∈ (dualRailCSS C).toStabilizerCode.subgroup at hf
    rw [CSSCode.mem_toStabilizerCode_iff] at hf
    rcases hf with ⟨a', ha', h', hh', rfl⟩
    rw [dualRailCSS_C2, Submodule.mem_map] at ha'
    rcases ha' with ⟨a, ha, rfl⟩
    rw [dualRailCSS_C1, mem_euclideanDual_map_dupVec_iff] at hh'
    rw [← dualRailTau_pauliXVec, shiftedPauliZVec_dualRailCSS_eq, ← mul_assoc, ← map_mul]
    rw [mem_dualRailStabilizer_iff]
    refine ⟨pauliXVec a * shiftedPauliZVec C.shift (foldVec h'), ?_,
      fun j ↦ decide (h' (oddIdx j) ≠ 0), rfl⟩
    exact (C.mem_toStabilizerCode_iff _).mpr ⟨a, ha, foldVec h', hh', rfl⟩
  · rw [dualRailStabilizer_subgroup_def, Subgroup.closure_le]
    rintro f (⟨g, hg, rfl⟩ | ⟨j, rfl⟩)
    · change g ∈ C.toStabilizerCode.subgroup at hg
      rw [CSSCode.mem_toStabilizerCode_iff] at hg
      change _ ∈ (dualRailCSS C).toStabilizerCode.subgroup
      rw [CSSCode.mem_toStabilizerCode_iff]
      rcases hg with ⟨a, ha, h, hh, rfl⟩
      have hfold : foldVec (evenProjVec h) = h := by ext j; simp [foldVec, evenProjVec]
      refine ⟨dupVec a, Submodule.mem_map_of_mem ha, evenProjVec h, ?_, ?_⟩
      · rw [dualRailCSS_C1, mem_euclideanDual_map_dupVec_iff, hfold]; exact hh
      · rw [map_mul, dualRailTau_pauliXVec, shiftedPauliZVec_dualRailCSS_eq, hfold]
        have hodd : ∀ j : Fin n, evenProjVec h (oddIdx j) = 0 := fun j ↦ by simp [evenProjVec]
        simp [hodd]
    · change _ ∈ (dualRailCSS C).toStabilizerCode.subgroup
      rw [CSSCode.mem_toStabilizerCode_iff]
      let p : Fin (2 * n) → ZMod 2 := fun m ↦ if m.1 / 2 = j.1 then 1 else 0
      have hfold : foldVec p = 0 := by
        ext i; simp only [foldVec, LinearMap.coe_mk, AddHom.coe_mk, p, evenIdx_val, oddIdx_val]
        split_ifs with h1 h2
        · exact show (1 : ZMod 2) + 1 = 0 from by decide
        · omega
        · omega
        · rfl
      refine ⟨0, (dualRailCSS C).C₂.zero_mem, p, ?_, ?_⟩
      · rw [dualRailCSS_C1, mem_euclideanDual_map_dupVec_iff, hfold]
        exact (Submodule.euclideanDual C.C₁).zero_mem
      · rw [pauliXVec_zero, one_mul, shiftedPauliZVec_dualRailCSS_eq, hfold,
          shiftedPauliZVec_zero, map_one, one_mul]
        have hodd : (fun i : Fin n ↦ decide (p (oddIdx i) ≠ 0)) = fun i ↦ decide (i = j) := by
          ext i
          simp only [p, oddIdx_val, Fin.ext_iff, ne_eq, decide_eq_decide]
          split_ifs with h
          · simp [show (1 : ZMod 2) ≠ 0 from by decide]; omega
          · simp; omega
        rw [hodd, dualRailPairZProd_single]

/-- Dual-rail concatenation of any CSS code yields an $n$-CE CSS code. -/
theorem isCECSSCode_dualRailCSS {n : ℕ} (C : CSSCode n) :
    IsCECSSCode n (dualRailCSS C) := by
  rw [isCECSSCode_def, dualRailCSS_toStabilizerCode]
  exact isCECode_dualRailStabilizer C.toStabilizerCode

/-- Dual-rail concatenation preserves the $\mathbb{F}_2$-dimension of $C_1$. -/
theorem finrank_C1_dualRailCSS {n : ℕ} (C : CSSCode n) :
    Module.finrank (ZMod 2) (dualRailCSS C).C₁ = Module.finrank (ZMod 2) C.C₁ := by
  rw [dualRailCSS_C1]
  exact (Submodule.equivMapOfInjective dupVec dupVec_injective C.C₁).symm.finrank_eq

/-- Dual-rail concatenation preserves the $\mathbb{F}_2$-dimension of $C_2$. -/
theorem finrank_C2_dualRailCSS {n : ℕ} (C : CSSCode n) :
    Module.finrank (ZMod 2) (dualRailCSS C).C₂ = Module.finrank (ZMod 2) C.C₂ := by
  rw [dualRailCSS_C2]
  exact (Submodule.equivMapOfInjective dupVec dupVec_injective C.C₂).symm.finrank_eq

private lemma cssXDistance_eq {n : ℕ} (C : CSSCode n) :
    C.cssXDistance = sInf { d | ∃ x ∈ C.C₁, x ∉ C.C₂ ∧ hammingNorm x = d } := by rfl

private lemma cssZDistance_eq {n : ℕ} (C : CSSCode n) :
    C.cssZDistance = sInf { d | ∃ z ∈ Submodule.euclideanDual C.C₂,
      z ∉ Submodule.euclideanDual C.C₁ ∧ hammingNorm z = d } := by rfl

/-- Dual-rail concatenation doubles the CSS $X$-distance:
$d_X(\mathcal{C}') = 2\,d_X(\mathcal{C})$. -/
theorem cssXDistance_dualRailCSS {n : ℕ} (C : CSSCode n) :
    (dualRailCSS C).cssXDistance = 2 * C.cssXDistance := by
  rw [cssXDistance_eq, cssXDistance_eq]
  set S := { d | ∃ x ∈ C.C₁, x ∉ C.C₂ ∧ hammingNorm x = d }
  set T := { d | ∃ x' ∈ (dualRailCSS C).C₁, x' ∉ (dualRailCSS C).C₂ ∧ hammingNorm x' = d }
  have hT : T = (2 * ·) '' S := by
    ext d
    simp only [T, S, dualRailCSS_C1, dualRailCSS_C2, Submodule.mem_map, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x', ⟨x, hx1, rfl⟩, hx2, rfl⟩
      refine ⟨hammingNorm x, ⟨x, hx1, ?_, rfl⟩, (hammingNorm_dupVec x).symm⟩
      exact fun hmem ↦ hx2 ⟨x, hmem, rfl⟩
    · rintro ⟨w, ⟨x, hx1, hx2, rfl⟩, rfl⟩
      refine ⟨dupVec x, ⟨x, hx1, rfl⟩, ?_, hammingNorm_dupVec x⟩
      rintro ⟨y, hy2, hyx⟩
      exact hx2 ((dupVec_injective hyx) ▸ hy2)
  rw [hT]
  by_cases hne : S.Nonempty
  · apply le_antisymm
    · exact Nat.sInf_le ⟨sInf S, Nat.sInf_mem hne, rfl⟩
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨d, hd, rfl⟩
      exact Nat.mul_le_mul_left 2 (Nat.sInf_le hd)
  · have hSe : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hSe, Set.image_empty, Nat.sInf_empty, mul_zero]

/-- Dual-rail concatenation preserves the CSS $Z$-distance:
$d_Z(\mathcal{C}') = d_Z(\mathcal{C})$. -/
theorem cssZDistance_dualRailCSS {n : ℕ} (C : CSSCode n) :
    (dualRailCSS C).cssZDistance = C.cssZDistance := by
  rw [cssZDistance_eq, cssZDistance_eq]
  set S := { d | ∃ z ∈ Submodule.euclideanDual C.C₂,
    z ∉ Submodule.euclideanDual C.C₁ ∧ hammingNorm z = d }
  set T := { d | ∃ z' ∈ Submodule.euclideanDual (dualRailCSS C).C₂,
    z' ∉ Submodule.euclideanDual (dualRailCSS C).C₁ ∧ hammingNorm z' = d }
  have hsub : S ⊆ T := by
    rintro d ⟨z, hz2, hz1, rfl⟩
    have hfold : foldVec (evenProjVec z) = z := by ext j; simp [foldVec, evenProjVec]
    refine ⟨evenProjVec z, ?_, ?_, ?_⟩
    · rw [dualRailCSS_C2, mem_euclideanDual_map_dupVec_iff, hfold]; exact hz2
    · rw [dualRailCSS_C1, mem_euclideanDual_map_dupVec_iff, hfold]; exact hz1
    · simp only [hammingNorm, Finset.card_filter]
      rw [sum_fin_two_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [evenProjVec]
  by_cases hT : T.Nonempty
  · have hS : S.Nonempty := by
      rcases hT with ⟨d, z', hz2, hz1, _⟩
      rw [dualRailCSS_C2, mem_euclideanDual_map_dupVec_iff] at hz2
      rw [dualRailCSS_C1, mem_euclideanDual_map_dupVec_iff] at hz1
      exact ⟨hammingNorm (foldVec z'), foldVec z', hz2, hz1, rfl⟩
    apply le_antisymm
    · exact le_csInf hS fun d hd ↦ Nat.sInf_le (hsub hd)
    · refine le_csInf hT ?_
      rintro d ⟨z', hz2, hz1, rfl⟩
      rw [dualRailCSS_C2, mem_euclideanDual_map_dupVec_iff] at hz2
      rw [dualRailCSS_C1, mem_euclideanDual_map_dupVec_iff] at hz1
      have hle1 : sInf S ≤ hammingNorm (foldVec z') := Nat.sInf_le ⟨foldVec z', hz2, hz1, rfl⟩
      have hle2 : hammingNorm (foldVec z') ≤ hammingNorm z' := by
        rw [hammingNorm, hammingNorm, Finset.card_filter, Finset.card_filter,
          sum_fin_two_mul]
        have htri : ∀ a b : ZMod 2, (if a + b ≠ 0 then (1 : ℕ) else 0) ≤
            (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) := by decide
        refine Finset.sum_le_sum fun j _ ↦ htri (z' (evenIdx j)) (z' (oddIdx j))
      exact hle1.trans hle2
  · have hTe : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hT
    have hSe : S = ∅ := Set.eq_empty_of_subset hsub hTe
    rw [hTe, hSe]

/-- Dual-rail concatenation does not decrease CSS minimum distance:
$d(\mathcal{C}) \le d(\mathcal{C}')$. -/
theorem cssDistance_le_dualRailCSS {n : ℕ} (C : CSSCode n) :
    C.cssDistance ≤ (dualRailCSS C).cssDistance := by
  rw [CSSCode.cssDistance_def, CSSCode.cssDistance_def, cssXDistance_dualRailCSS,
    cssZDistance_dualRailCSS]
  exact min_le_min (Nat.le_mul_of_pos_left _ (by decide)) le_rfl

end DualRailCSSCode

section SymplecticPartners

/-- The single-qubit operator $X_{2j+1}$ anticommutes with the pair stabilizer $-Z_{2j} Z_{2j+1}$.
-/
theorem pauliX_oddIdx_mul_dualRailPairZ {n : ℕ} (j : Fin n) :
    pauliX (oddIdx j) * dualRailPairZ j = negOne * (dualRailPairZ j * pauliX (oddIdx j)) := by
  ext m
  · simp only [mul_phase, pauliX_phase, dualRailPairZ_phase, pauliX_zVec, dualRailPairZ_xVec,
      negOne_phase, negOne_zVec, Bool.false_and, Bool.and_false]
    have h0 : (Finset.univ.filter fun _ : Fin (2 * n) ↦ false = true).card = 0 := by simp
    have h1 : (Finset.univ.filter fun m : Fin (2 * n) ↦
        (dualRailPairZ j).zVec m && (pauliX (oddIdx j)).xVec m).card = 1 := by
      have hf : (Finset.univ.filter fun m : Fin (2 * n) ↦
          (dualRailPairZ j).zVec m && (pauliX (oddIdx j)).xVec m) = {oddIdx j} := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          dualRailPairZ_zVec, pauliX_xVec, Bool.and_eq_true, decide_eq_true_eq,
          Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ by subst h; exact ⟨by rw [oddIdx_val]; omega, rfl⟩⟩
      rw [hf, Finset.card_singleton]
    rw [h0, h1]
    decide
  · simp [Bool.xor_comm]
  · simp [Bool.xor_comm]

/-- Each $X_{2j+1}$ commutes with every pair stabilizer $-Z_{2i} Z_{2i+1}$ for $i \ne j$. -/
theorem commute_pauliX_oddIdx_dualRailPairZ_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Commute (pauliX (oddIdx j)) (dualRailPairZ i) := by
  rw [PauliOp.commute_iff]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hm : m = oddIdx j
  · subst hm
    have hne : (oddIdx j).1 / 2 ≠ i.1 := by
      rw [oddIdx_val]; intro h; apply hij; exact Fin.ext (by omega)
    simp [hne]
  · simp [hm]

/-- Each $X_{2j+1}$ commutes with $\tau(g)$ for every $g \in \mathcal{G}_n$. -/
theorem commute_pauliX_oddIdx_dualRailTau {n : ℕ} (j : Fin n) (g : PauliOp n) :
    Commute (pauliX (oddIdx j)) (dualRailTau n g) := by
  rw [PauliOp.commute_iff]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hm : m = oddIdx j
  · subst hm; simp
  · simp [hm]

end SymplecticPartners

end Papers.arxiv_2507_10395
