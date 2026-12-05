module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narayan S Iyer, Shraddha Sharma,
   "Quantum-Kaniadakis entropy as a measure of quantum correlations through implicit bounds",
   arXiv:2510.07241 (v1), https://arxiv.org/abs/2510.07241v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Kaniadakis
public import PaperLib.InformationTheory.QuantumEntropy.Kaniadakis
public import PaperLib.InformationTheory.QuantumEntropy.EntangledFraction
public import PaperLib.InformationTheory.QuantumEntropy.ProjectiveSteering
public import PaperLib.InformationTheory.QuantumEntropy.RenyiDivergence
public import TauCeti.LinearAlgebra.Matrix.Pauli
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Section 2: Notation, Generalized Bloch–Fano Decomposition, Quantum Entropies, and Threshold

This module formalizes the core Section 2 definitions, general $d_A \otimes d_B$ and two-qubit
Bloch–Fano decompositions, quantum entropy limits, and teleportation-usefulness threshold for
Narayan S Iyer and Shraddha Sharma, *Quantum-Kaniadakis entropy as a measure of quantum
correlations through implicit bounds*, `arXiv:2510.07241v1`
(`sn-article.tex`).

## Main definitions and results

1. **Section 2.1, Eq. (4) — General $d_A \otimes d_B$ Bloch–Fano decomposition
   (`sn-article.tex:195-198`)**:
   - `IsGeneralizedPauliBasis`: Hermitian, traceless, Hilbert–Schmidt orthogonal basis
     ($\mathrm{Tr}(g_x g_y) = 2\delta_{xy}$) of cardinality $d^2 - 1$.
   - `GellMannIdx` and `gellMannBasis`: explicit generalized Gell–Mann matrices on $\mathbb{C}^d$
     for arbitrary finite dimension $d$, proved to satisfy `IsGeneralizedPauliBasis` in
     `isGeneralizedPauliBasis_gellMannBasis`.
   - `genBlochVecA`, `genBlochVecB`, `genCorrelationTensor`, `blochFanoBipartite`, and
     `eq_blochFanoBipartite` (specialized to Gell–Mann generators in
     `eq_blochFanoBipartite_gellMann`): exact bipartite Bloch–Fano reconstruction for every
     Hermitian trace-$1$ operator on nonempty finite-dimensional spaces $m \otimes n$.
2. **Section 2.1, Eq. (5) — Two-qubit Pauli specialization (`sn-article.tex:199-203`, `327-341`)**:
   - `pauliBasis` (`isGeneralizedPauliBasis_pauliBasis`, `gellMannBasis_fin_two_eq_pauliBasis`),
     `blochVecA`, `blochVecB`, `correlationTensor`, `blochFanoTwoQubit`, and `eq_blochFanoTwoQubit`.
3. **Sections 2.2–2.3 (`sn-article.tex:208-274`)**:
   - `vonNeumannEntropyBits` and `condVonNeumannEntropyBits` (Definitions 1–2, eqs. 6–7)
     alongside `Matrix.kaniadakisEntropy`, `Matrix.condKaniadakisEntropy`, and
     `Matrix.kaniadakisMutualInfo` (Definitions 3–5, eqs. 11, 13, 14).
   - `quantumTsallisEntropy` and `Matrix.quantumRenyiEntropy`, with $\alpha \to 1$ limits to
     `Matrix.vonNeumannEntropy` (eq. 12) and the two-sided witness
     `exists_isDensityMatrix_not_tendsto_kaniadakisEntropy_vonNeumannEntropyBits` recording the
     natural-logarithm versus base-$2$-logarithm normalization discrepancy in eq. (12).
4. **Section 2.4 (`sn-article.tex:277-291`, `849`)**:
   - `IsTeleportationUseful` ($FEF(\rho) > d^{-1}$, implying entanglement on density matrices).

See `HorodeckiFEF.lean` for Horodecki's two-qubit FEF theorem (eq. 17) and `BellNonlocality.lean`
for Section 2.5.1 Bell LHV nonlocality (eqs. 18–19). All results in this module depend only on
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_07241

open scoped BigOperators ComplexOrder Kronecker Matrix
open Filter Topology

/-! ### 1. General $d_A \otimes d_B$ Bloch–Fano Decomposition (Eq. 4) -/

/-- A generalized Pauli (Gell–Mann-type) operator basis `g : ι → Matrix m m ℂ` on $M_m(\mathbb{C})$
consists of $|\iota| = |m|^2 - 1$ traceless Hermitian matrices satisfying the Hilbert–Schmidt
orthogonality $\mathrm{Tr}(g_x g_y) = 2\delta_{xy}$ (`sn-article.tex:198`). -/
structure IsGeneralizedPauliBasis {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]
    (g : ι → Matrix m m ℂ) : Prop where
  isHermitian : ∀ x, (g x).IsHermitian
  trace_eq_zero : ∀ x, (g x).trace = 0
  trace_mul : ∀ x y, (g x * g y).trace = if x = y then 2 else 0
  card_eq : Fintype.card ι = Fintype.card m ^ 2 - 1

/-- Index type for the $d^2 - 1$ generalized Gell–Mann generators on $\mathbb{C}^d$: ordered
off-diagonal pairs `(j, k)` with `j ≠ k` (`j < k` symmetric, `k < j` antisymmetric) plus `d - 1`
diagonal Cartan generators. -/
abbrev GellMannIdx (d : ℕ) : Type :=
  {p : Fin d × Fin d // p.1 ≠ p.2} ⊕ Fin (d - 1)

/-- Cardinality of `GellMannIdx d` equals $d^2 - 1$ for every $d \in \mathbb{N}$. -/
theorem card_gellMannIdx (d : ℕ) : Fintype.card (GellMannIdx d) = d ^ 2 - 1 := by
  rw [Fintype.card_sum, Fintype.card_fin]
  have hdiag : Fintype.card {p : Fin d × Fin d // p.1 = p.2} = d := by
    let e : Fin d ≃ {p : Fin d × Fin d // p.1 = p.2} :=
      { toFun := fun i ↦ ⟨(i, i), rfl⟩
        invFun := fun p ↦ p.1.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ Subtype.ext (Prod.ext rfl hij) }
    rw [Fintype.card_congr e.symm, Fintype.card_fin]
  have hoff : Fintype.card {p : Fin d × Fin d // p.1 ≠ p.2} = d * d - d := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, hdiag]
  rw [hoff]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rfl
  · have hle : d ≤ d * d := Nat.le_mul_self d
    rw [Nat.pow_two]; omega

/-- Explicit generalized Gell–Mann generators on $M_d(\mathbb{C})$ (`sn-article.tex:195-198`):
- symmetric matrices $|j\rangle\langle k| + |k\rangle\langle j|$ for $j < k$,
- antisymmetric matrices $-i|k\rangle\langle j| + i|j\rangle\langle k|$ for $k < j$,
- diagonal matrices $\sqrt{\frac{2}{k(k+1)}}\bigl(\sum_{j < k} |j\rangle\langle j| -
  k|k\rangle\langle k|\bigr)$ for $k = l + 1 \in \{1, \dots, d - 1\}$. -/
def gellMannBasis (d : ℕ) : GellMannIdx d → Matrix (Fin d) (Fin d) ℂ
  | Sum.inl ⟨(j, k), _⟩ =>
      if j < k then
        Matrix.of fun r s ↦ if (r = j ∧ s = k) ∨ (r = k ∧ s = j) then 1 else 0
      else
        Matrix.of fun r s ↦
          if r = k ∧ s = j then -Complex.I else if r = j ∧ s = k then Complex.I else 0
  | Sum.inr l =>
      let k : ℕ := l.1 + 1
      let c : ℝ := Real.sqrt (2 / ((k : ℝ) * (k + 1)))
      Matrix.diagonal fun r : Fin d ↦
        if r.1 < k then (c : ℂ) else if r.1 = k then -((k : ℂ) * (c : ℂ)) else 0

/-- Definitional expansion of `gellMannBasis`. -/
theorem gellMannBasis_def (d : ℕ) (x : GellMannIdx d) :
    gellMannBasis d x =
      match x with
      | Sum.inl ⟨(j, k), _⟩ =>
          if j < k then
            Matrix.of fun r s ↦ if (r = j ∧ s = k) ∨ (r = k ∧ s = j) then 1 else 0
          else
            Matrix.of fun r s ↦
              if r = k ∧ s = j then -Complex.I else if r = j ∧ s = k then Complex.I else 0
      | Sum.inr l =>
          let k : ℕ := l.1 + 1
          let c : ℝ := Real.sqrt (2 / ((k : ℝ) * (k + 1)))
          Matrix.diagonal fun r : Fin d ↦
            if r.1 < k then (c : ℂ) else if r.1 = k then -((k : ℂ) * (c : ℂ)) else 0 := by
  cases x <;> rfl

private lemma gellMannBasis_inl_lt_apply {d : ℕ} {j k : Fin d} (hjk : j ≠ k) (hlt : j < k)
    (r s : Fin d) :
    gellMannBasis d (Sum.inl ⟨(j, k), hjk⟩) r s =
      if (r = j ∧ s = k) ∨ (r = k ∧ s = j) then 1 else 0 := by
  rw [gellMannBasis_def]; dsimp only
  rw [ite_eq_left hlt, Matrix.of_apply]

private lemma gellMannBasis_inl_gt_apply {d : ℕ} {j k : Fin d} (hjk : j ≠ k) (hgt : ¬ j < k)
    (r s : Fin d) :
    gellMannBasis d (Sum.inl ⟨(j, k), hjk⟩) r s =
      if r = k ∧ s = j then -Complex.I else if r = j ∧ s = k then Complex.I else 0 := by
  rw [gellMannBasis_def]; dsimp only
  rw [ite_eq_right hgt, Matrix.of_apply]

private def gellMannDiagCoeff (d : ℕ) (l : Fin (d - 1)) (r : Fin d) : ℂ :=
  let k : ℕ := l.1 + 1
  let c : ℝ := Real.sqrt (2 / ((k : ℝ) * (k + 1)))
  if r.1 < k then (c : ℂ) else if r.1 = k then -((k : ℂ) * (c : ℂ)) else 0

private lemma gellMannBasis_inr_eq_diagonal {d : ℕ} (l : Fin (d - 1)) :
    gellMannBasis d (Sum.inr l) = Matrix.diagonal (gellMannDiagCoeff d l) := rfl

private lemma isHermitian_gellMannBasis {d : ℕ} (x : GellMannIdx d) :
    (gellMannBasis d x).IsHermitian := by
  rcases x with ⟨⟨j, k⟩, hjk⟩ | l
  · rw [Matrix.IsHermitian]; ext r s
    simp only [Matrix.conjTranspose_apply]
    have hjk' : j ≠ k := hjk
    by_cases hlt : j < k
    · rw [gellMannBasis_inl_lt_apply hjk hlt s r, gellMannBasis_inl_lt_apply hjk hlt r s]
      by_cases h1 : (s = j ∧ r = k) ∨ (s = k ∧ r = j)
      · have h2 : (r = j ∧ s = k) ∨ (r = k ∧ s = j) := by
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        simp [h1, h2]
      · have h2 : ¬ ((r = j ∧ s = k) ∨ (r = k ∧ s = j)) := fun h ↦ h1 (by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
        simp [h1, h2]
    · rw [gellMannBasis_inl_gt_apply hjk hlt s r, gellMannBasis_inl_gt_apply hjk hlt r s]
      by_cases h1 : s = k ∧ r = j
      · have h2' : r = j ∧ s = k := ⟨h1.2, h1.1⟩
        have hne2 : ¬ (r = k ∧ s = j) := fun h ↦ hjk' (h1.2.symm.trans h.1)
        rw [ite_eq_right hne2, ite_eq_left h2', ite_eq_left h1]
        simp
      · by_cases h2 : s = j ∧ r = k
        · have h1' : r = k ∧ s = j := ⟨h2.2, h2.1⟩
          rw [ite_eq_left h1', ite_eq_right h1, ite_eq_left h2]
          simp
        · have h1' : ¬ (r = k ∧ s = j) := fun h ↦ h2 ⟨h.2, h.1⟩
          have h2' : ¬ (r = j ∧ s = k) := fun h ↦ h1 ⟨h.2, h.1⟩
          simp [h1, h2, h1', h2']
  · rw [gellMannBasis_inr_eq_diagonal, Matrix.isHermitian_diagonal_iff]
    intro r; simp only [gellMannDiagCoeff, isSelfAdjoint_iff]
    split_ifs <;> simp

private lemma sum_fin_lt_const {d k : ℕ} (hk : k < d) (a : ℂ) :
    (∑ r : Fin d, if r.1 < k then a else 0) = (k : ℂ) * a := by
  let s := Finset.univ.filter (fun r : Fin d ↦ r.1 < k)
  have heq : (∑ r : Fin d, if r.1 < k then a else 0) = ∑ _ ∈ s, a := by
    rw [Finset.sum_filter]
  have hcard : s.card = k := by
    let e : Fin k ≃ s :=
      { toFun := fun i ↦ ⟨⟨i.1, lt_trans i.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
        invFun := fun r ↦ ⟨r.1.1, (Finset.mem_filter.mp r.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe s, Fintype.card_congr e.symm, Fintype.card_fin]
  rw [heq, Finset.sum_const, hcard, nsmul_eq_mul]

private lemma sum_fin_eq_const {d k : ℕ} (hk : k < d) (b : ℂ) :
    (∑ r : Fin d, if r.1 = k then b else 0) = b := by
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro r _ hr
    have hne : r.1 ≠ k := fun h ↦ hr (Fin.ext h)
    simp [hne]
  · simp

private lemma sum_gellMannDiagCoeff {d : ℕ} (l : Fin (d - 1)) :
    ∑ r : Fin d, gellMannDiagCoeff d l r = 0 := by
  set k : ℕ := l.1 + 1
  set c : ℝ := Real.sqrt (2 / ((k : ℝ) * (k + 1)))
  have hk : k < d := by omega
  have hsplit (r : Fin d) :
      gellMannDiagCoeff d l r =
        (if r.1 < k then (c : ℂ) else 0) +
          (if r.1 = k then -((k : ℂ) * (c : ℂ)) else 0) := by
    change (if r.1 < k then (c : ℂ) else if r.1 = k then -((k : ℂ) * (c : ℂ)) else 0) =
      (if r.1 < k then (c : ℂ) else 0) + (if r.1 = k then -((k : ℂ) * (c : ℂ)) else 0)
    by_cases h1 : r.1 < k
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h1.ne, add_zero]
    · rw [ite_eq_right h1, ite_eq_right h1, zero_add]
  simp_rw [hsplit, Finset.sum_add_distrib, sum_fin_lt_const hk, sum_fin_eq_const hk]
  ring

private lemma trace_gellMannBasis {d : ℕ} (x : GellMannIdx d) :
    (gellMannBasis d x).trace = 0 := by
  rcases x with ⟨⟨j, k⟩, hjk⟩ | l
  · rw [Matrix.trace]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp only [Matrix.diag_apply]
    by_cases hlt : j < k
    · rw [gellMannBasis_inl_lt_apply hjk hlt r r]
      have hne : ¬ ((r = j ∧ r = k) ∨ (r = k ∧ r = j)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hjk rfl
      simp [hne]
    · rw [gellMannBasis_inl_gt_apply hjk hlt r r]
      have h1 : ¬ (r = k ∧ r = j) := fun h ↦ hjk (h.2.symm.trans h.1)
      have h2 : ¬ (r = j ∧ r = k) := fun h ↦ hjk (h.1.symm.trans h.2)
      simp [h1, h2]
  · rw [gellMannBasis_inr_eq_diagonal, Matrix.trace_diagonal]
    exact sum_gellMannDiagCoeff l

private lemma sum_prod_eq_add_off {d : ℕ} {j k : Fin d} (hjk : j ≠ k) (f : Fin d → Fin d → ℂ)
    (hf : ∀ r s, (r, s) ≠ (j, k) → (r, s) ≠ (k, j) → f r s = 0) :
    (∑ r : Fin d, ∑ s : Fin d, f r s) = f j k + f k j := by
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_eq_add (f := fun p : Fin d × Fin d ↦ f p.1 p.2)
    (j, k) (k, j) (fun h ↦ hjk (congrArg Prod.fst h)) ?_ ?_ ?_
  · intro ⟨r, s⟩ _ ⟨h1, h2⟩; exact hf r s h1 h2
  · intro h; exact absurd (Finset.mem_univ (j, k)) h
  · intro h; exact absurd (Finset.mem_univ (k, j)) h

private lemma trace_gellMannBasis_inl_mul {d : ℕ} {j k : Fin d} (hjk : j ≠ k)
    (B : Matrix (Fin d) (Fin d) ℂ) :
    (gellMannBasis d (Sum.inl ⟨(j, k), hjk⟩) * B).trace =
      if j < k then B k j + B j k else Complex.I * (B k j - B j k) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  split_ifs with hlt
  · have hsum := sum_prod_eq_add_off hjk
        (fun r s ↦ gellMannBasis d (Sum.inl ⟨(j, k), hjk⟩) r s * B s r) fun r s h1 h2 ↦ by
      rw [gellMannBasis_inl_lt_apply hjk hlt r s]
      have hcond : ¬ ((r = j ∧ s = k) ∨ (r = k ∧ s = j)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact h1 rfl; exact h2 rfl]
      simp [hcond]
    rw [hsum, gellMannBasis_inl_lt_apply hjk hlt j k, gellMannBasis_inl_lt_apply hjk hlt k j]
    simp
  · have hsum := sum_prod_eq_add_off hjk
        (fun r s ↦ gellMannBasis d (Sum.inl ⟨(j, k), hjk⟩) r s * B s r) fun r s h1 h2 ↦ by
      rw [gellMannBasis_inl_gt_apply hjk hlt r s]
      have ha : ¬ (r = k ∧ s = j) := fun ⟨hr, hs⟩ ↦ h2 (Prod.ext hr hs)
      have hb : ¬ (r = j ∧ s = k) := fun ⟨hr, hs⟩ ↦ h1 (Prod.ext hr hs)
      simp [ha, hb]
    rw [hsum, gellMannBasis_inl_gt_apply hjk hlt j k, gellMannBasis_inl_gt_apply hjk hlt k j]
    simp [hjk, hjk.symm]
    ring

private lemma trace_gellMannBasis_inr_mul_inr {d : ℕ} (l₁ l₂ : Fin (d - 1)) :
    (gellMannBasis d (Sum.inr l₁) * gellMannBasis d (Sum.inr l₂)).trace =
      if l₁ = l₂ then 2 else 0 := by
  have hle_case {a b : Fin (d - 1)} (hab : a ≤ b) :
      (gellMannBasis d (Sum.inr a) * gellMannBasis d (Sum.inr b)).trace =
        if a = b then 2 else 0 := by
    rw [gellMannBasis_inr_eq_diagonal, gellMannBasis_inr_eq_diagonal,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    set k₁ : ℕ := a.1 + 1
    set k₂ : ℕ := b.1 + 1
    set c₁ : ℝ := Real.sqrt (2 / ((k₁ : ℝ) * (k₁ + 1)))
    set c₂ : ℝ := Real.sqrt (2 / ((k₂ : ℝ) * (k₂ + 1)))
    have hk₁ : k₁ < d := by omega
    rcases hab.eq_or_lt with rfl | hlt
    · simp only [↓reduceIte]
      have hterm (r : Fin d) :
          gellMannDiagCoeff d a r * gellMannDiagCoeff d a r =
            (if r.1 < k₁ then (c₁ : ℂ) ^ 2 else 0) +
              (if r.1 = k₁ then ((k₁ : ℂ) ^ 2 * (c₁ : ℂ) ^ 2) else 0) := by
        change (if r.1 < k₁ then (c₁ : ℂ) else if r.1 = k₁ then -((k₁ : ℂ) * (c₁ : ℂ)) else 0) *
            (if r.1 < k₁ then (c₁ : ℂ) else if r.1 = k₁ then -((k₁ : ℂ) * (c₁ : ℂ)) else 0) =
          (if r.1 < k₁ then (c₁ : ℂ) ^ 2 else 0) +
            (if r.1 = k₁ then ((k₁ : ℂ) ^ 2 * (c₁ : ℂ) ^ 2) else 0)
        rcases lt_trichotomy r.1 k₁ with h1 | h1 | h1
        · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h1.ne, add_zero, sq]
        · have hnot : ¬ (r.1 < k₁) := by omega
          rw [ite_eq_right hnot, ite_eq_right hnot, ite_eq_left h1, ite_eq_left h1, zero_add]
          ring
        · have hnot : ¬ (r.1 < k₁) := by omega
          have hne : r.1 ≠ k₁ := by omega
          rw [ite_eq_right hnot, ite_eq_right hnot, ite_eq_right hne, ite_eq_right hne,
            add_zero, zero_mul]
      simp_rw [hterm, Finset.sum_add_distrib, sum_fin_lt_const hk₁, sum_fin_eq_const hk₁]
      have hsq : (c₁ : ℂ) ^ 2 = (2 : ℂ) / ((k₁ : ℂ) * ((k₁ : ℂ) + 1)) := by
        have hc0 : 0 ≤ (2 / ((k₁ : ℝ) * (k₁ + 1))) := by positivity
        have hreal : c₁ ^ 2 = 2 / ((k₁ : ℝ) * (k₁ + 1)) := Real.sq_sqrt hc0
        rw [← Complex.ofReal_pow, hreal]
        push_cast; rfl
      have hk1_ne : (k₁ : ℂ) ≠ 0 := by exact_mod_cast (show k₁ ≠ 0 by omega)
      have hk11_ne : (k₁ : ℂ) + 1 ≠ 0 := by exact_mod_cast (show k₁ + 1 ≠ 0 by omega)
      rw [hsq]
      field_simp [hk1_ne, hk11_ne]
      ring
    · simp only [hlt.ne, ↓reduceIte]
      have hk12 : k₁ < k₂ := Nat.add_lt_add_right hlt 1
      have hterm (r : Fin d) :
          gellMannDiagCoeff d a r * gellMannDiagCoeff d b r =
            (c₂ : ℂ) * gellMannDiagCoeff d a r := by
        change (if r.1 < k₁ then (c₁ : ℂ) else if r.1 = k₁ then -((k₁ : ℂ) * (c₁ : ℂ)) else 0) *
            (if r.1 < k₂ then (c₂ : ℂ) else if r.1 = k₂ then -((k₂ : ℂ) * (c₂ : ℂ)) else 0) =
          (c₂ : ℂ) *
            (if r.1 < k₁ then (c₁ : ℂ) else if r.1 = k₁ then -((k₁ : ℂ) * (c₁ : ℂ)) else 0)
        rcases lt_trichotomy r.1 k₁ with h1 | h1 | h1
        · have h2 : r.1 < k₂ := lt_trans h1 hk12
          rw [ite_eq_left h1, ite_eq_left h2, mul_comm]
        · have h2 : r.1 < k₂ := h1 ▸ hk12
          have hnot : ¬ (r.1 < k₁) := by omega
          rw [ite_eq_right hnot, ite_eq_left h1, ite_eq_left h2, mul_comm]
        · have hnot : ¬ (r.1 < k₁) := by omega
          have hne : r.1 ≠ k₁ := by omega
          rw [ite_eq_right hnot, ite_eq_right hne, zero_mul, mul_zero]
      simp_rw [hterm, ← Finset.mul_sum, sum_gellMannDiagCoeff, mul_zero]
  rcases le_total l₁ l₂ with h12 | h21
  · exact hle_case h12
  · rw [Matrix.trace_mul_comm, hle_case h21]; by_cases h : l₁ = l₂ <;> simp [h, eq_comm]

private lemma trace_gellMannBasis_mul {d : ℕ} (x y : GellMannIdx d) :
    (gellMannBasis d x * gellMannBasis d y).trace = if x = y then 2 else 0 := by
  rcases x with ⟨⟨j, k⟩, hjk⟩ | l₁ <;> rcases y with ⟨⟨j', k'⟩, hjk'⟩ | l₂
  · rw [trace_gellMannBasis_inl_mul hjk]
    by_cases h1 : j < k <;> by_cases h2 : j' < k'
    · rw [ite_eq_left h1, gellMannBasis_inl_lt_apply hjk' h2, gellMannBasis_inl_lt_apply hjk' h2]
      by_cases hsame : j = j' ∧ k = k'
      · rcases hsame with ⟨rfl, rfl⟩
        simp [hjk, hjk.symm]; norm_num
      · have hne : (Sum.inl ⟨(j, k), hjk⟩ : GellMannIdx d) ≠ Sum.inl ⟨(j', k'), hjk'⟩ := by
          intro h; apply hsame; simpa [Prod.ext_iff] using h
        have h1' : ¬ ((k = j' ∧ j = k') ∨ (k = k' ∧ j = j')) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact absurd (lt_trans h1 h2) (lt_irrefl _)
          · exact hsame ⟨rfl, rfl⟩
        have h2' : ¬ ((j = j' ∧ k = k') ∨ (j = k' ∧ k = j')) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hsame ⟨rfl, rfl⟩
          · exact absurd (lt_trans h1 h2) (lt_irrefl _)
        simp [hne, h1', h2']
    · have hlt' : k' < j' := lt_of_le_of_ne (not_lt.mp h2) hjk'.symm
      have hne : (Sum.inl ⟨(j, k), hjk⟩ : GellMannIdx d) ≠ Sum.inl ⟨(j', k'), hjk'⟩ := by
        intro h
        have hij : j = j' ∧ k = k' := by simpa [Prod.ext_iff] using h
        exact h2 (hij.1 ▸ hij.2 ▸ h1)
      rw [ite_eq_left h1, ite_eq_right hne,
        gellMannBasis_inl_gt_apply hjk' h2, gellMannBasis_inl_gt_apply hjk' h2]
      by_cases hflip : j = k' ∧ k = j'
      · rcases hflip with ⟨rfl, rfl⟩
        simp [hjk, hjk.symm]
      · have h1a : ¬ (k = k' ∧ j = j') := fun h ↦ absurd (h.1 ▸ h.2 ▸ h1) (not_lt.mpr hlt'.le)
        have h1b : ¬ (k = j' ∧ j = k') := fun h ↦ hflip ⟨h.2, h.1⟩
        have h2a : ¬ (j = k' ∧ k = j') := hflip
        have h2b : ¬ (j = j' ∧ k = k') := fun h ↦ absurd (h.1 ▸ h.2 ▸ h1) (not_lt.mpr hlt'.le)
        simp [h1a, h1b, h2a, h2b]
    · have hlt : k < j := lt_of_le_of_ne (not_lt.mp h1) hjk.symm
      have hne : (Sum.inl ⟨(j, k), hjk⟩ : GellMannIdx d) ≠ Sum.inl ⟨(j', k'), hjk'⟩ := by
        intro h
        have hij : j = j' ∧ k = k' := by simpa [Prod.ext_iff] using h
        exact h1 (hij.1 ▸ hij.2 ▸ h2)
      rw [ite_eq_right h1, ite_eq_right hne,
        gellMannBasis_inl_lt_apply hjk' h2, gellMannBasis_inl_lt_apply hjk' h2]
      by_cases hflip : j = k' ∧ k = j'
      · rcases hflip with ⟨rfl, rfl⟩
        simp [hjk, hjk.symm]
      · have h1a : ¬ ((k = j' ∧ j = k') ∨ (k = k' ∧ j = j')) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hflip ⟨rfl, rfl⟩
          · exact absurd (lt_trans hlt h2) (lt_irrefl _)
        have h2a : ¬ ((j = j' ∧ k = k') ∨ (j = k' ∧ k = j')) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact absurd (lt_trans hlt h2) (lt_irrefl _)
          · exact hflip ⟨rfl, rfl⟩
        simp [h1a, h2a]
    · have hlt : k < j := lt_of_le_of_ne (not_lt.mp h1) hjk.symm
      have hlt' : k' < j' := lt_of_le_of_ne (not_lt.mp h2) hjk'.symm
      rw [ite_eq_right h1, gellMannBasis_inl_gt_apply hjk' h2,
        gellMannBasis_inl_gt_apply hjk' h2]
      by_cases hsame : j = j' ∧ k = k'
      · rcases hsame with ⟨rfl, rfl⟩
        rw [ite_eq_left rfl]
        simp only [and_self, ↓reduceIte, hjk, hjk.symm]
        calc
          Complex.I * (-Complex.I - Complex.I) = -(2 * Complex.I ^ 2) := by ring
          _ = 2 := by rw [Complex.I_sq]; ring
      · have hne : (Sum.inl ⟨(j, k), hjk⟩ : GellMannIdx d) ≠ Sum.inl ⟨(j', k'), hjk'⟩ := by
          intro h; apply hsame; simpa [Prod.ext_iff] using h
        have h1a : ¬ (k = k' ∧ j = j') := fun h ↦ hsame ⟨h.2, h.1⟩
        have h1b : ¬ (k = j' ∧ j = k') := fun h ↦ absurd (h.1 ▸ h.2 ▸ hlt) (not_lt.mpr hlt'.le)
        have h2a : ¬ (j = k' ∧ k = j') := fun h ↦ absurd (h.1 ▸ h.2 ▸ hlt') (not_lt.mpr hlt.le)
        have h2b : ¬ (j = j' ∧ k = k') := hsame
        simp [hne, h1a, h1b, h2a, h2b]
  · rw [trace_gellMannBasis_inl_mul hjk, gellMannBasis_inr_eq_diagonal]
    simp [Matrix.diagonal_apply_ne _ hjk, Matrix.diagonal_apply_ne _ hjk.symm]
  · rw [Matrix.trace_mul_comm, trace_gellMannBasis_inl_mul hjk', gellMannBasis_inr_eq_diagonal]
    simp [Matrix.diagonal_apply_ne _ hjk', Matrix.diagonal_apply_ne _ hjk'.symm]
  · simpa using trace_gellMannBasis_inr_mul_inr l₁ l₂

/-- Every dimension's generalized Gell–Mann family `gellMannBasis d` satisfies
`IsGeneralizedPauliBasis`. -/
theorem isGeneralizedPauliBasis_gellMannBasis (d : ℕ) :
    IsGeneralizedPauliBasis (gellMannBasis d) where
  isHermitian := isHermitian_gellMannBasis
  trace_eq_zero := trace_gellMannBasis
  trace_mul := trace_gellMannBasis_mul
  card_eq := by rw [card_gellMannIdx, Fintype.card_fin]

/-- Alice's generalized Bloch vector $a_x = \frac{d_A}{2}\mathrm{Re}\,\mathrm{Tr}\bigl((g_x^A
\otimes I_B)\rho\bigr)$ of a bipartite operator $\rho$ (`sn-article.tex:195-198`). -/
def genBlochVecA {m n ιA : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (gA : ιA → Matrix m m ℂ) (ρ : Matrix (m × n) (m × n) ℂ) (x : ιA) : ℝ :=
  ((Fintype.card m : ℝ) / 2) * RCLike.re (((gA x ⊗ₖ (1 : Matrix n n ℂ)) * ρ).trace)

/-- Definitional expansion of `genBlochVecA`. -/
theorem genBlochVecA_def {m n ιA : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (gA : ιA → Matrix m m ℂ) (ρ : Matrix (m × n) (m × n) ℂ) :
    genBlochVecA gA ρ = fun x ↦
      ((Fintype.card m : ℝ) / 2) * RCLike.re (((gA x ⊗ₖ (1 : Matrix n n ℂ)) * ρ).trace) := by
  rfl

/-- Bob's generalized Bloch vector $b_y = \frac{d_B}{2}\mathrm{Re}\,\mathrm{Tr}\bigl((I_A
\otimes g_y^B)\rho\bigr)$ of a bipartite operator $\rho$ (`sn-article.tex:195-198`). -/
def genBlochVecB {m n ιB : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (gB : ιB → Matrix n n ℂ) (ρ : Matrix (m × n) (m × n) ℂ) (y : ιB) : ℝ :=
  ((Fintype.card n : ℝ) / 2) * RCLike.re ((((1 : Matrix m m ℂ) ⊗ₖ gB y) * ρ).trace)

/-- Definitional expansion of `genBlochVecB`. -/
theorem genBlochVecB_def {m n ιB : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (gB : ιB → Matrix n n ℂ) (ρ : Matrix (m × n) (m × n) ℂ) :
    genBlochVecB gB ρ = fun y ↦
      ((Fintype.card n : ℝ) / 2) * RCLike.re ((((1 : Matrix m m ℂ) ⊗ₖ gB y) * ρ).trace) := by
  rfl

/-- Generalized $d_A \otimes d_B$ correlation tensor
$T_{xy} = \frac{d_A d_B}{4}\mathrm{Re}\,\mathrm{Tr}\bigl((g_x^A \otimes g_y^B)\rho\bigr)$
(`sn-article.tex:195-198`). -/
def genCorrelationTensor {m n ιA ιB : Type*} [Fintype m] [Fintype n]
    (gA : ιA → Matrix m m ℂ) (gB : ιB → Matrix n n ℂ)
    (ρ : Matrix (m × n) (m × n) ℂ) : Matrix ιA ιB ℝ :=
  Matrix.of fun x y ↦
    ((Fintype.card m * Fintype.card n : ℝ) / 4) * RCLike.re (((gA x ⊗ₖ gB y) * ρ).trace)

/-- Definitional expansion of `genCorrelationTensor`. -/
theorem genCorrelationTensor_def {m n ιA ιB : Type*} [Fintype m] [Fintype n]
    (gA : ιA → Matrix m m ℂ) (gB : ιB → Matrix n n ℂ)
    (ρ : Matrix (m × n) (m × n) ℂ) :
    genCorrelationTensor gA gB ρ = Matrix.of fun x y ↦
      ((Fintype.card m * Fintype.card n : ℝ) / 4) *
        RCLike.re (((gA x ⊗ₖ gB y) * ρ).trace) := by rfl

/-- General $d_A \otimes d_B$ Bloch–Fano expansion (Equation (4), `sn-article.tex:195-198`,
supplying the two `+` signs omitted in print at line 196):
$\frac{1}{d_A d_B}\bigl[I_A \otimes I_B + \sum_x a_x (g_x^A \otimes I_B) +
\sum_y b_y (I_A \otimes g_y^B) + \sum_{x, y} T_{xy} (g_x^A \otimes g_y^B)\bigr]$. -/
def blochFanoBipartite {m n ιA ιB : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype ιA] [Fintype ιB]
    (gA : ιA → Matrix m m ℂ) (gB : ιB → Matrix n n ℂ)
    (a : ιA → ℝ) (b : ιB → ℝ) (T : Matrix ιA ιB ℝ) :
    Matrix (m × n) (m × n) ℂ :=
  ((Fintype.card m * Fintype.card n : ℂ))⁻¹ •
    ((1 : Matrix (m × n) (m × n) ℂ) +
      (∑ x : ιA, (a x : ℂ) • (gA x ⊗ₖ (1 : Matrix n n ℂ))) +
      (∑ y : ιB, (b y : ℂ) • ((1 : Matrix m m ℂ) ⊗ₖ gB y)) +
      ∑ x : ιA, ∑ y : ιB, (T x y : ℂ) • (gA x ⊗ₖ gB y))

/-- Definitional expansion of `blochFanoBipartite`. -/
theorem blochFanoBipartite_def {m n ιA ιB : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype ιA] [Fintype ιB]
    (gA : ιA → Matrix m m ℂ) (gB : ιB → Matrix n n ℂ)
    (a : ιA → ℝ) (b : ιB → ℝ) (T : Matrix ιA ιB ℝ) :
    blochFanoBipartite gA gB a b T =
      ((Fintype.card m * Fintype.card n : ℂ))⁻¹ •
        ((1 : Matrix (m × n) (m × n) ℂ) +
          (∑ x : ιA, (a x : ℂ) • (gA x ⊗ₖ (1 : Matrix n n ℂ))) +
          (∑ y : ιB, (b y : ℂ) • ((1 : Matrix m m ℂ) ⊗ₖ gB y)) +
          ∑ x : ιA, ∑ y : ιB, (T x y : ℂ) • (gA x ⊗ₖ gB y)) := by rfl

private lemma conjTranspose_kronecker_complex {m n : Type*} (A : Matrix m m ℂ)
    (B : Matrix n n ℂ) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerMap_apply]

private lemma isHermitian_kronecker_complex {m n : Type*} {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_kronecker_complex, hA.eq, hB.eq]

private lemma isHermitian_real_coe_smul {ι : Type*} {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (c : ℝ) : ((c : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

private lemma isHermitian_sum {ι α : Type*} {s : Finset α}
    {f : α → Matrix ι ι ℂ} (hf : ∀ x ∈ s, (f x).IsHermitian) :
    (∑ x ∈ s, f x).IsHermitian := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.isHermitian_zero]
  | @insert a s has ih =>
      rw [Finset.sum_insert has]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma one_prod_eq_kronecker {m n : Type*} [DecidableEq m] [DecidableEq n] :
    (1 : Matrix (m × n) (m × n) ℂ) =
      (1 : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ) := by
  ext ⟨r₁, r₂⟩ ⟨s₁, s₂⟩
  by_cases h1 : r₁ = s₁ <;> by_cases h2 : r₂ = s₂ <;> simp [Matrix.one_apply, h1, h2]

/-- Every general Bloch–Fano matrix with real coordinates `(a, b, T)` over generalized Pauli bases
is Hermitian. -/
theorem isHermitian_blochFanoBipartite {m n ιA ιB : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    {gA : ιA → Matrix m m ℂ} {gB : ιB → Matrix n n ℂ}
    (hgA : IsGeneralizedPauliBasis gA) (hgB : IsGeneralizedPauliBasis gB)
    (a : ιA → ℝ) (b : ιB → ℝ) (T : Matrix ιA ιB ℝ) :
    (blochFanoBipartite gA gB a b T).IsHermitian := by
  rw [blochFanoBipartite_def]
  have hinv :
      ((Fintype.card m * Fintype.card n : ℂ))⁻¹ =
        (((Fintype.card m * Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hinv]
  refine isHermitian_real_coe_smul ?_ _
  refine (((Matrix.isHermitian_one.add ?_).add ?_).add ?_)
  · exact isHermitian_sum fun x _ ↦
      isHermitian_real_coe_smul
        (isHermitian_kronecker_complex (hgA.isHermitian x) Matrix.isHermitian_one) (a x)
  · exact isHermitian_sum fun y _ ↦
      isHermitian_real_coe_smul
        (isHermitian_kronecker_complex Matrix.isHermitian_one (hgB.isHermitian y)) (b y)
  · exact isHermitian_sum fun x _ ↦ isHermitian_sum fun y _ ↦
      isHermitian_real_coe_smul
        (isHermitian_kronecker_complex (hgA.isHermitian x) (hgB.isHermitian y)) (T x y)

/-- Every general Bloch–Fano matrix over nonempty finite-dimensional subsystems has trace $1$. -/
@[simp, grind =]
theorem trace_blochFanoBipartite {m n ιA ιB : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB]
    {gA : ιA → Matrix m m ℂ} {gB : ιB → Matrix n n ℂ}
    (hgA : IsGeneralizedPauliBasis gA) (hgB : IsGeneralizedPauliBasis gB)
    (a : ιA → ℝ) (b : ιB → ℝ) (T : Matrix ιA ιB ℝ) :
    (blochFanoBipartite gA gB a b T).trace = 1 := by
  rw [blochFanoBipartite_def, one_prod_eq_kronecker]
  simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_kronecker,
    hgA.trace_eq_zero, hgB.trace_eq_zero, Matrix.trace_one, smul_eq_mul, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero]
  have hm : (Fintype.card m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact inv_mul_cancel₀ (mul_ne_zero hm hn)

/-- Recovering Alice's generalized Bloch vector from `blochFanoBipartite gA gB a b T`. -/
@[simp, grind =]
theorem genBlochVecA_blochFanoBipartite {m n ιA ιB : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB]
    {gA : ιA → Matrix m m ℂ} {gB : ιB → Matrix n n ℂ}
    (hgA : IsGeneralizedPauliBasis gA) (hgB : IsGeneralizedPauliBasis gB)
    (a : ιA → ℝ) (b : ιB → ℝ) (T : Matrix ιA ιB ℝ) :
    genBlochVecA gA (blochFanoBipartite gA gB a b T) = a := by
  ext x
  rw [genBlochVecA_def, blochFanoBipartite_def, one_prod_eq_kronecker]
  dsimp only
  rw [Matrix.mul_smul, Matrix.trace_smul]
  simp only [Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sum,
    Matrix.trace_smul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.trace_kronecker, hgA.trace_eq_zero, hgB.trace_eq_zero, hgA.trace_mul, Matrix.trace_one,
    mul_zero, zero_mul, smul_zero, Finset.sum_const_zero, add_zero, zero_add]
  have hsum :
      (∑ x' : ιA, (a x' : ℂ) • ((if x = x' then (2 : ℂ) else 0) * (Fintype.card n : ℂ))) =
        (a x : ℂ) * 2 * (Fintype.card n : ℂ) := by
    rw [Finset.sum_eq_single x]
    · simp; ring
    · intro x' _ hx'; simp [hx'.symm]
    · simp
  rw [hsum, smul_eq_mul]
  have hm : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrew :
      ((Fintype.card m : ℂ) * (Fintype.card n : ℂ))⁻¹ *
          ((a x : ℂ) * 2 * (Fintype.card n : ℂ)) =
        ((Fintype.card m : ℂ))⁻¹ * (2 * (a x : ℂ)) := by
    field_simp [hn]
  rw [hrew]
  have hreal :
      (((Fintype.card m : ℂ))⁻¹ * (2 * (a x : ℂ))) =
        (((Fintype.card m : ℝ)⁻¹ * (2 * a x) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal]
  simp only [RCLike.re_eq_complex_re, Complex.ofReal_re]
  field_simp [hm]

/-- Recovering Bob's generalized Bloch vector from `blochFanoBipartite gA gB a b T`. -/
@[simp, grind =]
theorem genBlochVecB_blochFanoBipartite {m n ιA ιB : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB]
    {gA : ιA → Matrix m m ℂ} {gB : ιB → Matrix n n ℂ}
    (hgA : IsGeneralizedPauliBasis gA) (hgB : IsGeneralizedPauliBasis gB)
    (a : ιA → ℝ) (b : ιB → ℝ) (T : Matrix ιA ιB ℝ) :
    genBlochVecB gB (blochFanoBipartite gA gB a b T) = b := by
  ext y
  rw [genBlochVecB_def, blochFanoBipartite_def, one_prod_eq_kronecker]
  dsimp only
  rw [Matrix.mul_smul, Matrix.trace_smul]
  simp only [Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sum,
    Matrix.trace_smul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.trace_kronecker, hgA.trace_eq_zero, hgB.trace_eq_zero, hgB.trace_mul, Matrix.trace_one,
    mul_zero, zero_mul, smul_zero, Finset.sum_const_zero, add_zero, zero_add]
  have hsum :
      (∑ y' : ιB, (b y' : ℂ) • ((Fintype.card m : ℂ) * (if y = y' then (2 : ℂ) else 0))) =
        (b y : ℂ) * 2 * (Fintype.card m : ℂ) := by
    rw [Finset.sum_eq_single y]
    · simp; ring
    · intro y' _ hy'; simp [hy'.symm]
    · simp
  rw [hsum, smul_eq_mul]
  have hm : (Fintype.card m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrew :
      ((Fintype.card m : ℂ) * (Fintype.card n : ℂ))⁻¹ *
          ((b y : ℂ) * 2 * (Fintype.card m : ℂ)) =
        ((Fintype.card n : ℂ))⁻¹ * (2 * (b y : ℂ)) := by
    field_simp [hm]
  rw [hrew]
  have hreal :
      (((Fintype.card n : ℂ))⁻¹ * (2 * (b y : ℂ))) =
        (((Fintype.card n : ℝ)⁻¹ * (2 * b y) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal]
  simp only [RCLike.re_eq_complex_re, Complex.ofReal_re]
  field_simp [hn]

/-- Recovering the generalized correlation tensor from `blochFanoBipartite gA gB a b T`. -/
@[simp, grind =]
theorem genCorrelationTensor_blochFanoBipartite {m n ιA ιB : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB]
    {gA : ιA → Matrix m m ℂ} {gB : ιB → Matrix n n ℂ}
    (hgA : IsGeneralizedPauliBasis gA) (hgB : IsGeneralizedPauliBasis gB)
    (a : ιA → ℝ) (b : ιB → ℝ) (T : Matrix ιA ιB ℝ) :
    genCorrelationTensor gA gB (blochFanoBipartite gA gB a b T) = T := by
  ext x y
  rw [genCorrelationTensor_def, Matrix.of_apply, blochFanoBipartite_def, one_prod_eq_kronecker,
    Matrix.mul_smul, Matrix.trace_smul]
  simp only [Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sum,
    Matrix.trace_smul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker,
    hgA.trace_eq_zero, hgB.trace_eq_zero, hgA.trace_mul, hgB.trace_mul, mul_zero, zero_mul,
    smul_zero, Finset.sum_const_zero, add_zero, zero_add]
  have hsum :
      (∑ x' : ιA, ∑ y' : ιB,
          (T x' y' : ℂ) •
            ((if x = x' then (2 : ℂ) else 0) * (if y = y' then (2 : ℂ) else 0))) =
        4 * (T x y : ℂ) := by
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp; ring
      · intro y' _ hy'; simp [hy'.symm]
      · simp
    · intro x' _ hx'
      exact Finset.sum_eq_zero fun y' _ ↦ by simp [hx'.symm]
    · simp
  rw [hsum, smul_eq_mul]
  have hm : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hreal :
      ((Fintype.card m : ℂ) * (Fintype.card n : ℂ))⁻¹ * (4 * (T x y : ℂ)) =
        (((Fintype.card m * Fintype.card n : ℝ)⁻¹ * (4 * T x y) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal]
  simp only [RCLike.re_eq_complex_re, Complex.ofReal_re]
  field_simp [hm, hn]

private lemma trace_mul_eq_zero_of_isHermitian {ι : Type*} [Fintype ι] {P D : Matrix ι ι ℂ}
    (hP : P.IsHermitian) (hD : D.IsHermitian) (hre : RCLike.re (P * D).trace = 0) :
    (P * D).trace = 0 := by
  have hconj : star (P * D).trace = (P * D).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hD.eq, hP.eq,
      Matrix.trace_mul_comm]
  apply Complex.ext hre
  have him : ((P * D).trace).im = -((P * D).trace).im := by
    have := congrArg Complex.im hconj; simpa using this.symm
  simp only [Complex.zero_im]; linarith

private def augBasis {m ι : Type*} [DecidableEq m] (g : ι → Matrix m m ℂ) :
    Unit ⊕ ι → Matrix m m ℂ
  | Sum.inl () => 1
  | Sum.inr x => g x

private def augNorm (m : Type*) [Fintype m] {ι : Type*} : Unit ⊕ ι → ℂ
  | Sum.inl () => Fintype.card m
  | Sum.inr _ => 2

private lemma trace_augBasis_mul {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    [DecidableEq ι] {g : ι → Matrix m m ℂ} (hg : IsGeneralizedPauliBasis g) (p q : Unit ⊕ ι) :
    (augBasis g p * augBasis g q).trace = if p = q then augNorm m p else 0 := by
  rcases p with ⟨⟩ | x <;> rcases q with ⟨⟩ | y
  · simp [augBasis, augNorm]
  · simp [augBasis, hg.trace_eq_zero]
  · simp [augBasis, hg.trace_eq_zero]
  · simp [augBasis, augNorm, hg.trace_mul]

private lemma augNorm_ne_zero (m : Type*) [Fintype m] [Nonempty m] {ι : Type*} (p : Unit ⊕ ι) :
    augNorm m p ≠ 0 := by
  rcases p with ⟨⟩ | x
  · exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  · exact two_ne_zero

/-- **Exact General $d_A \otimes d_B$ Bloch–Fano Decomposition (Equation (4))**: for every
nonempty finite systems $m, n$, any generalized Pauli bases `gA`, `gB`, and any Hermitian
trace-$1$ matrix $\rho \in M_{m \times n}(\mathbb{C})$, $\rho$ equals
`blochFanoBipartite gA gB (genBlochVecA gA ρ) (genBlochVecB gB ρ) (genCorrelationTensor gA gB ρ)`.
-/
theorem eq_blochFanoBipartite {m n ιA ιB : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB]
    {gA : ιA → Matrix m m ℂ} {gB : ιB → Matrix n n ℂ}
    (hgA : IsGeneralizedPauliBasis gA) (hgB : IsGeneralizedPauliBasis gB)
    {ρ : Matrix (m × n) (m × n) ℂ} (hH : ρ.IsHermitian) (htr : ρ.trace = 1) :
    ρ = blochFanoBipartite gA gB (genBlochVecA gA ρ) (genBlochVecB gB ρ)
      (genCorrelationTensor gA gB ρ) := by
  let σ := blochFanoBipartite gA gB (genBlochVecA gA ρ) (genBlochVecB gB ρ)
    (genCorrelationTensor gA gB ρ)
  let D := ρ - σ
  suffices hD0 : D = 0 by exact sub_eq_zero.mp hD0
  have hDH : D.IsHermitian := hH.sub (isHermitian_blochFanoBipartite hgA hgB _ _ _)
  have hD_tr : D.trace = 0 := by
    simp [D, σ, htr, trace_blochFanoBipartite hgA hgB]
  have hD_A (x : ιA) : ((gA x ⊗ₖ (1 : Matrix n n ℂ)) * D).trace = 0 := by
    refine trace_mul_eq_zero_of_isHermitian
      (isHermitian_kronecker_complex (hgA.isHermitian x) Matrix.isHermitian_one) hDH ?_
    have hrec := congrFun (genBlochVecA_blochFanoBipartite hgA hgB (genBlochVecA gA ρ)
      (genBlochVecB gB ρ) (genCorrelationTensor gA gB ρ)) x
    simp only [genBlochVecA_def] at hrec
    have hm : (Fintype.card m : ℝ) / 2 ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) two_ne_zero
    have hre_eq :
        RCLike.re (((gA x ⊗ₖ (1 : Matrix n n ℂ)) * σ).trace) =
          RCLike.re (((gA x ⊗ₖ (1 : Matrix n n ℂ)) * ρ).trace) :=
      mul_left_cancel₀ hm hrec
    change RCLike.re (((gA x ⊗ₖ (1 : Matrix n n ℂ)) * (ρ - σ)).trace) = 0
    rw [Matrix.mul_sub, Matrix.trace_sub, map_sub, hre_eq, sub_self]
  have hD_B (y : ιB) : (((1 : Matrix m m ℂ) ⊗ₖ gB y) * D).trace = 0 := by
    refine trace_mul_eq_zero_of_isHermitian
      (isHermitian_kronecker_complex Matrix.isHermitian_one (hgB.isHermitian y)) hDH ?_
    have hrec := congrFun (genBlochVecB_blochFanoBipartite hgA hgB (genBlochVecA gA ρ)
      (genBlochVecB gB ρ) (genCorrelationTensor gA gB ρ)) y
    simp only [genBlochVecB_def] at hrec
    have hn : (Fintype.card n : ℝ) / 2 ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) two_ne_zero
    have hre_eq :
        RCLike.re ((((1 : Matrix m m ℂ) ⊗ₖ gB y) * σ).trace) =
          RCLike.re ((((1 : Matrix m m ℂ) ⊗ₖ gB y) * ρ).trace) :=
      mul_left_cancel₀ hn hrec
    change RCLike.re ((((1 : Matrix m m ℂ) ⊗ₖ gB y) * (ρ - σ)).trace) = 0
    rw [Matrix.mul_sub, Matrix.trace_sub, map_sub, hre_eq, sub_self]
  have hD_AB (x : ιA) (y : ιB) : ((gA x ⊗ₖ gB y) * D).trace = 0 := by
    refine trace_mul_eq_zero_of_isHermitian
      (isHermitian_kronecker_complex (hgA.isHermitian x) (hgB.isHermitian y)) hDH ?_
    have hrec := congrArg (fun M ↦ M x y) (genCorrelationTensor_blochFanoBipartite hgA hgB
      (genBlochVecA gA ρ) (genBlochVecB gB ρ) (genCorrelationTensor gA gB ρ))
    simp only [genCorrelationTensor_def, Matrix.of_apply] at hrec
    have hmn : (Fintype.card m * Fintype.card n : ℝ) / 4 ≠ 0 :=
      div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) (by norm_num)
    have hre_eq :
        RCLike.re (((gA x ⊗ₖ gB y) * σ).trace) = RCLike.re (((gA x ⊗ₖ gB y) * ρ).trace) :=
      mul_left_cancel₀ hmn hrec
    change RCLike.re (((gA x ⊗ₖ gB y) * (ρ - σ)).trace) = 0
    rw [Matrix.mul_sub, Matrix.trace_sub, map_sub, hre_eq, sub_self]
  let B : (Unit ⊕ ιA) × (Unit ⊕ ιB) → Matrix (m × n) (m × n) ℂ :=
    fun pq ↦ augBasis gA pq.1 ⊗ₖ augBasis gB pq.2
  have hB_tr (pq pq' : (Unit ⊕ ιA) × (Unit ⊕ ιB)) :
      (B pq * B pq').trace =
        if pq = pq' then augNorm m pq.1 * augNorm n pq.2 else 0 := by
    simp only [B, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      trace_augBasis_mul hgA, trace_augBasis_mul hgB]
    by_cases h1 : pq.1 = pq'.1 <;> by_cases h2 : pq.2 = pq'.2
    · have hpq : pq = pq' := Prod.ext h1 h2
      simp [hpq]
    · have hpq : pq ≠ pq' := fun h ↦ h2 (congrArg Prod.snd h)
      simp [h1, h2, hpq]
    · have hpq : pq ≠ pq' := fun h ↦ h1 (congrArg Prod.fst h)
      simp [h1, h2, hpq]
    · have hpq : pq ≠ pq' := fun h ↦ h1 (congrArg Prod.fst h)
      simp [h1, h2, hpq]
  have hli : LinearIndependent ℂ B := by
    rw [linearIndependent_iff']
    intro s c hc pq hpq
    have htr_prod :
        ((B pq) * (∑ pq' ∈ s, c pq' • B pq')).trace =
          c pq * (augNorm m pq.1 * augNorm n pq.2) := by
      rw [Matrix.mul_sum, Matrix.trace_sum]
      simp_rw [Matrix.mul_smul, Matrix.trace_smul, hB_tr, smul_eq_mul]
      rw [Finset.sum_eq_single pq]
      · simp
      · intro pq' _ hne; simp [hne.symm]
      · intro hnot; exact absurd hpq hnot
    rw [hc, Matrix.mul_zero, Matrix.trace_zero] at htr_prod
    have hnorm : augNorm m pq.1 * augNorm n pq.2 ≠ 0 :=
      mul_ne_zero (augNorm_ne_zero m pq.1) (augNorm_ne_zero n pq.2)
    exact (mul_eq_zero.mp htr_prod.symm).resolve_right hnorm
  have hcard_eq :
      Fintype.card ((Unit ⊕ ιA) × (Unit ⊕ ιB)) =
        Module.finrank ℂ (Matrix (m × n) (m × n) ℂ) := by
    have hm1 : 1 ≤ Fintype.card m ^ 2 := by
      have : 1 ≤ Fintype.card m := Fintype.card_pos
      nlinarith
    have hn1 : 1 ≤ Fintype.card n ^ 2 := by
      have : 1 ≤ Fintype.card n := Fintype.card_pos
      nlinarith
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, hgA.card_eq,
      hgB.card_eq, Nat.add_sub_cancel' hm1, Nat.add_sub_cancel' hn1, Module.finrank_matrix,
      Module.finrank_self, mul_one, Fintype.card_prod]
    ring
  have hspan : Submodule.span ℂ (Set.range B) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli, hcard_eq]
  have hD_mem : D ∈ Submodule.span ℂ (Set.range B) := hspan ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.mp hD_mem
  have hD_orth (pq : (Unit ⊕ ιA) × (Unit ⊕ ιB)) : (B pq * D).trace = 0 := by
    rcases pq with ⟨⟨⟩ | x, ⟨⟩ | y⟩
    · simp only [B, augBasis, ← one_prod_eq_kronecker, Matrix.one_mul, hD_tr]
    · simpa [B, augBasis] using hD_B y
    · simpa [B, augBasis] using hD_A x
    · simpa [B, augBasis] using hD_AB x y
  have hc0 (pq : (Unit ⊕ ιA) × (Unit ⊕ ιB)) : c pq = 0 := by
    have htr_prod :
        (B pq * D).trace = c pq * (augNorm m pq.1 * augNorm n pq.2) := by
      rw [← hc, Matrix.mul_sum, Matrix.trace_sum]
      simp_rw [Matrix.mul_smul, Matrix.trace_smul, hB_tr, smul_eq_mul]
      rw [Finset.sum_eq_single pq]
      · simp
      · intro pq' _ hne; simp [hne.symm]
      · simp
    rw [hD_orth pq] at htr_prod
    have hnorm : augNorm m pq.1 * augNorm n pq.2 ≠ 0 :=
      mul_ne_zero (augNorm_ne_zero m pq.1) (augNorm_ne_zero n pq.2)
    exact (mul_eq_zero.mp htr_prod.symm).resolve_right hnorm
  calc
    D = ∑ pq, c pq • B pq := hc.symm
    _ = 0 := Finset.sum_eq_zero fun pq _ ↦ by simp [hc0 pq]

/-- Explicit general $d_A \otimes d_B$ Bloch–Fano reconstruction in the generalized Gell–Mann
basis `gellMannBasis` for arbitrary positive dimensions $d_A, d_B \ge 1$. -/
theorem eq_blochFanoBipartite_gellMann {dA dB : ℕ} [NeZero dA] [NeZero dB]
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hH : ρ.IsHermitian)
    (htr : ρ.trace = 1) :
    ρ = blochFanoBipartite (gellMannBasis dA) (gellMannBasis dB)
      (genBlochVecA (gellMannBasis dA) ρ) (genBlochVecB (gellMannBasis dB) ρ)
      (genCorrelationTensor (gellMannBasis dA) (gellMannBasis dB) ρ) :=
  eq_blochFanoBipartite (isGeneralizedPauliBasis_gellMannBasis dA)
    (isGeneralizedPauliBasis_gellMannBasis dB) hH htr

/-! ### 2. Pauli Basis and Two-Qubit Bloch–Fano Specialization (Eq. 5) -/

/-- The three Pauli basis matrices $\sigma_0 = \sigma_x$, $\sigma_1 = \sigma_y$, and
$\sigma_2 = \sigma_z$ on $\mathbb{C}^2$, defined via `TauCeti.pauli` on standard basis vectors. -/
def pauliBasis (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (Pi.single i 1)

/-- Definitional expansion of `pauliBasis`. -/
theorem pauliBasis_def (i : Fin 3) : pauliBasis i = TauCeti.pauli (Pi.single i 1) := by rfl

/-- Explicit $2 \times 2$ matrix representation of $\sigma_x = \mathrm{pauliBasis}\ 0$. -/
theorem pauliBasis_zero : pauliBasis 0 = !![(0 : ℂ), 1; 1, 0] := by
  ext r s; fin_cases r <;> fin_cases s <;> simp [pauliBasis_def, TauCeti.pauli_apply]

/-- Explicit $2 \times 2$ matrix representation of $\sigma_y = \mathrm{pauliBasis}\ 1$. -/
theorem pauliBasis_one : pauliBasis 1 = !![(0 : ℂ), -Complex.I; Complex.I, 0] := by
  ext r s; fin_cases r <;> fin_cases s <;> simp [pauliBasis_def, TauCeti.pauli_apply]

/-- Explicit $2 \times 2$ matrix representation of $\sigma_z = \mathrm{pauliBasis}\ 2$. -/
theorem pauliBasis_two : pauliBasis 2 = !![(1 : ℂ), 0; 0, -1] := by
  ext r s; fin_cases r <;> fin_cases s <;> simp [pauliBasis_def, TauCeti.pauli_apply]

/-- Equivalence matching `Fin 3` with `GellMannIdx 2` (`sn-article.tex:198`). -/
def gellMannFinTwoEquiv : Fin 3 ≃ GellMannIdx 2 where
  toFun
    | 0 => Sum.inl ⟨(0, 1), by decide⟩
    | 1 => Sum.inl ⟨(1, 0), by decide⟩
    | 2 => Sum.inr 0
  invFun
    | Sum.inl ⟨(i, _), _⟩ => if i = 0 then 0 else 1
    | Sum.inr _ => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with ⟨⟨i, j⟩, hij⟩ | l
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · rfl
      · rfl
      · exact absurd rfl hij
    · fin_cases l; rfl

/-- For $d = 2$, the generalized Gell–Mann basis coincides with `pauliBasis`. -/
theorem gellMannBasis_fin_two_eq_pauliBasis (i : Fin 3) :
    gellMannBasis 2 (gellMannFinTwoEquiv i) = pauliBasis i := by
  fin_cases i
  · ext r s; fin_cases r <;> fin_cases s <;>
      simp [gellMannFinTwoEquiv, gellMannBasis_def, pauliBasis_zero]
  · ext r s; fin_cases r <;> fin_cases s <;>
      simp [gellMannFinTwoEquiv, gellMannBasis_def, pauliBasis_one]
  · change gellMannBasis 2 (Sum.inr 0) = pauliBasis 2
    have h0 : gellMannDiagCoeff 2 0 0 = 1 := by
      suffices ((Real.sqrt (2 / (1 * (1 + 1))) : ℝ) : ℂ) = 1 by
        simpa [gellMannDiagCoeff]
      norm_num
    have h1 : gellMannDiagCoeff 2 0 1 = -1 := by
      suffices -((Real.sqrt (2 / (1 * (1 + 1))) : ℝ) : ℂ) = -1 by
        simpa [gellMannDiagCoeff]
      norm_num
    rw [gellMannBasis_inr_eq_diagonal]
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [h0, h1, pauliBasis_two]

/-- Each Pauli basis matrix is Hermitian. -/
theorem isHermitian_pauliBasis (i : Fin 3) : (pauliBasis i).IsHermitian :=
  TauCeti.isHermitian_pauli (Pi.single i 1)

/-- Each Pauli basis matrix has trace zero. -/
@[simp, grind =]
theorem trace_pauliBasis (i : Fin 3) : (pauliBasis i).trace = 0 :=
  TauCeti.trace_pauli (Pi.single i 1)

/-- Each Pauli basis matrix squares to the $2 \times 2$ identity matrix. -/
@[simp, grind =]
theorem pauliBasis_mul_self (i : Fin 3) : pauliBasis i * pauliBasis i = 1 := by
  rw [pauliBasis_def, TauCeti.pauli_mul_self]
  have hdot : Pi.single i (1 : ℝ) ⬝ᵥ Pi.single i (1 : ℝ) = 1 := by simp
  simp [hdot]

/-- Hilbert–Schmidt orthogonality of the Pauli basis:
$\mathrm{Tr}(\sigma_i \sigma_j) = 2\delta_{ij}$. -/
theorem trace_pauliBasis_mul_pauliBasis (i j : Fin 3) :
    (pauliBasis i * pauliBasis j).trace = if i = j then 2 else 0 := by
  rw [pauliBasis_def, pauliBasis_def, TauCeti.trace_pauli_mul_pauli]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- `pauliBasis` is an instance of `IsGeneralizedPauliBasis` for $m = \mathrm{Fin}\ 2$. -/
theorem isGeneralizedPauliBasis_pauliBasis : IsGeneralizedPauliBasis pauliBasis where
  isHermitian := isHermitian_pauliBasis
  trace_eq_zero := trace_pauliBasis
  trace_mul := trace_pauliBasis_mul_pauliBasis
  card_eq := by decide

/-- Coordinate expansion of `TauCeti.pauli x` in `pauliBasis`. -/
theorem pauli_eq_sum_pauliBasis (x : Fin 3 → ℝ) :
    TauCeti.pauli x = ∑ i : Fin 3, (x i : ℂ) • pauliBasis i := by
  have hx : x = ∑ i : Fin 3, x i • Pi.single i 1 := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.map_smul, pauliBasis_def]
  ext r s; simp [Complex.real_smul]

/-- Alice's reduced Bloch vector $a_i = \mathrm{Re}\,\mathrm{Tr}((\sigma_i \otimes I_2)\rho)$ of a
two-qubit matrix $\rho$. -/
def blochVecA (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i : Fin 3) : ℝ :=
  RCLike.re (((pauliBasis i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ρ).trace)

/-- Definitional expansion of `blochVecA`. -/
theorem blochVecA_def (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    blochVecA ρ =
      fun i ↦ RCLike.re (((pauliBasis i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ρ).trace) := by rfl

/-- Componentwise evaluation of `blochVecA`. -/
@[simp, grind =]
theorem blochVecA_apply (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i : Fin 3) :
    blochVecA ρ i = RCLike.re (((pauliBasis i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ρ).trace) := by
  rfl

/-- Bob's reduced Bloch vector $b_j = \mathrm{Re}\,\mathrm{Tr}((I_2 \otimes \sigma_j)\rho)$ of a
two-qubit matrix $\rho$. -/
def blochVecB (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (j : Fin 3) : ℝ :=
  RCLike.re ((((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliBasis j) * ρ).trace)

/-- Definitional expansion of `blochVecB`. -/
theorem blochVecB_def (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    blochVecB ρ =
      fun j ↦ RCLike.re ((((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliBasis j) * ρ).trace) := by rfl

/-- Componentwise evaluation of `blochVecB`. -/
@[simp, grind =]
theorem blochVecB_apply (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (j : Fin 3) :
    blochVecB ρ j = RCLike.re ((((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliBasis j) * ρ).trace) := by
  rfl

/-- The $3 \times 3$ real correlation tensor $T_{ij} = \mathrm{Re}\,\mathrm{Tr}((\sigma_i \otimes
\sigma_j)\rho)$ of a two-qubit matrix $\rho$. -/
def correlationTensor (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ RCLike.re (((pauliBasis i ⊗ₖ pauliBasis j) * ρ).trace)

/-- Definitional expansion of `correlationTensor`. -/
theorem correlationTensor_def (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    correlationTensor ρ =
      Matrix.of fun i j ↦ RCLike.re (((pauliBasis i ⊗ₖ pauliBasis j) * ρ).trace) := by rfl

/-- Entrywise evaluation of `correlationTensor`. -/
@[simp, grind =]
theorem correlationTensor_apply (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i j : Fin 3) :
    correlationTensor ρ i j = RCLike.re (((pauliBasis i ⊗ₖ pauliBasis j) * ρ).trace) := by rfl

/-- Two-qubit Bloch–Fano operator (Equation (5), `sn-article.tex:199-201`):
$\frac{1}{4}\bigl(I_4 + (\vec{a}\cdot\vec{\sigma})\otimes I_2 +
I_2 \otimes (\vec{b}\cdot\vec{\sigma}) + \sum_{i,j} T_{ij}\,\sigma_i \otimes \sigma_j\bigr)$. -/
def blochFanoTwoQubit (a b : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (4 : ℂ)⁻¹ •
    ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
      (TauCeti.pauli a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ TauCeti.pauli b) +
      ∑ i : Fin 3, ∑ j : Fin 3, (T i j : ℂ) • (pauliBasis i ⊗ₖ pauliBasis j))

/-- Definitional expansion of `blochFanoTwoQubit`. -/
theorem blochFanoTwoQubit_def (a b : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    blochFanoTwoQubit a b T =
      (4 : ℂ)⁻¹ •
        ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
          (TauCeti.pauli a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ TauCeti.pauli b) +
          ∑ i : Fin 3, ∑ j : Fin 3, (T i j : ℂ) • (pauliBasis i ⊗ₖ pauliBasis j)) := by rfl

private lemma sum_kronecker_left {ι m n : Type*} (s : Finset ι) (f : ι → Matrix m m ℂ)
    (B : Matrix n n ℂ) : (∑ k ∈ s, f k) ⊗ₖ B = ∑ k ∈ s, (f k ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

private lemma kronecker_sum_right {ι m n : Type*} (A : Matrix m m ℂ) (s : Finset ι)
    (f : ι → Matrix n n ℂ) : A ⊗ₖ (∑ k ∈ s, f k) = ∑ k ∈ s, (A ⊗ₖ f k) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- Equation (5) `blochFanoTwoQubit` is the exact $d_A = d_B = 2$ Pauli specialization of
Equation (4) `blochFanoBipartite`. -/
theorem blochFanoBipartite_pauliBasis_eq (a b : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    blochFanoBipartite pauliBasis pauliBasis a b T = blochFanoTwoQubit a b T := by
  rw [blochFanoBipartite_def, blochFanoTwoQubit_def, pauli_eq_sum_pauliBasis a,
    pauli_eq_sum_pauliBasis b, sum_kronecker_left, kronecker_sum_right]
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, Fintype.card_fin]
  norm_num

/-- At $d_A = d_B = 2$ with `pauliBasis`, `genBlochVecA`, `genBlochVecB`, and
`genCorrelationTensor` specialize directly to `blochVecA`, `blochVecB`, and `correlationTensor`.
-/
@[simp]
theorem genCoords_pauliBasis_eq (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    genBlochVecA pauliBasis ρ = blochVecA ρ ∧
      genBlochVecB pauliBasis ρ = blochVecB ρ ∧
      genCorrelationTensor pauliBasis pauliBasis ρ = correlationTensor ρ := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; simp [genBlochVecA_def, blochVecA_apply]
  · ext j; simp [genBlochVecB_def, blochVecB_apply]
  · ext i j; simp [genCorrelationTensor_def, correlationTensor_apply]; norm_num

/-- Every two-qubit Bloch–Fano matrix with real parameters $(a, b, T)$ is Hermitian. -/
theorem isHermitian_blochFanoTwoQubit (a b : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    (blochFanoTwoQubit a b T).IsHermitian := by
  rw [← blochFanoBipartite_pauliBasis_eq]
  exact isHermitian_blochFanoBipartite isGeneralizedPauliBasis_pauliBasis
    isGeneralizedPauliBasis_pauliBasis a b T

/-- Every two-qubit Bloch–Fano matrix has trace $1$. -/
@[simp, grind =]
theorem trace_blochFanoTwoQubit (a b : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    (blochFanoTwoQubit a b T).trace = 1 := by
  rw [← blochFanoBipartite_pauliBasis_eq]
  exact trace_blochFanoBipartite isGeneralizedPauliBasis_pauliBasis
    isGeneralizedPauliBasis_pauliBasis a b T

/-- Right partial trace $\mathrm{Tr}_B$ of `blochFanoTwoQubit a b T` equals
$\frac{1}{2}(I_2 + \vec{a}\cdot\vec{\sigma})$. -/
@[simp, grind =]
theorem partialTraceRight_blochFanoTwoQubit (a b : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    (blochFanoTwoQubit a b T).partialTraceRight = (2 : ℂ)⁻¹ • (1 + TauCeti.pauli a) := by
  have hsum :
      Matrix.partialTraceRight
        (∑ i : Fin 3, ∑ j : Fin 3, (T i j : ℂ) • (pauliBasis i ⊗ₖ pauliBasis j)) = 0 := by
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.partialTraceRight_apply, Fin.sum_univ_three, pauliBasis_zero, pauliBasis_one,
        pauliBasis_two] <;> ring
  rw [blochFanoTwoQubit_def, Matrix.partialTraceRight_smul, Matrix.partialTraceRight_add,
    Matrix.partialTraceRight_add, Matrix.partialTraceRight_add, Matrix.partialTraceRight_one,
    Matrix.partialTraceRight_kronecker, Matrix.partialTraceRight_kronecker, hsum]
  simp only [TauCeti.trace_pauli, zero_smul, add_zero, Fintype.card_fin, Matrix.trace_one,
    Nat.cast_ofNat]
  ext r s; simp; ring

/-- Left partial trace $\mathrm{Tr}_A$ of `blochFanoTwoQubit a b T` equals
$\frac{1}{2}(I_2 + \vec{b}\cdot\vec{\sigma})$. -/
@[simp, grind =]
theorem partialTraceLeft_blochFanoTwoQubit (a b : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    (blochFanoTwoQubit a b T).partialTraceLeft = (2 : ℂ)⁻¹ • (1 + TauCeti.pauli b) := by
  have hsum :
      Matrix.partialTraceLeft
        (∑ i : Fin 3, ∑ j : Fin 3, (T i j : ℂ) • (pauliBasis i ⊗ₖ pauliBasis j)) = 0 := by
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.partialTraceLeft_apply, Fin.sum_univ_three, pauliBasis_zero, pauliBasis_one,
        pauliBasis_two] <;> ring
  rw [blochFanoTwoQubit_def, Matrix.partialTraceLeft_smul, Matrix.partialTraceLeft_add,
    Matrix.partialTraceLeft_add, Matrix.partialTraceLeft_add, Matrix.partialTraceLeft_one,
    Matrix.partialTraceLeft_kronecker, Matrix.partialTraceLeft_kronecker, hsum]
  simp only [TauCeti.trace_pauli, zero_smul, add_zero, Fintype.card_fin, Matrix.trace_one,
    Nat.cast_ofNat]
  ext r s; simp; ring

/-- Recovering Alice's Bloch vector from `blochFanoTwoQubit a b T`. -/
@[simp, grind =]
theorem blochVecA_blochFanoTwoQubit (a b : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    blochVecA (blochFanoTwoQubit a b T) = a := by
  rw [← blochFanoBipartite_pauliBasis_eq, ← (genCoords_pauliBasis_eq _).1]
  exact genBlochVecA_blochFanoBipartite isGeneralizedPauliBasis_pauliBasis
    isGeneralizedPauliBasis_pauliBasis a b T

/-- Recovering Bob's Bloch vector from `blochFanoTwoQubit a b T`. -/
@[simp, grind =]
theorem blochVecB_blochFanoTwoQubit (a b : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    blochVecB (blochFanoTwoQubit a b T) = b := by
  rw [← blochFanoBipartite_pauliBasis_eq, ← (genCoords_pauliBasis_eq _).2.1]
  exact genBlochVecB_blochFanoBipartite isGeneralizedPauliBasis_pauliBasis
    isGeneralizedPauliBasis_pauliBasis a b T

/-- Recovering the correlation tensor from `blochFanoTwoQubit a b T`. -/
@[simp, grind =]
theorem correlationTensor_blochFanoTwoQubit (a b : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    correlationTensor (blochFanoTwoQubit a b T) = T := by
  rw [← blochFanoBipartite_pauliBasis_eq, ← (genCoords_pauliBasis_eq _).2.2]
  exact genCorrelationTensor_blochFanoBipartite isGeneralizedPauliBasis_pauliBasis
    isGeneralizedPauliBasis_pauliBasis a b T

/-- **Exact Two-Qubit Bloch–Fano Decomposition (Equation (5))**: every Hermitian trace-$1$
two-qubit matrix equals `blochFanoTwoQubit (blochVecA ρ) (blochVecB ρ) (correlationTensor ρ)`. -/
theorem eq_blochFanoTwoQubit {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hH : ρ.IsHermitian) (htr : ρ.trace = 1) :
    ρ = blochFanoTwoQubit (blochVecA ρ) (blochVecB ρ) (correlationTensor ρ) := by
  have heq := eq_blochFanoBipartite isGeneralizedPauliBasis_pauliBasis
    isGeneralizedPauliBasis_pauliBasis hH htr
  simpa [blochFanoBipartite_pauliBasis_eq, genCoords_pauliBasis_eq] using heq

/-! ### 3. Base-2 Von Neumann Entropy and Quantum Rényi / Tsallis Limits -/

/-- Base-$2$ von Neumann entropy $S_2(\rho) = (\ln 2)^{-1} S(\rho)$ measured in bits. -/
def vonNeumannEntropyBits {m : Type*} [Fintype m] [DecidableEq m] (ρ : Matrix m m ℂ) : ℝ :=
  (Real.log 2)⁻¹ * ρ.vonNeumannEntropy

/-- Definitional expansion of `vonNeumannEntropyBits`. -/
theorem vonNeumannEntropyBits_def {m : Type*} [Fintype m] [DecidableEq m] (ρ : Matrix m m ℂ) :
    vonNeumannEntropyBits ρ = (Real.log 2)⁻¹ * ρ.vonNeumannEntropy := by rfl

/-- Conditional base-$2$ von Neumann entropy $S_2(A \mid B)_\rho = S_2(\rho_{AB}) - S_2(\rho_B)$.
-/
def condVonNeumannEntropyBits {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : Matrix (m × n) (m × n) ℂ) : ℝ :=
  vonNeumannEntropyBits ρ - vonNeumannEntropyBits ρ.partialTraceLeft

/-- Definitional expansion of `condVonNeumannEntropyBits`. -/
theorem condVonNeumannEntropyBits_def {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : Matrix (m × n) (m × n) ℂ) :
    condVonNeumannEntropyBits ρ =
      vonNeumannEntropyBits ρ - vonNeumannEntropyBits ρ.partialTraceLeft := by rfl

/-- Relation between `condVonNeumannEntropyBits` and `Matrix.condKaniadakisEntropy 0`. -/
theorem condVonNeumannEntropyBits_eq_inv_log_two_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : Matrix (m × n) (m × n) ℂ) :
    condVonNeumannEntropyBits ρ = (Real.log 2)⁻¹ * Matrix.condKaniadakisEntropy 0 ρ := by
  rw [condVonNeumannEntropyBits_def, vonNeumannEntropyBits_def, vonNeumannEntropyBits_def,
    Matrix.condKaniadakisEntropy_zero_param]; ring

/-- **Base-$2$ versus natural-logarithm limit witness (Equation (12))**: on the maximally mixed
single-qubit density matrix $\rho = \frac{1}{2} I_2$, the two-sided $\alpha \to 0$ limit of
$S_\alpha^{\mathcal{K}}(\rho)$ converges to the natural-logarithm von Neumann entropy $\ln 2$ rather
than the base-$2$ entropy $S_2(\rho) = 1$. -/
theorem exists_isDensityMatrix_not_tendsto_kaniadakisEntropy_vonNeumannEntropyBits :
    ∃ ρ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.IsDensityMatrix ∧
      Tendsto (fun α ↦ ρ.kaniadakisEntropy α)
        (nhds 0) (nhds ρ.vonNeumannEntropy) ∧
      Tendsto (fun α ↦ ρ.kaniadakisEntropy α)
        (nhdsWithin 0 ({0}ᶜ)) (nhds ρ.vonNeumannEntropy) ∧
      ¬ Tendsto (fun α ↦ ρ.kaniadakisEntropy α)
        (nhds 0) (nhds (vonNeumannEntropyBits ρ)) ∧
      ¬ Tendsto (fun α ↦ ρ.kaniadakisEntropy α)
        (nhdsWithin 0 ({0}ᶜ)) (nhds (vonNeumannEntropyBits ρ)) := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := ((Fintype.card (Fin 2) : ℝ)⁻¹ • 1)
  have hρ : ρ.IsDensityMatrix := Matrix.isDensityMatrix_inv_card_smul_one
  have hvN : ρ.vonNeumannEntropy = Real.log 2 := by
    simpa [ρ] using (Matrix.vonNeumannEntropy_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt_one : Real.log 2 < 1 := by
    have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    simpa using Real.log_lt_log two_pos hexp
  have hbits : vonNeumannEntropyBits ρ = 1 := by
    rw [vonNeumannEntropyBits_def, hvN, inv_mul_cancel₀ hlog2_pos.ne']
  have htend : Tendsto (fun α ↦ ρ.kaniadakisEntropy α) (nhds 0) (nhds ρ.vonNeumannEntropy) :=
    hρ.posSemidef.tendsto_kaniadakisEntropy_nhds_zero
  have htendNE : Tendsto (fun α ↦ ρ.kaniadakisEntropy α)
      (nhdsWithin 0 ({0}ᶜ)) (nhds ρ.vonNeumannEntropy) :=
    hρ.posSemidef.tendsto_kaniadakisEntropy_nhdsNE_zero
  refine ⟨ρ, hρ, htend, htendNE, fun htend_bits ↦ ?_, fun htendNE_bits ↦ ?_⟩
  · have heq : ρ.vonNeumannEntropy = vonNeumannEntropyBits ρ := tendsto_nhds_unique htend htend_bits
    linarith
  · have : (nhdsWithin (0 : ℝ) ({0}ᶜ)).NeBot :=
      nhdsWithin_Ioi_neBot le_rfl |>.mono (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
    have heq : ρ.vonNeumannEntropy = vonNeumannEntropyBits ρ :=
      tendsto_nhds_unique htendNE htendNE_bits
    linarith

/-- Quantum Tsallis $\alpha$-entropy
$S_\alpha^T(\rho) = (1 - \alpha)^{-1}(\mathrm{Tr}\,\rho^\alpha - 1)$ for $\alpha \neq 1$,
continuously extended by $S(\rho)$ at $\alpha = 1$. -/
def quantumTsallisEntropy {m : Type*} [Fintype m] [DecidableEq m] (α : ℝ)
    (ρ : Matrix m m ℂ) : ℝ :=
  if α = 1 then ρ.vonNeumannEntropy
  else (1 - α)⁻¹ * (RCLike.re (cfc (fun x : ℝ ↦ if 0 < x then x ^ α else 0) ρ).trace - 1)

/-- Definitional expansion of `quantumTsallisEntropy`. -/
theorem quantumTsallisEntropy_def {m : Type*} [Fintype m] [DecidableEq m] (α : ℝ)
    (ρ : Matrix m m ℂ) :
    quantumTsallisEntropy α ρ =
      if α = 1 then ρ.vonNeumannEntropy
      else (1 - α)⁻¹ *
        (RCLike.re (cfc (fun x : ℝ ↦ if 0 < x then x ^ α else 0) ρ).trace - 1) := by rfl

private lemma hasDerivAt_powerTrace_one {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    (RCLike.re (cfc (fun x : ℝ ↦ if 0 < x then x ^ (1 : ℝ) else 0) ρ).trace = 1) ∧
    HasDerivAt
      (fun α : ℝ ↦ RCLike.re (cfc (fun x : ℝ ↦ if 0 < x then x ^ α else 0) ρ).trace)
      (-ρ.vonNeumannEntropy) (1 : ℝ) := by
  let φ : ℝ → ℝ := fun α ↦ RCLike.re (cfc (fun x : ℝ ↦ if 0 < x then x ^ α else 0) ρ).trace
  have hφ_eq (α : ℝ) :
      φ α = ∑ i : m, (if 0 < hρ.isHermitian.eigenvalues i then
        hρ.isHermitian.eigenvalues i ^ α else 0) := by
    simp only [φ, hρ.isHermitian.trace_cfc, map_sum, RCLike.ofReal_re]
  have hφ1 : φ 1 = 1 := by
    rw [hφ_eq 1]
    have hcongr : ∑ i : m, (if 0 < hρ.isHermitian.eigenvalues i then
        hρ.isHermitian.eigenvalues i ^ (1 : ℝ) else 0) =
        ∑ i : m, hρ.isHermitian.eigenvalues i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases (hρ.posSemidef.eigenvalues_nonneg i).eq_or_lt with h0 | hpos
      · simp [← h0]
      · simp [hpos]
    rw [hcongr]; simpa [hρ.isHermitian.trace_eq_sum_eigenvalues] using hρ.re_trace
  refine ⟨hφ1, ?_⟩
  have hterm (i : m) :
      HasDerivAt
        (fun α : ℝ ↦ if 0 < hρ.isHermitian.eigenvalues i then
          hρ.isHermitian.eigenvalues i ^ α else 0)
        (-Real.negMulLog (hρ.isHermitian.eigenvalues i)) (1 : ℝ) := by
    rcases (hρ.posSemidef.eigenvalues_nonneg i).eq_or_lt with h0 | hpos
    · simp only [← h0, lt_irrefl, ↓reduceIte, Real.negMulLog_zero, neg_zero]
      exact hasDerivAt_const (1 : ℝ) 0
    · simp only [hpos, ↓reduceIte]
      have hd := (hasDerivAt_id (1 : ℝ)).const_rpow hpos
      have hd_eq :
          Real.log (hρ.isHermitian.eigenvalues i) * 1 *
              hρ.isHermitian.eigenvalues i ^ (id (1 : ℝ)) =
            -Real.negMulLog (hρ.isHermitian.eigenvalues i) := by
        simp [Real.negMulLog]; ring
      rw [hd_eq] at hd; simpa using hd
  have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hvN : (∑ i ∈ Finset.univ, -Real.negMulLog (hρ.isHermitian.eigenvalues i)) =
      -ρ.vonNeumannEntropy := by
    rw [Finset.sum_neg_distrib, hρ.isHermitian.vonNeumannEntropy_eq_sum_negMulLog]
  rw [hvN] at hsum
  exact hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun α ↦ by rw [Finset.sum_apply, ← hφ_eq α])

/-- **Quantum Tsallis limit at $\alpha \to 1$**: for every density matrix $\rho$,
$\lim_{\alpha \to 1} S_\alpha^T(\rho) = S(\rho)$. -/
theorem tendsto_quantumTsallisEntropy_nhdsNE_one {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    Tendsto (fun α ↦ quantumTsallisEntropy α ρ)
      (nhdsWithin 1 ({1}ᶜ)) (nhds ρ.vonNeumannEntropy) := by
  obtain ⟨hφ1, hderiv⟩ := hasDerivAt_powerTrace_one hρ
  have hslope := hderiv.tendsto_slope.neg; rw [neg_neg] at hslope
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : α ≠ 1)
  simp only [slope_def_field, hφ1, quantumTsallisEntropy_def, hα, ↓reduceIte]
  have hinv : -(α - 1)⁻¹ = (1 - α)⁻¹ := by
    rw [show (1 - α : ℝ) = -(α - 1) by ring, inv_neg]
  rw [div_eq_inv_mul, ← neg_mul, hinv]

/-- **Quantum Rényi limit at $\alpha \to 1$**: for every density matrix $\rho$,
$\lim_{\alpha \to 1} S_\alpha^r(\rho) = S(\rho)$, recalling
`Matrix.IsDensityMatrix.tendsto_quantumRenyiEntropy_nhdsNE_one` on `Matrix.quantumRenyiEntropy`. -/
theorem tendsto_quantumRenyiEntropy_nhdsNE_one {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    Tendsto (fun α ↦ Matrix.quantumRenyiEntropy α ρ)
      (nhdsWithin 1 ({1}ᶜ)) (nhds ρ.vonNeumannEntropy) :=
  hρ.tendsto_quantumRenyiEntropy_nhdsNE_one

/-! ### 4. Teleportation Usefulness Threshold (`sn-article.tex:277-291`, `849`) -/

/-- A $d \otimes d$ bipartite state $\rho$ is useful for standard quantum teleportation above the
classical fidelity threshold if $FEF(\rho) > d^{-1}$. -/
def IsTeleportationUseful {m : Type*} [Fintype m] [DecidableEq m]
    (ρ : Matrix (m × m) (m × m) ℂ) : Prop :=
  (Fintype.card m : ℝ)⁻¹ < ρ.fullyEntangledFraction

/-- Definitional expansion of `IsTeleportationUseful`. -/
theorem isTeleportationUseful_def {m : Type*} [Fintype m] [DecidableEq m]
    (ρ : Matrix (m × m) (m × m) ℂ) :
    IsTeleportationUseful ρ = ((Fintype.card m : ℝ)⁻¹ < ρ.fullyEntangledFraction) := by rfl

/-- Equivalence form of `IsTeleportationUseful`. -/
theorem isTeleportationUseful_iff {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix (m × m) (m × m) ℂ} :
    IsTeleportationUseful ρ ↔ (Fintype.card m : ℝ)⁻¹ < ρ.fullyEntangledFraction := by rfl

/-- Two-qubit specialization: `IsTeleportationUseful ρ ↔ 2⁻¹ < ρ.fullyEntangledFraction`. -/
@[simp, grind =]
theorem isTeleportationUseful_fin_two_iff {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} :
    IsTeleportationUseful ρ ↔ (2⁻¹ : ℝ) < ρ.fullyEntangledFraction := by
  rw [isTeleportationUseful_iff, Fintype.card_fin, Nat.cast_ofNat]

/-- Every teleportation-useful bipartite density matrix is entangled. -/
theorem IsTeleportationUseful.isEntangledDensity {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix (m × m) (m × m) ℂ} (h : IsTeleportationUseful ρ) (hρ : ρ.IsDensityMatrix) :
    ρ.IsEntangledDensity :=
  hρ.isEntangledDensity_of_inv_card_lt_fullyEntangledFraction h

end Papers.arxiv_2510_07241

end

end
