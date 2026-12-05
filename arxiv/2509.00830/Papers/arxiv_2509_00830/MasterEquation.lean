module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunghyun Lee, "Multispecies totally
   asymmetric simple exclusion process with long-range swap", arXiv:2509.00830 (v1),
   https://arxiv.org/abs/2509.00830v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00830.ClusterReducibility
public import Papers.arxiv_2509_00830.MarkovProcess

/-!
# General-$n$ Master Equation, Proposition 3.5, and Markov Generator Bridge

Formalization of Proposition 3.5, the general-$n$ master equation
`\eqref{1148pm816}`, and its exact equivalence with the Markov forward master generator of
`MarkovProcess` from Sections 3.1.2 and 2.2 of Eunghyun Lee, *Multispecies totally asymmetric
simple exclusion process with long-range swap* (`arXiv:2509.00830v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2509_00830.blockStart`, `Papers.arxiv_2509_00830.blockShiftPos`: start index
  of the maximal consecutive cluster ending at `k` and the corresponding shifted `OrderedPos n`.
* `Papers.arxiv_2509_00830.clusterMasterRHS`,
  `Papers.arxiv_2509_00830.clusterMasterRHS_eq_consecutive`,
  `Papers.arxiv_2509_00830.clusterMasterRHS_eq_markovGenerator`: general-$n$ master operator,
  specialization to `\eqref{1148pm816}`, and exact equivalence with the `jumpRate`/`predFinset`
  forward generator.
* `Papers.arxiv_2509_00830.prop_3_5_block_masterEq`,
  `Papers.arxiv_2509_00830.prop_3_5_consecutive_masterEq`,
  `Papers.arxiv_2509_00830.prop_3_5_masterEq`: Proposition `\label{443pm813}` deriving the
  general-$n$ master equations in cluster-matrix form, `\eqref{1148pm816}` consecutive form, and
  Markov forward ODE form from `freeEvolODE` and `pairwiseBC`.
* `Papers.arxiv_2509_00830.transitionMatrixPos`,
  `Papers.arxiv_2509_00830.transitionMatrix_hasDerivAt_block`: position-vector extension of
  `transitionMatrix` and its general-$n$ cluster master equation.

## Source correspondence

* Section 3.1.2, Proposition 3.5 (`\label{443pm813}`, `\eqref{1148pm816}`,
  `Multispecies_totally_asymmetric_exclusion_process_with_long_range_swap.tex:1234-1375,1685-1709`):
  `clusterMasterRHS`, `clusterMasterRHS_eq_consecutive`, `prop_3_5_block_masterEq`,
  `prop_3_5_consecutive_masterEq`, `prop_3_5_masterEq`.
* Section 2.2 (`lines 445-564`): `clusterMasterRHS_eq_markovGenerator`, `transitionMatrixPos`,
  `transitionMatrix_hasDerivAt_block`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_00830

open Matrix BigOperators Finset TauCeti.BraidGroup

/-! ### Maximal consecutive block starts and shifted ordered configurations -/

private theorem orderedPos_sub_ge' {n : ℕ} (X : OrderedPos n) {a b : Fin n} (hab : a ≤ b) :
    (b.1 : ℤ) - a.1 ≤ X.1 b - X.1 a := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b.1 = a.1 + d := ⟨b.1 - a.1, by omega⟩
  induction d generalizing b with
  | zero => have : b = a := Fin.ext (by omega); subst this; simp
  | succ d ih =>
    let b' : Fin n := ⟨a.1 + d, by omega⟩
    have h1 := ih (b := b') (Fin.mk_le_mk.mpr (Nat.le_add_right _ _)) rfl
    have h2 : X.1 b' < X.1 b := X.2 (Fin.mk_lt_mk.mpr (by omega))
    have hb' : (b'.1 : ℕ) = a.1 + d := rfl
    omega

/-- Leftmost index `s ≤ k` in the maximal consecutive particle cluster containing `k`. -/
def blockStart {n : ℕ} (X : OrderedPos n) (k : Fin n) : Fin n :=
  (Finset.univ.filter fun s : Fin n ↦ s ≤ k ∧ X.1 k - X.1 s = (k.1 : ℤ) - s.1).min'
    ⟨k, by simp⟩

theorem blockStart_def {n : ℕ} (X : OrderedPos n) (k : Fin n) :
    blockStart X k =
      (Finset.univ.filter fun s : Fin n ↦ s ≤ k ∧ X.1 k - X.1 s = (k.1 : ℤ) - s.1).min'
        ⟨k, by simp⟩ := by rfl

theorem blockStart_le {n : ℕ} (X : OrderedPos n) (k : Fin n) : blockStart X k ≤ k := by
  rw [blockStart_def]
  let S := Finset.univ.filter fun s : Fin n ↦ s ≤ k ∧ X.1 k - X.1 s = (k.1 : ℤ) - s.1
  exact (Finset.mem_filter.mp (Finset.min'_mem S ⟨k, by simp [S]⟩)).2.1

theorem blockStart_consec {n : ℕ} (X : OrderedPos n) (k : Fin n) :
    X.1 k - X.1 (blockStart X k) = (k.1 : ℤ) - (blockStart X k).1 := by
  rw [blockStart_def]
  let S := Finset.univ.filter fun s : Fin n ↦ s ≤ k ∧ X.1 k - X.1 s = (k.1 : ℤ) - s.1
  exact (Finset.mem_filter.mp (Finset.min'_mem S ⟨k, by simp [S]⟩)).2.2

theorem blockStart_consec_of_le {n : ℕ} (X : OrderedPos n) {k i : Fin n}
    (hsi : blockStart X k ≤ i) (hik : i ≤ k) :
    X.1 i - X.1 (blockStart X k) = (i.1 : ℤ) - (blockStart X k).1 := by
  have h1 := orderedPos_sub_ge' X hsi
  have h2 := orderedPos_sub_ge' X hik
  have h3 := blockStart_consec X k
  omega

theorem blockStart_isStart {n : ℕ} (X : OrderedPos n) (k : Fin n) :
    (blockStart X k).1 = 0 ∨
      ∃ h : 0 < (blockStart X k).1,
        X.1 ⟨(blockStart X k).1 - 1, by have := (blockStart X k).2; omega⟩ + 1 <
          X.1 (blockStart X k) := by
  by_cases h : 0 < (blockStart X k).1
  · right; refine ⟨h, ?_⟩
    let s' : Fin n := ⟨(blockStart X k).1 - 1, by have := (blockStart X k).2; omega⟩
    have hs'_lt : s' < blockStart X k := by
      change (blockStart X k).1 - 1 < (blockStart X k).1; omega
    have hnot : s' ∉ Finset.univ.filter
        (fun s : Fin n ↦ s ≤ k ∧ X.1 k - X.1 s = (k.1 : ℤ) - s.1) :=
      fun hm ↦ not_lt.mpr (Finset.min'_le _ s' hm) hs'_lt
    have hne : X.1 k - X.1 s' ≠ (k.1 : ℤ) - s'.1 := fun heq ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hs'_lt.le (blockStart_le X k), heq⟩)
    have hlt := X.2 hs'_lt
    have hcon := blockStart_consec X k
    dsimp [s'] at hlt hne ⊢
    omega
  · left; omega

/-- Ordered position configuration obtained by shifting the consecutive cluster
`blockStart X k .. k` left by one site. -/
def blockShiftPos {n : ℕ} (X : OrderedPos n) (k : Fin n) : OrderedPos n :=
  ⟨blockShiftLeft X.1 (blockStart X k).1 k.1, by
    intro a b hab; simp only [blockShiftLeft_apply]
    split_ifs with ha hb hb
    · have := X.2 hab; omega
    · have := X.2 hab; omega
    · have hsa : a < blockStart X k := by
        by_contra hle; push Not at hle; exact ha ⟨hle, le_trans hab.le hb.2⟩
      rcases blockStart_isStart X k with hz | ⟨hpos, hgap⟩
      · have : a.1 < (blockStart X k).1 := hsa; omega
      · let s' : Fin n := ⟨(blockStart X k).1 - 1, by have := (blockStart X k).2; omega⟩
        have hale : a ≤ s' := by
          change a.1 ≤ (blockStart X k).1 - 1; have : a.1 < (blockStart X k).1 := hsa; omega
        have h1 : X.1 a ≤ X.1 s' := X.2.monotone hale
        have h2 : X.1 (blockStart X k) ≤ X.1 b := X.2.monotone hb.1
        have hgap' : X.1 s' + 1 < X.1 (blockStart X k) := hgap
        omega
    · exact X.2 hab⟩

@[simp]
theorem blockShiftPos_apply {n : ℕ} (X : OrderedPos n) (k i : Fin n) :
    (blockShiftPos X k).1 i =
      if (blockStart X k).1 ≤ i.1 ∧ i.1 ≤ k.1 then X.1 i - 1 else X.1 i := by
  simp only [blockShiftPos, blockShiftLeft_apply]

theorem blockEnd_blockShiftPos {n : ℕ} (X : OrderedPos n) (k : Fin n) :
    blockEnd (blockShiftPos X k) (blockStart X k) = k := by
  let s := blockStart X k
  have hsk : s ≤ k := blockStart_le X k
  have hcon_k : (blockShiftPos X k).1 k - (blockShiftPos X k).1 s = (k.1 : ℤ) - s.1 := by
    rw [blockShiftPos_apply, ite_eq_left_iff.mpr fun hn ↦ absurd ⟨Fin.le_def.mp hsk, le_rfl⟩ hn,
      blockShiftPos_apply, ite_eq_left_iff.mpr fun hn ↦ absurd ⟨le_rfl, Fin.le_def.mp hsk⟩ hn]
    have hcon := blockStart_consec X k
    change X.1 k - 1 - (X.1 s - 1) = (k.1 : ℤ) - s.1
    change X.1 k - X.1 s = (k.1 : ℤ) - s.1 at hcon
    omega
  have hle : k ≤ blockEnd (blockShiftPos X k) s := by
    rw [blockEnd_def]
    exact Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk, hcon_k⟩)
  refine le_antisymm ?_ hle
  by_contra hgt; push Not at hgt
  set r := blockEnd (blockShiftPos X k) s
  have hcon_r : (blockShiftPos X k).1 r - (blockShiftPos X k).1 s = (r.1 : ℤ) - s.1 :=
    blockEnd_consec (blockShiftPos X k) s
  have hrout : ¬ ((blockStart X k).1 ≤ r.1 ∧ r.1 ≤ k.1) :=
    fun ⟨_, hrk⟩ ↦ not_le.mpr hgt hrk
  have hs_in : (blockStart X k).1 ≤ s.1 ∧ s.1 ≤ k.1 := ⟨le_rfl, hsk⟩
  rw [blockShiftPos_apply, ite_eq_right_iff.mpr fun hp ↦ absurd hp hrout,
    blockShiftPos_apply, ite_eq_left_iff.mpr fun hn ↦ absurd hs_in hn] at hcon_r
  have hr_ge : (r.1 : ℤ) - k.1 ≤ X.1 r - X.1 k := orderedPos_sub_ge' X hgt.le
  have hcon := blockStart_consec X k
  change X.1 k - X.1 s = (k.1 : ℤ) - s.1 at hcon
  omega

theorem mem_blockEnd_iff_blockStart {n : ℕ} (X : OrderedPos n) (m j : Fin n) :
    (m < j ∧ j ≤ blockEnd X m) ↔ (blockStart X j ≤ m ∧ m < j) := by
  constructor
  · rintro ⟨hmj, hjr⟩
    have hc := blockEnd_consec_of_le X hmj.le hjr
    refine ⟨?_, hmj⟩
    rw [blockStart_def]
    exact Finset.min'_le _ m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmj.le, hc⟩)
  · rintro ⟨hsm, hmj⟩
    have hc1 := blockStart_consec_of_le X hsm hmj.le
    have hc2 := blockStart_consec X j
    refine ⟨hmj, ?_⟩
    rw [blockEnd_def]
    exact Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmj.le, by omega⟩)

/-! ### General-$n$ cluster master equation and Markov generator bridge -/

/-- General-$n$ algebraic master operator for an arbitrary ordered configuration `X : OrderedPos n`:
collects cluster-shifted forward jumps and within-cluster long-range swaps over every maximal
consecutive cluster ending at `k : Fin n`. -/
noncomputable def clusterMasterRHS {n N : ℕ}
    (G : OrderedPos n → ℝ → Matrix (Word n N) (Word n N) ℂ)
    (X : OrderedPos n) (t : ℝ) : Matrix (Word n N) (Word n N) ℂ :=
  (∑ k : Fin n,
      descProd (matBNat n N ℂ) ((blockStart X k).1 + 1) k.1 * G (blockShiftPos X k) t) +
    (∑ k : Fin n,
      (∑ i ∈ Finset.Icc ((blockStart X k).1 + 1) k.1, matMSwap n N ℂ i (k.1 + 1)) * G X t) -
    (n : ℂ) • G X t

theorem clusterMasterRHS_def {n N : ℕ}
    (G : OrderedPos n → ℝ → Matrix (Word n N) (Word n N) ℂ)
    (X : OrderedPos n) (t : ℝ) :
    clusterMasterRHS G X t =
      (∑ k : Fin n,
          descProd (matBNat n N ℂ) ((blockStart X k).1 + 1) k.1 * G (blockShiftPos X k) t) +
        (∑ k : Fin n,
          (∑ i ∈ Finset.Icc ((blockStart X k).1 + 1) k.1, matMSwap n N ℂ i (k.1 + 1)) * G X t) -
        (n : ℂ) • G X t := by rfl

private theorem blockStart_eq_zero_of_consec {n : ℕ} {X : OrderedPos n} {x : ℤ}
    (hX : ∀ m : Fin n, X.1 m = x + m.1) (k : Fin n) :
    blockStart X k = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2⟩ := by
  refine le_antisymm ?_ (Fin.le_def.mpr (Nat.zero_le _))
  rw [blockStart_def]
  let z0 : Fin n := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2⟩
  exact Finset.min'_le _ z0
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (Nat.zero_le _), by simp [z0, hX]⟩)

/-- Specialization of `clusterMasterRHS` to the fully consecutive configuration
`X = (x, x + 1, ..., x + n - 1)`, recovering the exact matrix coefficients
$\mathbf{M}_i$ and $\mathbf{M}_0$ of `\eqref{1148pm816}`. -/
theorem clusterMasterRHS_eq_consecutive {n N : ℕ}
    (U : PosVec n → ℝ → Matrix (Word n N) (Word n N) ℂ)
    (X : OrderedPos n) (x : ℤ) (hX : ∀ m : Fin n, X.1 m = x + m.1) (t : ℝ) :
    clusterMasterRHS (fun Z s ↦ U Z.1 s) X t =
      (∑ k : Fin n, matMForward n N ℂ (k.1 + 1) * U (blockShiftLeft X.1 0 k.1) t) +
        matMZero n N ℂ * U X.1 t - (n : ℂ) • U X.1 t := by
  have h1 : ∑ k : Fin n,
      descProd (matBNat n N ℂ) ((blockStart X k).1 + 1) k.1 * U (blockShiftPos X k).1 t =
      ∑ k : Fin n, matMForward n N ℂ (k.1 + 1) * U (blockShiftLeft X.1 0 k.1) t := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hb0 : (blockStart X k).1 = 0 := congrArg Fin.val (blockStart_eq_zero_of_consec hX k)
    have hshift : (blockShiftPos X k).1 = blockShiftLeft X.1 0 k.1 := by
      funext i; simp only [blockShiftPos_apply, blockShiftLeft_apply, hb0]
    rw [hb0, zero_add, matMForward_def, Nat.add_sub_cancel, hshift]
  have hswap : (∑ k : Fin n,
      (∑ i ∈ Finset.Icc ((blockStart X k).1 + 1) k.1, matMSwap n N ℂ i (k.1 + 1)) * U X.1 t) =
      matMZero n N ℂ * U X.1 t := by
    rw [← Finset.sum_mul]
    congr 1
    have hcongr : ∑ k : Fin n, ∑ i ∈ Finset.Icc ((blockStart X k).1 + 1) k.1,
        matMSwap n N ℂ i (k.1 + 1) =
        ∑ k : Fin n, ∑ i ∈ Finset.Icc 1 k.1, matMSwap n N ℂ i (k.1 + 1) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [congrArg Fin.val (blockStart_eq_zero_of_consec hX k)]
    rw [hcongr, matMZero_def, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      ∑ i ∈ Finset.Icc 1 k, matMSwap n N ℂ i (k + 1))]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    let S₁ := (Finset.range n).sigma fun k ↦ Finset.Icc 1 k
    let S₂ := (Finset.Icc 1 (n - 1)).sigma fun i ↦ Finset.Icc (i + 1) n
    refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1 + 1⟩) (fun q ↦ ⟨q.2 - 1, q.1⟩)
      (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ rfl)
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.2.1, by omega⟩, by omega, by omega⟩
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq ⊢
      exact ⟨by omega, hq.1.1, by omega⟩
    · exact rfl
    · simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
  rw [clusterMasterRHS_def, h1, hswap]

private theorem descProd_matBNat_apply {n N : ℕ} (R : Type*) [Semiring R] {s k : Fin n}
    (hsk : s ≤ k) (π μ : Word n N) :
    descProd (matBNat n N R) (s.1 + 1) k.1 π μ =
      if (∀ p : Fin n, s.1 + 1 ≤ p.1 → p.1 ≤ k.1 → μ s ≤ μ p) ∧ π = rotLeft μ s.1 k.1 then
        1
      else 0 := by
  have hvec : descProd (matBNat n N R) (s.1 + 1) k.1 π μ =
      (descProd (matBNat n N R) (s.1 + 1) k.1 *ᵥ ket R μ) π := by
    simp [Matrix.mulVec, dotProduct, ket_apply]
  rw [hvec]
  rcases eq_or_lt_of_le hsk with rfl | hlt
  · rw [descProd_eq_one_of_lt (matBNat n N R) (Nat.lt_succ_self s.1), Matrix.one_mulVec]
    have hrot : rotLeft μ s.1 s.1 = μ := by
      funext q; rw [rotLeft_def]; split_ifs with h1 h2
      · omega
      · exact congrArg μ (Fin.ext h2.1.symm)
      · rfl
    rw [hrot]; simp only [ket_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ⟨fun p hp1 hp2 ↦ by omega, h1⟩ h2
    · exact absurd h2.2 h1
    · rfl
  · rw [descProd_matBNat_mulVec_ket R (by omega) hlt (by have := k.2; omega) μ]
    have hs : (⟨s.1 + 1 - 1, by have := s.2; omega⟩ : Fin n) = s := Fin.ext rfl
    rw [hs]; simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one]
    split_ifs with h1 h2 h2
    · rw [h2.2]; simp [ket_apply]
    · simp only [ket_apply]
      split_ifs with hπ
      · exact absurd ⟨h1, hπ⟩ h2
      · rfl
    · exact absurd h2.1 h1
    · rfl

private theorem matMSwap_apply_eq {n N : ℕ} (R : Type*) [Semiring R] {m k : Fin n} (hmk : m < k)
    (π μ : Word n N) :
    matMSwap n N R (m.1 + 1) (k.1 + 1) π μ =
      if μ k < μ m ∧ (∀ p : Fin n, m < p → p < k → μ m ≤ μ p) ∧ π = μ ∘ Equiv.swap m k then
        1
      else 0 := by
  have hvec : matMSwap n N R (m.1 + 1) (k.1 + 1) π μ =
      (matMSwap n N R (m.1 + 1) (k.1 + 1) *ᵥ ket R μ) π := by
    simp [Matrix.mulVec, dotProduct, ket_apply]
  rw [hvec, matMSwap_mulVec_ket R (by omega) (Nat.succ_lt_succ hmk) (by have := k.2; omega) μ]
  have hm : (⟨m.1 + 1 - 1, by have := m.2; omega⟩ : Fin n) = m := Fin.ext rfl
  have hk : (⟨k.1 + 1 - 1, by have := k.2; omega⟩ : Fin n) = k := Fin.ext rfl
  rw [hm, hk]
  split_ifs with h1 h2 h2
  · rw [h2.2.2]; simp [ket_apply]
  · simp only [ket_apply]
    split_ifs with hπ
    · exact absurd ⟨h1.1, h1.2, hπ⟩ h2
    · rfl
  · exact absurd ⟨h2.1, h2.2.1⟩ h1
  · rfl

private theorem none_jumpStep_iff {n N : ℕ} (X : OrderedPos n) (π : Word n N)
    (X' : OrderedPos n) (μ : Word n N) (m : Fin n) :
    (nearestWeakerIdx (X', μ) m = none ∧ jumpStep (X', μ) m = (X, π)) ↔
      ∃ k : Fin n, m = blockStart X k ∧ X' = blockShiftPos X k ∧
        (∀ p : Fin n, m.1 + 1 ≤ p.1 → p.1 ≤ k.1 → μ m ≤ μ p) ∧
        π = rotLeft μ m.1 k.1 := by
  constructor
  · rintro ⟨hnw, hj⟩
    set k := blockEnd X' m
    have hmk : m ≤ k := le_blockEnd X' m
    have hpos : ∀ a : Fin n,
        X.1 a = if m ≤ a ∧ a ≤ k then X'.1 a + 1 else X'.1 a := fun a ↦ by
      have ha := congrFun (congrArg (fun c : Config n N ↦ c.1.1) hj) a
      rw [jumpStep_of_none_pos hnw] at ha; exact ha.symm
    have hk_eq : X.1 k = X'.1 k + 1 := by
      rw [hpos k, ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hmk, le_rfl⟩ hn]
    have hm_eq : X.1 m = X'.1 m + 1 := by
      rw [hpos m, ite_eq_left_iff.mpr fun hn ↦ absurd ⟨le_rfl, hmk⟩ hn]
    have hconX : X.1 k - X.1 m = (k.1 : ℤ) - m.1 := by
      have hcon' : X'.1 k - X'.1 m = (k.1 : ℤ) - m.1 := blockEnd_consec X' m
      omega
    have hm_start : m = blockStart X k := by
      refine le_antisymm ?_ ?_
      · by_contra hgt; push Not at hgt
        set s := blockStart X k
        have hsm : s < m := hgt
        have hm_pos : 0 < m.1 := lt_of_le_of_lt (Nat.zero_le _) hsm
        let m1 : Fin n := ⟨m.1 - 1, by have := m.2; omega⟩
        have hsm1 : s ≤ m1 := by change s.1 ≤ m.1 - 1; have : s.1 < m.1 := hsm; omega
        have hm1k : m1 ≤ k := le_trans (show m1 ≤ m by change m.1 - 1 ≤ m.1; omega) hmk
        have hcs1 := blockStart_consec_of_le X hsm1 hm1k
        have hcs2 := blockStart_consec_of_le X hsm.le hmk
        have hm1_out : ¬ (m ≤ m1 ∧ m1 ≤ k) := fun ⟨h, _⟩ ↦ by change m.1 ≤ m.1 - 1 at h; omega
        have hx1 : X.1 m1 = X'.1 m1 := by
          rw [hpos m1, ite_eq_right_iff.mpr fun hp ↦ absurd hp hm1_out]
        have hlt := X'.2 (show m1 < m by change m.1 - 1 < m.1; omega)
        have hm1_val : (m1.1 : ℤ) = (m.1 : ℤ) - 1 := by dsimp [m1]; omega
        omega
      · rw [blockStart_def]
        exact Finset.min'_le _ m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk, hconX⟩)
    have hX'eq : X' = blockShiftPos X k := by
      apply Subtype.ext; funext a
      have ha := hpos a; simp only [blockShiftPos_apply, ← hm_start]
      split_ifs with h1 <;> omega
    have hall : ∀ p : Fin n, m.1 + 1 ≤ p.1 → p.1 ≤ k.1 → μ m ≤ μ p := fun p hp1 hp2 ↦
      (nearestWeakerIdx_eq_none_iff (X', μ) m).mp hnw p
        (show m < p by change m.1 < p.1; omega) (show p ≤ k by change p.1 ≤ k.1; exact hp2)
    have hπ : π = rotLeft μ m.1 k.1 := by
      funext a
      have ha := congrFun (congrArg Prod.snd hj) a
      dsimp at ha
      rw [jumpStep_of_none_word hnw] at ha; rw [← ha, rotLeft_def]
      dsimp only [k]
      by_cases ha1 : m ≤ a ∧ a < blockEnd X' m
      · have han : a.1 + 1 < n := lt_of_le_of_lt ha1.2 (blockEnd X' m).2
        rw [dite_eq_left ha1, dite_eq_left ⟨ha1.1, ha1.2, han⟩]
      · have hcond1 : ¬ (m.1 ≤ a.1 ∧ a.1 < (blockEnd X' m).1 ∧ a.1 + 1 < n) :=
          fun ⟨h1, h2, _⟩ ↦ ha1 ⟨h1, h2⟩
        rw [dite_eq_right ha1, dite_eq_right hcond1]
        by_cases ha2 : a = blockEnd X' m
        · rw [ite_eq_left_iff.mpr fun hn ↦ absurd ha2 hn,
            dite_eq_left ⟨congrArg Fin.val ha2, m.2⟩]
        · have hcond2 : ¬ (a.1 = (blockEnd X' m).1 ∧ m.1 < n) :=
            fun ⟨h, _⟩ ↦ ha2 (Fin.ext h)
          rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp ha2, dite_eq_right hcond2]
    exact ⟨k, hm_start, hX'eq, hall, hπ⟩
  · rintro ⟨k, rfl, rfl, hall, rfl⟩
    have hbe : blockEnd (blockShiftPos X k) (blockStart X k) = k := blockEnd_blockShiftPos X k
    have hnw : nearestWeakerIdx (blockShiftPos X k, μ) (blockStart X k) = none := by
      rw [nearestWeakerIdx_eq_none_iff]; intro j h1 h2
      rw [hbe] at h2
      exact hall j (Nat.succ_le_of_lt h1) h2
    refine ⟨hnw, Prod.ext ?_ ?_⟩
    · apply Subtype.ext; funext a
      rw [jumpStep_of_none_pos hnw, hbe, blockShiftPos_apply]
      dsimp only; split_ifs <;> omega
    · funext a
      simp only [jumpStep_of_none_word hnw, hbe]
      rw [rotLeft_def]
      by_cases ha1 : blockStart X k ≤ a ∧ a < k
      · have han : a.1 + 1 < n := by have := k.2; have : a.1 < k.1 := ha1.2; omega
        rw [dite_eq_left ha1, dite_eq_left ⟨ha1.1, ha1.2, han⟩]
      · have hcond1 : ¬ ((blockStart X k).1 ≤ a.1 ∧ a.1 < k.1 ∧ a.1 + 1 < n) :=
          fun ⟨h1, h2, _⟩ ↦ ha1 ⟨h1, h2⟩
        rw [dite_eq_right ha1, dite_eq_right hcond1]
        by_cases ha2 : a = k
        · rw [ite_eq_left_iff.mpr fun hn ↦ absurd ha2 hn,
            dite_eq_left ⟨congrArg Fin.val ha2, (blockStart X k).2⟩]
        · have hcond2 : ¬ (a.1 = k.1 ∧ (blockStart X k).1 < n) := fun ⟨h, _⟩ ↦ ha2 (Fin.ext h)
          rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp ha2, dite_eq_right hcond2]

private theorem some_jumpStep_iff {n N : ℕ} (X : OrderedPos n) (π : Word n N)
    (X' : OrderedPos n) (μ : Word n N) (m k : Fin n) :
    (nearestWeakerIdx (X', μ) m = some k ∧ jumpStep (X', μ) m = (X, π)) ↔
      (X' = X ∧ blockStart X k ≤ m ∧ m < k ∧ μ k < μ m ∧
        (∀ p : Fin n, m < p → p < k → μ m ≤ μ p) ∧ π = μ ∘ Equiv.swap m k) := by
  constructor
  · rintro ⟨hs, hj⟩
    rw [jumpStep_of_some hs, Prod.mk.injEq] at hj
    dsimp only at hj
    rcases hj with ⟨hXeq, rfl⟩
    rw [hXeq] at hs
    rcases (nearestWeakerIdx_eq_some_iff (X, μ) m k).mp hs with ⟨hmk, hkr, hsp, hall⟩
    obtain ⟨hsm, _⟩ := (mem_blockEnd_iff_blockStart X m k).mp ⟨hmk, hkr⟩
    exact ⟨hXeq, hsm, hmk, hsp, hall, rfl⟩
  · rintro ⟨hXeq, hsm, hmk, hsp, hall, rfl⟩
    obtain ⟨_, hkr⟩ := (mem_blockEnd_iff_blockStart X m k).mpr ⟨hsm, hmk⟩
    have hs : nearestWeakerIdx (X, μ) m = some k :=
      (nearestWeakerIdx_eq_some_iff (X, μ) m k).mpr ⟨hmk, hkr, hsp, hall⟩
    rw [hXeq]
    exact ⟨hs, jumpStep_of_some hs⟩

private theorem sum_none_jumpStep_eq {n N : ℕ}
    (G : OrderedPos n → ℝ → Matrix (Word n N) (Word n N) ℂ)
    (X : OrderedPos n) (t : ℝ) (π ν : Word n N) :
    (∑ c' ∈ predFinset (X, π), ∑ m : Fin n,
        if nearestWeakerIdx c' m = none ∧ jumpStep c' m = (X, π) then G c'.1 t c'.2 ν else 0) =
      (∑ k : Fin n,
        descProd (matBNat n N ℂ) ((blockStart X k).1 + 1) k.1 * G (blockShiftPos X k) t) π ν := by
  let S₁ := (predFinset (X, π) ×ˢ (Finset.univ : Finset (Fin n))).filter
    fun p : Config n N × Fin n ↦ nearestWeakerIdx p.1 p.2 = none ∧ jumpStep p.1 p.2 = (X, π)
  let S₂ := (Finset.univ : Finset (Fin n × Word n N)).filter
    fun q : Fin n × Word n N ↦
      (∀ p : Fin n, (blockStart X q.1).1 + 1 ≤ p.1 → p.1 ≤ q.1.1 →
        q.2 (blockStart X q.1) ≤ q.2 p) ∧ π = rotLeft q.2 (blockStart X q.1).1 q.1.1
  have hLHS : (∑ c' ∈ predFinset (X, π), ∑ m : Fin n,
      if nearestWeakerIdx c' m = none ∧ jumpStep c' m = (X, π) then G c'.1 t c'.2 ν else 0) =
      ∑ p ∈ S₁, G p.1.1 t p.1.2 ν := by
    rw [← Finset.sum_product']
    simp [S₁, Finset.sum_filter]
  have hRHS : (∑ k : Fin n,
      descProd (matBNat n N ℂ) ((blockStart X k).1 + 1) k.1 * G (blockShiftPos X k) t) π ν =
      ∑ q ∈ S₂, G (blockShiftPos X q.1) t q.2 ν := by
    simp only [Matrix.sum_apply, Matrix.mul_apply]
    have hcongr : ∀ k : Fin n,
        (∑ μ : Word n N,
          descProd (matBNat n N ℂ) ((blockStart X k).1 + 1) k.1 π μ *
            G (blockShiftPos X k) t μ ν) =
        ∑ μ : Word n N,
          if (∀ p : Fin n, (blockStart X k).1 + 1 ≤ p.1 → p.1 ≤ k.1 →
              μ (blockStart X k) ≤ μ p) ∧ π = rotLeft μ (blockStart X k).1 k.1 then
            G (blockShiftPos X k) t μ ν else 0 := fun k ↦
      Finset.sum_congr rfl fun μ _ ↦ by
        rw [descProd_matBNat_apply ℂ (blockStart_le X k) π μ]
        split_ifs <;> simp
    simp_rw [hcongr]
    rw [← Fintype.sum_prod_type']
    simp [S₂, Finset.sum_filter]
  rw [hLHS, hRHS]
  refine Finset.sum_nbij' (fun p ↦ (blockEnd p.1.1 p.2, p.1.2))
    (fun q ↦ ((blockShiftPos X q.1, q.2), blockStart X q.1))
    (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
  · simp only [S₁, S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      true_and] at hp ⊢
    obtain ⟨k, hm, hX', hall, hπ⟩ := (none_jumpStep_iff X π p.1.1 p.1.2 p.2).mp hp.2
    have hkeq : blockEnd p.1.1 p.2 = k := by rw [hX', hm]; exact blockEnd_blockShiftPos X k
    rw [hkeq, ← hm]; exact ⟨hall, hπ⟩
  · simp only [S₁, S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      true_and] at hq ⊢
    have hboth := (none_jumpStep_iff X π (blockShiftPos X q.1) q.2 (blockStart X q.1)).mpr
      ⟨q.1, rfl, rfl, hq.1, hq.2⟩
    exact ⟨mem_predFinset_of_jumpStep hboth.2, hboth⟩
  · simp only [S₁, Finset.mem_filter] at hp
    obtain ⟨k, hm, hX', _, _⟩ := (none_jumpStep_iff X π p.1.1 p.1.2 p.2).mp hp.2
    have hkeq : blockEnd p.1.1 p.2 = k := by rw [hX', hm]; exact blockEnd_blockShiftPos X k
    rw [hkeq]
    exact Prod.ext (Prod.ext hX'.symm rfl) hm.symm
  · simp only [S₂, Finset.mem_filter] at hq
    exact Prod.ext (blockEnd_blockShiftPos X q.1) rfl
  · simp only [S₁, Finset.mem_filter] at hp
    obtain ⟨k, hm, hX', _, _⟩ := (none_jumpStep_iff X π p.1.1 p.1.2 p.2).mp hp.2
    have hkeq : blockEnd p.1.1 p.2 = k := by rw [hX', hm]; exact blockEnd_blockShiftPos X k
    rw [hkeq, hX']

private theorem sum_some_jumpStep_eq {n N : ℕ}
    (G : OrderedPos n → ℝ → Matrix (Word n N) (Word n N) ℂ)
    (X : OrderedPos n) (t : ℝ) (π ν : Word n N) :
    (∑ c' ∈ predFinset (X, π), ∑ m : Fin n,
        if (nearestWeakerIdx c' m).isSome ∧ jumpStep c' m = (X, π) then G c'.1 t c'.2 ν else 0) =
      (∑ k : Fin n,
        (∑ i ∈ Finset.Icc ((blockStart X k).1 + 1) k.1, matMSwap n N ℂ i (k.1 + 1)) * G X t)
        π ν := by
  classical
  let T₁ := (predFinset (X, π) ×ˢ (Finset.univ : Finset (Fin n))).filter
    fun p : Config n N × Fin n ↦ (nearestWeakerIdx p.1 p.2).isSome ∧ jumpStep p.1 p.2 = (X, π)
  let T₂ := (Finset.univ : Finset (Fin n × Fin n × Word n N)).filter
    fun q : Fin n × Fin n × Word n N ↦
      blockStart X q.1 ≤ q.2.1 ∧ q.2.1 < q.1 ∧ q.2.2 q.1 < q.2.2 q.2.1 ∧
        (∀ r : Fin n, q.2.1 < r → r < q.1 → q.2.2 q.2.1 ≤ q.2.2 r) ∧
        π = q.2.2 ∘ Equiv.swap q.2.1 q.1
  have hLHS : (∑ c' ∈ predFinset (X, π), ∑ m : Fin n,
      if (nearestWeakerIdx c' m).isSome ∧ jumpStep c' m = (X, π) then G c'.1 t c'.2 ν else 0) =
      ∑ p ∈ T₁, G p.1.1 t p.1.2 ν := by
    rw [← Finset.sum_product']
    simp [T₁, Finset.sum_filter]
  have hRHS : (∑ k : Fin n,
      (∑ i ∈ Finset.Icc ((blockStart X k).1 + 1) k.1, matMSwap n N ℂ i (k.1 + 1)) * G X t) π ν =
      ∑ q ∈ T₂, G X t q.2.2 ν := by
    simp only [Matrix.sum_apply, Matrix.sum_mul, Matrix.mul_apply]
    have hinner : ∀ k : Fin n,
        (∑ i ∈ Finset.Icc ((blockStart X k).1 + 1) k.1,
          ∑ μ : Word n N, matMSwap n N ℂ i (k.1 + 1) π μ * G X t μ ν) =
        ∑ m ∈ (Finset.univ : Finset (Fin n)).filter (fun m ↦ blockStart X k ≤ m ∧ m < k),
          ∑ μ : Word n N,
            if μ k < μ m ∧ (∀ r : Fin n, m < r → r < k → μ m ≤ μ r) ∧
                π = μ ∘ Equiv.swap m k then
              G X t μ ν else 0 := fun k ↦ by
      refine Finset.sum_nbij'
        (fun i ↦ if hi : i ≤ k.1 then ⟨i - 1, lt_of_le_of_lt ((Nat.sub_le i 1).trans hi) k.2⟩
          else k)
        (fun m ↦ m.1 + 1)
        (fun i hi ↦ ?_) (fun m hm ↦ ?_) (fun i hi ↦ ?_) (fun m hm ↦ ?_) (fun i hi ↦ ?_)
      · simp only [Finset.mem_Icc] at hi
        rw [dite_eq_left hi.2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by change (blockStart X k).1 ≤ i - 1; omega, by change i - 1 < k.1; omega⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact Finset.mem_Icc.mpr ⟨by have : (blockStart X k).1 ≤ m.1 := hm.1; omega,
          by have : m.1 < k.1 := hm.2; omega⟩
      · simp only [Finset.mem_Icc] at hi
        rw [dite_eq_left hi.2]; dsimp; omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        have hmk' : m.1 + 1 ≤ k.1 := hm.2
        rw [dite_eq_left hmk']; ext; dsimp
      · simp only [Finset.mem_Icc] at hi
        rw [dite_eq_left hi.2]
        let m : Fin n := ⟨i - 1, lt_of_le_of_lt ((Nat.sub_le i 1).trans hi.2) k.2⟩
        have hmk : m < k := by change i - 1 < k.1; omega
        have hieq : i = m.1 + 1 := by dsimp [m]; omega
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        conv_lhs => rw [hieq, matMSwap_apply_eq ℂ hmk π μ]
        split_ifs <;> simp
    have hinner' : ∀ k : Fin n,
        (∑ i ∈ Finset.Icc ((blockStart X k).1 + 1) k.1,
          ∑ μ : Word n N, matMSwap n N ℂ i (k.1 + 1) π μ * G X t μ ν) =
        ∑ m : Fin n, ∑ μ : Word n N,
          if blockStart X k ≤ m ∧ m < k ∧ μ k < μ m ∧
              (∀ r : Fin n, m < r → r < k → μ m ≤ μ r) ∧ π = μ ∘ Equiv.swap m k then
            G X t μ ν else 0 := fun k ↦ by
      rw [hinner k, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hmk
      · refine Finset.sum_congr rfl fun μ _ ↦ ?_
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd ⟨hmk.1, hmk.2, h1⟩ h2
        · exact absurd h2.2.2 h1
        · rfl
      · symm; refine Finset.sum_eq_zero fun μ _ ↦ ite_eq_right_iff.mpr fun h ↦
          False.elim (hmk ⟨h.1, h.2.1⟩)
    simp_rw [hinner']
    simp_rw [← Fintype.sum_prod_type']
    simp [T₂, Finset.sum_filter]
  rw [hLHS, hRHS]
  have hget : ∀ (p : Config n N × Fin n), p ∈ T₁ →
      ∃ k : Fin n, nearestWeakerIdx p.1 p.2 = some k := fun p hp ↦ by
    have hs := ((Finset.mem_filter.mp hp).2).1
    cases h : nearestWeakerIdx p.1 p.2
    · simp [h] at hs
    · exact ⟨_, rfl⟩
  let f : Config n N × Fin n → Fin n × Fin n × Word n N := fun p ↦
    match nearestWeakerIdx p.1 p.2 with
    | some k => (k, p.2, p.1.2)
    | none => (p.2, p.2, p.1.2)
  refine Finset.sum_nbij' f (fun q ↦ ((X, q.2.2), q.2.1))
    (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨k, hk⟩ := hget p hp
    have hj := ((Finset.mem_filter.mp hp).2).2
    obtain ⟨rfl, hsm, hmk, hsp, hall, hπ⟩ :=
      (some_jumpStep_iff X π p.1.1 p.1.2 p.2 k).mp ⟨hk, hj⟩
    simp only [f, hk, T₂, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hsm, hmk, hsp, hall, hπ⟩
  · simp only [T₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hboth := (some_jumpStep_iff X π X q.2.2 q.2.1 q.1).mpr
      ⟨rfl, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_predFinset_of_jumpStep hboth.2, Finset.mem_univ _⟩, ?_, hboth.2⟩
    simp [hboth.1]
  · obtain ⟨k, hk⟩ := hget p hp
    have hj := ((Finset.mem_filter.mp hp).2).2
    obtain ⟨hX', _, _, _, _, _⟩ := (some_jumpStep_iff X π p.1.1 p.1.2 p.2 k).mp ⟨hk, hj⟩
    dsimp only [f]; rw [hk]
    exact Prod.ext (Prod.ext hX'.symm rfl) rfl
  · simp only [T₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hs := ((some_jumpStep_iff X π X q.2.2 q.2.1 q.1).mpr
      ⟨rfl, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2⟩).1
    dsimp only [f]; rw [hs]
  · obtain ⟨k, hk⟩ := hget p hp
    have hj := ((Finset.mem_filter.mp hp).2).2
    obtain ⟨hX', _, _, _, _, _⟩ := (some_jumpStep_iff X π p.1.1 p.1.2 p.2 k).mp ⟨hk, hj⟩
    dsimp only [f]; rw [hk, hX']

/-- Exact equivalence between the general-$n$ algebraic cluster operator `clusterMasterRHS` and the
Markov forward master generator built from `jumpRate` and `predFinset` in `MarkovProcess`. -/
theorem clusterMasterRHS_eq_markovGenerator {n N : ℕ}
    (G : OrderedPos n → ℝ → Matrix (Word n N) (Word n N) ℂ)
    (X : OrderedPos n) (t : ℝ) (π ν : Word n N) :
    clusterMasterRHS G X t π ν =
      (∑ c' ∈ predFinset (X, π),
        (jumpRate c' (X, π) : ℂ) * G c'.1 t c'.2 ν) - (n : ℂ) * G X t π ν := by
  rw [clusterMasterRHS_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [← sum_none_jumpStep_eq G X t π ν, ← sum_some_jumpStep_eq G X t π ν, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  have hjr : (jumpRate c' (X, π) : ℂ) =
      ∑ m : Fin n, if jumpStep c' m = (X, π) then (1 : ℂ) else 0 := by
    rw [jumpRate_eq_card_filter, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> simp
  rw [hjr, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hj : jumpStep c' m = (X, π) <;> cases hnw : nearestWeakerIdx c' m <;> simp [hj]

/-! ### Proposition 3.5: general-$n$ two-particle reducibility -/

/-- Cluster reduction step for Proposition 3.5: assuming `pairwiseBC U`, the
free-evolution operator at any ordered configuration `X : OrderedPos n` collapses to
`clusterMasterRHS`. -/
theorem prop_3_5_cluster_step {n N : ℕ}
    (U : PosVec n → ℝ → Matrix (Word n N) (Word n N) ℂ)
    (hbc : pairwiseBC U) (X : OrderedPos n) (t : ℝ) :
    (∑ k : Fin n, U (shiftLeftAt X.1 k) t) - (n : ℂ) • U X.1 t =
      clusterMasterRHS (fun Z s ↦ U Z.1 s) X t := by
  rw [clusterMasterRHS_def]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases eq_or_lt_of_le (blockStart_le X k) with hsk | hsk
  · have hdesc : descProd (matBNat n N ℂ) ((blockStart X k).1 + 1) k.1 = 1 :=
      descProd_eq_one_of_lt (matBNat n N ℂ) (by rw [hsk]; exact Nat.lt_succ_self k.1)
    have hicc : Finset.Icc ((blockStart X k).1 + 1) k.1 = ∅ :=
      Finset.Icc_eq_empty (by rw [hsk]; omega)
    have hshift : (blockShiftPos X k).1 = shiftLeftAt X.1 k := by
      funext j; rw [blockShiftPos_apply, shiftLeftAt_def]
      by_cases hj : j = k
      · subst hj; simp [hsk]
      · have hne : j.1 ≠ k.1 := fun h ↦ hj (Fin.ext h)
        rw [Function.update_of_ne hj, ite_eq_right_iff.mpr fun h ↦ by rw [hsk] at h; omega]
    rw [hdesc, Matrix.one_mul, hshift, hicc, Finset.sum_empty, Matrix.zero_mul, add_zero]
  · set s := (blockStart X k).1
    set l := k.1 - s
    have hl : 1 ≤ l := by change (blockStart X k).1 < k.1 at hsk; omega
    have hsl : s + l < n := by have := k.2; change s + (k.1 - s) < n; omega
    have hk_eq : (⟨s + l, hsl⟩ : Fin n) = k := Fin.ext (by dsimp [s, l]; omega)
    have hsl_eq : s + l = k.1 := by dsimp [s, l]; omega
    have hcon : ∀ (m : ℕ) (hm : m ≤ l), X.1 ⟨s + m, by omega⟩ = X.1 (blockStart X k) + m := by
      intro m hm
      have hsi : blockStart X k ≤ ⟨s + m, by omega⟩ := by change s ≤ s + m; omega
      have hik : (⟨s + m, by omega⟩ : Fin n) ≤ k := by change s + m ≤ k.1; omega
      have hc := blockStart_consec_of_le X hsi hik
      dsimp at hc; omega
    have hred := lemma_3_11_shifted_cluster_bc U hbc hl hsl X.1 (X.1 (blockStart X k)) hcon t
    rw [hk_eq, hsl_eq] at hred
    refine hred.trans ?_
    have hpos : blockShiftLeft X.1 s k.1 = (blockShiftPos X k).1 :=
      funext fun j ↦ by simp [blockShiftPos_apply, blockShiftLeft_apply, s]
    rw [hpos]

/-- Proposition 3.5, cluster-matrix form: any solution of `freeEvolODE U` and
`pairwiseBC U` satisfies the general-$n$ cluster master equation for every ordered configuration
`X : OrderedPos n`. -/
theorem prop_3_5_block_masterEq {n N : ℕ}
    (U : PosVec n → ℝ → Matrix (Word n N) (Word n N) ℂ)
    (hfree : freeEvolODE U) (hbc : pairwiseBC U) (X : OrderedPos n) (t : ℝ) :
    HasMatrixDerivAt (fun s ↦ U X.1 s) (clusterMasterRHS (fun Z s ↦ U Z.1 s) X t) t :=
  ((freeEvolODE_iff U).mp hfree X.1 t).congr_deriv (prop_3_5_cluster_step U hbc X t)

/-- Proposition 3.5, `\eqref{1148pm816}` consecutive-cluster form: when
`X = (x, x + 1, ..., x + n - 1)`, `U` satisfies equation `\eqref{1148pm816}` with matrices
`matMForward` ($\mathbf{M}_i$) and `matMZero` ($\mathbf{M}_0$). -/
theorem prop_3_5_consecutive_masterEq {n N : ℕ}
    (U : PosVec n → ℝ → Matrix (Word n N) (Word n N) ℂ)
    (hfree : freeEvolODE U) (hbc : pairwiseBC U) (X : OrderedPos n) (x : ℤ)
    (hX : ∀ m : Fin n, X.1 m = x + m.1) (t : ℝ) :
    HasMatrixDerivAt (fun s ↦ U X.1 s)
      ((∑ k : Fin n, matMForward n N ℂ (k.1 + 1) * U (blockShiftLeft X.1 0 k.1) t) +
        matMZero n N ℂ * U X.1 t - (n : ℂ) • U X.1 t) t :=
  (prop_3_5_block_masterEq U hfree hbc X t).congr_deriv
    (clusterMasterRHS_eq_consecutive U X x hX t)

/-- Proposition 3.5, Markov forward ODE form: any solution of `freeEvolODE U`
and `pairwiseBC U` satisfies the exact forward master equation of `MarkovProcess` for every
ordered configuration `X : OrderedPos n`. -/
theorem prop_3_5_masterEq {n N : ℕ}
    (U : PosVec n → ℝ → Matrix (Word n N) (Word n N) ℂ)
    (hfree : freeEvolODE U) (hbc : pairwiseBC U) (X : OrderedPos n) (t : ℝ)
    (π ν : Word n N) :
    HasDerivAt (fun s ↦ U X.1 s π ν)
      ((∑ c' ∈ predFinset (X, π),
        (jumpRate c' (X, π) : ℂ) * U c'.1.1 t c'.2 ν) - (n : ℂ) * U X.1 t π ν) t := by
  have hd := (hasMatrixDerivAt_iff _ _ _).mp (prop_3_5_block_masterEq U hfree hbc X t) π ν
  rwa [clusterMasterRHS_eq_markovGenerator (fun Z s ↦ U Z.1 s) X t π ν] at hd

/-! ### General-$n$ cluster master equation for `transitionMatrix` -/

/-- Extension of `transitionMatrix` to `PosVec n` (supported on `StrictMono` position vectors). -/
noncomputable def transitionMatrixPos (n N : ℕ) (Y : OrderedPos n) (X : PosVec n) (t : ℝ) :
    Matrix (Word n N) (Word n N) ℂ := by
  classical
  exact if h : StrictMono X then transitionMatrix Y ⟨X, h⟩ t else 0

@[simp]
theorem transitionMatrixPos_of_strictMono {n N : ℕ} (Y : OrderedPos n) (X : OrderedPos n)
    (t : ℝ) : transitionMatrixPos n N Y X.1 t = transitionMatrix Y X t := by
  classical
  simp [transitionMatrixPos, X.2]

/-- The uniformized transition matrix `transitionMatrix Y` satisfies the general-$n$ algebraic
cluster master equation `clusterMasterRHS` for every `X : OrderedPos n`. -/
theorem transitionMatrix_hasDerivAt_block {n N : ℕ} (Y X : OrderedPos n) (t : ℝ) :
    HasMatrixDerivAt (fun s ↦ transitionMatrix (N := N) Y X s)
      (clusterMasterRHS (fun Z s ↦ transitionMatrix (N := N) Y Z s) X t) t := by
  rw [hasMatrixDerivAt_iff]; intro π ν
  rw [clusterMasterRHS_eq_markovGenerator (fun Z s ↦ transitionMatrix (N := N) Y Z s) X t π ν]
  exact hasDerivAt_transitionMatrix Y X t π ν

end Papers.arxiv_2509_00830
