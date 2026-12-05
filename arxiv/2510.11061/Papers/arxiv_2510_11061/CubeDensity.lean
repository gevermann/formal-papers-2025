module

public import Papers.arxiv_2510_11061.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Cube and Ball Asymptotic Density of Roughly Shift-Invariant Sets

Formalization under standard Lean axioms of Section 3 (Propositions 1–4 and Theorem 1) of
A. Dudko and S. Favorov, *A new description of uniformly spread discrete sets*
(`arXiv:2510.11061`, `PPF63.tex`, lines 164–169 and 199–317).

## Main declarations

- **Upper bounds on unit cubes, integer cubes, and expanded shells**:
  `Papers.arxiv_2510_11061.proposition_1`.
- **Uniform translation-stability of integer-cube counts**:
  `Papers.arxiv_2510_11061.proposition_2_explicit`, `Papers.arxiv_2510_11061.proposition_2`.
- **Lower bounds on sufficiently large cubes**:
  `Papers.arxiv_2510_11061.proposition_3`.
- **Uniform cube density and scaling**:
  `Papers.arxiv_2510_11061.proposition_4`, `Papers.arxiv_2510_11061.density`,
  `Papers.arxiv_2510_11061.density_pos`,
  `Papers.arxiv_2510_11061.tendstoUniformly_cube_density`,
  `Papers.arxiv_2510_11061.density_eq_of_tendsto_cube`,
  `Papers.arxiv_2510_11061.density_image_smul`.
- **Uniform Euclidean ball density**:
  `Papers.arxiv_2510_11061.tendstoUniformly_ball_density`,
  `Papers.arxiv_2510_11061.theorem_1`.

## Source correspondence

Corresponds to `PPF63.tex` (`arXiv:2510.11061`):
- Section 3, Proposition 1 (`\label{P1}`, `lines 212–226`):
  `Papers.arxiv_2510_11061.proposition_1`.
- Section 3, Proposition 2 (`\label{P2}`, `lines 235–248`):
  `Papers.arxiv_2510_11061.proposition_2_explicit`, `Papers.arxiv_2510_11061.proposition_2`.
- Section 3, Proposition 3 (`\label{P3}`, `lines 254–258`):
  `Papers.arxiv_2510_11061.proposition_3`.
- Section 3, Proposition 4 (`\label{P4}`, `lines 260–293`):
  `Papers.arxiv_2510_11061.proposition_4`, `Papers.arxiv_2510_11061.density`,
  `Papers.arxiv_2510_11061.density_pos`,
  `Papers.arxiv_2510_11061.tendstoUniformly_cube_density`.
- Section 2 & Section 3, Theorem 1 (`\label{T1}`, `lines 164–169, 296–316`):
  `Papers.arxiv_2510_11061.tendstoUniformly_ball_density`,
  `Papers.arxiv_2510_11061.theorem_1`.

## Formalization Notes

In `PPF63.tex` (`arXiv:2510.11061`), Proposition 3 (`\label{P3}`,
line 255) prints "the set `Q(x, 2L)` is nonempty" (intending `A ∩ Q(x, 2L)` is nonempty, as proved
on line 257), and Propositions 3–4 and Theorem 1 omit the nonemptiness hypothesis `A.Nonempty`
(the empty set `A = ∅` is roughly shift-invariant with density `0`, not `D > 0`). Accordingly,
`Papers.arxiv_2510_11061.proposition_3`, `Papers.arxiv_2510_11061.proposition_4`, and
`Papers.arxiv_2510_11061.theorem_1` include `hA_ne : A.Nonempty`. See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2510_11061

open Filter MeasureTheory

/-! ### Private arithmetic, measure, and covering helpers -/

private lemma add_pow_sub_pow_le {d : ℕ} {N M : ℕ} (hM : M ≤ N) :
    (((N + M) ^ d - N ^ d : ℕ) : ℝ) ≤ (d : ℝ) * 2 ^ (d - 1) * (M : ℝ) * (N : ℝ) ^ (d - 1) := by
  have hpow_le : N ^ d ≤ (N + M) ^ d := Nat.pow_le_pow_left (Nat.le_add_right N M) d
  rw [Nat.cast_sub hpow_le]
  push_cast
  have hMnonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hNM : (N : ℝ) + (M : ℝ) ≤ 2 * (N : ℝ) := by
    have : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hM
    linarith
  have hgeom : ((N : ℝ) + (M : ℝ)) ^ d - (N : ℝ) ^ d =
      (M : ℝ) * ∑ k ∈ Finset.range d, ((N : ℝ) + (M : ℝ)) ^ k * (N : ℝ) ^ (d - 1 - k) := by
    have h := geom_sum₂_mul ((N : ℝ) + (M : ℝ)) (N : ℝ) d
    have hdiff : ((N : ℝ) + (M : ℝ)) - (N : ℝ) = (M : ℝ) := by ring
    rw [hdiff, mul_comm] at h
    exact h.symm
  rw [hgeom]
  have hterm : ∀ k ∈ Finset.range d,
      ((N : ℝ) + (M : ℝ)) ^ k * (N : ℝ) ^ (d - 1 - k) ≤ 2 ^ (d - 1) * (N : ℝ) ^ (d - 1) := by
    intro k hk
    have hklt : k < d := Finset.mem_range.mp hk
    have hkle : k ≤ d - 1 := Nat.le_sub_one_of_lt hklt
    have hsum_exp : k + (d - 1 - k) = d - 1 := Nat.add_sub_of_le hkle
    calc ((N : ℝ) + (M : ℝ)) ^ k * (N : ℝ) ^ (d - 1 - k)
        ≤ (2 * (N : ℝ)) ^ k * (N : ℝ) ^ (d - 1 - k) := by
          gcongr
      _ = 2 ^ k * ((N : ℝ) ^ k * (N : ℝ) ^ (d - 1 - k)) := by rw [mul_pow, mul_assoc]
      _ = 2 ^ k * (N : ℝ) ^ (d - 1) := by rw [← pow_add, hsum_exp]
      _ ≤ 2 ^ (d - 1) * (N : ℝ) ^ (d - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg N) _)
          exact pow_le_pow_right₀ (by norm_num) hkle
  have hsum_le : ∑ k ∈ Finset.range d, ((N : ℝ) + (M : ℝ)) ^ k * (N : ℝ) ^ (d - 1 - k) ≤
      (d : ℝ) * (2 ^ (d - 1) * (N : ℝ) ^ (d - 1)) := by
    calc ∑ k ∈ Finset.range d, ((N : ℝ) + (M : ℝ)) ^ k * (N : ℝ) ^ (d - 1 - k)
        ≤ ∑ _k ∈ Finset.range d, (2 ^ (d - 1) * (N : ℝ) ^ (d - 1)) := Finset.sum_le_sum hterm
      _ = (d : ℝ) * (2 ^ (d - 1) * (N : ℝ) ^ (d - 1)) := by simp
  calc (M : ℝ) * ∑ k ∈ Finset.range d, ((N : ℝ) + (M : ℝ)) ^ k * (N : ℝ) ^ (d - 1 - k)
      ≤ (M : ℝ) * ((d : ℝ) * (2 ^ (d - 1) * (N : ℝ) ^ (d - 1))) :=
        mul_le_mul_of_nonneg_left hsum_le hMnonneg
    _ = (d : ℝ) * 2 ^ (d - 1) * (M : ℝ) * (N : ℝ) ^ (d - 1) := by ring

private lemma rpow_sub_half_eq {d : ℕ} [NeZero d] {N : ℕ} (hN : 0 < N) :
    (N : ℝ) ^ ((d : ℝ) - 1 / 2) = (N : ℝ) ^ (d - 1) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [← Real.rpow_natCast (N : ℝ) (d - 1), ← Real.rpow_add hNpos]
  congr 1
  rw [Nat.cast_sub hd, Nat.cast_one]
  ring

private lemma shell_bound_of_large {d : ℕ} [NeZero d] {L K N : ℕ} (hK : 0 < K)
    (hN : (d : ℝ) * 2 ^ d * (L : ℝ) * (K : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 2)) :
    ((((N + 2 * L) ^ d - N ^ d) * K : ℕ) : ℝ) < (N : ℝ) ^ ((d : ℝ) - 1 / 2) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd_cast_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hN_rpow_pos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 2) :=
    lt_of_le_of_lt (by positivity) hN
  have hN_pos : 0 < N := by
    by_contra h0
    have hNeq : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hNeq
    simp at hN_rpow_pos
  have hN_cast_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  by_cases hL0 : L = 0
  · subst hL0
    simp only [mul_zero, add_zero, tsub_self, zero_mul, Nat.cast_zero]
    exact Real.rpow_pos_of_pos hN_cast_pos _
  · have hL_pos : 0 < L := Nat.pos_of_ne_zero hL0
    have hL_cast_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    have h2L_le_N : 2 * L ≤ N := by
      have h1 : (2 * L : ℝ) ≤ (d : ℝ) * 2 ^ d * (L : ℝ) * (K : ℝ) := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd_pos
        have hd2 : (2 : ℝ) ≤ (d : ℝ) * (2 : ℝ) ^ d := by nlinarith
        have hLK : (L : ℝ) ≤ (L : ℝ) * (K : ℝ) := by nlinarith
        calc (2 * L : ℝ) = 2 * (L : ℝ) := rfl
          _ ≤ ((d : ℝ) * 2 ^ d) * ((L : ℝ) * (K : ℝ)) :=
              mul_le_mul hd2 hLK hL_cast_pos.le (by positivity)
          _ = (d : ℝ) * 2 ^ d * (L : ℝ) * (K : ℝ) := by ring
      have h2 : (2 * L : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 2) := lt_of_le_of_lt h1 hN
      have h3 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
        calc (N : ℝ) ^ ((1 : ℝ) / 2)
            ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _
      have h4 : (2 * L : ℝ) < (N : ℝ) := lt_of_lt_of_le h2 h3
      exact_mod_cast h4.le
    have hpow := add_pow_sub_pow_le (d := d) h2L_le_N
    have h2pow : (2 : ℝ) ^ (d - 1) * 2 = (2 : ℝ) ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel hd_pos]
    rw [Nat.cast_mul, rpow_sub_half_eq hN_pos]
    have hcoeff : (d : ℝ) * 2 ^ (d - 1) * ((2 * L : ℕ) : ℝ) * (N : ℝ) ^ (d - 1) * (K : ℝ) =
        ((d : ℝ) * 2 ^ d * (L : ℝ) * (K : ℝ)) * (N : ℝ) ^ (d - 1) := by
      push_cast
      calc (d : ℝ) * 2 ^ (d - 1) * (2 * (L : ℝ)) * (N : ℝ) ^ (d - 1) * (K : ℝ)
          = (d : ℝ) * (2 ^ (d - 1) * 2) * (L : ℝ) * (K : ℝ) * (N : ℝ) ^ (d - 1) := by ring
        _ = (d : ℝ) * 2 ^ d * (L : ℝ) * (K : ℝ) * (N : ℝ) ^ (d - 1) := by rw [h2pow]
    calc (((N + 2 * L) ^ d - N ^ d : ℕ) : ℝ) * (K : ℝ)
        ≤ ((d : ℝ) * 2 ^ (d - 1) * ((2 * L : ℕ) : ℝ) * (N : ℝ) ^ (d - 1)) * (K : ℝ) :=
          mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg K)
      _ = ((d : ℝ) * 2 ^ d * (L : ℝ) * (K : ℝ)) * (N : ℝ) ^ (d - 1) := hcoeff
      _ < (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ (d - 1) :=
          mul_lt_mul_of_pos_right hN (pow_pos hN_cast_pos _)
      _ = (N : ℝ) ^ (d - 1) * (N : ℝ) ^ ((1 : ℝ) / 2) := mul_comm _ _

private lemma ncard_biUnion_finset_of_pairwiseDisjoint_local {α β : Type*}
    (s : Finset α) (f : α → Set β)
    (hdisj : Set.Pairwise (s : Set α) (Function.onFun Disjoint f))
    (hfin : ∀ i, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  have hunion : (⋃ i ∈ s, f i).Finite := s.finite_toSet.biUnion fun i _ ↦ hfin i
  rw [Set.ncard_eq_toFinset_card _ hunion]
  have htoFinset : hunion.toFinset = s.biUnion (fun i ↦ (hfin i).toFinset) := by
    ext x
    simp
  have hdisj' : Set.Pairwise (s : Set α) (Function.onFun Disjoint fun i ↦ (hfin i).toFinset) := by
    intro i hi j hj hij
    change Disjoint (hfin i).toFinset (hfin j).toFinset
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [Set.Finite.mem_toFinset] at hxi hxj
    exact Set.disjoint_left.mp (hdisj hi hj hij) hxi hxj
  rw [htoFinset, Finset.card_biUnion hdisj']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Set.ncard_eq_toFinset_card _ (hfin i)]

/-! ### Proposition 1: Upper bounds on unit cubes, integer cubes, and expanded shells -/

/-- Given a locally finite set `A ⊆ ℝ^d` (`d ≥ 1`) satisfying the uniform `ℓ^∞` shift-bijection
bound `< L`, there exists `K > 0` such that:
1. every unit cube `Q(x, 1)` contains strictly fewer than `K` points of `A`,
2. every integer cube `Q(x, N)` contains at most `K * N ^ d` points of `A`,
3. whenever `d * 2 ^ d * L * K < N ^ (1 / 2)`, the shell
   `Q(x - L · 𝟏, N + 2 L) \ Q(x, N)` contains strictly fewer than `N ^ (d - 1 / 2)`
   points of `A`. -/
theorem proposition_1 {d : ℕ} [NeZero d] {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA_loc : ProbabilityTheory.IsLocallyFiniteSet A) (L : ℕ)
    (hL : ∀ x : EuclideanSpace ℝ (Fin d), ∃ σ : A ≃ A,
      ∀ a : A, ‖WithLp.ofLp ((a : EuclideanSpace ℝ (Fin d)) + x -
        (σ a : EuclideanSpace ℝ (Fin d)))‖ < (L : ℝ)) :
    ∃ K : ℕ, 0 < K ∧
      (∀ x : EuclideanSpace ℝ (Fin d), (A ∩ halfClosedCube x 1).ncard < K) ∧
      (∀ (x : EuclideanSpace ℝ (Fin d)) (N : ℕ), (A ∩ halfClosedCube x N).ncard ≤ K * N ^ d) ∧
      (∀ (x : EuclideanSpace ℝ (Fin d)) (N : ℕ),
        (d : ℝ) * 2 ^ d * (L : ℝ) * (K : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 2) →
          ((A ∩ (halfClosedCube (x - (L : ℝ) • onesVec d) ((N + 2 * L : ℕ) : ℝ) \
            halfClosedCube x N)).ncard : ℝ) < (N : ℝ) ^ ((d : ℝ) - 1 / 2)) := by
  let K : ℕ := (A ∩ halfClosedCube (-(L : ℝ) • onesVec d) (1 + 2 * (L : ℝ))).ncard + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hunit : ∀ x : EuclideanSpace ℝ (Fin d), (A ∩ halfClosedCube x 1).ncard < K := by
    intro x
    obtain ⟨σ, hσ⟩ := hL (-x)
    have hle := ncard_inter_halfClosedCube_le_of_shift hA_loc (-x) x 1 (L : ℝ) σ hσ
    have hbase : x + -x - (L : ℝ) • onesVec d = -(L : ℝ) • onesVec d := by
      rw [add_neg_cancel, zero_sub, neg_smul]
    rw [hbase] at hle
    exact Nat.lt_succ_of_le hle
  have hcube : ∀ (x : EuclideanSpace ℝ (Fin d)) (N : ℕ),
      (A ∩ halfClosedCube x N).ncard ≤ K * N ^ d := by
    intro x N
    have hmul := ncard_inter_halfClosedCube_nat_mul hA_loc x N zero_le_one
    rw [mul_one] at hmul
    rw [hmul]
    calc ∑ k : Fin d → Fin N,
          (A ∩ halfClosedCube (x + WithLp.toLp 2 (fun j ↦ (k j : ℝ) * 1)) 1).ncard
        ≤ ∑ _k : Fin d → Fin N, K := Finset.sum_le_sum fun k _ ↦ le_of_lt (hunit _)
      _ = N ^ d * K := by simp
      _ = K * N ^ d := mul_comm _ _
  have hshell : ∀ (x : EuclideanSpace ℝ (Fin d)) (N : ℕ),
      (d : ℝ) * 2 ^ d * (L : ℝ) * (K : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 2) →
        ((A ∩ (halfClosedCube (x - (L : ℝ) • onesVec d) ((N + 2 * L : ℕ) : ℝ) \
          halfClosedCube x N)).ncard : ℝ) < (N : ℝ) ^ ((d : ℝ) - 1 / 2) := by
    intro x N hN
    have hnat := ncard_inter_halfClosedCube_expand_sdiff_le hA_loc x L N K
      (fun y ↦ le_of_lt (hunit y))
    have hcast : ((A ∩ (halfClosedCube (x - (L : ℝ) • onesVec d) ((N + 2 * L : ℕ) : ℝ) \
        halfClosedCube x N)).ncard : ℝ) ≤ ((((N + 2 * L) ^ d - N ^ d) * K : ℕ) : ℝ) := by
      exact_mod_cast hnat
    exact lt_of_le_of_lt hcast (shell_bound_of_large hK_pos hN)
  exact ⟨K, hK_pos, hunit, hcube, hshell⟩

/-! ### Proposition 2: Uniform translation stability of integer cube counts -/

/-- Explicit-threshold translation stability of integer cube counts: under the `ℓ^∞`
shift-bijection bound `< L`, there exists `K > 0` such that for all `N` with
`d * 2 ^ d * L * K < N ^ (1 / 2)` and all `x ∈ ℝ^d`,
`|#(A ∩ Q(x, N)) - #(A ∩ Q(0, N))| < N ^ (d - 1 / 2)`. -/
theorem proposition_2_explicit {d : ℕ} [NeZero d] {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA_loc : ProbabilityTheory.IsLocallyFiniteSet A) (L : ℕ)
    (hL : ∀ x : EuclideanSpace ℝ (Fin d), ∃ σ : A ≃ A,
      ∀ a : A, ‖WithLp.ofLp ((a : EuclideanSpace ℝ (Fin d)) + x -
        (σ a : EuclideanSpace ℝ (Fin d)))‖ < (L : ℝ)) :
    ∃ K : ℕ, 0 < K ∧
      ∀ (N : ℕ), (d : ℝ) * 2 ^ d * (L : ℝ) * (K : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 2) →
        ∀ x : EuclideanSpace ℝ (Fin d),
          |((A ∩ halfClosedCube x N).ncard : ℝ) - ((A ∩ halfClosedCube 0 N).ncard : ℝ)| <
            (N : ℝ) ^ ((d : ℝ) - 1 / 2) := by
  obtain ⟨K, hK_pos, _, _, hshell⟩ := proposition_1 hA_loc L hL
  refine ⟨K, hK_pos, fun N hN x ↦ ?_⟩
  have hsub_sdiff : ∀ b : EuclideanSpace ℝ (Fin d),
      ((A ∩ halfClosedCube (b - (L : ℝ) • onesVec d) ((N + 2 * L : ℕ) : ℝ)).ncard : ℝ) -
        ((A ∩ halfClosedCube b N).ncard : ℝ) =
      ((A ∩ (halfClosedCube (b - (L : ℝ) • onesVec d) ((N + 2 * L : ℕ) : ℝ) \
        halfClosedCube b N)).ncard : ℝ) := by
    intro b
    have hQsub : halfClosedCube b (N : ℝ) ⊆
        halfClosedCube (b - (L : ℝ) • onesVec d) ((N + 2 * L : ℕ) : ℝ) := by
      have hcast : ((N + 2 * L : ℕ) : ℝ) = (N : ℝ) + 2 * (L : ℝ) := by push_cast; ring
      rw [hcast]
      exact halfClosedCube_subset_expand b N (Nat.cast_nonneg L)
    have hAsub : A ∩ halfClosedCube b (N : ℝ) ⊆
        A ∩ halfClosedCube (b - (L : ℝ) • onesVec d) ((N + 2 * L : ℕ) : ℝ) :=
      Set.inter_subset_inter_right A hQsub
    have hfin := inter_halfClosedCube_finite_of_isLocallyFiniteSet hA_loc
      (b - (L : ℝ) • onesVec d) ((N + 2 * L : ℕ) : ℝ)
    have hsdiff_eq : (A ∩ halfClosedCube (b - (L : ℝ) • onesVec d) ((N + 2 * L : ℕ) : ℝ)) \
        (A ∩ halfClosedCube b (N : ℝ)) =
        A ∩ (halfClosedCube (b - (L : ℝ) • onesVec d) ((N + 2 * L : ℕ) : ℝ) \
          halfClosedCube b (N : ℝ)) := by
      ext y
      simp only [Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    have hadd := Set.ncard_sdiff_add_ncard_of_subset hAsub hfin
    rw [hsdiff_eq] at hadd
    have haddR : ((A ∩ (halfClosedCube (b - (L : ℝ) • onesVec d) ((N + 2 * L : ℕ) : ℝ) \
        halfClosedCube b (N : ℝ))).ncard : ℝ) + ((A ∩ halfClosedCube b (N : ℝ)).ncard : ℝ) =
        ((A ∩ halfClosedCube (b - (L : ℝ) • onesVec d) ((N + 2 * L : ℕ) : ℝ)).ncard : ℝ) := by
      exact_mod_cast hadd
    linarith
  have hcast : ((N + 2 * L : ℕ) : ℝ) = (N : ℝ) + 2 * (L : ℝ) := by push_cast; ring
  have h1 : ((A ∩ halfClosedCube x N).ncard : ℝ) - ((A ∩ halfClosedCube 0 N).ncard : ℝ) <
      (N : ℝ) ^ ((d : ℝ) - 1 / 2) := by
    obtain ⟨σ, hσ⟩ := hL (-x)
    have hle := ncard_inter_halfClosedCube_le_of_shift hA_loc (-x) x N (L : ℝ) σ hσ
    have hbase : x + -x - (L : ℝ) • onesVec d = 0 - (L : ℝ) • onesVec d := by
      rw [add_neg_cancel]
    rw [hbase, ← hcast] at hle
    have hleR : ((A ∩ halfClosedCube x N).ncard : ℝ) ≤
        ((A ∩ halfClosedCube (0 - (L : ℝ) • onesVec d) ((N + 2 * L : ℕ) : ℝ)).ncard : ℝ) := by
      exact_mod_cast hle
    have hsh := hshell 0 N hN
    linarith [hsub_sdiff 0]
  have h2 : ((A ∩ halfClosedCube 0 N).ncard : ℝ) - ((A ∩ halfClosedCube x N).ncard : ℝ) <
      (N : ℝ) ^ ((d : ℝ) - 1 / 2) := by
    obtain ⟨σ, hσ⟩ := hL x
    have hle := ncard_inter_halfClosedCube_le_of_shift hA_loc x 0 N (L : ℝ) σ hσ
    rw [zero_add, ← hcast] at hle
    have hleR : ((A ∩ halfClosedCube 0 N).ncard : ℝ) ≤
        ((A ∩ halfClosedCube (x - (L : ℝ) • onesVec d) ((N + 2 * L : ℕ) : ℝ)).ncard : ℝ) := by
      exact_mod_cast hle
    have hsh := hshell x N hN
    linarith [hsub_sdiff x]
  exact abs_lt.mpr ⟨by linarith, h1⟩

/-- Translation stability of integer cube counts: for every roughly shift-invariant set `A ⊆ ℝ^d`
(`d ≥ 1`), there exists `N₀ : ℕ` such that for all `N ≥ N₀` and all `x ∈ ℝ^d`,
`|#(A ∩ Q(x, N)) - #(A ∩ Q(0, N))| < N ^ (d - 1 / 2)`. -/
theorem proposition_2 {d : ℕ} [NeZero d] {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsRoughlyShiftInvariant A) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x : EuclideanSpace ℝ (Fin d),
      |((A ∩ halfClosedCube x N).ncard : ℝ) - ((A ∩ halfClosedCube 0 N).ncard : ℝ)| <
        (N : ℝ) ^ ((d : ℝ) - 1 / 2) := by
  obtain ⟨hloc, L, hL⟩ := isRoughlyShiftInvariant_iff_supNorm_nat.mp hA
  obtain ⟨K, _, hK⟩ := proposition_2_explicit hloc L hL
  let C : ℝ := (d : ℝ) * 2 ^ d * (L : ℝ) * (K : ℝ)
  refine ⟨Nat.floor (C ^ 2) + 1, fun N hN x ↦ hK N ?_ x⟩
  have hCnonneg : 0 ≤ C := by positivity
  have hlt : C ^ 2 < (N : ℝ) := by
    have h1 : C ^ 2 < ((Nat.floor (C ^ 2) + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one (C ^ 2)
    have h2 : ((Nat.floor (C ^ 2) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hsqrt : C < Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq hCnonneg]
    exact Real.sqrt_lt_sqrt (sq_nonneg C) hlt
  rwa [Real.sqrt_eq_rpow] at hsqrt

/-! ### Proposition 3: Nonemptiness and lower density bound on cubes -/

/-- Nonemptiness and lower density bound on cubes: let `A ⊆ ℝ^d` be nonempty and
locally finite with uniform `ℓ^∞` shift-bijection bound `< L`. Then `0 < L`, every cube
`Q(x, 2 L)` meets `A`, and for every `N : ℕ` divisible by `2 * L`,
`(N / (2 L)) ^ d ≤ #(A ∩ Q(x, N))`. -/
theorem proposition_3 {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA_loc : ProbabilityTheory.IsLocallyFiniteSet A) (hA_ne : A.Nonempty) (L : ℕ)
    (hL : ∀ x : EuclideanSpace ℝ (Fin d), ∃ σ : A ≃ A,
      ∀ a : A, ‖WithLp.ofLp ((a : EuclideanSpace ℝ (Fin d)) + x -
        (σ a : EuclideanSpace ℝ (Fin d)))‖ < (L : ℝ)) :
    0 < L ∧
      (∀ x : EuclideanSpace ℝ (Fin d), (A ∩ halfClosedCube x (2 * (L : ℝ))).Nonempty) ∧
      (∀ (x : EuclideanSpace ℝ (Fin d)) (N : ℕ),
        2 * L ∣ N → (((N : ℝ) / (2 * (L : ℝ))) ^ d) ≤ ((A ∩ halfClosedCube x N).ncard : ℝ)) := by
  obtain ⟨a₀, ha₀⟩ := hA_ne
  obtain ⟨σ₀, hσ₀⟩ := hL 0
  have hLposR : (0 : ℝ) < (L : ℝ) := lt_of_le_of_lt (norm_nonneg _) (hσ₀ ⟨a₀, ha₀⟩)
  have hLpos : 0 < L := by exact_mod_cast hLposR
  have hne_cube : ∀ x : EuclideanSpace ℝ (Fin d),
      (A ∩ halfClosedCube x (2 * (L : ℝ))).Nonempty := by
    intro x
    let v : EuclideanSpace ℝ (Fin d) := x + (L : ℝ) • onesVec d - a₀
    obtain ⟨σ, hσ⟩ := hL v
    let a' : A := σ ⟨a₀, ha₀⟩
    refine ⟨(a' : EuclideanSpace ℝ (Fin d)), a'.property, fun j ↦ ?_⟩
    have hlt := hσ ⟨a₀, ha₀⟩
    have hj : ‖((a₀ + v - (a' : EuclideanSpace ℝ (Fin d))) j)‖ < (L : ℝ) :=
      (pi_norm_lt_iff hLposR).mp hlt j
    have hval : a₀ + v = x + (L : ℝ) • onesVec d := by simp [v]
    rw [hval, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply,
      mul_one, Real.norm_eq_abs, abs_lt] at hj
    exact ⟨by linarith, by linarith⟩
  have hlower : ∀ (x : EuclideanSpace ℝ (Fin d)) (N : ℕ),
      2 * L ∣ N → (((N : ℝ) / (2 * (L : ℝ))) ^ d) ≤ ((A ∩ halfClosedCube x N).ncard : ℝ) := by
    intro x N ⟨q, hq⟩
    have hmul : (N : ℝ) = (q : ℝ) * (2 * (L : ℝ)) := by
      rw [hq]
      push_cast
      ring
    have hdiv : (N : ℝ) / (2 * (L : ℝ)) = (q : ℝ) := by
      rw [hmul, mul_div_cancel_right₀ _ (by positivity)]
    rw [hdiv, hmul, ncard_inter_halfClosedCube_nat_mul hA_loc x q (by positivity)]
    have hge : q ^ d ≤ ∑ k : Fin d → Fin q,
        (A ∩ halfClosedCube (x + WithLp.toLp 2 (fun j ↦ (k j : ℝ) * (2 * (L : ℝ))))
          (2 * (L : ℝ))).ncard := by
      calc q ^ d
          = ∑ _k : Fin d → Fin q, 1 := by simp
        _ ≤ ∑ k : Fin d → Fin q,
            (A ∩ halfClosedCube (x + WithLp.toLp 2 (fun j ↦ (k j : ℝ) * (2 * (L : ℝ))))
              (2 * (L : ℝ))).ncard := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact Set.ncard_pos
              (inter_halfClosedCube_finite_of_isLocallyFiniteSet hA_loc _ _) |>.mpr (hne_cube _)
    exact_mod_cast hge
  exact ⟨hLpos, hne_cube, hlower⟩

/-! ### Proposition 4: Uniform cube density -/

/-- The integer-cube density sequence `N ↦ #(A ∩ Q(0, N)) / N ^ d` is Cauchy for any roughly
shift-invariant set `A ⊆ ℝ^d` (`d ≥ 1`). -/
private lemma cube_density_seq_cauchy {d : ℕ} [NeZero d] {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsRoughlyShiftInvariant A) :
    CauchySeq (fun N : ℕ ↦ ((A ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) N).ncard : ℝ) /
      (N : ℝ) ^ d) := by
  have hloc := hA.isLocallyFiniteSet
  obtain ⟨N₀, hP2⟩ := proposition_2 hA
  have hP2_pair : ∀ N ≥ N₀, ∀ x y : EuclideanSpace ℝ (Fin d),
      |((A ∩ halfClosedCube x N).ncard : ℝ) - ((A ∩ halfClosedCube y N).ncard : ℝ)| <
        2 * (N : ℝ) ^ ((d : ℝ) - 1 / 2) := by
    intro N hN x y
    have hx := hP2 N hN x
    have hy := hP2 N hN y
    have htri : ((A ∩ halfClosedCube x N).ncard : ℝ) - ((A ∩ halfClosedCube y N).ncard : ℝ) =
        (((A ∩ halfClosedCube x N).ncard : ℝ) - ((A ∩ halfClosedCube 0 N).ncard : ℝ)) -
        (((A ∩ halfClosedCube y N).ncard : ℝ) - ((A ∩ halfClosedCube 0 N).ncard : ℝ)) := by ring
    rw [htri]
    calc |(((A ∩ halfClosedCube x N).ncard : ℝ) - ((A ∩ halfClosedCube 0 N).ncard : ℝ)) -
          (((A ∩ halfClosedCube y N).ncard : ℝ) - ((A ∩ halfClosedCube 0 N).ncard : ℝ))|
        ≤ |((A ∩ halfClosedCube x N).ncard : ℝ) - ((A ∩ halfClosedCube 0 N).ncard : ℝ)| +
          |((A ∩ halfClosedCube y N).ncard : ℝ) - ((A ∩ halfClosedCube 0 N).ncard : ℝ)| :=
          abs_sub _ _
      _ < (N : ℝ) ^ ((d : ℝ) - 1 / 2) + (N : ℝ) ^ ((d : ℝ) - 1 / 2) := add_lt_add hx hy
      _ = 2 * (N : ℝ) ^ ((d : ℝ) - 1 / 2) := by ring
  let u : ℕ → ℝ := fun N ↦ ((A ∩ halfClosedCube 0 N).ncard : ℝ) / (N : ℝ) ^ d
  have hsub_mul : ∀ {N q : ℕ}, N ≥ max N₀ 1 → 0 < q →
      |u (q * N) - u N| < 2 * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
    intro N q hN hq
    have hN0 : N ≥ N₀ := le_trans (le_max_left _ _) hN
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hqd_pos : (0 : ℝ) < (q : ℝ) ^ d := pow_pos hqpos d
    have hNd_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos hNpos d
    have hpart : (A ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) ((q * N : ℕ) : ℝ)).ncard =
        ∑ k : Fin d → Fin q,
          (A ∩ halfClosedCube (0 + WithLp.toLp 2 (fun j ↦ (k j : ℝ) * (N : ℝ))) (N : ℝ)).ncard := by
      have hcast : ((q * N : ℕ) : ℝ) = (q : ℝ) * (N : ℝ) := by push_cast; ring
      rw [hcast]
      exact ncard_inter_halfClosedCube_nat_mul hloc 0 q (Nat.cast_nonneg N)
    have hpartR :
        ((A ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) ((q * N : ℕ) : ℝ)).ncard : ℝ) =
        ∑ k : Fin d → Fin q,
          ((A ∩ halfClosedCube (0 + WithLp.toLp 2 (fun j ↦ (k j : ℝ) * (N : ℝ)))
            (N : ℝ)).ncard : ℝ) := by
      rw [hpart]
      push_cast
      rfl
    have hdiff_sum :
        ((A ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) ((q * N : ℕ) : ℝ)).ncard : ℝ) -
          (q : ℝ) ^ d * ((A ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) (N : ℝ)).ncard : ℝ) =
        ∑ k : Fin d → Fin q,
          (((A ∩ halfClosedCube (0 + WithLp.toLp 2 (fun j ↦ (k j : ℝ) * (N : ℝ)))
            (N : ℝ)).ncard : ℝ) -
            ((A ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) (N : ℝ)).ncard : ℝ)) := by
      rw [hpartR, Finset.sum_sub_distrib]
      simp
    have hsum_abs :
        |((A ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) ((q * N : ℕ) : ℝ)).ncard : ℝ) -
          (q : ℝ) ^ d * ((A ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) (N : ℝ)).ncard : ℝ)| <
        (q : ℝ) ^ d * (2 * (N : ℝ) ^ ((d : ℝ) - 1 / 2)) := by
      rw [hdiff_sum]
      calc |∑ k : Fin d → Fin q,
            (((A ∩ halfClosedCube (0 + WithLp.toLp 2 (fun j ↦ (k j : ℝ) * (N : ℝ)))
              (N : ℝ)).ncard : ℝ) -
              ((A ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) (N : ℝ)).ncard : ℝ))|
          ≤ ∑ k : Fin d → Fin q,
              |((A ∩ halfClosedCube (0 + WithLp.toLp 2 (fun j ↦ (k j : ℝ) * (N : ℝ)))
                (N : ℝ)).ncard : ℝ) -
                ((A ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) (N : ℝ)).ncard : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _k : Fin d → Fin q, (2 * (N : ℝ) ^ ((d : ℝ) - 1 / 2)) := by
            have hne : (Finset.univ : Finset (Fin d → Fin q)).Nonempty :=
              ⟨fun _ ↦ ⟨0, hq⟩, Finset.mem_univ _⟩
            exact Finset.sum_lt_sum_of_nonempty hne fun k _ ↦ hP2_pair N hN0 _ 0
        _ = (q : ℝ) ^ d * (2 * (N : ℝ) ^ ((d : ℝ) - 1 / 2)) := by simp
    have hu_diff : u (q * N) - u N =
        (((A ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) ((q * N : ℕ) : ℝ)).ncard : ℝ) -
          (q : ℝ) ^ d * ((A ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) (N : ℝ)).ncard : ℝ)) /
        ((q : ℝ) ^ d * (N : ℝ) ^ d) := by
      simp only [u]
      rw [Nat.cast_mul, mul_pow]
      field_simp [hqd_pos.ne', hNd_pos.ne']
    rw [hu_diff, abs_div, abs_of_pos (mul_pos hqd_pos hNd_pos)]
    have hrpow_div : (N : ℝ) ^ ((d : ℝ) - 1 / 2) / (N : ℝ) ^ d = (N : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast (N : ℝ) d, ← Real.rpow_sub hNpos]
      congr 1
      ring
    calc |((A ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) ((q * N : ℕ) : ℝ)).ncard : ℝ) -
            (q : ℝ) ^ d * ((A ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) (N : ℝ)).ncard : ℝ)| /
          ((q : ℝ) ^ d * (N : ℝ) ^ d)
        < ((q : ℝ) ^ d * (2 * (N : ℝ) ^ ((d : ℝ) - 1 / 2))) / ((q : ℝ) ^ d * (N : ℝ) ^ d) :=
          div_lt_div_of_pos_right hsum_abs (mul_pos hqd_pos hNd_pos)
      _ = 2 * ((N : ℝ) ^ ((d : ℝ) - 1 / 2) / (N : ℝ) ^ d) := by
          field_simp [hqd_pos.ne', hNd_pos.ne']
      _ = 2 * (N : ℝ) ^ (-(1 : ℝ) / 2) := by rw [hrpow_div]
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let M : ℕ := max (max N₀ 1) (Nat.floor ((4 / ε) ^ 2) + 1)
  refine ⟨M, fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
  have hn₁' : n₁ ≥ max N₀ 1 := le_trans (le_max_left _ _) hn₁
  have hn₂' : n₂ ≥ max N₀ 1 := le_trans (le_max_left _ _) hn₂
  have hn₁_pos : 0 < n₁ := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn₁')
  have hn₂_pos : 0 < n₂ := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn₂')
  have hbound : ∀ n ≥ M, 2 * (n : ℝ) ^ (-(1 : ℝ) / 2) < ε / 2 := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans (le_max_right N₀ 1) (le_trans (le_max_left _ _) hn)
      exact_mod_cast this
    have hgt : (4 / ε) ^ 2 < (n : ℝ) := by
      have h1 : (4 / ε) ^ 2 < ((Nat.floor ((4 / ε) ^ 2) + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one ((4 / ε) ^ 2)
      have h2 : ((Nat.floor ((4 / ε) ^ 2) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hn
      linarith
    have hsqrt : 4 / ε < Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 / ε)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hrpow_inv : (n : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt (n : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
      congr 1
      ring
    rw [hrpow_inv]
    have hinv : (Real.sqrt (n : ℝ))⁻¹ < ε / 4 := by
      rw [inv_lt_comm₀ hsqrt_pos (by positivity)]
      simpa [one_div] using hsqrt
    linarith
  have h1 := hsub_mul hn₁' hn₂_pos
  have h2 := hsub_mul hn₂' hn₁_pos
  rw [mul_comm n₂ n₁] at h1
  rw [Real.dist_eq]
  have hsplit : u n₁ - u n₂ = (u (n₁ * n₂) - u n₂) - (u (n₁ * n₂) - u n₁) := by ring
  rw [hsplit]
  calc |(u (n₁ * n₂) - u n₂) - (u (n₁ * n₂) - u n₁)|
      ≤ |u (n₁ * n₂) - u n₂| + |u (n₁ * n₂) - u n₁| := abs_sub _ _
    _ < 2 * (n₂ : ℝ) ^ (-(1 : ℝ) / 2) + 2 * (n₁ : ℝ) ^ (-(1 : ℝ) / 2) := add_lt_add h2 h1
    _ < ε / 2 + ε / 2 := add_lt_add (hbound n₂ hn₂) (hbound n₁ hn₁)
    _ = ε := by ring

private lemma cube_density_limit_pos {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsRoughlyShiftInvariant A) (hA_ne : A.Nonempty) {D : ℝ}
    (hD_lim : Tendsto
      (fun N : ℕ ↦ ((A ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) N).ncard : ℝ) /
        (N : ℝ) ^ d) atTop (nhds D)) :
    0 < D := by
  obtain ⟨hloc, L, hL⟩ := isRoughlyShiftInvariant_iff_supNorm_nat.mp hA
  obtain ⟨hLpos, _, hP3⟩ := proposition_3 hloc hA_ne L hL
  have hsub_lim : Tendsto (fun m : ℕ ↦
      ((A ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d))
          (((2 * L) * (m + 1) : ℕ) : ℝ)).ncard : ℝ) /
        (((2 * L) * (m + 1) : ℕ) : ℝ) ^ d) atTop (nhds D) :=
    hD_lim.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by
      have h2L : 1 ≤ 2 * L := by omega
      calc b ≤ m := hm
        _ ≤ m + 1 := Nat.le_succ m
        _ = 1 * (m + 1) := (one_mul _).symm
        _ ≤ (2 * L) * (m + 1) := Nat.mul_le_mul_right _ h2L⟩)
  have hge : ∀ m : ℕ, (1 / (2 * (L : ℝ))) ^ d ≤
      ((A ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d))
          (((2 * L) * (m + 1) : ℕ) : ℝ)).ncard : ℝ) /
        (((2 * L) * (m + 1) : ℕ) : ℝ) ^ d := by
    intro m
    have hmpos : (0 : ℝ) < (((2 * L) * (m + 1) : ℕ) : ℝ) := by positivity
    have hdvd : 2 * L ∣ (2 * L) * (m + 1) := dvd_mul_right _ _
    have h3 := hP3 0 ((2 * L) * (m + 1)) hdvd
    have hratio :
        (((2 * L) * (m + 1) : ℕ) : ℝ) / (2 * (L : ℝ)) =
        ((1 / (2 * (L : ℝ))) * (((2 * L) * (m + 1) : ℕ) : ℝ)) := by ring
    rw [hratio, mul_pow] at h3
    exact (le_div_iff₀ (pow_pos hmpos d)).mpr h3
  have hD_ge : (1 / (2 * (L : ℝ))) ^ d ≤ D :=
    ge_of_tendsto hsub_lim (Eventually.of_forall hge)
  exact lt_of_lt_of_le (by positivity) hD_ge

private lemma tendsto_nat_div_add_one_pow (d : ℕ) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) / ((N : ℝ) + 1)) ^ d) atTop (nhds 1) := by
  have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) + 1)) atTop (nhds 1) := by
    have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) + 1 / (N : ℝ)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at hinv
    have hinv' := hinv.inv₀ one_ne_zero
    rw [inv_one] at hinv'
    refine hinv'.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    field_simp [hNpos.ne']
  simpa only [one_pow] using h1.pow d

private lemma tendsto_nat_add_one_div_pow (d : ℕ) :
    Tendsto (fun N : ℕ ↦ (((N : ℝ) + 1) / (N : ℝ)) ^ d) atTop (nhds 1) := by
  have h1 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) / (N : ℝ)) atTop (nhds 1) := by
    have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) + 1 / (N : ℝ)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    field_simp [hNpos.ne']
  simpa only [one_pow] using h1.pow d

/-- Uniform asymptotic cube density: for every nonempty roughly shift-invariant set `A ⊆ ℝ^d`
(`d ≥ 1`), there exists `D > 0` such that `T ^ (-d) * #(A ∩ Q(x, T)) → D` as `T → ∞`, uniformly
in `x ∈ ℝ^d`. -/
theorem proposition_4 {d : ℕ} [NeZero d] {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsRoughlyShiftInvariant A) (hA_ne : A.Nonempty) :
    ∃ D : ℝ, 0 < D ∧
      TendstoUniformly
        (fun T : ℝ ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
          T ^ (-(d : ℝ)) * ((A ∩ halfClosedCube x T).ncard : ℝ))
        (fun _ ↦ D) atTop := by
  have hloc := hA.isLocallyFiniteSet
  obtain ⟨N₀, hP2⟩ := proposition_2 hA
  let u : ℕ → ℝ := fun N ↦ ((A ∩ halfClosedCube 0 N).ncard : ℝ) / (N : ℝ) ^ d
  obtain ⟨D, hD_lim⟩ := cauchySeq_tendsto_of_complete (cube_density_seq_cauchy hA)
  refine ⟨D, cube_density_limit_pos hA hA_ne hD_lim, ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlim_low : Tendsto (fun N : ℕ ↦
      (u N - (N : ℝ) ^ (-(1 : ℝ) / 2)) * ((N : ℝ) / ((N : ℝ) + 1)) ^ d) atTop (nhds D) := by
    have hzero : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 : ℝ) / 2)) atTop (nhds 0) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).congr
        fun N ↦ by simp only [Function.comp_apply, neg_div]
    simpa using (hD_lim.sub hzero).mul (tendsto_nat_div_add_one_pow d)
  have hlim_high : Tendsto (fun N : ℕ ↦
      (u (N + 1) + ((N + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) * (((N : ℝ) + 1) / (N : ℝ)) ^ d)
      atTop (nhds D) := by
    have hD_shift : Tendsto (fun N : ℕ ↦ u (N + 1)) atTop (nhds D) :=
      hD_lim.comp (tendsto_add_atTop_nat 1)
    have hzero : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) atTop (nhds 0) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr
        fun N ↦ by simp only [Function.comp_apply, neg_div]
    simpa using (hD_shift.add hzero).mul (tendsto_nat_add_one_div_pow d)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim_low) ε hε
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hlim_high) ε hε
  let N_star : ℕ := max (max N₀ 1) (max N₁ N₂)
  rw [eventually_atTop]
  refine ⟨(N_star : ℝ), fun T hT x ↦ ?_⟩
  let N : ℕ := Nat.floor T
  have hT_pos : 0 < T := by
    have h1 : (1 : ℝ) ≤ (N_star : ℝ) := by
      exact_mod_cast le_trans (le_max_right N₀ 1) (le_max_left _ _)
    linarith
  have hN_ge_star : N_star ≤ N := Nat.le_floor hT
  have hN_ge_N0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_ge_star
  have hN_ge_1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_ge_star
  have hN_ge_N1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_ge_star
  have hN_ge_N2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_ge_star
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge_1
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hN_le_T : (N : ℝ) ≤ T := Nat.floor_le hT_pos.le
  have hT_le_N1 : T ≤ (N : ℝ) + 1 := le_of_lt (Nat.lt_floor_add_one T)
  have hmono_low : ((A ∩ halfClosedCube x N).ncard : ℝ) ≤ ((A ∩ halfClosedCube x T).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard
      (Set.inter_subset_inter_right A (halfClosedCube_subset_halfClosedCube x hN_le_T))
      (inter_halfClosedCube_finite_of_isLocallyFiniteSet hloc x T)
  have hmono_high :
      ((A ∩ halfClosedCube x T).ncard : ℝ) ≤
        ((A ∩ halfClosedCube x ((N + 1 : ℕ) : ℝ)).ncard : ℝ) := by
    have hTle : T ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast Set.ncard_le_ncard
      (Set.inter_subset_inter_right A (halfClosedCube_subset_halfClosedCube x hTle))
      (inter_halfClosedCube_finite_of_isLocallyFiniteSet hloc x ((N + 1 : ℕ) : ℝ))
  have hval_eq : T ^ (-(d : ℝ)) * ((A ∩ halfClosedCube x T).ncard : ℝ) =
      ((A ∩ halfClosedCube x T).ncard : ℝ) / T ^ d := by
    rw [Real.rpow_neg hT_pos.le, Real.rpow_natCast, inv_mul_eq_div]
  have hlow_step :
      (u N - (N : ℝ) ^ (-(1 : ℝ) / 2)) * ((N : ℝ) / ((N : ℝ) + 1)) ^ d ≤
      ((A ∩ halfClosedCube x T).ncard : ℝ) / T ^ d := by
    have hP2N := (abs_lt.mp (hP2 N hN_ge_N0 x)).1
    have hdivN : u N - (N : ℝ) ^ (-(1 : ℝ) / 2) ≤
        ((A ∩ halfClosedCube x N).ncard : ℝ) / (N : ℝ) ^ d := by
      have hrpow : (N : ℝ) ^ ((d : ℝ) - 1 / 2) / (N : ℝ) ^ d = (N : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast (N : ℝ) d, ← Real.rpow_sub hN_pos]
        congr 1; ring
      simp only [u]
      rw [← hrpow, ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg hN_pos.le d)
    calc (u N - (N : ℝ) ^ (-(1 : ℝ) / 2)) * ((N : ℝ) / ((N : ℝ) + 1)) ^ d
        ≤ (((A ∩ halfClosedCube x N).ncard : ℝ) / (N : ℝ) ^ d) * ((N : ℝ) / ((N : ℝ) + 1)) ^ d :=
          mul_le_mul_of_nonneg_right hdivN (by positivity)
      _ = ((A ∩ halfClosedCube x N).ncard : ℝ) / ((N : ℝ) + 1) ^ d := by
          rw [div_pow]
          field_simp [hN_pos.ne', (by linarith : (N : ℝ) + 1 ≠ 0)]
      _ ≤ ((A ∩ halfClosedCube x T).ncard : ℝ) / T ^ d := by
          have h1 : ((A ∩ halfClosedCube x N).ncard : ℝ) / ((N : ℝ) + 1) ^ d ≤
              ((A ∩ halfClosedCube x T).ncard : ℝ) / ((N : ℝ) + 1) ^ d :=
            div_le_div_of_nonneg_right hmono_low (by positivity)
          have h2 : ((A ∩ halfClosedCube x T).ncard : ℝ) / ((N : ℝ) + 1) ^ d ≤
              ((A ∩ halfClosedCube x T).ncard : ℝ) / T ^ d :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hT_pos d)
              (pow_le_pow_left₀ hT_pos.le hT_le_N1 d)
          exact le_trans h1 h2
  have hhigh_step :
      ((A ∩ halfClosedCube x T).ncard : ℝ) / T ^ d ≤
      (u (N + 1) + ((N + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) * (((N : ℝ) + 1) / (N : ℝ)) ^ d := by
    have hP2N1 := (abs_lt.mp (hP2 (N + 1) (le_trans hN_ge_N0 (Nat.le_succ N)) x)).2
    have hdivN1 : ((A ∩ halfClosedCube x ((N + 1 : ℕ) : ℝ)).ncard : ℝ) / ((N + 1 : ℕ) : ℝ) ^ d ≤
        u (N + 1) + ((N + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) := by
      have hrpow : ((N + 1 : ℕ) : ℝ) ^ ((d : ℝ) - 1 / 2) / ((N + 1 : ℕ) : ℝ) ^ d =
          ((N + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast ((N + 1 : ℕ) : ℝ) d, ← Real.rpow_sub hN1_pos]
        congr 1; ring
      simp only [u]
      rw [← hrpow, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg hN1_pos.le d)
    calc ((A ∩ halfClosedCube x T).ncard : ℝ) / T ^ d
        ≤ ((A ∩ halfClosedCube x ((N + 1 : ℕ) : ℝ)).ncard : ℝ) / (N : ℝ) ^ d := by
          have h1 : ((A ∩ halfClosedCube x T).ncard : ℝ) / T ^ d ≤
              ((A ∩ halfClosedCube x ((N + 1 : ℕ) : ℝ)).ncard : ℝ) / T ^ d :=
            div_le_div_of_nonneg_right hmono_high (pow_nonneg hT_pos.le d)
          have h2 : ((A ∩ halfClosedCube x ((N + 1 : ℕ) : ℝ)).ncard : ℝ) / T ^ d ≤
              ((A ∩ halfClosedCube x ((N + 1 : ℕ) : ℝ)).ncard : ℝ) / (N : ℝ) ^ d :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hN_pos d)
              (pow_le_pow_left₀ hN_pos.le hN_le_T d)
          exact le_trans h1 h2
      _ = (((A ∩ halfClosedCube x ((N + 1 : ℕ) : ℝ)).ncard : ℝ) / ((N + 1 : ℕ) : ℝ) ^ d) *
            (((N : ℝ) + 1) / (N : ℝ)) ^ d := by
          rw [div_pow]
          have hcast1 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
          rw [hcast1]
          field_simp [hN_pos.ne', (by linarith : (N : ℝ) + 1 ≠ 0)]
      _ ≤ (u (N + 1) + ((N + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) * (((N : ℝ) + 1) / (N : ℝ)) ^ d :=
          mul_le_mul_of_nonneg_right hdivN1 (by positivity)
  have hdist_low := hN₁ N hN_ge_N1
  have hdist_high := hN₂ N hN_ge_N2
  rw [Real.dist_eq, abs_lt] at hdist_low hdist_high
  rw [Real.dist_eq, hval_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### Named density functional and scaling -/

/-- The unique positive asymptotic density `D > 0` of a nonempty roughly shift-invariant set
`A ⊆ ℝ^d` (`d ≥ 1`). -/
noncomputable def density {d : ℕ} [NeZero d] {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsRoughlyShiftInvariant A) (hA_ne : A.Nonempty) : ℝ :=
  Classical.choose (proposition_4 hA hA_ne)

/-- The asymptotic density of any nonempty roughly shift-invariant set is strictly positive. -/
theorem density_pos {d : ℕ} [NeZero d] {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsRoughlyShiftInvariant A) (hA_ne : A.Nonempty) :
    0 < density hA hA_ne :=
  (Classical.choose_spec (proposition_4 hA hA_ne)).1

/-- Uniform convergence of cube densities `T ^ (-d) * #(A ∩ Q(x, T))` to `density hA hA_ne`. -/
theorem tendstoUniformly_cube_density {d : ℕ} [NeZero d] {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsRoughlyShiftInvariant A) (hA_ne : A.Nonempty) :
    TendstoUniformly
      (fun T : ℝ ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
        T ^ (-(d : ℝ)) * ((A ∩ halfClosedCube x T).ncard : ℝ))
      (fun _ ↦ density hA hA_ne) atTop :=
  (Classical.choose_spec (proposition_4 hA hA_ne)).2

/-- Uniqueness of `density`: any limit `D` of `T ^ (-d) * #(A ∩ Q(0, T))` as `T → ∞` equals
`density hA hA_ne`. -/
theorem density_eq_of_tendsto_cube {d : ℕ} [NeZero d] {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsRoughlyShiftInvariant A) (hA_ne : A.Nonempty) {D : ℝ}
    (hD : Tendsto (fun T : ℝ ↦
        T ^ (-(d : ℝ)) * ((A ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) T).ncard : ℝ))
      atTop (nhds D)) :
    density hA hA_ne = D :=
  tendsto_nhds_unique ((tendstoUniformly_cube_density hA hA_ne).tendsto_at 0) hD

/-- Scaling law for the density: for `c > 0`, scaling a nonempty roughly shift-invariant set `A`
by `c` multiplies its density by `c ^ (-d)`. -/
theorem density_image_smul {d : ℕ} [NeZero d] {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsRoughlyShiftInvariant A) (hA_ne : A.Nonempty) {c : ℝ} (hc : 0 < c) :
    density (hA.image_smul hc.ne') (hA_ne.image (c • ·)) =
      c ^ (-(d : ℝ)) * density hA hA_ne := by
  refine density_eq_of_tendsto_cube (hA.image_smul hc.ne') (hA_ne.image (c • ·)) ?_
  have hlimA : Tendsto (fun S : ℝ ↦
      S ^ (-(d : ℝ)) * ((A ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) S).ncard : ℝ))
      atTop (nhds (density hA hA_ne)) :=
    (tendstoUniformly_cube_density hA hA_ne).tendsto_at 0
  have hscale_atTop : Tendsto (fun T : ℝ ↦ c⁻¹ * T) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (inv_pos.mpr hc) tendsto_id
  have hlim_scaled : Tendsto (fun T : ℝ ↦
      c ^ (-(d : ℝ)) * ((c⁻¹ * T) ^ (-(d : ℝ)) *
        ((A ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) (c⁻¹ * T)).ncard : ℝ)))
      atTop (nhds (c ^ (-(d : ℝ)) * density hA hA_ne)) :=
    (hlimA.comp hscale_atTop).const_mul (c ^ (-(d : ℝ)))
  refine hlim_scaled.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hcube : (c • ·) '' (A ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) (c⁻¹ * T)) =
      ((c • ·) '' A) ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) T := by
    have hinj : Function.Injective (fun x : EuclideanSpace ℝ (Fin d) ↦ c • x) :=
      smul_right_injective _ hc.ne'
    rw [Set.image_inter hinj, halfClosedCube_smul_zero hc, mul_inv_cancel_left₀ hc.ne']
  have hcard : (((c • ·) '' A) ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) T).ncard =
      (A ∩ halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) (c⁻¹ * T)).ncard := by
    rw [← hcube]
    exact Set.ncard_image_of_injective _ (smul_right_injective _ hc.ne')
  rw [hcard, ← mul_assoc, ← Real.mul_rpow hc.le (mul_nonneg (inv_nonneg.mpr hc.le) hT.le),
    mul_inv_cancel_left₀ hc.ne']

/-! ### Theorem 1: Uniform Euclidean ball density -/

/-- Cover of an open ball `B(x, R)` (`R > 0`) by finitely many pairwise disjoint lattice cubes
`Q(r · z, r)` of side `r > 0`, all contained in `B(x, R + r * √d)`. -/
private lemma exists_cube_cover_ball {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) {R r : ℝ} (hr : 0 < r) :
    ∃ S : Finset (Fin d → ℤ),
      Metric.ball x R ⊆ (⋃ z ∈ S, halfClosedCube (r • intLatticeVec z) r) ∧
      (⋃ z ∈ S, halfClosedCube (r • intLatticeVec z) r) ⊆ Metric.ball x (R + r * Real.sqrt d) := by
  classical
  let box : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun j ↦ Finset.Icc ⌊(x j - R) / r⌋ ⌈(x j + R) / r⌉
  let S : Finset (Fin d → ℤ) :=
    box.filter fun z ↦ (halfClosedCube (r • intLatticeVec z) r ∩ Metric.ball x R).Nonempty
  refine ⟨S, ?_, ?_⟩
  · intro y hy
    let z : Fin d → ℤ := fun j ↦ ⌊y j / r⌋
    have hyz : y ∈ halfClosedCube (r • intLatticeVec z) r := by
      intro j
      simp only [PiLp.smul_apply, smul_eq_mul, intLatticeVec_apply, z]
      have h1 : (⌊y j / r⌋ : ℝ) ≤ y j / r := Int.floor_le _
      have h2 : y j / r < (⌊y j / r⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hlo : r * (⌊y j / r⌋ : ℝ) ≤ y j := by
        have := (le_div_iff₀ hr).mp h1
        linarith
      have hhi : y j < r * (⌊y j / r⌋ : ℝ) + r := by
        have := (div_lt_iff₀ hr).mp h2
        linarith
      exact ⟨hlo, hhi⟩
    have hzbox : z ∈ box := by
      simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, z]
      intro j
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hj : |y j - x j| < R := by
        have hle := PiLp.norm_apply_le (y - x) j
        rw [PiLp.sub_apply, Real.norm_eq_abs] at hle
        exact lt_of_le_of_lt hle hy
      have hlo : x j - R < y j := by linarith [(abs_lt.mp hj).1]
      have hhi : y j < x j + R := by linarith [(abs_lt.mp hj).2]
      refine ⟨Int.floor_mono (div_le_div_of_nonneg_right hlo.le hr.le), ?_⟩
      exact le_trans (Int.floor_le_iff.mpr (by
        have hdiv : y j / r ≤ (x j + R) / r := div_le_div_of_nonneg_right hhi.le hr.le
        have hceil : (x j + R) / r ≤ (⌈(x j + R) / r⌉ : ℝ) := Int.le_ceil _
        linarith)) le_rfl
    have hzS : z ∈ S := Finset.mem_filter.mpr ⟨hzbox, ⟨y, hyz, hy⟩⟩
    exact Set.mem_biUnion hzS hyz
  · intro y hy
    simp only [Set.mem_iUnion, exists_prop] at hy
    obtain ⟨z, hzS, hyz⟩ := hy
    obtain ⟨_, ⟨w, hwz, hwB⟩⟩ := Finset.mem_filter.mp hzS
    rw [Metric.mem_ball] at hwB ⊢
    have hdist : dist y w ≤ r * Real.sqrt d := dist_le_of_mem_halfClosedCube hr.le hyz hwz
    exact lt_of_le_of_lt (dist_triangle y w x) (by linarith)

private lemma tendsto_add_sqrt_div_pow (d : ℕ) :
    Tendsto (fun T : ℝ ↦ ((T + Real.sqrt T * Real.sqrt d) / T) ^ d) atTop (nhds 1) := by
  have hbase : Tendsto (fun T : ℝ ↦ 1 + Real.sqrt d / Real.sqrt T) atTop (nhds (1 + 0)) := by
    have hsqrt_top : Tendsto Real.sqrt atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun t ↦
        (Real.sqrt_eq_rpow t).symm
    exact tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsqrt_top)
  rw [add_zero] at hbase
  have hcongr : Tendsto (fun T : ℝ ↦ (T + Real.sqrt T * Real.sqrt d) / T) atTop (nhds 1) := by
    refine hbase.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT.le
    have hne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    field_simp [hT.ne', hne]
    calc (Real.sqrt T + Real.sqrt d) * T
        = Real.sqrt T * T + Real.sqrt d * (Real.sqrt T * Real.sqrt T) := by
          rw [hsq]; ring
      _ = Real.sqrt T * (T + Real.sqrt d * Real.sqrt T) := by ring
  simpa only [one_pow] using hcongr.pow d

private lemma tendsto_sub_sqrt_div_pow (d : ℕ) :
    Tendsto (fun T : ℝ ↦ ((T - Real.sqrt T * Real.sqrt d) / T) ^ d) atTop (nhds 1) := by
  have hbase : Tendsto (fun T : ℝ ↦ 1 - Real.sqrt d / Real.sqrt T) atTop (nhds (1 - 0)) := by
    have hsqrt_top : Tendsto Real.sqrt atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun t ↦
        (Real.sqrt_eq_rpow t).symm
    exact tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hsqrt_top)
  rw [sub_zero] at hbase
  have hcongr : Tendsto (fun T : ℝ ↦ (T - Real.sqrt T * Real.sqrt d) / T) atTop (nhds 1) := by
    refine hbase.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT.le
    have hne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    field_simp [hT.ne', hne]
    calc (Real.sqrt T - Real.sqrt d) * T
        = Real.sqrt T * T - Real.sqrt d * (Real.sqrt T * Real.sqrt T) := by
          rw [hsq]; ring
      _ = Real.sqrt T * (T - Real.sqrt d * Real.sqrt T) := by ring
  simpa only [one_pow] using hcongr.pow d

private lemma volume_biUnion_lattice_cubes {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (S : Finset (Fin d → ℤ)) :
    (volume (⋃ z ∈ S, halfClosedCube (r • intLatticeVec z) r)).toReal =
      (S.card : ℝ) * r ^ d := by
  have hdisj : Set.Pairwise (S : Set (Fin d → ℤ))
      (Function.onFun Disjoint fun z ↦ halfClosedCube (r • intLatticeVec z) r) := by
    intro z₁ _ z₂ _ hne
    simpa only [zero_add] using pairwiseDisjoint_halfClosedCube_intLattice 0 hr hne
  have hvol_eq : volume (⋃ z ∈ S, halfClosedCube (r • intLatticeVec z) r) =
      ∑ z ∈ S, volume (halfClosedCube (r • intLatticeVec z) r) :=
    measure_biUnion_finset hdisj fun z _ ↦ measurableSet_halfClosedCube _ r
  rw [hvol_eq]
  have hsum_eq : ∑ z ∈ S, volume (halfClosedCube (r • intLatticeVec z) r) =
      (S.card : ENNReal) * ENNReal.ofReal (r ^ d) := by
    simp only [volume_halfClosedCube _ hr, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg hr d)]

private lemma ncard_inter_biUnion_lattice_cubes {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hloc : ProbabilityTheory.IsLocallyFiniteSet A) {r : ℝ} (hr : 0 ≤ r) (S : Finset (Fin d → ℤ)) :
    (A ∩ (⋃ z ∈ S, halfClosedCube (r • intLatticeVec z) r)).ncard =
      ∑ z ∈ S, (A ∩ halfClosedCube (r • intLatticeVec z) r).ncard := by
  rw [Set.inter_iUnion₂]
  refine ncard_biUnion_finset_of_pairwiseDisjoint_local S _ ?_
    (fun z ↦ inter_halfClosedCube_finite_of_isLocallyFiniteSet hloc _ r)
  intro z₁ _ z₂ _ hne
  have hdisj : Disjoint (halfClosedCube (r • intLatticeVec z₁) r)
      (halfClosedCube (r • intLatticeVec z₂) r) := by
    simpa only [zero_add] using pairwiseDisjoint_halfClosedCube_intLattice 0 hr hne
  exact hdisj.mono Set.inter_subset_right Set.inter_subset_right

/-- Uniform asymptotic Euclidean ball density at `density hA hA_ne`: for every nonempty roughly
shift-invariant set `A ⊆ ℝ^d` (`d ≥ 1`), the ball density `#(A ∩ B(x, T)) / m_d(B(x, T))`
converges to `density hA hA_ne` as `T → ∞`, uniformly in `x ∈ ℝ^d`. -/
theorem tendstoUniformly_ball_density {d : ℕ} [NeZero d] {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsRoughlyShiftInvariant A) (hA_ne : A.Nonempty) :
    TendstoUniformly
      (fun T : ℝ ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
        ((A ∩ Metric.ball x T).ncard : ℝ) / (volume (Metric.ball x T)).toReal)
      (fun _ ↦ density hA hA_ne) atTop := by
  let D : ℝ := density hA hA_ne
  have hD_pos : 0 < D := density_pos hA hA_ne
  have hcube_unif := tendstoUniformly_cube_density hA hA_ne
  let ω : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
      MeasureTheory.measure_ball_lt_top.ne
  have hvol_ball : ∀ (x : EuclideanSpace ℝ (Fin d)) {R : ℝ}, 0 < R →
      (volume (Metric.ball x R)).toReal = R ^ d * ω := by
    intro x R hR
    have hhaar := Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin d))) x hR
    rw [finrank_euclideanSpace_fin] at hhaar
    rw [hhaar, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le d)]
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let δ : ℝ := min (ε / 4) (D / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
  have hδ_le_D : δ ≤ D / 2 := min_le_right _ _
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hcube_unif) δ hδ_pos)
  have hev_upper : ∀ᶠ T : ℝ in atTop,
      (D + δ) * ((T + Real.sqrt T * Real.sqrt d) / T) ^ d < D + ε := by
    have hlim : Tendsto (fun T : ℝ ↦
        (D + δ) * ((T + Real.sqrt T * Real.sqrt d) / T) ^ d) atTop (nhds (D + δ)) := by
      simpa using (tendsto_add_sqrt_div_pow d).const_mul (D + δ)
    exact hlim.eventually (gt_mem_nhds (by linarith))
  have hev_lower : ∀ᶠ T : ℝ in atTop,
      D - ε < (D - δ) * ((T - Real.sqrt T * Real.sqrt d) / T) ^ d := by
    have hlim : Tendsto (fun T : ℝ ↦
        (D - δ) * ((T - Real.sqrt T * Real.sqrt d) / T) ^ d) atTop (nhds (D - δ)) := by
      simpa using (tendsto_sub_sqrt_div_pow d).const_mul (D - δ)
    exact hlim.eventually (lt_mem_nhds (by linarith))
  have hev_r : ∀ᶠ T : ℝ in atTop, max r₀ 1 ≤ Real.sqrt T := by
    rw [eventually_atTop]
    refine ⟨(max r₀ 1) ^ 2, fun T hT ↦ ?_⟩
    rw [← Real.sqrt_sq (le_trans zero_le_one (le_max_right r₀ 1))]
    exact Real.sqrt_le_sqrt hT
  have hev_sub : ∀ᶠ T : ℝ in atTop, 0 < T - Real.sqrt T * Real.sqrt d := by
    rw [eventually_atTop]
    refine ⟨(Real.sqrt d + 1) ^ 2, fun T hT ↦ ?_⟩
    have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT
    have hsq : Real.sqrt d + 1 ≤ Real.sqrt T := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt d + 1)]
      exact Real.sqrt_le_sqrt hT
    have hmul : Real.sqrt T * Real.sqrt d < Real.sqrt T * Real.sqrt T :=
      mul_lt_mul_of_pos_left (by linarith) (Real.sqrt_pos.mpr hTpos)
    rw [Real.mul_self_sqrt hTpos.le] at hmul
    linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev_r, hev_sub, hev_upper, hev_lower]
    with T hT_pos hsqrt_ge hsub_pos hup_eps hlo_eps x
  let r : ℝ := Real.sqrt T
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hT_pos
  have hr_ge : r₀ ≤ r := le_trans (le_max_left r₀ 1) hsqrt_ge
  have hcube_bound : ∀ y : EuclideanSpace ℝ (Fin d),
      (D - δ) * r ^ d ≤ ((A ∩ halfClosedCube y r).ncard : ℝ) ∧
      ((A ∩ halfClosedCube y r).ncard : ℝ) ≤ (D + δ) * r ^ d := by
    intro y
    have hdist := hr₀ r hr_ge y
    rw [Real.dist_eq, abs_lt, Real.rpow_neg hr_pos.le, Real.rpow_natCast, inv_mul_eq_div] at hdist
    exact ⟨le_of_lt ((lt_div_iff₀ (pow_pos hr_pos d)).mp (by linarith)),
      le_of_lt ((div_lt_iff₀ (pow_pos hr_pos d)).mp (by linarith))⟩
  obtain ⟨S_up, hS_up_cov, hS_up_sub⟩ := exists_cube_cover_ball (R := T) x hr_pos
  have hcard_up : ((A ∩ Metric.ball x T).ncard : ℝ) ≤ (D + δ) * ((S_up.card : ℝ) * r ^ d) := by
    have hfin_union : (A ∩ (⋃ z ∈ S_up, halfClosedCube (r • intLatticeVec z) r)).Finite := by
      rw [Set.inter_iUnion₂]
      exact S_up.finite_toSet.biUnion fun z _ ↦
        inter_halfClosedCube_finite_of_isLocallyFiniteSet hA.isLocallyFiniteSet _ r
    have hmonoR : ((A ∩ Metric.ball x T).ncard : ℝ) ≤
        ∑ z ∈ S_up, ((A ∩ halfClosedCube (r • intLatticeVec z) r).ncard : ℝ) := by
      have hcast : ((A ∩ (⋃ z ∈ S_up, halfClosedCube (r • intLatticeVec z) r)).ncard : ℝ) =
          ∑ z ∈ S_up, ((A ∩ halfClosedCube (r • intLatticeVec z) r).ncard : ℝ) := by
        rw [ncard_inter_biUnion_lattice_cubes hA.isLocallyFiniteSet hr_pos.le S_up]
        push_cast; rfl
      rw [← hcast]
      exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_right A hS_up_cov) hfin_union
    calc ((A ∩ Metric.ball x T).ncard : ℝ)
        ≤ ∑ z ∈ S_up, ((A ∩ halfClosedCube (r • intLatticeVec z) r).ncard : ℝ) := hmonoR
      _ ≤ ∑ _z ∈ S_up, ((D + δ) * r ^ d) := Finset.sum_le_sum fun z _ ↦ (hcube_bound _).2
      _ = (D + δ) * ((S_up.card : ℝ) * r ^ d) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hvol_up : (S_up.card : ℝ) * r ^ d ≤ (T + r * Real.sqrt d) ^ d * ω := by
    rw [← volume_biUnion_lattice_cubes hr_pos.le S_up,
      ← hvol_ball x (by positivity : 0 < T + r * Real.sqrt d)]
    exact ENNReal.toReal_mono MeasureTheory.measure_ball_lt_top.ne (measure_mono hS_up_sub)
  have hupper_final :
      ((A ∩ Metric.ball x T).ncard : ℝ) / (volume (Metric.ball x T)).toReal < D + ε := by
    rw [hvol_ball x hT_pos]
    have hden_pos : 0 < T ^ d * ω := mul_pos (pow_pos hT_pos d) hω_pos
    calc ((A ∩ Metric.ball x T).ncard : ℝ) / (T ^ d * ω)
        ≤ ((D + δ) * ((S_up.card : ℝ) * r ^ d)) / (T ^ d * ω) :=
          div_le_div_of_nonneg_right hcard_up hden_pos.le
      _ ≤ ((D + δ) * ((T + r * Real.sqrt d) ^ d * ω)) / (T ^ d * ω) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvol_up (by linarith)) hden_pos.le
      _ = (D + δ) * ((T + r * Real.sqrt d) / T) ^ d := by
          rw [div_pow]; field_simp [hT_pos.ne', hω_pos.ne']
      _ < D + ε := hup_eps
  obtain ⟨S_lo, hS_lo_cov, hS_lo_sub⟩ := exists_cube_cover_ball (R := T - r * Real.sqrt d) x hr_pos
  have hS_lo_in_T : (⋃ z ∈ S_lo, halfClosedCube (r • intLatticeVec z) r) ⊆ Metric.ball x T := by
    have hr_cancel : T - r * Real.sqrt d + r * Real.sqrt d = T := sub_add_cancel _ _
    rwa [hr_cancel] at hS_lo_sub
  have hcard_lo : (D - δ) * ((S_lo.card : ℝ) * r ^ d) ≤ ((A ∩ Metric.ball x T).ncard : ℝ) := by
    have hmonoR : ∑ z ∈ S_lo, ((A ∩ halfClosedCube (r • intLatticeVec z) r).ncard : ℝ) ≤
        ((A ∩ Metric.ball x T).ncard : ℝ) := by
      have hcast : ((A ∩ (⋃ z ∈ S_lo, halfClosedCube (r • intLatticeVec z) r)).ncard : ℝ) =
          ∑ z ∈ S_lo, ((A ∩ halfClosedCube (r • intLatticeVec z) r).ncard : ℝ) := by
        rw [ncard_inter_biUnion_lattice_cubes hA.isLocallyFiniteSet hr_pos.le S_lo]
        push_cast; rfl
      rw [← hcast]
      exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_right A hS_lo_in_T)
        (inter_ball_finite_of_isLocallyFiniteSet hA.isLocallyFiniteSet x T)
    calc (D - δ) * ((S_lo.card : ℝ) * r ^ d)
        = ∑ _z ∈ S_lo, ((D - δ) * r ^ d) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ z ∈ S_lo, ((A ∩ halfClosedCube (r • intLatticeVec z) r).ncard : ℝ) :=
          Finset.sum_le_sum fun z _ ↦ (hcube_bound _).1
      _ ≤ ((A ∩ Metric.ball x T).ncard : ℝ) := hmonoR
  have hvol_lo : (T - r * Real.sqrt d) ^ d * ω ≤ (S_lo.card : ℝ) * r ^ d := by
    rw [← volume_biUnion_lattice_cubes hr_pos.le S_lo, ← hvol_ball x hsub_pos]
    have hfin_vol : volume (⋃ z ∈ S_lo, halfClosedCube (r • intLatticeVec z) r) ≠ ⊤ :=
      ne_top_of_le_ne_top MeasureTheory.measure_ball_lt_top.ne (measure_mono hS_lo_in_T)
    exact ENNReal.toReal_mono hfin_vol (measure_mono hS_lo_cov)
  have hlower_final :
      D - ε < ((A ∩ Metric.ball x T).ncard : ℝ) / (volume (Metric.ball x T)).toReal := by
    rw [hvol_ball x hT_pos]
    have hden_pos : 0 < T ^ d * ω := mul_pos (pow_pos hT_pos d) hω_pos
    calc D - ε
        < (D - δ) * ((T - r * Real.sqrt d) / T) ^ d := hlo_eps
      _ = ((D - δ) * ((T - r * Real.sqrt d) ^ d * ω)) / (T ^ d * ω) := by
          rw [div_pow]; field_simp [hT_pos.ne', hω_pos.ne']
      _ ≤ ((D - δ) * ((S_lo.card : ℝ) * r ^ d)) / (T ^ d * ω) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvol_lo (by linarith)) hden_pos.le
      _ ≤ ((A ∩ Metric.ball x T).ncard : ℝ) / (T ^ d * ω) :=
          div_le_div_of_nonneg_right hcard_lo hden_pos.le
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Existence of a uniform strictly positive asymptotic Euclidean ball density: for every nonempty
roughly shift-invariant set `A ⊆ ℝ^d` (`d ≥ 1`), there exists `D > 0` such that
`#(A ∩ B(x, T)) / m_d(B(x, T)) → D` as `T → ∞`, uniformly with respect to `x ∈ ℝ^d`. -/
theorem theorem_1 {d : ℕ} [NeZero d] {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsRoughlyShiftInvariant A) (hA_ne : A.Nonempty) :
    ∃ D : ℝ, 0 < D ∧
      TendstoUniformly
        (fun T : ℝ ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
          ((A ∩ Metric.ball x T).ncard : ℝ) / (volume (Metric.ball x T)).toReal)
        (fun _ ↦ D) atTop :=
  ⟨density hA hA_ne, density_pos hA hA_ne, tendstoUniformly_ball_density hA hA_ne⟩

end Papers.arxiv_2510_11061

end
