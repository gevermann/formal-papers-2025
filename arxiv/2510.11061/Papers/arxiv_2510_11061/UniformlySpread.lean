module

public import PaperLib.Combinatorics.Quiver.SkewFlow
public import Papers.arxiv_2510_11061.CubeDensity

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Uniformly Spread Structure of Roughly Shift-Invariant Sets

Formalization under standard Lean axioms of Section 4 (Theorem 2 and Theorem 3) and the
ball-asymptotic Corollary (Section 2, equation `\label{D}` and Corollary) of A. Dudko and
S. Favorov, *A new description of uniformly spread discrete sets*
(`arXiv:2510.11061`, `PPF63.tex`, lines 171–190 and 326–533).

## Main declarations

- **Roughly shift-invariant sets are uniformly spread (Theorem 2)**:
  `Papers.arxiv_2510_11061.IsRoughlyShiftInvariant.isUniformlySpread`,
  `Papers.arxiv_2510_11061.IsRoughlyShiftInvariant.exists_isUniformlySpread`,
  `Papers.arxiv_2510_11061.theorem_2`.
- **Direct Euclidean ball discrepancy and asymptotic Corollary**:
  `Papers.arxiv_2510_11061.ball_discrepancy_of_equiv_scaledIntLattice`,
  `Papers.arxiv_2510_11061.isUniformlySpread_ball_discrepancy`,
  `Papers.arxiv_2510_11061.isUniformlySpread_ball_annulus_discrepancy`,
  `Papers.arxiv_2510_11061.corollary_ball_asymptotic`.
- **Integer skew-symmetric flow rounding on locally finite directed graphs (Theorem 3)**:
  `Papers.arxiv_2510_11061.theorem_3`.

## Source correspondence

Corresponds to `PPF63.tex` (`arXiv:2510.11061`):
- Section 2 & Section 4, Theorem 2 (`\label{T2}`, `lines 171–176, 326–517`):
  `Papers.arxiv_2510_11061.IsRoughlyShiftInvariant.isUniformlySpread`,
  `Papers.arxiv_2510_11061.IsRoughlyShiftInvariant.exists_isUniformlySpread`,
  `Papers.arxiv_2510_11061.theorem_2`.
- Section 2, equation `\label{D}` (`lines 180–183`):
  `Papers.arxiv_2510_11061.isUniformlySpread_ball_annulus_discrepancy` (proved directly from the
  bounded-displacement bijection onto the scaled lattice without invoking Laczkovich's full
  measure-theoretic characterization).
- Section 2, Corollary (`lines 185–190`):
  `Papers.arxiv_2510_11061.isUniformlySpread_ball_discrepancy`,
  `Papers.arxiv_2510_11061.corollary_ball_asymptotic`.
- Section 4, Theorem 3 (`\label{T3}`, `lines 525–533`):
  `Papers.arxiv_2510_11061.theorem_3` (generalizing the source statement by omitting the unused
  countability assumption on the vertex set `V`, deduced directly from
  `Quiver.exists_int_isSkewFlow_floor_or_floor_add_one`).

## Formalization Notes

In `PPF63.tex` (`arXiv:2510.11061`), Theorem 2 (`\label{T2}`,
lines 171–176) and the Corollary (lines 185–190) omit the nonemptiness hypothesis `A.Nonempty`
(the empty set is roughly shift-invariant with density `0` and admits no bijection onto
`D ^ (-1 / d) · ℤ^d`), and line 172 contains a minor typographical slip writing "a bijection `Θ`
from `ℕ` onto `D ^ (-1/d) ℤ^d`" before evaluating `Θ(a)` at `a ∈ A` on line 174. Accordingly,
`Papers.arxiv_2510_11061.theorem_2` and `Papers.arxiv_2510_11061.corollary_ball_asymptotic`
include `hA_ne : A.Nonempty` and state `Θ` on `A`. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2510_11061

open Filter MeasureTheory

/-! ### Private `ℓ^∞`-unit-distance graph on `ℤ^d` -/

private def infUnitGraph (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj i j := i ≠ j ∧ ∀ r : Fin d, |i r - j r| ≤ 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun r ↦ by rw [abs_sub_comm]; exact h.2 r⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def infNeighborFinset {d : ℕ} (i : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun r : Fin d ↦ Finset.Icc (i r - 1) (i r + 1)).erase i

private lemma mem_infNeighborFinset {d : ℕ} (i j : Fin d → ℤ) :
    j ∈ infNeighborFinset i ↔ (infUnitGraph d).Adj i j := by
  simp only [infNeighborFinset, Finset.mem_erase, Fintype.mem_piFinset, Finset.mem_Icc,
    infUnitGraph]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne.symm, fun r ↦ ?_⟩
    obtain ⟨h1, h2⟩ := h r
    rw [abs_le]
    exact ⟨by omega, by omega⟩
  · rintro ⟨hne, h⟩
    refine ⟨hne.symm, fun r ↦ ?_⟩
    have hr := abs_le.mp (h r)
    exact ⟨by omega, by omega⟩

private instance instFintypeNeighborSetInfUnitGraph (d : ℕ) (i : Fin d → ℤ) :
    Fintype ((infUnitGraph d).neighborSet i) :=
  Fintype.ofFinset (infNeighborFinset i) fun j ↦ by
    rw [SimpleGraph.mem_neighborSet, mem_infNeighborFinset]

private lemma neighborFinset_infUnitGraph {d : ℕ} (i : Fin d → ℤ) :
    (infUnitGraph d).neighborFinset i = infNeighborFinset i := by
  ext j
  rw [SimpleGraph.mem_neighborFinset, mem_infNeighborFinset]

private lemma card_neighborFinset_infUnitGraph_le {d : ℕ} (i : Fin d → ℤ) :
    ((infUnitGraph d).neighborFinset i).card ≤ 3 ^ d := by
  rw [neighborFinset_infUnitGraph]
  calc (infNeighborFinset i).card
      ≤ (Fintype.piFinset fun r : Fin d ↦ Finset.Icc (i r - 1) (i r + 1)).card :=
        Finset.card_erase_le
    _ = 3 ^ d := by
        rw [Fintype.card_piFinset]
        have h3 : ∀ r : Fin d, (Finset.Icc (i r - 1) (i r + 1)).card = 3 := fun r ↦ by
          rw [Int.card_Icc]
          omega
        simp [h3]

/-! ### Private cube-index and parameter-selection helpers -/

private lemma exists_good_cube_size {d : ℕ} [NeZero d] {L K : ℕ} (hL : 0 < L) :
    ∃ N : ℕ,
      2 * L ∣ N ∧
      2 * L < N ∧
      (d : ℝ) * 2 ^ d * (L : ℝ) * (K : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 2) ∧
      3 ^ d * ((N : ℝ) ^ ((d : ℝ) - 1 / 2) + 1) < ((N : ℝ) / (2 * (L : ℝ))) ^ d := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let M : ℝ := max ((d : ℝ) * 2 ^ d * (L : ℝ) * (K : ℝ)) (2 * (6 * (L : ℝ)) ^ d)
  have hM_nonneg : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  let m : ℕ := max 2 (Nat.floor (M ^ 2) + 1)
  let N : ℕ := 2 * L * m
  have hm_ge2 : 2 ≤ m := le_max_left _ _
  have h2L_pos : 0 < 2 * L := by omega
  have h2L_lt_N : 2 * L < N := by
    have : 2 * L * 1 < 2 * L * m := Nat.mul_lt_mul_of_pos_left (by omega) h2L_pos
    simpa [N] using this
  have hN_pos : 0 < N := lt_trans h2L_pos h2L_lt_N
  have hN_cast_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hM_lt_sqrt : M < (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : M ^ 2 < ((Nat.floor (M ^ 2) + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one (M ^ 2)
    have h2 : ((Nat.floor (M ^ 2) + 1 : ℕ) : ℝ) ≤ (m : ℝ) :=
      Nat.cast_le.mpr (le_max_right 2 (Nat.floor (M ^ 2) + 1))
    have h3 : (m : ℝ) ≤ (N : ℝ) := by
      have : 1 * m ≤ (2 * L) * m := Nat.mul_le_mul_right m (by omega)
      exact_mod_cast (by simpa [N] using this : m ≤ N)
    have hlt : M ^ 2 < (N : ℝ) := by linarith
    have hsqrt : M < Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq hM_nonneg]
      exact Real.sqrt_lt_sqrt (sq_nonneg M) hlt
    rwa [Real.sqrt_eq_rpow] at hsqrt
  have hcond1 : (d : ℝ) * 2 ^ d * (L : ℝ) * (K : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 2) :=
    lt_of_le_of_lt (le_max_left _ _) hM_lt_sqrt
  have hcond2 : 2 * (6 * (L : ℝ)) ^ d < (N : ℝ) ^ ((1 : ℝ) / 2) :=
    lt_of_le_of_lt (le_max_right _ _) hM_lt_sqrt
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
  have hsub_nonneg : (0 : ℝ) ≤ (d : ℝ) - 1 / 2 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    linarith
  have hone_le : (1 : ℝ) ≤ (N : ℝ) ^ ((d : ℝ) - 1 / 2) := Real.one_le_rpow hN_ge1 hsub_nonneg
  have hrpow_mul : (N : ℝ) ^ ((d : ℝ) - 1 / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) ^ d := by
    rw [← Real.rpow_add hN_cast_pos]
    have hexp : ((d : ℝ) - 1 / 2) + (1 : ℝ) / 2 = (d : ℝ) := by ring
    rw [hexp, Real.rpow_natCast]
  have hL_cast_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have h2Ld_pos : (0 : ℝ) < (2 * (L : ℝ)) ^ d := by positivity
  have h6L : (6 * (L : ℝ)) ^ d = 3 ^ d * (2 * (L : ℝ)) ^ d := by
    rw [← mul_pow]
    congr 1
    ring
  have hcond3 : 3 ^ d * ((N : ℝ) ^ ((d : ℝ) - 1 / 2) + 1) < ((N : ℝ) / (2 * (L : ℝ))) ^ d := by
    rw [div_pow, lt_div_iff₀ h2Ld_pos]
    have hpos_rpow : (0 : ℝ) < (N : ℝ) ^ ((d : ℝ) - 1 / 2) := Real.rpow_pos_of_pos hN_cast_pos _
    calc 3 ^ d * ((N : ℝ) ^ ((d : ℝ) - 1 / 2) + 1) * (2 * (L : ℝ)) ^ d
        ≤ 3 ^ d * (2 * (N : ℝ) ^ ((d : ℝ) - 1 / 2)) * (2 * (L : ℝ)) ^ d := by
          gcongr
          linarith
      _ = (2 * (3 ^ d * (2 * (L : ℝ)) ^ d)) * (N : ℝ) ^ ((d : ℝ) - 1 / 2) := by ring
      _ = (2 * (6 * (L : ℝ)) ^ d) * (N : ℝ) ^ ((d : ℝ) - 1 / 2) := by rw [← h6L]
      _ < (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((d : ℝ) - 1 / 2) :=
          mul_lt_mul_of_pos_right hcond2 hpos_rpow
      _ = (N : ℝ) ^ d := by rw [mul_comm, hrpow_mul]
  exact ⟨N, dvd_mul_right _ _, h2L_lt_N, hcond1, hcond3⟩

private noncomputable def cubeIdx {d : ℕ} (N : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun r ↦ ⌊x r / (N : ℝ)⌋

private lemma mem_halfClosedCube_cubeIdx {d : ℕ} {N : ℕ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ halfClosedCube ((N : ℝ) • intLatticeVec (cubeIdx N x)) (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  intro r
  simp only [PiLp.smul_apply, smul_eq_mul, intLatticeVec_apply, cubeIdx]
  have h1 : (⌊x r / (N : ℝ)⌋ : ℝ) ≤ x r / (N : ℝ) := Int.floor_le _
  have h2 : x r / (N : ℝ) < (⌊x r / (N : ℝ)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hlo : (N : ℝ) * (⌊x r / (N : ℝ)⌋ : ℝ) ≤ x r := by
    have := (le_div_iff₀ hNpos).mp h1
    linarith
  have hhi : x r < (N : ℝ) * (⌊x r / (N : ℝ)⌋ : ℝ) + (N : ℝ) := by
    have := (div_lt_iff₀ hNpos).mp h2
    linarith
  exact ⟨hlo, hhi⟩

private lemma eq_cubeIdx_of_mem_halfClosedCube {d : ℕ} {N : ℕ} (hN : 0 < N)
    {i : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ halfClosedCube ((N : ℝ) • intLatticeVec i) (N : ℝ)) :
    i = cubeIdx N x := by
  by_contra hne
  have hdisj : Disjoint (halfClosedCube ((N : ℝ) • intLatticeVec i) (N : ℝ))
      (halfClosedCube ((N : ℝ) • intLatticeVec (cubeIdx N x)) (N : ℝ)) := by
    simpa only [zero_add] using
      pairwiseDisjoint_halfClosedCube_intLattice (0 : EuclideanSpace ℝ (Fin d))
        (Nat.cast_nonneg N) hne
  exact Set.disjoint_left.mp hdisj hx (mem_halfClosedCube_cubeIdx hN x)

private lemma ncard_biUnion_finset_of_pairwiseDisjoint_sub {α β : Type*}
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

/-! ### Private Stage 1: Per-shift flux balance and Tychonoff limit flow -/

private lemma shift_near_cube_indices {d : ℕ} {L N : ℕ} (h2L_lt_N : 2 * L < N)
    {x j i : Fin d → ℤ} {a b : EuclideanSpace ℝ (Fin d)}
    (haj : a ∈ halfClosedCube ((N : ℝ) • intLatticeVec j) (N : ℝ))
    (hbix : b ∈ halfClosedCube ((N : ℝ) • intLatticeVec (i + x)) (N : ℝ))
    (hshift : ‖WithLp.ofLp (a + (N : ℝ) • intLatticeVec x - b)‖ < (L : ℝ)) :
    ∀ r : Fin d, |i r - j r| ≤ 1 := by
  have hN_cast_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_lt_N : (L : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : L < N)
  intro r
  have hLpos : (0 : ℝ) < (L : ℝ) := lt_of_le_of_lt (norm_nonneg _) hshift
  have hr_norm : ‖(a + (N : ℝ) • intLatticeVec x - b) r‖ < (L : ℝ) :=
    (pi_norm_lt_iff hLpos).mp hshift r
  rw [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intLatticeVec_apply,
    Real.norm_eq_abs, abs_lt] at hr_norm
  obtain ⟨hj1, hj2⟩ := haj r
  obtain ⟨hi1, hi2⟩ := hbix r
  simp only [PiLp.smul_apply, smul_eq_mul, intLatticeVec_apply, Pi.add_apply, Int.cast_add]
    at hj1 hj2 hi1 hi2
  have hdiff1 : (N : ℝ) * ((j r - i r : ℤ) : ℝ) < 2 * (N : ℝ) := by push_cast; linarith
  have hdiff2 : (N : ℝ) * ((i r - j r : ℤ) : ℝ) < 2 * (N : ℝ) := by push_cast; linarith
  have h1 : ((j r - i r : ℤ) : ℝ) < 2 := by nlinarith
  have h2 : ((i r - j r : ℤ) : ℝ) < 2 := by nlinarith
  have h1Z : j r - i r < 2 := by exact_mod_cast h1
  have h2Z : i r - j r < 2 := by exact_mod_cast h2
  rw [abs_le]
  exact ⟨by omega, by omega⟩

private lemma shift_flux_shell_bound {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB_loc : ProbabilityTheory.IsLocallyFiniteSet B) {L N : ℕ}
    (hshell : ∀ x : EuclideanSpace ℝ (Fin d),
      ((B ∩ (halfClosedCube (x - (L : ℝ) • onesVec d) ((N + 2 * L : ℕ) : ℝ) \
        halfClosedCube x N)).ncard : ℝ) < (N : ℝ) ^ ((d : ℝ) - 1 / 2))
    {x j i : Fin d → ℤ} (hadj : (infUnitGraph d).Adj i j) (σ : B ≃ B)
    (hσ : ∀ a : B,
      ‖WithLp.ofLp ((a : EuclideanSpace ℝ (Fin d)) + (N : ℝ) • intLatticeVec x -
        (σ a : EuclideanSpace ℝ (Fin d)))‖ < (L : ℝ)) :
    (({a : B | (a : EuclideanSpace ℝ (Fin d)) ∈
          halfClosedCube ((N : ℝ) • intLatticeVec j) (N : ℝ)} ∩
        σ ⁻¹' {a : B | (a : EuclideanSpace ℝ (Fin d)) ∈
          halfClosedCube ((N : ℝ) • intLatticeVec (i + x)) (N : ℝ)}).ncard : ℝ) <
      (N : ℝ) ^ ((d : ℝ) - 1 / 2) := by
  let Q : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ halfClosedCube ((N : ℝ) • intLatticeVec k) (N : ℝ)
  let S : Set B := {a : B | (a : EuclideanSpace ℝ (Fin d)) ∈ Q j} ∩
    σ ⁻¹' {a : B | (a : EuclideanSpace ℝ (Fin d)) ∈ Q (i + x)}
  have hsub : (Subtype.val ∘ σ) '' S ⊆
      B ∩ (halfClosedCube ((N : ℝ) • intLatticeVec (j + x) - (L : ℝ) • onesVec d)
        ((N + 2 * L : ℕ) : ℝ) \ Q (j + x)) := by
    rintro y ⟨a, ⟨haj, haix⟩, rfl⟩
    refine ⟨(σ a).2, ?_, ?_⟩
    · intro r
      have hlt := hσ a
      have hLpos : (0 : ℝ) < (L : ℝ) := lt_of_le_of_lt (norm_nonneg _) hlt
      have hr_norm : ‖((a : EuclideanSpace ℝ (Fin d)) + (N : ℝ) • intLatticeVec x -
          (σ a : EuclideanSpace ℝ (Fin d))) r‖ < (L : ℝ) := (pi_norm_lt_iff hLpos).mp hlt r
      rw [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intLatticeVec_apply,
        Real.norm_eq_abs, abs_lt] at hr_norm
      obtain ⟨hj1, hj2⟩ := haj r
      simp only [PiLp.smul_apply, smul_eq_mul, intLatticeVec_apply] at hj1 hj2
      simp only [Function.comp_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        intLatticeVec_apply, onesVec_apply, mul_one, Pi.add_apply, Int.cast_add, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat]
      exact ⟨by linarith, by linarith⟩
    · intro hmem
      have hne : i + x ≠ j + x := fun heq ↦ hadj.1 (add_right_cancel heq)
      have hdisj : Disjoint (Q (i + x)) (Q (j + x)) := by
        simpa only [Q, zero_add] using
          pairwiseDisjoint_halfClosedCube_intLattice (0 : EuclideanSpace ℝ (Fin d))
            (Nat.cast_nonneg N) hne
      exact Set.disjoint_left.mp hdisj haix hmem
  have hinj : Function.Injective (Subtype.val ∘ σ) := Subtype.val_injective.comp σ.injective
  have hfin_sh : (B ∩ (halfClosedCube ((N : ℝ) • intLatticeVec (j + x) - (L : ℝ) • onesVec d)
      ((N + 2 * L : ℕ) : ℝ) \ Q (j + x))).Finite :=
    (inter_halfClosedCube_finite_of_isLocallyFiniteSet hB_loc _ _).subset
      (Set.inter_subset_inter_right B Set.sdiff_subset)
  have hle : S.ncard ≤
      (B ∩ (halfClosedCube ((N : ℝ) • intLatticeVec (j + x) - (L : ℝ) • onesVec d)
        ((N + 2 * L : ℕ) : ℝ) \ Q (j + x))).ncard := by
    rw [← Set.ncard_image_of_injective S hinj]
    exact Set.ncard_le_ncard hsub hfin_sh
  exact lt_of_le_of_lt (Nat.cast_le.mpr hle) (hshell ((N : ℝ) • intLatticeVec (j + x)))

private lemma shift_flux_balance {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB_loc : ProbabilityTheory.IsLocallyFiniteSet B) {L N : ℕ} (h2L_lt_N : 2 * L < N)
    (hshell : ∀ x : EuclideanSpace ℝ (Fin d),
      ((B ∩ (halfClosedCube (x - (L : ℝ) • onesVec d) ((N + 2 * L : ℕ) : ℝ) \
        halfClosedCube x N)).ncard : ℝ) < (N : ℝ) ^ ((d : ℝ) - 1 / 2))
    (x : Fin d → ℤ) (σ : B ≃ B)
    (hσ : ∀ a : B,
      ‖WithLp.ofLp ((a : EuclideanSpace ℝ (Fin d)) + (N : ℝ) • intLatticeVec x -
        (σ a : EuclideanSpace ℝ (Fin d)))‖ < (L : ℝ)) :
    let P : (Fin d → ℤ) → ℕ := fun i ↦
      (B ∩ halfClosedCube ((N : ℝ) • intLatticeVec i) (N : ℝ)).ncard
    ∃ px : (Fin d → ℤ) → (Fin d → ℤ) → ℝ,
      (∀ i j, px j i = -px i j) ∧
      (∀ i j, |px i j| ≤ (N : ℝ) ^ ((d : ℝ) - 1 / 2)) ∧
      (∀ i, (P (i + x) : ℝ) = (P i : ℝ) - ∑ j ∈ (infUnitGraph d).neighborFinset i, px i j) := by
  classical
  intro P
  have hN_pos : 0 < N := by omega
  let Q : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ halfClosedCube ((N : ℝ) • intLatticeVec i) (N : ℝ)
  let BQ : (Fin d → ℤ) → Set B := fun i ↦ {a : B | (a : EuclideanSpace ℝ (Fin d)) ∈ Q i}
  let M : (Fin d → ℤ) → (Fin d → ℤ) → Set B := fun j i ↦ BQ j ∩ σ ⁻¹' (BQ (i + x))
  have hBQ_fin : ∀ i, (BQ i).Finite := fun i ↦
    ((inter_halfClosedCube_finite_of_isLocallyFiniteSet hB_loc ((N : ℝ) • intLatticeVec i)
        (N : ℝ)).preimage
      Subtype.val_injective.injOn).subset (fun a ha ↦ ⟨a.2, ha⟩)
  have hBQ_ncard : ∀ i, (BQ i).ncard = P i := fun i ↦ by
    have himg : Subtype.val '' BQ i = B ∩ Q i := by
      ext y
      simp only [Set.mem_image, BQ, Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ⟨a.2, ha⟩, fun ⟨hyB, hyQ⟩ ↦ ⟨⟨y, hyB⟩, hyQ, rfl⟩⟩
    rw [← Set.ncard_image_of_injective (BQ i) Subtype.val_injective, himg]
  have hM_fin : ∀ j i, (M j i).Finite := fun j i ↦ (hBQ_fin j).subset Set.inter_subset_left
  have hM_near : ∀ {j i : Fin d → ℤ} {a : B}, a ∈ M j i → ∀ r : Fin d, |i r - j r| ≤ 1 :=
    fun ⟨haj, haix⟩ ↦ shift_near_cube_indices h2L_lt_N haj haix (hσ _)
  have hM_shell : ∀ {j i : Fin d → ℤ}, (infUnitGraph d).Adj i j →
      ((M j i).ncard : ℝ) < (N : ℝ) ^ ((d : ℝ) - 1 / 2) :=
    fun hadj ↦ shift_flux_shell_bound hB_loc hshell hadj σ hσ
  have hPi_part : ∀ i : Fin d → ℤ,
      P i = (M i i).ncard + ∑ j ∈ (infUnitGraph d).neighborFinset i, (M i j).ncard := by
    intro i
    let S : Finset (Fin d → ℤ) := insert i ((infUnitGraph d).neighborFinset i)
    have hnotmem : i ∉ (infUnitGraph d).neighborFinset i := by
      rw [SimpleGraph.mem_neighborFinset]; exact (infUnitGraph d).loopless.irrefl i
    have hcov : BQ i = ⋃ j ∈ S, M i j := by
      ext a
      simp only [Set.mem_iUnion, exists_prop, M, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro hai
        let j : Fin d → ℤ := cubeIdx N (σ a : EuclideanSpace ℝ (Fin d)) - x
        have hjx : j + x = cubeIdx N (σ a : EuclideanSpace ℝ (Fin d)) := sub_add_cancel _ _
        have haM : a ∈ M i j := ⟨hai, by rw [hjx]; exact mem_halfClosedCube_cubeIdx hN_pos _⟩
        have hnear := hM_near haM
        have hjS : j ∈ S := by
          simp only [S, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
          by_cases hji : j = i
          · exact Or.inl hji
          · exact Or.inr ⟨Ne.symm hji, fun r ↦ by rw [abs_sub_comm]; exact hnear r⟩
        exact ⟨j, hjS, haM⟩
      · rintro ⟨_, _, hai, _⟩
        exact hai
    have hdisj : Set.Pairwise (S : Set (Fin d → ℤ)) (Function.onFun Disjoint (M i)) := by
      intro j₁ _ j₂ _ hne
      change Disjoint (M i j₁) (M i j₂)
      rw [Set.disjoint_left]
      intro a ⟨_, h1⟩ ⟨_, h2⟩
      have hne' : j₁ + x ≠ j₂ + x := fun heq ↦ hne (add_right_cancel heq)
      have hd : Disjoint (Q (j₁ + x)) (Q (j₂ + x)) := by
        simpa only [Q, zero_add] using
          pairwiseDisjoint_halfClosedCube_intLattice (0 : EuclideanSpace ℝ (Fin d))
            (Nat.cast_nonneg N) hne'
      exact Set.disjoint_left.mp hd h1 h2
    rw [← hBQ_ncard i, hcov, ncard_biUnion_finset_of_pairwiseDisjoint_sub S (M i) hdisj
      (fun j ↦ hM_fin i j), Finset.sum_insert hnotmem]
  have hPix_part : ∀ i : Fin d → ℤ,
      P (i + x) = (M i i).ncard + ∑ j ∈ (infUnitGraph d).neighborFinset i, (M j i).ncard := by
    intro i
    let S : Finset (Fin d → ℤ) := insert i ((infUnitGraph d).neighborFinset i)
    have hnotmem : i ∉ (infUnitGraph d).neighborFinset i := by
      rw [SimpleGraph.mem_neighborFinset]; exact (infUnitGraph d).loopless.irrefl i
    have hcov : BQ (i + x) = ⋃ j ∈ S, σ '' M j i := by
      ext b
      simp only [Set.mem_iUnion, exists_prop, Set.mem_image]
      constructor
      · intro hb
        let a : B := σ.symm b
        let j : Fin d → ℤ := cubeIdx N (a : EuclideanSpace ℝ (Fin d))
        have haM : a ∈ M j i := ⟨mem_halfClosedCube_cubeIdx hN_pos _, by
          change (σ a : EuclideanSpace ℝ (Fin d)) ∈ Q (i + x)
          simpa [a] using (show (b : EuclideanSpace ℝ (Fin d)) ∈ Q (i + x) from hb)⟩
        have hnear := hM_near haM
        have hjS : j ∈ S := by
          simp only [S, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
          by_cases hji : j = i
          · exact Or.inl hji
          · exact Or.inr ⟨Ne.symm hji, hnear⟩
        exact ⟨j, hjS, a, haM, σ.apply_symm_apply b⟩
      · rintro ⟨_, _, a, ⟨_, haix⟩, rfl⟩
        exact haix
    have hdisj : Set.Pairwise (S : Set (Fin d → ℤ))
        (Function.onFun Disjoint fun j ↦ σ '' M j i) := by
      intro j₁ _ j₂ _ hne
      change Disjoint (σ '' M j₁ i) (σ '' M j₂ i)
      rw [Set.disjoint_left]
      rintro _ ⟨a₁, ⟨h1, _⟩, rfl⟩ ⟨a₂, ⟨h2, _⟩, heq⟩
      have haeq : a₁ = a₂ := σ.injective heq.symm
      subst haeq
      have hd : Disjoint (Q j₁) (Q j₂) := by
        simpa only [Q, zero_add] using
          pairwiseDisjoint_halfClosedCube_intLattice (0 : EuclideanSpace ℝ (Fin d))
            (Nat.cast_nonneg N) hne
      exact Set.disjoint_left.mp hd h1 h2
    rw [← hBQ_ncard (i + x), hcov,
      ncard_biUnion_finset_of_pairwiseDisjoint_sub S (fun j ↦ σ '' M j i) hdisj
        (fun j ↦ (hM_fin j i).image σ),
      Finset.sum_insert hnotmem, Set.ncard_image_of_injective _ σ.injective]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ Set.ncard_image_of_injective _ σ.injective
  let px : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun i j ↦
    if (infUnitGraph d).Adj i j then ((M i j).ncard : ℝ) - ((M j i).ncard : ℝ) else 0
  refine ⟨px, fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases h : (infUnitGraph d).Adj i j
    · simp only [px, ite_eq_left h, ite_eq_left h.symm]; ring
    · have h' : ¬ (infUnitGraph d).Adj j i := fun hji ↦ h hji.symm
      simp [px, h, h']
  · by_cases h : (infUnitGraph d).Adj i j
    · simp only [px, ite_eq_left h]
      have h1 : ((M i j).ncard : ℝ) < (N : ℝ) ^ ((d : ℝ) - 1 / 2) := hM_shell h.symm
      have h2 : ((M j i).ncard : ℝ) < (N : ℝ) ^ ((d : ℝ) - 1 / 2) := hM_shell h
      have h1nn : (0 : ℝ) ≤ ((M i j).ncard : ℝ) := Nat.cast_nonneg _
      have h2nn : (0 : ℝ) ≤ ((M j i).ncard : ℝ) := Nat.cast_nonneg _
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · simp only [px, ite_eq_right h, abs_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  · have h1 : (P i : ℝ) = ((M i i).ncard : ℝ) +
        ∑ j ∈ (infUnitGraph d).neighborFinset i, ((M i j).ncard : ℝ) := by
      exact_mod_cast hPi_part i
    have h2 : (P (i + x) : ℝ) = ((M i i).ncard : ℝ) +
        ∑ j ∈ (infUnitGraph d).neighborFinset i, ((M j i).ncard : ℝ) := by
      exact_mod_cast hPix_part i
    have hsum : ∑ j ∈ (infUnitGraph d).neighborFinset i, px i j =
        ∑ j ∈ (infUnitGraph d).neighborFinset i, ((M i j).ncard : ℝ) -
        ∑ j ∈ (infUnitGraph d).neighborFinset i, ((M j i).ncard : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hadj : (infUnitGraph d).Adj i j := (SimpleGraph.mem_neighborFinset _ _ _).mp hj
      simp [px, hadj]
    linarith

private lemma exists_real_skewFlow_of_density_one {d : ℕ} [NeZero d]
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsRoughlyShiftInvariant B) (hB_ne : B.Nonempty)
    (hD1 : density hB hB_ne = 1) {L N : ℕ} (h2L_lt_N : 2 * L < N)
    (hL : ∀ x : EuclideanSpace ℝ (Fin d), ∃ σ : B ≃ B,
      ∀ a : B, ‖WithLp.ofLp ((a : EuclideanSpace ℝ (Fin d)) + x -
        (σ a : EuclideanSpace ℝ (Fin d)))‖ < (L : ℝ))
    (hshell : ∀ x : EuclideanSpace ℝ (Fin d),
      ((B ∩ (halfClosedCube (x - (L : ℝ) • onesVec d) ((N + 2 * L : ℕ) : ℝ) \
        halfClosedCube x N)).ncard : ℝ) < (N : ℝ) ^ ((d : ℝ) - 1 / 2)) :
    let P : (Fin d → ℤ) → ℕ := fun i ↦
      (B ∩ halfClosedCube ((N : ℝ) • intLatticeVec i) (N : ℝ)).ncard
    ∃ p : (Fin d → ℤ) → (Fin d → ℤ) → ℝ,
      (∀ i j, p j i = -p i j) ∧
      (∀ i j, |p i j| ≤ (N : ℝ) ^ ((d : ℝ) - 1 / 2)) ∧
      (∀ i, ∑ j ∈ (infUnitGraph d).neighborFinset i, p i j =
        (((P i : ℤ) - (N ^ d : ℤ) : ℤ) : ℝ)) := by
  intro P
  have hB_loc := hB.isLocallyFiniteSet
  have hN_pos : 0 < N := by omega
  have hN_cast_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  choose σ hσ using fun x : Fin d → ℤ ↦ hL ((N : ℝ) • intLatticeVec x)
  choose px hpx_skew hpx_abs hpx_bal using fun x : Fin d → ℤ ↦
    shift_flux_balance hB_loc h2L_lt_N hshell x (σ x) (hσ x)
  let C : ℝ := (N : ℝ) ^ ((d : ℝ) - 1 / 2)
  have hC_nonneg : 0 ≤ C := Real.rpow_nonneg (Nat.cast_nonneg N) _
  let avg : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun T i j ↦
    (((T + 1 : ℕ) : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Fin (T + 1), px (fun r ↦ (x r : ℤ)) i j
  have havg_mem : ∀ T i j, avg T i j ∈ Set.Icc (-C) C := by
    intro T i j
    rw [Set.mem_Icc]
    have hTpos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) ^ d := by positivity
    have habs : |avg T i j| ≤ C := by
      simp only [avg, abs_mul, abs_inv, abs_of_pos hTpos]
      calc ((((T + 1 : ℕ) : ℝ) ^ d)⁻¹) *
            |∑ x : Fin d → Fin (T + 1), px (fun r ↦ (x r : ℤ)) i j|
          ≤ ((((T + 1 : ℕ) : ℝ) ^ d)⁻¹) *
            ∑ x : Fin d → Fin (T + 1), |px (fun r ↦ (x r : ℤ)) i j| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hTpos.le)
        _ ≤ ((((T + 1 : ℕ) : ℝ) ^ d)⁻¹) * ∑ _x : Fin d → Fin (T + 1), C :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun x _ ↦ hpx_abs (fun r ↦ (x r : ℤ)) i j)
              (inv_nonneg.mpr hTpos.le)
        _ = C := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow]
            field_simp [hTpos.ne']
    exact abs_le.mp habs
  have havg_skew : ∀ T i j, avg T i j + avg T j i = 0 := by
    intro T i j
    simp only [avg, ← mul_add, ← Finset.sum_add_distrib]
    have hzero : ∀ x : Fin d → Fin (T + 1),
        px (fun r ↦ (x r : ℤ)) i j + px (fun r ↦ (x r : ℤ)) j i = 0 := fun x ↦ by
      rw [hpx_skew (fun r ↦ (x r : ℤ)) i j]; ring
    simp [hzero]
  have havg_div_eq : ∀ (T : ℕ) (i : Fin d → ℤ),
      (P i : ℝ) - ∑ j ∈ (infUnitGraph d).neighborFinset i, avg T i j =
        (N : ℝ) ^ d * ((((T + 1 : ℕ) : ℝ) * (N : ℝ)) ^ (-(d : ℝ)) *
          ((B ∩ halfClosedCube ((N : ℝ) • intLatticeVec i)
            (((T + 1 : ℕ) : ℝ) * (N : ℝ))).ncard : ℝ)) := by
    intro T i
    have hTpos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) ^ d := by positivity
    have hTN_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) * (N : ℝ) := by positivity
    have hsum_P : ((((T + 1 : ℕ) : ℝ) ^ d)⁻¹) *
        ∑ x : Fin d → Fin (T + 1), (P (i + fun r ↦ (x r : ℤ)) : ℝ) =
        (P i : ℝ) - ∑ j ∈ (infUnitGraph d).neighborFinset i, avg T i j := by
      have hbal_sum : ∑ x : Fin d → Fin (T + 1), (P (i + fun r ↦ (x r : ℤ)) : ℝ) =
          (((T + 1 : ℕ) : ℝ) ^ d) * (P i : ℝ) -
          ∑ j ∈ (infUnitGraph d).neighborFinset i,
            ∑ x : Fin d → Fin (T + 1), px (fun r ↦ (x r : ℤ)) i j := by
        calc ∑ x : Fin d → Fin (T + 1), (P (i + fun r ↦ (x r : ℤ)) : ℝ)
            = ∑ x : Fin d → Fin (T + 1),
                ((P i : ℝ) - ∑ j ∈ (infUnitGraph d).neighborFinset i,
                  px (fun r ↦ (x r : ℤ)) i j) :=
              Finset.sum_congr rfl fun x _ ↦ hpx_bal (fun r ↦ (x r : ℤ)) i
          _ = ∑ _x : Fin d → Fin (T + 1), (P i : ℝ) -
                ∑ x : Fin d → Fin (T + 1),
                  ∑ j ∈ (infUnitGraph d).neighborFinset i, px (fun r ↦ (x r : ℤ)) i j :=
              Finset.sum_sub_distrib _ _
          _ = (((T + 1 : ℕ) : ℝ) ^ d) * (P i : ℝ) -
                ∑ j ∈ (infUnitGraph d).neighborFinset i,
                  ∑ x : Fin d → Fin (T + 1), px (fun r ↦ (x r : ℤ)) i j := by
              rw [Finset.sum_comm]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_pow]
      rw [hbal_sum, mul_sub, inv_mul_cancel_left₀ hTpos.ne', Finset.mul_sum]
    rw [← hsum_P]
    have hmul_ncard :
        (B ∩ halfClosedCube ((N : ℝ) • intLatticeVec i)
          (((T + 1 : ℕ) : ℝ) * (N : ℝ))).ncard =
        ∑ x : Fin d → Fin (T + 1), P (i + fun r ↦ (x r : ℤ)) := by
      rw [ncard_inter_halfClosedCube_nat_mul hB_loc ((N : ℝ) • intLatticeVec i) (T + 1)
        (Nat.cast_nonneg N)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hvec : (N : ℝ) • intLatticeVec i + WithLp.toLp 2 (fun r ↦ (x r : ℝ) * (N : ℝ)) =
          (N : ℝ) • intLatticeVec (i + fun r ↦ (x r : ℤ)) := by
        ext r
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intLatticeVec_apply,
          Pi.add_apply, Int.cast_add, Int.cast_natCast]
        ring
      rw [hvec]
    rw [hmul_ncard, Real.rpow_neg hTN_pos.le, Real.rpow_natCast, mul_pow, mul_inv]
    push_cast
    have hNd_ne : (N : ℝ) ^ d ≠ 0 := (pow_pos hN_cast_pos d).ne'
    field_simp [hTpos.ne', hNd_ne]
  have havg_div_tendsto : ∀ i : Fin d → ℤ,
      Tendsto (fun T : ℕ ↦ (P i : ℝ) - ∑ j ∈ (infUnitGraph d).neighborFinset i, avg T i j)
        atTop (nhds ((N : ℝ) ^ d)) := by
    intro i
    have hlim := (tendstoUniformly_cube_density hB hB_ne).tendsto_at ((N : ℝ) • intLatticeVec i)
    rw [hD1] at hlim
    have hscale : Tendsto (fun T : ℕ ↦ ((T + 1 : ℕ) : ℝ) * (N : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hN_cast_pos
    have hcomp := (hlim.comp hscale).const_mul ((N : ℝ) ^ d)
    rw [mul_one] at hcomp
    exact hcomp.congr fun T ↦ (havg_div_eq T i).symm
  let X := ((Fin d → ℤ) × (Fin d → ℤ)) → Set.Icc (-C) C
  let seq : ℕ → X := fun T e ↦ ⟨avg T e.1 e.2, havg_mem T e.1 e.2⟩
  obtain ⟨pX, hpX⟩ := exists_clusterPt_of_compactSpace (Filter.map seq atTop)
  refine ⟨fun i j ↦ (pX (i, j) : ℝ), fun i j ↦ ?_, fun i j ↦ abs_le.mpr (pX (i, j)).2, fun i ↦ ?_⟩
  · let g : X → ℝ := fun f ↦ (f (i, j) : ℝ) + (f (j, i) : ℝ)
    have hg_cont : Continuous g :=
      (continuous_subtype_val.comp (continuous_apply (i, j))).add
        (continuous_subtype_val.comp (continuous_apply (j, i)))
    have hg_lim : Tendsto (fun T ↦ g (seq T)) atTop (nhds 0) := by
      simp only [g, seq, havg_skew]
      exact tendsto_const_nhds
    have h0 : g pX = 0 := eq_of_nhds_neBot (hpX.map hg_cont.continuousAt hg_lim)
    linarith
  · let g : X → ℝ := fun f ↦ (P i : ℝ) - ∑ j ∈ (infUnitGraph d).neighborFinset i, (f (i, j) : ℝ)
    have hg_cont : Continuous g :=
      continuous_const.sub (continuous_finsetSum _ fun j _ ↦
        continuous_subtype_val.comp (continuous_apply (i, j)))
    have hg_eq : g pX = (N : ℝ) ^ d :=
      eq_of_nhds_neBot (hpX.map hg_cont.continuousAt (havg_div_tendsto i))
    push_cast
    linarith

/-! ### Private Stage 4: One-shot partition bijection from integer skew-flow -/

@[instance_reducible]
private noncomputable def fintypeSubtypeInterSet {α : Type*} {A S : Set α}
    (hfin : (A ∩ S).Finite) : Fintype {a : A // (a : α) ∈ S} := by
  let e : {a : A // (a : α) ∈ S} ≃ ↥(A ∩ S) :=
    { toFun := fun a ↦ ⟨a.1.1, ⟨a.1.2, a.2⟩⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : Fintype ↥(A ∩ S) := hfin.fintype
  exact Fintype.ofEquiv ↥(A ∩ S) e.symm

private lemma card_fintypeSubtypeInterSet {α : Type*} {A S : Set α}
    (hfin : (A ∩ S).Finite) :
    @Fintype.card {a : A // (a : α) ∈ S} (fintypeSubtypeInterSet hfin) = (A ∩ S).ncard := by
  let e : {a : A // (a : α) ∈ S} ≃ ↥(A ∩ S) :=
    { toFun := fun a ↦ ⟨a.1.1, ⟨a.1.2, a.2⟩⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : Fintype ↥(A ∩ S) := hfin.fintype
  let _ : Fintype {a : A // (a : α) ∈ S} := fintypeSubtypeInterSet hfin
  rw [Fintype.card_congr e, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

private lemma isUniformlySpread_one_of_int_skewFlow {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB_loc : ProbabilityTheory.IsLocallyFiniteSet B) {N : ℕ} (hN_pos : 0 < N)
    (t : (Fin d → ℤ) → (Fin d → ℤ) → ℤ)
    (ht_skew : ∀ i j, t j i = -t i j)
    (ht_div : ∀ i, ∑ j ∈ (infUnitGraph d).neighborFinset i, t i j =
      ((B ∩ halfClosedCube ((N : ℝ) • intLatticeVec i) (N : ℝ)).ncard : ℤ) - (N ^ d : ℤ))
    (ht_bound_P : ∀ i, ∑ j ∈ (infUnitGraph d).neighborFinset i, (t i j).natAbs ≤
      (B ∩ halfClosedCube ((N : ℝ) • intLatticeVec i) (N : ℝ)).ncard)
    (ht_bound_N : ∀ i, ∑ j ∈ (infUnitGraph d).neighborFinset i, (t i j).natAbs ≤ N ^ d) :
    IsUniformlySpread B 1 := by
  classical
  let Q : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ halfClosedCube ((N : ℝ) • intLatticeVec i) (N : ℝ)
  let P : (Fin d → ℤ) → ℕ := fun i ↦ (B ∩ Q i).ncard
  let outDeg : (Fin d → ℤ) → ℕ := fun i ↦
    ∑ j ∈ (infUnitGraph d).neighborFinset i, (t i j).toNat
  let inDeg : (Fin d → ℤ) → ℕ := fun i ↦
    ∑ j ∈ (infUnitGraph d).neighborFinset i, (t j i).toNat
  have htoNat_le : ∀ k : ℤ, k.toNat ≤ k.natAbs := fun k ↦ by omega
  have hout_le : ∀ i, outDeg i ≤ P i := fun i ↦
    le_trans (Finset.sum_le_sum fun j _ ↦ htoNat_le (t i j)) (ht_bound_P i)
  have hin_le : ∀ i, inDeg i ≤ N ^ d := fun i ↦ by
    refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) (ht_bound_N i)
    rw [ht_skew i j]
    exact (htoNat_le (-t i j)).trans (by simp)
  have hstay_eq : ∀ i, P i - outDeg i = N ^ d - inDeg i := fun i ↦ by
    have hdiff_Z : (outDeg i : ℤ) - (inDeg i : ℤ) = (P i : ℤ) - (N ^ d : ℤ) := by
      rw [← ht_div i]
      simp only [outDeg, inDeg, Nat.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ht_skew i j]
      omega
    have hcast : ((P i - outDeg i : ℕ) : ℤ) = ((N ^ d - inDeg i : ℕ) : ℤ) := by
      rw [Nat.cast_sub (hout_le i), Nat.cast_sub (hin_le i), Nat.cast_pow]
      omega
    exact_mod_cast hcast
  let BCube : (Fin d → ℤ) → Type := fun i ↦ {a : B // (a : EuclideanSpace ℝ (Fin d)) ∈ Q i}
  let ZCube : (Fin d → ℤ) → Type :=
    fun i ↦ {z : scaledIntLattice (d := d) 1 // (z : EuclideanSpace ℝ (Fin d)) ∈ Q i}
  let _ : ∀ i, Fintype (BCube i) := fun i ↦
    fintypeSubtypeInterSet
      (inter_halfClosedCube_finite_of_isLocallyFiniteSet hB_loc ((N : ℝ) • intLatticeVec i) (N : ℝ))
  let _ : ∀ i, Fintype (ZCube i) := fun i ↦
    fintypeSubtypeInterSet
      (inter_halfClosedCube_finite_of_isLocallyFiniteSet
        (isLocallyFiniteSet_scaledIntLattice (d := d) one_ne_zero)
        ((N : ℝ) • intLatticeVec i) (N : ℝ))
  have hBCube_card : ∀ i, Fintype.card (BCube i) = P i := fun i ↦
    card_fintypeSubtypeInterSet
      (inter_halfClosedCube_finite_of_isLocallyFiniteSet hB_loc ((N : ℝ) • intLatticeVec i) (N : ℝ))
  have hZCube_card : ∀ i, Fintype.card (ZCube i) = N ^ d := fun i ↦ by
    rw [card_fintypeSubtypeInterSet]
    exact ncard_scaledIntLattice_one_inter_halfClosedCube i N
  have hsum_nb : ∀ (i : Fin d → ℤ) (f : (Fin d → ℤ) → ℕ),
      ∑ j : (infUnitGraph d).neighborSet i, f j.1 =
        ∑ j ∈ (infUnitGraph d).neighborFinset i, f j := fun i f ↦ by
    rw [← Finset.sum_coe_sort ((infUnitGraph d).neighborFinset i) f]
    exact Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun j ↦ by
        rw [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborFinset])
      _ _ fun _ ↦ rfl
  let eB : ∀ i, BCube i ≃
      Fin (P i - outDeg i) ⊕ (Σ j : (infUnitGraph d).neighborSet i, Fin (t i j.1).toNat) :=
    fun i ↦ Fintype.equivOfCardEq (by
      rw [hBCube_card i, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [hsum_nb i (fun j ↦ (t i j).toNat)]
      exact (Nat.sub_add_cancel (hout_le i)).symm)
  let eZ : ∀ i, ZCube i ≃
      Fin (P i - outDeg i) ⊕ (Σ j : (infUnitGraph d).neighborSet i, Fin (t j.1 i).toNat) :=
    fun i ↦ Fintype.equivOfCardEq (by
      rw [hZCube_card i, hstay_eq i, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [hsum_nb i (fun j ↦ (t j i).toNat)]
      exact (Nat.sub_add_cancel (hin_le i)).symm)
  let eB_glob : B ≃ Σ i : Fin d → ℤ, BCube i :=
    { toFun := fun a ↦ ⟨cubeIdx N (a : EuclideanSpace ℝ (Fin d)),
        ⟨a, mem_halfClosedCube_cubeIdx hN_pos _⟩⟩
      invFun := fun x ↦ x.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨i, a, ha⟩ ↦ by
        have hi : i = cubeIdx N (a : EuclideanSpace ℝ (Fin d)) :=
          eq_cubeIdx_of_mem_halfClosedCube hN_pos ha
        subst hi; rfl }
  let eZ_glob : scaledIntLattice (d := d) 1 ≃ Σ i : Fin d → ℤ, ZCube i :=
    { toFun := fun z ↦ ⟨cubeIdx N (z : EuclideanSpace ℝ (Fin d)),
        ⟨z, mem_halfClosedCube_cubeIdx hN_pos _⟩⟩
      invFun := fun x ↦ x.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨i, z, hz⟩ ↦ by
        have hi : i = cubeIdx N (z : EuclideanSpace ℝ (Fin d)) :=
          eq_cubeIdx_of_mem_halfClosedCube hN_pos hz
        subst hi; rfl }
  have hnb_symm : ∀ {i j : Fin d → ℤ},
      j ∈ (infUnitGraph d).neighborSet i → i ∈ (infUnitGraph d).neighborSet j := fun h ↦
    (SimpleGraph.mem_neighborSet _ _ _).mpr ((SimpleGraph.mem_neighborSet _ _ _).mp h).symm
  let eMid :
      (Σ i : Fin d → ℤ,
        Fin (P i - outDeg i) ⊕ (Σ j : (infUnitGraph d).neighborSet i, Fin (t i j.1).toNat)) ≃
      (Σ i : Fin d → ℤ,
        Fin (P i - outDeg i) ⊕ (Σ j : (infUnitGraph d).neighborSet i, Fin (t j.1 i).toNat)) :=
    { toFun := fun
        | ⟨i, Sum.inl k⟩ => ⟨i, Sum.inl k⟩
        | ⟨i, Sum.inr ⟨⟨j, hij⟩, k⟩⟩ => ⟨j, Sum.inr ⟨⟨i, hnb_symm hij⟩, k⟩⟩
      invFun := fun
        | ⟨i, Sum.inl k⟩ => ⟨i, Sum.inl k⟩
        | ⟨j, Sum.inr ⟨⟨i, hji⟩, k⟩⟩ => ⟨i, Sum.inr ⟨⟨j, hnb_symm hji⟩, k⟩⟩
      left_inv := by
        rintro ⟨i, k | ⟨⟨j, hij⟩, k⟩⟩ <;> rfl
      right_inv := by
        rintro ⟨i, k | ⟨⟨j, hji⟩, k⟩⟩ <;> rfl }
  let Θ : B ≃ scaledIntLattice (d := d) 1 :=
    eB_glob.trans ((Equiv.sigmaCongrRight eB).trans
      (eMid.trans ((Equiv.sigmaCongrRight fun i ↦ (eZ i).symm).trans eZ_glob.symm)))
  have h1rpow : (1 : ℝ) ^ (-(1 / (d : ℝ))) = 1 := Real.one_rpow _
  rw [isUniformlySpread_iff_supNorm, h1rpow]
  refine ⟨zero_lt_one, hB_loc, 2 * (N : ℝ), Θ, fun a ↦ ?_⟩
  have hN_cast_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  rw [pi_norm_lt_iff (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
  intro r
  let i : Fin d → ℤ := cubeIdx N (a : EuclideanSpace ℝ (Fin d))
  have ha_in : (a : EuclideanSpace ℝ (Fin d)) ∈ Q i := mem_halfClosedCube_cubeIdx hN_pos _
  have hΘ_in : ∃ j : Fin d → ℤ, (Θ a : EuclideanSpace ℝ (Fin d)) ∈ Q j ∧ |i r - j r| ≤ 1 := by
    cases hcase : eB i ⟨a, ha_in⟩ with
    | inl k =>
      refine ⟨i, ?_, by simp⟩
      have hval : Θ a = ((eZ i).symm (Sum.inl k)).1 := by
        simp [Θ, eB_glob, eZ_glob, eMid, i, hcase]
      rw [hval]
      exact ((eZ i).symm (Sum.inl k)).2
    | inr jk =>
      rcases jk with ⟨⟨j, hij⟩, k⟩
      have hadj : (infUnitGraph d).Adj i j := (SimpleGraph.mem_neighborSet _ _ _).mp hij
      refine ⟨j, ?_, hadj.2 r⟩
      have hval : Θ a = ((eZ j).symm (Sum.inr ⟨⟨i, hnb_symm hij⟩, k⟩)).1 := by
        simp [Θ, eB_glob, eZ_glob, eMid, i, hcase]
      rw [hval]
      exact ((eZ j).symm (Sum.inr ⟨⟨i, hnb_symm hij⟩, k⟩)).2
  obtain ⟨j, hΘj, hnear⟩ := hΘ_in
  obtain ⟨ha1, ha2⟩ := ha_in r
  obtain ⟨hΘ1, hΘ2⟩ := hΘj r
  simp only [PiLp.smul_apply, smul_eq_mul, intLatticeVec_apply] at ha1 ha2 hΘ1 hΘ2
  have hnearR : -1 ≤ (i r : ℝ) - (j r : ℝ) ∧ (i r : ℝ) - (j r : ℝ) ≤ 1 := by
    have := abs_le.mp hnear
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma isUniformlySpread_one_of_density_one {d : ℕ} [NeZero d]
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsRoughlyShiftInvariant B) (hB_ne : B.Nonempty)
    (hD1 : density hB hB_ne = 1) :
    IsUniformlySpread B 1 := by
  obtain ⟨hB_loc, L, hL⟩ := isRoughlyShiftInvariant_iff_supNorm_nat.mp hB
  obtain ⟨K, _, _, _, hshell_all⟩ := proposition_1 hB_loc L hL
  obtain ⟨hL_pos, _, hP3⟩ := proposition_3 hB_loc hB_ne L hL
  obtain ⟨N, h2L_dvd_N, h2L_lt_N, hN_cond1, hN_cond3⟩ :=
    exists_good_cube_size (d := d) (K := K) hL_pos
  have hN_pos : 0 < N := by omega
  have hshell : ∀ x : EuclideanSpace ℝ (Fin d),
      ((B ∩ (halfClosedCube (x - (L : ℝ) • onesVec d) ((N + 2 * L : ℕ) : ℝ) \
        halfClosedCube x N)).ncard : ℝ) < (N : ℝ) ^ ((d : ℝ) - 1 / 2) :=
    fun x ↦ hshell_all x N hN_cond1
  obtain ⟨p, hp_skew, hp_abs, hp_div⟩ :=
    exists_real_skewFlow_of_density_one hB hB_ne hD1 h2L_lt_N hL hshell
  let P : (Fin d → ℤ) → ℕ := fun i ↦
    (B ∩ halfClosedCube ((N : ℝ) • intLatticeVec i) (N : ℝ)).ncard
  let R : (Fin d → ℤ) → ℤ := fun i ↦ (P i : ℤ) - (N ^ d : ℤ)
  obtain ⟨t, ht_skew, _, ht_div, ht_bounds⟩ :=
    SimpleGraph.exists_int_skewFlow_neighborFinset (infUnitGraph d) R p
      (fun i j _ ↦ hp_skew i j) hp_div
  have hsum_abs_lt : ∀ i : Fin d → ℤ,
      (∑ j ∈ (infUnitGraph d).neighborFinset i, ((t i j).natAbs : ℝ)) <
        ((N : ℝ) / (2 * (L : ℝ))) ^ d := fun i ↦ by
    calc ∑ j ∈ (infUnitGraph d).neighborFinset i, ((t i j).natAbs : ℝ)
        = ∑ j ∈ (infUnitGraph d).neighborFinset i, |(t i j : ℝ)| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      _ ≤ ∑ _j ∈ (infUnitGraph d).neighborFinset i, ((N : ℝ) ^ ((d : ℝ) - 1 / 2) + 1) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hj
          linarith [(ht_bounds i j hadj).2.2.2, hp_abs i j]
      _ = (((infUnitGraph d).neighborFinset i).card : ℝ) *
            ((N : ℝ) ^ ((d : ℝ) - 1 / 2) + 1) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 ^ d * ((N : ℝ) ^ ((d : ℝ) - 1 / 2) + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_neighborFinset_infUnitGraph_le i
      _ < ((N : ℝ) / (2 * (L : ℝ))) ^ d := hN_cond3
  have ht_bound_P : ∀ i, ∑ j ∈ (infUnitGraph d).neighborFinset i, (t i j).natAbs ≤ P i := fun i ↦ by
    have hlt : ((∑ j ∈ (infUnitGraph d).neighborFinset i, (t i j).natAbs : ℕ) : ℝ) < (P i : ℝ) := by
      push_cast
      exact lt_of_lt_of_le (hsum_abs_lt i) (hP3 ((N : ℝ) • intLatticeVec i) N h2L_dvd_N)
    exact le_of_lt (by exact_mod_cast hlt)
  have ht_bound_N :
      ∀ i, ∑ j ∈ (infUnitGraph d).neighborFinset i, (t i j).natAbs ≤ N ^ d := fun i ↦ by
    have hdiv_le : ((N : ℝ) / (2 * (L : ℝ))) ^ d ≤ (N : ℝ) ^ d := by
      refine pow_le_pow_left₀ (by positivity) ?_ d
      have h2L1 : (1 : ℝ) ≤ 2 * (L : ℝ) := by
        have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
        linarith
      exact div_le_self (Nat.cast_nonneg N) h2L1
    have hlt : ((∑ j ∈ (infUnitGraph d).neighborFinset i, (t i j).natAbs : ℕ) : ℝ) <
        ((N ^ d : ℕ) : ℝ) := by
      push_cast
      exact lt_of_lt_of_le (hsum_abs_lt i) hdiv_le
    exact le_of_lt (by exact_mod_cast hlt)
  exact isUniformlySpread_one_of_int_skewFlow hB_loc hN_pos t ht_skew ht_div ht_bound_P ht_bound_N

/-! ### Theorem 2: Roughly shift-invariant sets are uniformly spread -/

/-- Every nonempty roughly shift-invariant set `A ⊆ ℝ^d` (`d ≥ 1`) is uniformly spread of density
`density hA hA_ne`. -/
theorem IsRoughlyShiftInvariant.isUniformlySpread {d : ℕ} [NeZero d]
    {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsRoughlyShiftInvariant A) (hA_ne : A.Nonempty) :
    IsUniformlySpread A (density hA hA_ne) := by
  let D : ℝ := density hA hA_ne
  have hD_pos : 0 < D := density_pos hA hA_ne
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  let c : ℝ := D ^ (1 / (d : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hD_pos _
  have hc_pow : c ^ d = D := by
    rw [← Real.rpow_natCast c d, ← Real.rpow_mul hD_pos.le]
    have hexp : 1 / (d : ℝ) * (d : ℝ) = 1 := by field_simp [hd_ne]
    rw [hexp, Real.rpow_one]
  let B : Set (EuclideanSpace ℝ (Fin d)) := (c • ·) '' A
  have hB : IsRoughlyShiftInvariant B := hA.image_smul hc_pos.ne'
  have hB_ne : B.Nonempty := hA_ne.image (c • ·)
  have hD1 : density hB hB_ne = 1 := by
    rw [density_image_smul hA hA_ne hc_pos, Real.rpow_neg hc_pos.le, Real.rpow_natCast, hc_pow]
    exact inv_mul_cancel₀ hD_pos.ne'
  have hB_unif : IsUniformlySpread B 1 := isUniformlySpread_one_of_density_one hB hB_ne hD1
  have hdiv1 : D / c ^ d = 1 := by rw [hc_pow, div_self hD_pos.ne']
  rw [← hdiv1] at hB_unif
  exact (isUniformlySpread_image_smul_iff hc_pos).mp hB_unif

/-- Existential form of Theorem 2: every nonempty roughly shift-invariant set `A ⊆ ℝ^d` (`d ≥ 1`)
is uniformly spread for some density `D > 0`. -/
theorem IsRoughlyShiftInvariant.exists_isUniformlySpread {d : ℕ} [NeZero d]
    {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsRoughlyShiftInvariant A) (hA_ne : A.Nonempty) :
    ∃ D > 0, IsUniformlySpread A D :=
  ⟨density hA hA_ne, density_pos hA hA_ne, hA.isUniformlySpread hA_ne⟩

/-- Every nonempty roughly shift-invariant set `A ⊆ ℝ^d` (`d ≥ 1`) is uniformly spread of density
`D = density hA hA_ne`, and there exist `C : ℝ` and a bijection
`Θ : A ≃ D ^ (-1 / d) · ℤ^d` with `‖a - Θ a‖ < C` for all `a ∈ A`. -/
theorem theorem_2 {d : ℕ} [NeZero d] {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsRoughlyShiftInvariant A) (hA_ne : A.Nonempty) :
    IsUniformlySpread A (density hA hA_ne) ∧
      ∃ C : ℝ, ∃ Θ : A ≃ scaledIntLattice (d := d) ((density hA hA_ne) ^ (-(1 / (d : ℝ)))),
        ∀ a : A, ‖(a : EuclideanSpace ℝ (Fin d)) - (Θ a : EuclideanSpace ℝ (Fin d))‖ < C := by
  obtain ⟨_, _, C, Θ, hΘ⟩ := hA.isUniformlySpread hA_ne
  exact ⟨hA.isUniformlySpread hA_ne, C, Θ, fun a ↦ by rw [norm_sub_rev]; exact hΘ a⟩

/-! ### Direct Euclidean ball discrepancy and Corollary -/

private lemma volume_ball_toReal_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    (volume (Metric.ball x R)).toReal =
      R ^ d * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
  have hhaar := Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin d))) x hR
  rw [finrank_euclideanSpace_fin] at hhaar
  rw [hhaar, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le d)]

private lemma scaledIntLattice_ball_ncard_bounds {d : ℕ} {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (volume (Metric.ball x (r - c * Real.sqrt d))).toReal ≤
      ((scaledIntLattice (d := d) c ∩ Metric.ball x r).ncard : ℝ) * c ^ d ∧
    ((scaledIntLattice (d := d) c ∩ Metric.ball x r).ncard : ℝ) * c ^ d ≤
      (volume (Metric.ball x (r + c * Real.sqrt d))).toReal := by
  classical
  have hinj : Function.Injective (fun z : Fin d → ℤ ↦ c • intLatticeVec z) :=
    (smul_right_injective _ hc.ne').comp intLatticeVec_injective
  let Zset : Set (Fin d → ℤ) := {z | c • intLatticeVec z ∈ Metric.ball x r}
  have himg : (fun z : Fin d → ℤ ↦ c • intLatticeVec z) '' Zset =
      scaledIntLattice (d := d) c ∩ Metric.ball x r := by
    ext y
    simp only [Set.mem_image, Zset, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_scaledIntLattice_iff]
    exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ ⟨⟨z, rfl⟩, hz⟩, fun ⟨⟨z, hz⟩, hy⟩ ↦ ⟨z, hz.symm ▸ hy, hz⟩⟩
  have hZfin : Zset.Finite := by
    have hfin := inter_ball_finite_of_isLocallyFiniteSet
      (isLocallyFiniteSet_scaledIntLattice (d := d) hc.ne') x r
    rw [← himg] at hfin
    exact hfin.of_finite_image hinj.injOn
  let S : Finset (Fin d → ℤ) := hZfin.toFinset
  have hScard : S.card = (scaledIntLattice (d := d) c ∩ Metric.ball x r).ncard := by
    rw [← himg, Set.ncard_image_of_injective Zset hinj, Set.ncard_eq_toFinset_card Zset hZfin]
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ z ∈ S, halfClosedCube (c • intLatticeVec z) c
  have hvolU : (volume U).toReal = (S.card : ℝ) * c ^ d := by
    have hdisj : Set.Pairwise (S : Set (Fin d → ℤ))
        (Function.onFun Disjoint fun z ↦ halfClosedCube (c • intLatticeVec z) c) := by
      intro z₁ _ z₂ _ hne
      simpa only [zero_add] using pairwiseDisjoint_halfClosedCube_intLattice 0 hc.le hne
    have hvol_eq : volume U = ∑ z ∈ S, volume (halfClosedCube (c • intLatticeVec z) c) :=
      measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_halfClosedCube _ c
    rw [hvol_eq]
    have hsum_eq : ∑ z ∈ S, volume (halfClosedCube (c • intLatticeVec z) c) =
        (S.card : ENNReal) * ENNReal.ofReal (c ^ d) := by
      simp only [volume_halfClosedCube _ hc.le, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (pow_nonneg hc.le d)]
  have hmem_self : ∀ z : Fin d → ℤ,
      c • intLatticeVec z ∈ halfClosedCube (c • intLatticeVec z) c := fun z j ↦ by
    exact ⟨le_rfl, lt_add_of_pos_right _ hc⟩
  have hU_sub : U ⊆ Metric.ball x (r + c * Real.sqrt d) := by
    intro y hy
    simp only [U, Set.mem_iUnion, exists_prop] at hy
    obtain ⟨z, hzS, hyz⟩ := hy
    have hzB : c • intLatticeVec z ∈ Metric.ball x r := (Set.Finite.mem_toFinset hZfin).mp hzS
    rw [Metric.mem_ball] at hzB ⊢
    have hdist : dist y (c • intLatticeVec z) ≤ c * Real.sqrt d :=
      dist_le_of_mem_halfClosedCube hc.le hyz (hmem_self z)
    exact lt_of_le_of_lt (dist_triangle y (c • intLatticeVec z) x) (by linarith)
  have hsub_U : Metric.ball x (r - c * Real.sqrt d) ⊆ U := by
    intro y hy
    let z : Fin d → ℤ := fun j ↦ ⌊y j / c⌋
    have hyz : y ∈ halfClosedCube (c • intLatticeVec z) c := by
      intro j
      simp only [PiLp.smul_apply, smul_eq_mul, intLatticeVec_apply, z]
      have h1 : (⌊y j / c⌋ : ℝ) ≤ y j / c := Int.floor_le _
      have h2 : y j / c < (⌊y j / c⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hlo : c * (⌊y j / c⌋ : ℝ) ≤ y j := by
        have := (le_div_iff₀ hc).mp h1; linarith
      have hhi : y j < c * (⌊y j / c⌋ : ℝ) + c := by
        have := (div_lt_iff₀ hc).mp h2; linarith
      exact ⟨hlo, hhi⟩
    have hzB : c • intLatticeVec z ∈ Metric.ball x r := by
      rw [Metric.mem_ball] at hy ⊢
      have hdist : dist (c • intLatticeVec z) y ≤ c * Real.sqrt d :=
        dist_le_of_mem_halfClosedCube hc.le (hmem_self z) hyz
      exact lt_of_le_of_lt (dist_triangle (c • intLatticeVec z) y x) (by linarith)
    have hzS : z ∈ S := (Set.Finite.mem_toFinset hZfin).mpr hzB
    exact Set.mem_biUnion hzS hyz
  have hvolU_lt_top : volume U ≠ ⊤ :=
    ne_top_of_le_ne_top MeasureTheory.measure_ball_lt_top.ne (measure_mono hU_sub)
  rw [← hScard, ← hvolU]
  exact ⟨ENNReal.toReal_mono hvolU_lt_top (measure_mono hsub_U),
    ENNReal.toReal_mono MeasureTheory.measure_ball_lt_top.ne (measure_mono hU_sub)⟩

private lemma add_pow_sub_pow_le_real {d : ℕ} {R M : ℝ} (hM : 0 ≤ M) (hMR : M ≤ R) :
    (R + M) ^ d - R ^ d ≤ (d : ℝ) * 2 ^ (d - 1) * M * R ^ (d - 1) := by
  have hR : 0 ≤ R := le_trans hM hMR
  have hgeom : (R + M) ^ d - R ^ d =
      M * ∑ k ∈ Finset.range d, (R + M) ^ k * R ^ (d - 1 - k) := by
    have h := geom_sum₂_mul (R + M) R d
    have hdiff : (R + M) - R = M := by ring
    rw [hdiff, mul_comm] at h
    exact h.symm
  rw [hgeom]
  have hterm : ∀ k ∈ Finset.range d,
      (R + M) ^ k * R ^ (d - 1 - k) ≤ 2 ^ (d - 1) * R ^ (d - 1) := by
    intro k hk
    have hkle : k ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
    have hsum_exp : k + (d - 1 - k) = d - 1 := Nat.add_sub_of_le hkle
    calc (R + M) ^ k * R ^ (d - 1 - k)
        ≤ (2 * R) ^ k * R ^ (d - 1 - k) := by
          gcongr; linarith
      _ = 2 ^ k * (R ^ k * R ^ (d - 1 - k)) := by rw [mul_pow, mul_assoc]
      _ = 2 ^ k * R ^ (d - 1) := by rw [← pow_add, hsum_exp]
      _ ≤ 2 ^ (d - 1) * R ^ (d - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR _)
          exact pow_le_pow_right₀ (by norm_num) hkle
  calc M * ∑ k ∈ Finset.range d, (R + M) ^ k * R ^ (d - 1 - k)
      ≤ M * ∑ _k ∈ Finset.range d, (2 ^ (d - 1) * R ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hM
    _ = (d : ℝ) * 2 ^ (d - 1) * M * R ^ (d - 1) := by simp; ring

private lemma pow_sub_sub_pow_le_real {d : ℕ} {R M : ℝ} (hM : 0 ≤ M) (hMR : M ≤ R) :
    R ^ d - (R - M) ^ d ≤ (d : ℝ) * 2 ^ (d - 1) * M * R ^ (d - 1) := by
  have hR : 0 ≤ R := le_trans hM hMR
  have hRM : 0 ≤ R - M := sub_nonneg.mpr hMR
  have hgeom : R ^ d - (R - M) ^ d =
      M * ∑ k ∈ Finset.range d, R ^ k * (R - M) ^ (d - 1 - k) := by
    have h := geom_sum₂_mul R (R - M) d
    have hdiff : R - (R - M) = M := by ring
    rw [hdiff, mul_comm] at h
    exact h.symm
  rw [hgeom]
  have hterm : ∀ k ∈ Finset.range d,
      R ^ k * (R - M) ^ (d - 1 - k) ≤ 2 ^ (d - 1) * R ^ (d - 1) := by
    intro k hk
    have hkle : k ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
    have hsum_exp : k + (d - 1 - k) = d - 1 := Nat.add_sub_of_le hkle
    calc R ^ k * (R - M) ^ (d - 1 - k)
        ≤ R ^ k * R ^ (d - 1 - k) := by
          gcongr; linarith
      _ = 1 * R ^ (d - 1) := by rw [one_mul, ← pow_add, hsum_exp]
      _ ≤ 2 ^ (d - 1) * R ^ (d - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR _)
          exact one_le_pow₀ (by norm_num)
  calc M * ∑ k ∈ Finset.range d, R ^ k * (R - M) ^ (d - 1 - k)
      ≤ M * ∑ _k ∈ Finset.range d, (2 ^ (d - 1) * R ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hM
    _ = (d : ℝ) * 2 ^ (d - 1) * M * R ^ (d - 1) := by simp; ring

private lemma ncard_preimage_ball_bounds_of_equiv {d : ℕ} [NeZero d] {ι : Type*}
    {f : ι → EuclideanSpace ℝ (Fin d)} {D C : ℝ} (hD : 0 < D)
    (σ : ι ≃ scaledIntLattice (d := d) (D ^ (-(1 / (d : ℝ)))))
    (hσ : ∀ i : ι, ‖(σ i : EuclideanSpace ℝ (Fin d)) - f i‖ < C)
    (x : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    let M : ℝ := C + D ^ (-(1 / (d : ℝ))) * Real.sqrt d
    D * (volume (Metric.ball x (R - M))).toReal ≤ ((f ⁻¹' Metric.ball x R).ncard : ℝ) ∧
    ((f ⁻¹' Metric.ball x R).ncard : ℝ) ≤ D * (volume (Metric.ball x (R + M))).toReal := by
  intro M
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  let c : ℝ := D ^ (-(1 / (d : ℝ)))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hD _
  have hc_pow : c ^ d = D⁻¹ := by
    rw [← Real.rpow_natCast c d, ← Real.rpow_mul hD.le]
    have hexp : -(1 / (d : ℝ)) * (d : ℝ) = -1 := by field_simp [hd_ne]
    rw [hexp, Real.rpow_neg_one]
  have hlat_fin : (scaledIntLattice (d := d) c ∩ Metric.ball x (R + C)).Finite :=
    inter_ball_finite_of_isLocallyFiniteSet
      (isLocallyFiniteSet_scaledIntLattice (d := d) hc_pos.ne') x (R + C)
  have hup_ncard : (f ⁻¹' Metric.ball x R).ncard ≤
      (scaledIntLattice (d := d) c ∩ Metric.ball x (R + C)).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun i ↦ (σ i : EuclideanSpace ℝ (Fin d)))
      (fun i hi ↦ ⟨(σ i).2, ?_⟩)
      (fun i₁ _ i₂ _ heq ↦ σ.injective (Subtype.ext heq)) hlat_fin
    rw [Set.mem_preimage, Metric.mem_ball] at hi
    rw [Metric.mem_ball]
    have hdist : dist (σ i : EuclideanSpace ℝ (Fin d)) (f i) < C := by
      rw [dist_eq_norm]; exact hσ i
    exact lt_of_le_of_lt (dist_triangle (σ i : EuclideanSpace ℝ (Fin d)) (f i) x) (by linarith)
  have hpre_fin : (f ⁻¹' Metric.ball x R).Finite := by
    refine hlat_fin.preimage (Subtype.val_injective.comp σ.injective).injOn |>.subset ?_
    intro i hi
    refine ⟨(σ i).2, ?_⟩
    rw [Set.mem_preimage, Metric.mem_ball] at hi
    rw [Function.comp_apply, Metric.mem_ball]
    have hdist : dist (σ i : EuclideanSpace ℝ (Fin d)) (f i) < C := by
      rw [dist_eq_norm]; exact hσ i
    exact lt_of_le_of_lt (dist_triangle (σ i : EuclideanSpace ℝ (Fin d)) (f i) x) (by linarith)
  have hlo_ncard : (scaledIntLattice (d := d) c ∩ Metric.ball x (R - C)).ncard ≤
      (f ⁻¹' Metric.ball x R).ncard := by
    classical
    let g : EuclideanSpace ℝ (Fin d) → ι := fun y ↦
      if hy : y ∈ scaledIntLattice (d := d) c then σ.symm ⟨y, hy⟩ else
        σ.symm ⟨0, ⟨0, by simp⟩⟩
    refine Set.ncard_le_ncard_of_injOn g (fun y ⟨hyL, hyB⟩ ↦ ?_)
      (fun y₁ ⟨hy₁, _⟩ y₂ ⟨hy₂, _⟩ h ↦ ?_) hpre_fin
    · simp only [Set.mem_preimage, g, dite_eq_left, hyL]
      rw [Metric.mem_ball] at hyB ⊢
      let i : ι := σ.symm ⟨y, hyL⟩
      have hσi : (σ i : EuclideanSpace ℝ (Fin d)) = y :=
        congrArg Subtype.val (σ.apply_symm_apply _)
      have hdist : dist (f i) y < C := by
        rw [dist_comm, dist_eq_norm, ← hσi]; exact hσ i
      exact lt_of_le_of_lt (dist_triangle (f i) y x) (by linarith)
    · simp only [g, dite_eq_left, hy₁, hy₂] at h
      exact congrArg Subtype.val (σ.symm.injective h)
  have hlat_up := (scaledIntLattice_ball_ncard_bounds hc_pos x (R + C)).2
  have hlat_lo := (scaledIntLattice_ball_ncard_bounds hc_pos x (R - C)).1
  rw [hc_pow] at hlat_up hlat_lo
  have hRadd : R + C + c * Real.sqrt d = R + M := by simp [M, c]; ring
  have hRsub : R - C - c * Real.sqrt d = R - M := by simp [M, c]; ring
  rw [hRadd] at hlat_up
  rw [hRsub] at hlat_lo
  have h1 : D * (volume (Metric.ball x (R - M))).toReal ≤
      ((scaledIntLattice (d := d) c ∩ Metric.ball x (R - C)).ncard : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlat_lo hD.le
    have hcancel :
        D * (((scaledIntLattice (d := d) c ∩ Metric.ball x (R - C)).ncard : ℝ) * D⁻¹) =
          ((scaledIntLattice (d := d) c ∩ Metric.ball x (R - C)).ncard : ℝ) := by
      field_simp [hD.ne']
    linarith
  have h2 : ((scaledIntLattice (d := d) c ∩ Metric.ball x (R + C)).ncard : ℝ) ≤
      D * (volume (Metric.ball x (R + M))).toReal := by
    have hmul := mul_le_mul_of_nonneg_left hlat_up hD.le
    have hcancel :
        D * (((scaledIntLattice (d := d) c ∩ Metric.ball x (R + C)).ncard : ℝ) * D⁻¹) =
          ((scaledIntLattice (d := d) c ∩ Metric.ball x (R + C)).ncard : ℝ) := by
      field_simp [hD.ne']
    linarith
  exact ⟨le_trans h1 (by exact_mod_cast hlo_ncard),
    le_trans (by exact_mod_cast hup_ncard) h2⟩

/-- Direct Euclidean ball discrepancy for any family `f : ι → ℝ^d` (`d ≥ 1`) admitting a
bounded-displacement bijection onto the scaled lattice `D ^ (-1 / d) · ℤ^d` (`D > 0`):
uniformly in `x ∈ ℝ^d` and `R ≥ 1`, `|#(f ⁻¹' B(x, R)) - D · m_d(B(x, R))| ≤ K · R ^ (d - 1)`. -/
theorem ball_discrepancy_of_equiv_scaledIntLattice {d : ℕ} [NeZero d] {ι : Type*}
    {f : ι → EuclideanSpace ℝ (Fin d)} {D C : ℝ} (hD : 0 < D)
    (σ : ι ≃ scaledIntLattice (d := d) (D ^ (-(1 / (d : ℝ)))))
    (hσ : ∀ i : ι, ‖(σ i : EuclideanSpace ℝ (Fin d)) - f i‖ < C) :
    ∃ K : ℝ, ∀ R ≥ 1, ∀ x : EuclideanSpace ℝ (Fin d),
      |((f ⁻¹' Metric.ball x R).ncard : ℝ) - D * (volume (Metric.ball x R)).toReal| ≤
        K * R ^ (d - 1) := by
  let c : ℝ := D ^ (-(1 / (d : ℝ)))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hD _
  have hC_pos : 0 < C := by
    obtain ⟨y, hy⟩ := scaledIntLattice_nonempty (d := d) c
    exact lt_of_le_of_lt (norm_nonneg _) (hσ (σ.symm ⟨y, hy⟩))
  let M : ℝ := C + c * Real.sqrt d
  have hM_pos : 0 < M := by positivity
  let ω : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hω_nonneg : 0 ≤ ω := ENNReal.toReal_nonneg
  let R₀ : ℝ := max (M + 1) 1
  let K₁ : ℝ := D * ω * ((d : ℝ) * 2 ^ (d - 1) * M)
  let K₂ : ℝ := D * ω * (R₀ + M) ^ d
  refine ⟨max K₁ K₂, fun R hR x ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  obtain ⟨hlo, hhi⟩ := ncard_preimage_ball_bounds_of_equiv hD σ hσ x R
  by_cases hbig : R₀ ≤ R
  · have hMR : M ≤ R := by
      have : M + 1 ≤ R := le_trans (le_max_left _ _) hbig
      linarith
    have hRM_pos : 0 < R - M := by
      have : M + 1 ≤ R := le_trans (le_max_left _ _) hbig
      linarith
    rw [volume_ball_toReal_eq x (by positivity : 0 < R + M)] at hhi
    rw [volume_ball_toReal_eq x hRM_pos] at hlo
    rw [volume_ball_toReal_eq x hR_pos]
    have hup_diff : ((f ⁻¹' Metric.ball x R).ncard : ℝ) - D * (R ^ d * ω) ≤ K₁ * R ^ (d - 1) := by
      calc ((f ⁻¹' Metric.ball x R).ncard : ℝ) - D * (R ^ d * ω)
          ≤ D * ((R + M) ^ d * ω) - D * (R ^ d * ω) := by linarith
        _ = (D * ω) * ((R + M) ^ d - R ^ d) := by ring
        _ ≤ (D * ω) * ((d : ℝ) * 2 ^ (d - 1) * M * R ^ (d - 1)) :=
            mul_le_mul_of_nonneg_left (add_pow_sub_pow_le_real hM_pos.le hMR) (by positivity)
        _ = K₁ * R ^ (d - 1) := by simp [K₁]; ring
    have hlo_diff : D * (R ^ d * ω) - ((f ⁻¹' Metric.ball x R).ncard : ℝ) ≤ K₁ * R ^ (d - 1) := by
      calc D * (R ^ d * ω) - ((f ⁻¹' Metric.ball x R).ncard : ℝ)
          ≤ D * (R ^ d * ω) - D * ((R - M) ^ d * ω) := by linarith
        _ = (D * ω) * (R ^ d - (R - M) ^ d) := by ring
        _ ≤ (D * ω) * ((d : ℝ) * 2 ^ (d - 1) * M * R ^ (d - 1)) :=
            mul_le_mul_of_nonneg_left (pow_sub_sub_pow_le_real hM_pos.le hMR) (by positivity)
        _ = K₁ * R ^ (d - 1) := by simp [K₁]; ring
    have hleK : K₁ * R ^ (d - 1) ≤ max K₁ K₂ * R ^ (d - 1) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hR_pos.le _)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · push Not at hbig
    rw [volume_ball_toReal_eq x (by positivity : 0 < R + M)] at hhi
    rw [volume_ball_toReal_eq x hR_pos]
    have hbound1 : ((f ⁻¹' Metric.ball x R).ncard : ℝ) ≤ K₂ := by
      calc ((f ⁻¹' Metric.ball x R).ncard : ℝ)
          ≤ D * ((R + M) ^ d * ω) := hhi
        _ = D * ω * (R + M) ^ d := by ring
        _ ≤ D * ω * (R₀ + M) ^ d := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact pow_le_pow_left₀ (by positivity) (by linarith) d
    have hbound2 : D * (R ^ d * ω) ≤ K₂ := by
      calc D * (R ^ d * ω)
          = D * ω * R ^ d := by ring
        _ ≤ D * ω * (R₀ + M) ^ d := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact pow_le_pow_left₀ hR_pos.le (by linarith) d
    have h1le : (1 : ℝ) ≤ R ^ (d - 1) := one_le_pow₀ hR
    have hK2_nonneg : 0 ≤ K₂ := by positivity
    have hK2_le : K₂ ≤ max K₁ K₂ * R ^ (d - 1) := by
      calc K₂ = K₂ * 1 := (mul_one K₂).symm
        _ ≤ max K₁ K₂ * R ^ (d - 1) :=
          mul_le_mul (le_max_right K₁ K₂) h1le zero_le_one (le_trans hK2_nonneg (le_max_right _ _))
    have hnn1 : (0 : ℝ) ≤ ((f ⁻¹' Metric.ball x R).ncard : ℝ) := Nat.cast_nonneg _
    have hnn2 : (0 : ℝ) ≤ D * (R ^ d * ω) := by positivity
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

/-- Uniform `O(R ^ (d - 1))` Euclidean ball discrepancy for any uniformly spread set `A ⊆ ℝ^d`
(`d ≥ 1`) of density `D`. -/
theorem isUniformlySpread_ball_discrepancy {d : ℕ} [NeZero d]
    {A : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ} (hA : IsUniformlySpread A D) :
    ∃ K R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ x : EuclideanSpace ℝ (Fin d),
      |((A ∩ Metric.ball x R).ncard : ℝ) - D * (volume (Metric.ball x R)).toReal| ≤
        K * R ^ (d - 1) := by
  obtain ⟨hD, _, C, σ, hσ⟩ := hA
  obtain ⟨K, hK⟩ := ball_discrepancy_of_equiv_scaledIntLattice (f := (Subtype.val : A → _)) hD σ hσ
  refine ⟨K, 1, zero_lt_one, fun R hR x ↦ ?_⟩
  have hcard : ((Subtype.val : A → EuclideanSpace ℝ (Fin d)) ⁻¹' Metric.ball x R).ncard =
      (A ∩ Metric.ball x R).ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
    exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ⟨a.2, ha⟩, fun ⟨hyA, hyB⟩ ↦ ⟨⟨y, hyA⟩, hyB, rfl⟩⟩
  rw [← hcard]
  exact hK R hR x

/-- Annulus-volume form of Euclidean ball discrepancy (equation `\label{D}` in Dudko–Favorov):
for every uniformly spread set `A ⊆ ℝ^d` (`d ≥ 1`) of density `D`, there exists `C'` such that
for all `R ≥ 1` and all `x ∈ ℝ^d`,
`|#(A ∩ B(x, R)) - D · m_d(B(x, R))| ≤ C' · m_d(B(0, R + 1) \ B(0, R - 1))`. -/
theorem isUniformlySpread_ball_annulus_discrepancy {d : ℕ} [NeZero d]
    {A : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ} (hA : IsUniformlySpread A D) :
    ∃ C' : ℝ, ∀ R ≥ 1, ∀ x : EuclideanSpace ℝ (Fin d),
      |((A ∩ Metric.ball x R).ncard : ℝ) - D * (volume (Metric.ball x R)).toReal| ≤
        C' * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 1) \
          Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R - 1))).toReal := by
  obtain ⟨hD, _, C, σ, hσ⟩ := hA
  obtain ⟨K, hK⟩ := ball_discrepancy_of_equiv_scaledIntLattice (f := (Subtype.val : A → _)) hD σ hσ
  let ω : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
      MeasureTheory.measure_ball_lt_top.ne
  refine ⟨max K 0 / ω, fun R hR x ↦ ?_⟩
  have hcard : ((Subtype.val : A → EuclideanSpace ℝ (Fin d)) ⁻¹' Metric.ball x R).ncard =
      (A ∩ Metric.ball x R).ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
    exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ⟨a.2, ha⟩, fun ⟨hyA, hyB⟩ ↦ ⟨⟨y, hyA⟩, hyB, rfl⟩⟩
  have hsub_ball : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R - 1) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 1) :=
    Metric.ball_subset_ball (by linarith)
  have hvol_diff :
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 1) \
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R - 1))).toReal =
      ((R + 1) ^ d - (R - 1) ^ d) * ω := by
    rw [MeasureTheory.measure_sdiff hsub_ball Metric.isOpen_ball.nullMeasurableSet
      MeasureTheory.measure_ball_lt_top.ne,
      ENNReal.toReal_sub_of_le (measure_mono hsub_ball) MeasureTheory.measure_ball_lt_top.ne,
      volume_ball_toReal_eq (0 : EuclideanSpace ℝ (Fin d)) (by linarith : 0 < R + 1)]
    have hvol_lo : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R - 1))).toReal =
        (R - 1) ^ d * ω := by
      rcases eq_or_lt_of_le hR with rfl | hgt
      · simp [zero_pow (NeZero.ne d)]
      · exact volume_ball_toReal_eq (0 : EuclideanSpace ℝ (Fin d)) (by linarith)
    rw [hvol_lo]
    ring
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hpow_ge : R ^ (d - 1) ≤ (R + 1) ^ d - (R - 1) ^ d := by
    have h1 : (R - 1) ^ d ≤ R ^ d := pow_le_pow_left₀ (by linarith) (by linarith) d
    have hgeom : (R + 1) ^ d - R ^ d = ∑ k ∈ Finset.range d, (R + 1) ^ k * R ^ (d - 1 - k) := by
      have h := geom_sum₂_mul (R + 1) R d
      have hdiff : (R + 1) - R = 1 := by ring
      rw [hdiff, mul_one] at h
      exact h.symm
    have h2 : R ^ (d - 1) ≤ (R + 1) ^ d - R ^ d := by
      rw [hgeom]
      have hmem : 0 ∈ Finset.range d := Finset.mem_range.mpr hd_pos
      have hsingle := Finset.single_le_sum (f := fun k ↦ (R + 1) ^ k * R ^ (d - 1 - k))
        (fun k _ ↦ by positivity) hmem
      simpa using hsingle
    linarith
  calc |((A ∩ Metric.ball x R).ncard : ℝ) - D * (volume (Metric.ball x R)).toReal|
      ≤ K * R ^ (d - 1) := by rw [← hcard]; exact hK R hR x
    _ ≤ max K 0 * R ^ (d - 1) :=
        mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity)
    _ = (max K 0 / ω) * (R ^ (d - 1) * ω) := by field_simp [hω_pos.ne']
    _ ≤ (max K 0 / ω) * (((R + 1) ^ d - (R - 1) ^ d) * ω) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_ge hω_pos.le) ?_
        exact div_nonneg (le_max_right K 0) hω_pos.le
    _ = (max K 0 / ω) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 1) \
          Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R - 1))).toReal := by rw [hvol_diff]

/-- Asymptotic Euclidean ball counting bound (Corollary in Section 2 of Dudko–Favorov): for every
nonempty roughly shift-invariant set `A ⊆ ℝ^d` (`d ≥ 1`) with density `D = density hA hA_ne`,
uniformly in `x ∈ ℝ^d`, `#(A ∩ B(x, R)) = D · m_d(B(x, R)) + O(R ^ (d - 1))` as `R → ∞`. -/
theorem corollary_ball_asymptotic {d : ℕ} [NeZero d] {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsRoughlyShiftInvariant A) (hA_ne : A.Nonempty) :
    ∃ K R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ x : EuclideanSpace ℝ (Fin d),
      |((A ∩ Metric.ball x R).ncard : ℝ) -
        density hA hA_ne * (volume (Metric.ball x R)).toReal| ≤ K * R ^ (d - 1) :=
  isUniformlySpread_ball_discrepancy (hA.isUniformlySpread hA_ne)

/-! ### Theorem 3: Integer skew-symmetric flow rounding on locally finite directed graphs -/

/-- Integer skew-symmetric flow rounding on arbitrary locally finite directed graphs with involutive
arrow reversal (strictly generalizing Theorem 3 of Dudko–Favorov by dropping the unnecessary
countability hypothesis on `V`): given integer vertex targets `R : V → ℤ` and a real
skew-symmetric flow `p` with vertex divergence `R`, there exists an integer skew-symmetric flow `t`
with vertex divergence `R` satisfying `t e ∈ {⌊p e⌋, ⌊p e⌋ + 1}` on every arrow `e`. -/
theorem theorem_3 {V : Type*} [Quiver V] [Quiver.HasInvolutiveReverse V]
    [∀ v : V, Fintype (Quiver.Star v)]
    (R : V → ℤ) (p : ∀ ⦃u v : V⦄, (u ⟶ v) → ℝ)
    (hp_skew : Quiver.IsSkewFlow p)
    (hp_div : Quiver.HasVertexDivergence p (fun v ↦ (R v : ℝ))) :
    ∃ t : ∀ ⦃u v : V⦄, (u ⟶ v) → ℤ,
      Quiver.IsSkewFlow t ∧
      Quiver.HasVertexDivergence t R ∧
      ∀ ⦃u v : V⦄ (e : u ⟶ v), t e = ⌊p e⌋ ∨ t e = ⌊p e⌋ + 1 := by
  obtain ⟨t, ht_skew, ht_div, ht_bounds⟩ :=
    Quiver.exists_int_isSkewFlow_floor_or_floor_add_one R p hp_skew hp_div
  exact ⟨t, ht_skew, ht_div, fun _ _ e ↦ (ht_bounds e).1⟩

end Papers.arxiv_2510_11061

end
