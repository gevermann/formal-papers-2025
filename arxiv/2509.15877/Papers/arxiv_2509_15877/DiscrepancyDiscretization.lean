module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer, "The
   star discrepancy of a union of randomly digitally shifted Korobov polynomial lattice point
   sets depends polynomially on the dimension", arXiv:2509.15877 (v2),
   https://arxiv.org/abs/2509.15877, DOI: https://doi.org/10.1016/j.jco.2026.102032. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2509_15877.DyadicBoxWalsh
/-!
# Star-Discrepancy Discretization and Shifted Point-Set Unions (`arXiv:2509.15877v2`)

Discretization of the star discrepancy over the closed dyadic grid $\overline{\mathbb{Q}}_{2^m}^s$
and discrepancy decomposition for multiset unions of $2^m$ digitally shifted $2^m$-point
configurations in `Papers.«arxiv-2509.15877»` for Josef Dick and Friedrich Pillichshammer, *The
star discrepancy of a union of randomly digitally shifted Korobov polynomial lattice point sets
depends polynomially on the dimension* (`arXiv:2509.15877v2`,
`Lat_Star_Dis_acc.tex`, Section 2.2).

## Main declarations

* `Papers.«arxiv-2509.15877».starDiscrepancy_le_sup_dyadicClosedGridCube_add`: discretization of
  star discrepancy over $\overline{\mathbb{Q}}_{2^m}^s$ with mesh error $s / 2^m$.
* `Papers.«arxiv-2509.15877».shiftedPointSetUnion`,
  `Papers.«arxiv-2509.15877».shiftedPointSetUnion_def`,
  `Papers.«arxiv-2509.15877».shiftedPointSetUnion_apply`,
  `Papers.«arxiv-2509.15877».shiftedPointSetUnion_mem_unitCube`,
  `Papers.«arxiv-2509.15877».shiftedPointSetUnion_mem_dyadicGridCube`: multiset union of $2^m$
  digitally shifted $2^m$-point sets.
* `Papers.«arxiv-2509.15877».signedLocalDiscrepancy_shiftedPointSetUnion`,
  `Papers.«arxiv-2509.15877».starDiscrepancy_shiftedPointSetUnion_le`: decomposition of signed
  local discrepancy and star discrepancy for `shiftedPointSetUnion`.

## Source correspondence

* `Lat_Star_Dis_acc.tex` (`arXiv:2509.15877v2`):
  * Section 2.2 (`\label{P_dis2}`, lines 287–302):
    `starDiscrepancy_le_sup_dyadicClosedGridCube_add`, `shiftedPointSetUnion`,
    `signedLocalDiscrepancy_shiftedPointSetUnion`, `starDiscrepancy_shiftedPointSetUnion_le`.
-/

public section

namespace Papers.arxiv_2509_15877

open MeasureTheory Set
open scoped BigOperators

/-! ### Star-Discrepancy Discretization (`\label{P_dis2}`, `Lat_Star_Dis_acc.tex`, Section 2.2) -/

/-- Discretization of the star discrepancy of any $N$-point configuration in $\mathbb{R}^s$ via the
closed dyadic grid $\overline{\mathbb{Q}}_{2^m}^s$ with error at most $s / 2^m$. -/
theorem starDiscrepancy_le_sup_dyadicClosedGridCube_add {m s N : ℕ}
    (P : Fin N → Fin s → ℝ) :
    NumberTheory.BracketingCover.starDiscrepancy P ≤
      (dyadicClosedGridCube m s).sup' (dyadicClosedGridCube_nonempty m s)
        (fun b ↦ |signedLocalDiscrepancy P (NumberTheory.BracketingCover.anchoredBox b)|) +
      (s : ℝ) / (2 : ℝ) ^ m := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp only [Nat.cast_zero, zero_div, add_zero]
    rw [NumberTheory.BracketingCover.starDiscrepancy_def]
    refine NumberTheory.BracketingCover.discrepancy_le_of_forall P ?_ ?_
    · obtain ⟨b₀, hb₀⟩ := dyadicClosedGridCube_nonempty m 0
      exact (abs_nonneg _).trans (Finset.le_sup'
        (fun b ↦ |signedLocalDiscrepancy P (NumberTheory.BracketingCover.anchoredBox b)|) hb₀)
    · intro B hB
      rcases NumberTheory.BracketingCover.mem_anchoredBoxes_iff.mp hB with ⟨z, _, rfl⟩
      have hz : z ∈ dyadicClosedGridCube m 0 :=
        mem_dyadicClosedGridCube_iff.mpr fun j ↦ Fin.elim0 j
      rw [← abs_signedLocalDiscrepancy_eq]
      exact Finset.le_sup'
        (fun b ↦ |signedLocalDiscrepancy P (NumberTheory.BracketingCover.anchoredBox b)|) hz
  · set δ : ℝ := (s : ℝ) / (2 : ℝ) ^ m
    have hδ_pos : 0 < δ := by have hsr : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos; positivity
    have hcov := NumberTheory.BracketingCover.isBracketingCover_equidistantGridCover s hδ_pos
    have hmesh : max 1 ⌈(s : ℝ) / δ⌉₊ = 2 ^ m := by
      have hdiv : (s : ℝ) / δ = ((2 ^ m : ℕ) : ℝ) := by
        dsimp only [δ]; have hsr : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
        field_simp [hsr]; push_cast; rfl
      rw [hdiv, Nat.ceil_natCast, max_eq_right (Nat.one_le_pow m 2 (by norm_num))]
    have hmesh_cast : ((max 1 ⌈(s : ℝ) / δ⌉₊ : ℕ) : ℝ) = (2 : ℝ) ^ m := by
      rw [hmesh, Nat.cast_pow, Nat.cast_ofNat]
    refine NumberTheory.BracketingCover.starDiscrepancy_le_add_of_abs_le P hcov fun p hp ↦ ?_
    rcases NumberTheory.BracketingCover.mem_equidistantGridCover_iff.mp hp with ⟨k, rfl⟩
    have hlo_mem : NumberTheory.BracketingCover.gridLower (max 1 ⌈(s : ℝ) / δ⌉₊) k ∈
        dyadicClosedGridCube m s := by
      refine mem_dyadicClosedGridCube_iff_forall.mpr fun j ↦ ?_
      rw [exists_nat_le_of_mem_dyadicClosedGrid]
      have hlt : (k j : ℕ) < 2 ^ m := hmesh ▸ (k j).isLt
      refine ⟨(k j : ℕ), hlt.le, ?_⟩
      rw [NumberTheory.BracketingCover.gridLower_apply]; congr 1
    have hhi_mem : NumberTheory.BracketingCover.gridUpper (max 1 ⌈(s : ℝ) / δ⌉₊) k ∈
        dyadicClosedGridCube m s := by
      refine mem_dyadicClosedGridCube_iff_forall.mpr fun j ↦ ?_
      rw [exists_nat_le_of_mem_dyadicClosedGrid]
      have hlt : (k j : ℕ) < 2 ^ m := hmesh ▸ (k j).isLt
      refine ⟨(k j : ℕ) + 1, hlt, ?_⟩
      rw [NumberTheory.BracketingCover.gridUpper_apply, Nat.cast_add, Nat.cast_one]; congr 1
    rw [← abs_signedLocalDiscrepancy_eq, ← abs_signedLocalDiscrepancy_eq]
    exact ⟨Finset.le_sup'
        (fun b ↦ |signedLocalDiscrepancy P (NumberTheory.BracketingCover.anchoredBox b)|) hlo_mem,
      Finset.le_sup'
        (fun b ↦ |signedLocalDiscrepancy P (NumberTheory.BracketingCover.anchoredBox b)|) hhi_mem⟩

private lemma mul_two_pow_add_lt {m : ℕ} (r n : Fin (2 ^ m)) :
    r.1 * 2 ^ m + n.1 < 2 ^ (2 * m) := by
  have hr : r.1 + 1 ≤ 2 ^ m := r.2
  calc r.1 * 2 ^ m + n.1 < r.1 * 2 ^ m + 2 ^ m := Nat.add_lt_add_left n.2 _
    _ = (r.1 + 1) * 2 ^ m := by ring
    _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ hr
    _ = 2 ^ (2 * m) := by rw [two_mul, pow_add]

/-- Multiset union $\bigcup_{r=0}^{2^m - 1} (E_r \oplus \bm{\sigma}_r)$ of $2^m$ digitally shifted
$2^m$-point configurations, indexed as a $2^{2m}$-point configuration via quotient and remainder
modulo $2^m$. -/
noncomputable def shiftedPointSetUnion (m : ℕ) {s : ℕ}
    (E : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ)
    (σ : Fin (2 ^ m) → Fin s → ℝ) : Fin (2 ^ (2 * m)) → Fin s → ℝ :=
  fun i ↦
    digitalShiftPointSet m
      (E ⟨i.1 / 2 ^ m, Nat.div_lt_of_lt_mul (by rw [← pow_add, ← two_mul]; exact i.2)⟩)
      (σ ⟨i.1 / 2 ^ m, Nat.div_lt_of_lt_mul (by rw [← pow_add, ← two_mul]; exact i.2)⟩)
      ⟨i.1 % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩
theorem shiftedPointSetUnion_def (m : ℕ) {s : ℕ}
    (E : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ)
    (σ : Fin (2 ^ m) → Fin s → ℝ) :
    shiftedPointSetUnion m E σ = fun i ↦
      digitalShiftPointSet m
        (E ⟨i.1 / 2 ^ m, Nat.div_lt_of_lt_mul (by rw [← pow_add, ← two_mul]; exact i.2)⟩)
        (σ ⟨i.1 / 2 ^ m, Nat.div_lt_of_lt_mul (by rw [← pow_add, ← two_mul]; exact i.2)⟩)
        ⟨i.1 % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ := by rfl
@[simp, grind =] theorem shiftedPointSetUnion_apply (m : ℕ) {s : ℕ}
    (E : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ)
    (σ : Fin (2 ^ m) → Fin s → ℝ) (i : Fin (2 ^ (2 * m))) :
    shiftedPointSetUnion m E σ i =
      digitalShiftVec m
        (E ⟨i.1 / 2 ^ m, Nat.div_lt_of_lt_mul (by rw [← pow_add, ← two_mul]; exact i.2)⟩
          ⟨i.1 % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩)
        (σ ⟨i.1 / 2 ^ m, Nat.div_lt_of_lt_mul (by rw [← pow_add, ← two_mul]; exact i.2)⟩) := by
  simp only [shiftedPointSetUnion_def, digitalShiftPointSet_apply]

private def finPowTwoMulEquiv (m : ℕ) : Fin (2 ^ m) × Fin (2 ^ m) ≃ Fin (2 ^ (2 * m)) where
  toFun p := ⟨p.1.1 * 2 ^ m + p.2.1, mul_two_pow_add_lt p.1 p.2⟩
  invFun i :=
    (⟨i.1 / 2 ^ m, Nat.div_lt_of_lt_mul (by rw [← pow_add, ← two_mul]; exact i.2)⟩,
      ⟨i.1 % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩)
  left_inv := fun ⟨r, n⟩ ↦ by
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · dsimp only; rw [mul_comm r.1, Nat.mul_add_div hpos, Nat.div_eq_of_lt n.2, add_zero]
    · dsimp only; rw [mul_comm r.1, Nat.mul_add_mod, Nat.mod_eq_of_lt n.2]
  right_inv i := Fin.ext <| by
    dsimp only; rw [mul_comm _ (2 ^ m)]; exact Nat.div_add_mod i.1 (2 ^ m)

/-- If every constituent point set $E_r$ lies in $[0, 1)^s$, then `shiftedPointSetUnion m E σ`
lies in $[0, 1)^s$. -/
theorem shiftedPointSetUnion_mem_unitCube {m s : ℕ}
    {E : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ}
    (hE : ∀ r n, E r n ∈ unitCube s)
    (σ : Fin (2 ^ m) → Fin s → ℝ) (i : Fin (2 ^ (2 * m))) :
    shiftedPointSetUnion m E σ i ∈ unitCube s := by
  rw [shiftedPointSetUnion_apply]
  exact digitalShiftVec_mem_unitCube (hE _ _) _
/-- If every constituent point set $E_r$ lies in $\mathbb{Q}_{2^m}^s$, then
`shiftedPointSetUnion m E σ` lies in $\mathbb{Q}_{2^m}^s$. -/
theorem shiftedPointSetUnion_mem_dyadicGridCube {m s : ℕ}
    {E : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ}
    (hE : ∀ r n, E r n ∈ dyadicGridCube m s)
    (σ : Fin (2 ^ m) → Fin s → ℝ) (i : Fin (2 ^ (2 * m))) :
    shiftedPointSetUnion m E σ i ∈ dyadicGridCube m s := by
  rw [shiftedPointSetUnion_apply]
  exact digitalShiftVec_mem_dyadicGridCube (hE _ _) _
/-- Signed local discrepancy of `shiftedPointSetUnion m E σ` equals the average of the signed
local discrepancies of the constituent shifted point sets $E_r \oplus \bm{\sigma}_r$. -/
theorem signedLocalDiscrepancy_shiftedPointSetUnion (m : ℕ) {s : ℕ}
    (E : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ)
    (σ : Fin (2 ^ m) → Fin s → ℝ) (J : Set (Fin s → ℝ)) :
    signedLocalDiscrepancy (shiftedPointSetUnion m E σ) J =
      (1 / (2 : ℝ) ^ m) * ∑ r : Fin (2 ^ m),
        signedLocalDiscrepancy (digitalShiftPointSet m (E r) (σ r)) J := by
  have hN1 : 2 ^ m ≠ 0 := (Nat.two_pow_pos m).ne'
  have hN2 : 2 ^ (2 * m) ≠ 0 := (Nat.two_pow_pos (2 * m)).ne'
  rw [signedLocalDiscrepancy_eq_sum_indicator _ J hN2]
  simp_rw [signedLocalDiscrepancy_eq_sum_indicator _ J hN1]
  have hsum : ∑ i : Fin (2 ^ (2 * m)), J.indicator (1 : (Fin s → ℝ) → ℝ)
      (shiftedPointSetUnion m E σ i) =
      ∑ r : Fin (2 ^ m), ∑ n : Fin (2 ^ m),
        J.indicator (1 : (Fin s → ℝ) → ℝ) (digitalShiftPointSet m (E r) (σ r) n) := by
    rw [← (finPowTwoMulEquiv m).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    have hinv := (finPowTwoMulEquiv m).left_inv (r, n)
    have hr_eq : (⟨(finPowTwoMulEquiv m (r, n)).1 / 2 ^ m,
        Nat.div_lt_of_lt_mul (by rw [← pow_add, ← two_mul]; exact (finPowTwoMulEquiv m (r, n)).2)⟩ :
        Fin (2 ^ m)) = r := congrArg Prod.fst hinv
    have hn_eq : (⟨(finPowTwoMulEquiv m (r, n)).1 % 2 ^ m,
        Nat.mod_lt _ (Nat.two_pow_pos m)⟩ : Fin (2 ^ m)) = n := congrArg Prod.snd hinv
    rw [shiftedPointSetUnion_apply, digitalShiftPointSet_apply, hr_eq, hn_eq]
  rw [hsum, Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]
  have hp1 : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
  have hp2 : ((2 ^ (2 * m) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * m) := by push_cast; rfl
  have hpow : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by rw [two_mul, pow_add]
  have hvol : (1 / (2 : ℝ) ^ m) * ∑ _r : Fin (2 ^ m), MeasureTheory.volume.real J =
      MeasureTheory.volume.real J := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hp1, ← mul_assoc,
      one_div_mul_cancel (by positivity), one_mul]
  rw [hp1, hp2, hpow, hvol]; ring
/-- Star-discrepancy bound for `shiftedPointSetUnion m E σ` over $\overline{\mathbb{Q}}_{2^m}^s$
with mesh error $s / 2^m$. -/
theorem starDiscrepancy_shiftedPointSetUnion_le (m : ℕ) {s : ℕ}
    (E : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ)
    (σ : Fin (2 ^ m) → Fin s → ℝ) :
    NumberTheory.BracketingCover.starDiscrepancy (shiftedPointSetUnion m E σ) ≤
      (dyadicClosedGridCube m s).sup' (dyadicClosedGridCube_nonempty m s)
        (fun b ↦ |(1 / (2 : ℝ) ^ m) * ∑ r : Fin (2 ^ m),
          signedLocalDiscrepancy (digitalShiftPointSet m (E r) (σ r))
            (NumberTheory.BracketingCover.anchoredBox b)|) +
      (s : ℝ) / (2 : ℝ) ^ m := by
  refine (starDiscrepancy_le_sup_dyadicClosedGridCube_add (m := m)
    (shiftedPointSetUnion m E σ)).trans ?_
  simp_rw [signedLocalDiscrepancy_shiftedPointSetUnion]; exact le_rfl

end Papers.arxiv_2509_15877
