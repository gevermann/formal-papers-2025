module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Orfanides, Tim Hoheisel, Marwa El
   Halabi, "Discrete and Continuous Difference of Submodular Minimization", arXiv:2506.07952
   (arXiv:2506.07952v1), https://arxiv.org/abs/2506.07952. Original paper copyright (c) 2025
   George Orfanides, Tim Hoheisel, Marwa El Halabi, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07952.NonDCDomains
public import Papers.arxiv_2506_07952.Reductions

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Non-Lipschitz $\ell_q$ Discretization (`arXiv:2506.07952v1`)

Local Lipschitz bound `lem_lqnormLipschitz` for `x ↦ |x|^q` (`0 < q < 1`) away from zero and
midpoint-avoiding discretization bounds `prop_lqnormDiscretization` (`0 < q < 1`),
`prop_lqnormDiscretization_zero_of_pos` (`q = 0, 0 < L`), and `prop_lqnormDiscretization_zero`
(`q = 0, 0 ≤ L`), including DS preservation of `F` and `F'`, from George Orfanides, Tim Hoheisel,
and Marwa El Halabi, *Discrete and Continuous Difference of Submodular Minimization*
(`arXiv:2506.07952v1`).

## Main declarations

- `Papers.arxiv_2506_07952.lem_lqnormLipschitz`
- `Papers.arxiv_2506_07952.isDSOn_lqnorm_discretization`
- `Papers.arxiv_2506_07952.lqnormDiscretization_submodular_diff`
- `Papers.arxiv_2506_07952.prop_lqnormDiscretization`
- `Papers.arxiv_2506_07952.prop_lqnormDiscretization_zero`
- `Papers.arxiv_2506_07952.prop_lqnormDiscretization_zero_k_eq_of_pos`
- `Papers.arxiv_2506_07952.prop_lqnormDiscretization_zero_of_pos`
- `Papers.arxiv_2506_07952.not_isDSOn_unshifted_lqnormDiscretization`

## Source correspondence

- `appendix-proofs.tex`: all declarations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_07952

section NonLipDiscretization

private lemma lem_lqnormLipschitz_ordered {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hab : a ≤ b) : b ^ q - a ^ q ≤ 2 * b ^ (q - 1) * (b - a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  by_cases hhalf : a ≤ b / 2
  · calc b ^ q - a ^ q ≤ b ^ q := sub_le_self _ (Real.rpow_nonneg ha.le q)
      _ = b ^ (q - 1) * b := by
          conv_lhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add hb, Real.rpow_one]
      _ ≤ b ^ (q - 1) * (2 * (b - a)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hb.le _)
      _ = 2 * b ^ (q - 1) * (b - a) := by ring
  · have ha_gt : b / 2 < a := lt_of_not_ge hhalf
    have hcont : ContinuousOn (fun u : ℝ ↦ u ^ q) (Set.Icc a b) := fun u hu ↦
      (Real.continuousAt_rpow_const u q
        (Or.inl (lt_of_lt_of_le ha hu.1).ne')).continuousWithinAt
    have hderiv : ∀ u ∈ Set.Ioo a b, HasDerivAt (fun t : ℝ ↦ t ^ q) (q * u ^ (q - 1)) u :=
      fun u hu ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans ha hu.1).ne')
    obtain ⟨c, ⟨hac, _⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q)
      (fun u ↦ q * u ^ (q - 1)) hlt hcont hderiv
    have hsub : b ^ q - a ^ q = (q * c ^ (q - 1)) * (b - a) :=
      ((eq_div_iff (sub_pos.2 hlt).ne').1 hslope).symm
    have hc_pow : c ^ (q - 1) ≤ (b / 2) ^ (q - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (lt_trans ha_gt hac).le (by linarith)
    have hb2_eq : (b / 2) ^ (q - 1) = b ^ (q - 1) * 2 ^ (1 - q) := by
      rw [div_eq_mul_inv, Real.mul_rpow hb.le (by positivity),
        ← Real.rpow_neg_one 2, ← Real.rpow_mul (by positivity), neg_one_mul, neg_sub]
    have h2_le : (2 : ℝ) ^ (1 - q) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 2)
    have hqc : q * c ^ (q - 1) ≤ 2 * b ^ (q - 1) := by
      calc q * c ^ (q - 1) ≤ 1 * c ^ (q - 1) :=
            mul_le_mul_of_nonneg_right hq1.le (Real.rpow_nonneg (lt_trans ha hac).le _)
        _ = c ^ (q - 1) := one_mul _
        _ ≤ (b / 2) ^ (q - 1) := hc_pow
        _ = b ^ (q - 1) * 2 ^ (1 - q) := hb2_eq
        _ ≤ b ^ (q - 1) * 2 := mul_le_mul_of_nonneg_left h2_le (Real.rpow_nonneg hb.le _)
        _ = 2 * b ^ (q - 1) := mul_comm _ _
    rw [hsub]; exact mul_le_mul_of_nonneg_right hqc (sub_nonneg.2 hlt.le)

/-- **Local `|x|^q` Lipschitz bound (`lem:lqnormLipchitz`)**: for `0 < q < 1` and nonzero
`x, y` of the same sign (`0 < x * y`),
`||y|^q - |x|^q| ≤ 2 * (max |y| |x|)^(q - 1) * |y - x|`. -/
theorem lem_lqnormLipschitz {q x y : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : 0 < x * y) :
    |(|y| ^ q - |x| ^ q)| ≤ 2 * (max |y| |x|) ^ (q - 1) * |y - x| := by
  have hsame : |y - x| = |(|y| - |x|)| := by
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · have hy0 : y < 0 := by nlinarith
      rw [abs_of_neg hy0, abs_of_neg hx0, sub_neg_eq_add, show -y + x = -(y - x) by ring, abs_neg]
    · simp at hxy
    · rw [abs_of_pos (by nlinarith : 0 < y), abs_of_pos hx0]
  rw [hsame]
  rcases le_total |x| |y| with hle | hle
  · rw [max_eq_left hle, abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow (abs_nonneg _) hle
      hq0.le)), abs_of_nonneg (sub_nonneg.2 hle)]
    exact lem_lqnormLipschitz_ordered hq0 hq1 (abs_pos.2 hx) hle
  · rw [max_eq_right hle, abs_sub_comm (|y| ^ q), abs_sub_comm |y| |x|,
      abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow (abs_nonneg _) hle hq0.le)),
      abs_of_nonneg (sub_nonneg.2 hle)]
    exact lem_lqnormLipschitz_ordered hq0 hq1 (abs_pos.2 hy) hle

private noncomputable def gridSnap (m : ℕ) (u : ℝ) : Fin (2 * m + 1) :=
  if u = 1 / 2 then ⟨m, by omega⟩
  else if u < 1 / 2 then
    ⟨min (m - 1) (Nat.floor (2 * (m : ℝ) * u)),
      Nat.lt_succ_of_le (le_trans (min_le_left _ _) (by omega))⟩
  else
    ⟨min (2 * m) (max (m + 1) (Nat.ceil (2 * (m : ℝ) * u))),
      Nat.lt_succ_of_le (min_le_left _ _)⟩

private lemma gridSnap_half {m : ℕ} (hm : 1 ≤ m) :
    ((gridSnap m (1 / 2) : ℕ) : ℝ) / (((2 * m + 1 : ℕ) : ℝ) - 1) = 1 / 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hval : (gridSnap m (1 / 2) : ℕ) = m := by simp [gridSnap]
  rw [hval, show ((2 * m + 1 : ℕ) : ℝ) - 1 = 2 * (m : ℝ) by push_cast; ring]
  field_simp [hm_pos.ne']

private lemma gridSnap_lt_half {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu0 : 0 ≤ u) (hu_lt : u < 1 / 2) :
    let val := ((gridSnap m u : ℕ) : ℝ) / (((2 * m + 1 : ℕ) : ℝ) - 1)
    val ≤ 1 / 2 - 1 / (2 * (m : ℝ)) ∧ |u - val| ≤ 1 / (2 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hfl_lt : Nat.floor (2 * (m : ℝ) * u) < m := by rw [Nat.floor_lt (by positivity)]; nlinarith
  have hsnap : (gridSnap m u : ℕ) = Nat.floor (2 * (m : ℝ) * u) := by
    dsimp only [gridSnap]; split_ifs
    · exfalso; linarith
    · exact min_eq_right (by omega)
  rw [show ((2 * m + 1 : ℕ) : ℝ) - 1 = 2 * (m : ℝ) by push_cast; ring, hsnap]
  have hfl_le : (Nat.floor (2 * (m : ℝ) * u) : ℝ) ≤ 2 * (m : ℝ) * u := Nat.floor_le (by positivity)
  have hlt_fl : 2 * (m : ℝ) * u < (Nat.floor (2 * (m : ℝ) * u) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm1 : (Nat.floor (2 * (m : ℝ) * u) : ℝ) ≤ (m : ℝ) - 1 :=
    (Nat.cast_le.2 (by omega : Nat.floor (2 * (m : ℝ) * u) ≤ m - 1)).trans_eq
      (by rw [Nat.cast_sub hm, Nat.cast_one])
  refine ⟨?_, abs_le.2 ⟨?_, ?_⟩⟩
  · rw [div_le_iff₀ (by positivity)]
    have : (1 / 2 - 1 / (2 * (m : ℝ))) * (2 * (m : ℝ)) = (m : ℝ) - 1 := by
      field_simp [hm_pos.ne']
    linarith
  · have : (Nat.floor (2 * (m : ℝ) * u) : ℝ) / (2 * (m : ℝ)) ≤ u := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith [show (0 : ℝ) < 1 / (2 * (m : ℝ)) by positivity]
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]; linarith

private lemma gridSnap_gt_half {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu1 : u ≤ 1) (hu_gt : 1 / 2 < u) :
    let val := ((gridSnap m u : ℕ) : ℝ) / (((2 * m + 1 : ℕ) : ℝ) - 1)
    1 / 2 + 1 / (2 * (m : ℝ)) ≤ val ∧ |u - val| ≤ 1 / (2 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hceil_gt : m < Nat.ceil (2 * (m : ℝ) * u) := by rw [Nat.lt_ceil]; nlinarith
  have hceil_le : Nat.ceil (2 * (m : ℝ) * u) ≤ 2 * m := by
    rw [Nat.ceil_le]; push_cast; nlinarith
  have hsnap : (gridSnap m u : ℕ) = Nat.ceil (2 * (m : ℝ) * u) := by
    dsimp only [gridSnap]; split_ifs
    · exfalso; linarith
    · exfalso; linarith
    · change min (2 * m) (max (m + 1) (Nat.ceil (2 * (m : ℝ) * u))) = Nat.ceil (2 * (m : ℝ) * u)
      rw [max_eq_right (by omega), min_eq_right hceil_le]
  rw [show ((2 * m + 1 : ℕ) : ℝ) - 1 = 2 * (m : ℝ) by push_cast; ring, hsnap]
  have hle_ceil : 2 * (m : ℝ) * u ≤ (Nat.ceil (2 * (m : ℝ) * u) : ℝ) := Nat.le_ceil _
  have hceil_lt : (Nat.ceil (2 * (m : ℝ) * u) : ℝ) < 2 * (m : ℝ) * u + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hm1 : (m : ℝ) + 1 ≤ (Nat.ceil (2 * (m : ℝ) * u) : ℝ) :=
    by exact_mod_cast (by omega : m + 1 ≤ Nat.ceil (2 * (m : ℝ) * u))
  refine ⟨?_, abs_le.2 ⟨?_, ?_⟩⟩
  · rw [le_div_iff₀ (by positivity)]
    have : (1 / 2 + 1 / (2 * (m : ℝ))) * (2 * (m : ℝ)) = (m : ℝ) + 1 := by
      field_simp [hm_pos.ne']
    linarith
  · rw [neg_le_sub_iff_le_add, div_le_iff₀ (by positivity)]
    have : (1 / (2 * (m : ℝ)) + u) * (2 * (m : ℝ)) = 1 + 2 * (m : ℝ) * u := by
      field_simp [hm_pos.ne']
    linarith
  · have : u ≤ (Nat.ceil (2 * (m : ℝ) * u) : ℝ) / (2 * (m : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith [show (0 : ℝ) < 1 / (2 * (m : ℝ)) by positivity]

private lemma grid_to_unitCube {n k : ℕ} (hk : 3 ≤ k) (x : Fin n → Fin k) :
    (fun i ↦ (x i : ℝ) / ((k : ℝ) - 1)) ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
  intro i _
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  refine ⟨div_nonneg (Nat.cast_nonneg _) hk1.le, (div_le_one hk1).2 ?_⟩
  exact (Nat.cast_le.2 (Nat.le_sub_one_of_lt (x i).isLt)).trans_eq
    (by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one])

private lemma gridSnap_norm_le {n m k : ℕ} (hm : 1 ≤ m) (hk : k = 2 * m + 1)
    {x : Fin n → ℝ} (hx : x ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)) :
    let x' : Fin n → Fin k := fun i ↦ (gridSnap m (x i)).cast hk.symm
    let φx' : Fin n → ℝ := fun i ↦ (x' i : ℝ) / ((k : ℝ) - 1)
    (∀ i, |x i - φx' i| ≤ 1 / (2 * (m : ℝ))) ∧ ‖x - φx'‖ ≤ 1 / (2 * (m : ℝ)) := by
  intro x' φx'
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hcoord (i : Fin n) : |x i - φx' i| ≤ 1 / (2 * (m : ℝ)) := by
    have hxi := hx i (Set.mem_univ i)
    have hφ_eq : φx' i = ((gridSnap m (x i) : ℕ) : ℝ) / (((2 * m + 1 : ℕ) : ℝ) - 1) := by
      simp only [φx', x', Fin.val_cast, hk]
    rw [hφ_eq]
    rcases lt_trichotomy (x i) (1 / 2) with hlt | heq | hgt
    · exact (gridSnap_lt_half hm hxi.1 hlt).2
    · rw [heq, gridSnap_half hm, sub_self, abs_zero]; positivity
    · exact (gridSnap_gt_half hm hxi.2 hgt).2
  exact ⟨hcoord, (pi_norm_le_iff_of_nonneg (by positivity)).2 hcoord⟩

private lemma discretization_sInf_and_minimizer {n k : ℕ} (hk : 3 ≤ k) {ε : ℝ}
    {F : (Fin n → ℝ) → ℝ}
    (happrox : ∀ x ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
      ∃ x' : Fin n → Fin k, |F x - F (fun i ↦ (x' i : ℝ) / ((k : ℝ) - 1))| ≤ ε / 2)
    (hne : (Finset.univ : Finset (Fin n → Fin k)).Nonempty) :
    (Finset.univ.inf' hne (fun x ↦ F (fun i ↦ (x i : ℝ) / ((k : ℝ) - 1))) - ε / 2 ≤
        sInf (F '' Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) ∧
      sInf (F '' Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) ≤
        Finset.univ.inf' hne (fun x ↦ F (fun i ↦ (x i : ℝ) / ((k : ℝ) - 1)))) ∧
    ∀ xStar : Fin n → Fin k,
      (∀ x : Fin n → Fin k,
        F (fun i ↦ (xStar i : ℝ) / ((k : ℝ) - 1)) ≤ F (fun i ↦ (x i : ℝ) / ((k : ℝ) - 1))) →
      (fun i ↦ (xStar i : ℝ) / ((k : ℝ) - 1)) ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) ∧
      F (fun i ↦ (xStar i : ℝ) / ((k : ℝ) - 1)) ≤
        sInf (F '' Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) + ε / 2 := by
  let unitCube : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  let F' : (Fin n → Fin k) → ℝ := fun x ↦ F (fun i ↦ (x i : ℝ) / ((k : ℝ) - 1))
  let minF' : ℝ := Finset.univ.inf' hne F'
  have hcube_ne : (F '' unitCube).Nonempty := ⟨F 0, 0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hlb : ∀ y ∈ F '' unitCube, minF' - ε / 2 ≤ y := by
    rintro y ⟨x, hx, rfl⟩; obtain ⟨x', hx'⟩ := happrox x hx
    have hmin_le : minF' ≤ F' x' := Finset.inf'_le F' (Finset.mem_univ x')
    linarith [(abs_le.1 hx').1]
  have hbdd : BddBelow (F '' unitCube) := ⟨minF' - ε / 2, hlb⟩
  have h1 : minF' - ε / 2 ≤ sInf (F '' unitCube) := le_csInf hcube_ne hlb
  have h2 : sInf (F '' unitCube) ≤ minF' := by
    obtain ⟨x₀, -, hx₀⟩ := Finset.exists_mem_eq_inf' hne F'
    dsimp only [minF']; rw [hx₀]
    exact csInf_le hbdd ⟨_, grid_to_unitCube hk x₀, rfl⟩
  refine ⟨⟨h1, h2⟩, fun xStar hxStar ↦ ⟨grid_to_unitCube hk xStar, ?_⟩⟩
  have hxStar_eq : F' xStar ≤ minF' := Finset.le_inf' hne F' fun y _ ↦ hxStar y
  dsimp only [F'] at hxStar_eq; linarith

/-- DS representability of `F(x) = ℓ'(x) + ‖B(2x - 1)‖_q^q` on `[0, 1]^n` and its discretization
`F'(x) = F(x / (k - 1))` on `[0 : k - 1]^n` (`k ≥ 3`), normalized by `- F 0`
(`prop:lqnormDiscretization`; note `F' 0 = F 0`). -/
theorem isDSOn_lqnorm_discretization {n k : ℕ} (hk : 3 ≤ k) (q B : ℝ)
    {ℓ' : (Fin n → ℝ) → ℝ}
    (hℓ_ds : IsDSOn (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) (fun x ↦ ℓ' x - ℓ' 0)) :
    let unitCube : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
    let F : (Fin n → ℝ) → ℝ := fun x ↦ ℓ' x + lqNormPow q (fun i ↦ B * (2 * x i - 1))
    let F' : (Fin n → Fin k) → ℝ := fun x ↦ F (fun i ↦ (x i : ℝ) / ((k : ℝ) - 1))
    IsDSOn unitCube (fun x ↦ F x - F 0) ∧ IsDSOn Set.univ (fun x ↦ F' x - F 0) := by
  intro unitCube F F'
  have : NeZero k := ⟨by omega⟩
  let ψ : (Fin n → ℝ) → ℝ := fun x ↦ lqNormPow q (fun i ↦ B * (2 * x i - 1))
  have hψ_mod : IsModularOn unitCube ψ := by
    by_cases hq : q = 0
    · subst hq
      have heq : ψ = fun x ↦ ∑ i : Fin n, if B * (2 * x i - 1) ≠ 0 then (1 : ℝ) else 0 := by
        ext x; classical
        dsimp only [ψ]
        rw [lqNormPow_zero, Finset.card_filter, Nat.cast_sum]
        simp
      rw [heq]
      exact isModularOn_of_separable unitCube (fun _ t ↦ if B * (2 * t - 1) ≠ 0 then (1 : ℝ) else 0)
    · have heq : ψ = fun x ↦ ∑ i : Fin n, |B * (2 * x i - 1)| ^ q := by
        ext x; dsimp only [ψ]; exact lqNormPow_of_ne_zero hq _
      rw [heq]; exact isModularOn_of_separable unitCube (fun _ t ↦ |B * (2 * t - 1)| ^ q)
  have h0_mem : (0 : Fin n → ℝ) ∈ unitCube := fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have h0_min : ∀ x ∈ unitCube, (0 : Fin n → ℝ) ≤ x := fun x hx i ↦ (hx i (Set.mem_univ i)).1
  have hψ_ds : IsDSOn unitCube (fun x ↦ ψ x - ψ 0) :=
    IsDSOn.of_isSubmodularOn (isNormalizedOn_sub_const h0_mem h0_min ψ)
      (hψ_mod.isSubmodularOn.sub_const (ψ 0))
  have hF_ds : IsDSOn unitCube (fun x ↦ F x - F 0) := by
    have heq : (fun x ↦ F x - F 0) = (fun x ↦ ℓ' x - ℓ' 0) + (fun x ↦ ψ x - ψ 0) := by
      ext x; dsimp only [Pi.add_apply, F, ψ]; ring
    rw [heq]; exact hℓ_ds.add hψ_ds
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  let φ : (Fin n → Fin k) → (Fin n → ℝ) := fun x i ↦ (x i : ℝ) / ((k : ℝ) - 1)
  have hφ_zero : φ 0 = 0 := by ext i; simp [φ]
  have hcoord_mono : Monotone (fun t : Fin k ↦ (t : ℝ) / ((k : ℝ) - 1)) := fun t₁ t₂ ht ↦
    div_le_div_of_nonneg_right (Nat.cast_le.2 ht) hden.le
  have hφ_sup : ∀ x y : Fin n → Fin k, φ (x ⊔ y) = φ x ⊔ φ y :=
    fun x y ↦ funext fun i ↦ hcoord_mono.map_max
  have hφ_inf : ∀ x y : Fin n → Fin k, φ (x ⊓ y) = φ x ⊓ φ y :=
    fun x y ↦ funext fun i ↦ hcoord_mono.map_min
  rcases hF_ds with ⟨G, H, hGn, hHn, hGs, hHs, hEq⟩
  have hnorm_grid : ∀ g : (Fin n → ℝ) → ℝ, IsNormalizedOn unitCube g →
      IsNormalizedOn Set.univ (fun x : Fin n → Fin k ↦ g (φ x)) := by
    intro g; rw [isNormalizedOn_iff, isNormalizedOn_iff]
    rintro ⟨xMin, hxMin, hmin, hg0⟩
    obtain rfl : xMin = 0 := le_antisymm (hmin 0 h0_mem) (h0_min xMin hxMin)
    exact ⟨0, Set.mem_univ _, fun y _ i ↦ Fin.zero_le (y i), by simpa [hφ_zero] using hg0⟩
  have hsub_grid : ∀ g : (Fin n → ℝ) → ℝ, IsSubmodularOn unitCube g →
      IsSubmodularOn Set.univ (fun x : Fin n → Fin k ↦ g (φ x)) := by
    intro g hg; rw [isSubmodularOn_iff] at hg ⊢; intro x _ y _
    simpa only [hφ_sup, hφ_inf] using hg (φ x) (grid_to_unitCube hk x) (φ y)
      (grid_to_unitCube hk y)
  refine ⟨⟨G, H, hGn, hHn, hGs, hHs, hEq⟩, ?_⟩
  refine ⟨fun x ↦ G (φ x), fun x ↦ H (φ x), hnorm_grid G hGn, hnorm_grid H hHn,
    hsub_grid G hGs, hsub_grid H hHs, fun x _ ↦ ?_⟩
  exact hEq (φ x) (grid_to_unitCube hk x)

/-- Every discretized `F'` in `isDSOn_lqnorm_discretization` decomposes as an (unnormalized)
difference of two submodular functions on `Fin n → Fin k` (`k ≥ 3`). -/
theorem lqnormDiscretization_submodular_diff {n k : ℕ} (hk : 3 ≤ k) (q B : ℝ)
    {ℓ' : (Fin n → ℝ) → ℝ}
    (hℓ_ds : IsDSOn (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) (fun x ↦ ℓ' x - ℓ' 0)) :
    let F : (Fin n → ℝ) → ℝ := fun x ↦ ℓ' x + lqNormPow q (fun i ↦ B * (2 * x i - 1))
    let F' : (Fin n → Fin k) → ℝ := fun x ↦ F (fun i ↦ (x i : ℝ) / ((k : ℝ) - 1))
    ∃ G' H' : (Fin n → Fin k) → ℝ,
      IsSubmodularOn Set.univ G' ∧ IsSubmodularOn Set.univ H' ∧ ∀ x, F' x = G' x - H' x := by
  intro F F'
  obtain ⟨G, H, _, _, hGs, hHs, hEq⟩ := (isDSOn_lqnorm_discretization hk q B hℓ_ds).2
  refine ⟨fun x ↦ G x + F 0, H, hGs.add_const (F 0), hHs, fun x ↦ ?_⟩
  have hx := hEq x (Set.mem_univ x)
  linarith

/-- **Non-Lipschitz `ℓ_q` discretization (`prop:lqnormDiscretization`, `0 < q < 1`)**:
on `[0, 1]^n`, when `ℓ'` is DS (up to additive normalization) and `L`-Lipschitz w.r.t. `‖·‖_∞`,
`F(x) = ℓ'(x) + ‖B(2x - 1)‖_q^q` and its `(2m + 1)`-grid discretization `F'` are normalized DS
(after subtracting `F 0 = F' 0`) and satisfy `min F' - ε / 2 ≤ min F ≤ min F'`. -/
theorem prop_lqnormDiscretization {n : ℕ} [NeZero n] {q B ε L : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hB : 0 < B) (hε : 0 < ε) (hL : 0 ≤ L)
    {ℓ' : (Fin n → ℝ) → ℝ}
    (hℓ_ds : IsDSOn (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) (fun x ↦ ℓ' x - ℓ' 0))
    (hLip : ∀ x ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
      ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1), |ℓ' x - ℓ' y| ≤ L * ‖x - y‖)
    {k : ℕ}
    (hk : k = 2 * max (Nat.ceil (2 * L / ε))
      (Nat.ceil (B * ((8 * (n : ℝ) / ε) ^ (1 / q)))) + 1) :
    let unitCube : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
    let F : (Fin n → ℝ) → ℝ := fun x ↦ ℓ' x + lqNormPow q (fun i ↦ B * (2 * x i - 1))
    let F' : (Fin n → Fin k) → ℝ := fun x ↦ F (fun i ↦ (x i : ℝ) / ((k : ℝ) - 1))
    3 ≤ k ∧
    IsDSOn unitCube (fun x ↦ F x - F 0) ∧
    IsDSOn Set.univ (fun x ↦ F' x - F 0) ∧
    ∀ hne : (Finset.univ : Finset (Fin n → Fin k)).Nonempty,
      let minF' : ℝ := Finset.univ.inf' hne F'
      (minF' - ε / 2 ≤ sInf (F '' unitCube) ∧ sInf (F '' unitCube) ≤ minF') ∧
      ∀ xStar : Fin n → Fin k, (∀ x : Fin n → Fin k, F' xStar ≤ F' x) →
        (fun i ↦ (xStar i : ℝ) / ((k : ℝ) - 1)) ∈ unitCube ∧
        F (fun i ↦ (xStar i : ℝ) / ((k : ℝ) - 1)) ≤ sInf (F '' unitCube) + ε / 2 := by
  intro unitCube F F'
  let m : ℕ := max (Nat.ceil (2 * L / ε)) (Nat.ceil (B * ((8 * (n : ℝ) / ε) ^ (1 / q))))
  have hm_eq : k = 2 * m + 1 := hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hBpow_pos : 0 < B * ((8 * (n : ℝ) / ε) ^ (1 / q)) :=
    mul_pos hB (Real.rpow_pos_of_pos (by positivity) _)
  have hm_pos_nat : 1 ≤ m := le_trans (Nat.ceil_pos.2 hBpow_pos) (le_max_right _ _)
  have hk3 : 3 ≤ k := by omega
  obtain ⟨hF_ds, hF'_ds⟩ := isDSOn_lqnorm_discretization hk3 q B hℓ_ds
  refine ⟨hk3, hF_ds, hF'_ds, fun hne ↦ discretization_sInf_and_minimizer hk3 (fun x hx ↦ ?_) hne⟩
  let x' : Fin n → Fin k := fun i ↦ (gridSnap m (x i)).cast hm_eq.symm
  let φx' : Fin n → ℝ := fun i ↦ (x' i : ℝ) / ((k : ℝ) - 1)
  refine ⟨x', ?_⟩
  obtain ⟨hcoord, hnorm⟩ := gridSnap_norm_le hm_pos_nat hm_eq hx
  have hφ_eq (i : Fin n) :
      φx' i = ((gridSnap m (x i) : ℕ) : ℝ) / (((2 * m + 1 : ℕ) : ℝ) - 1) := by
    simp only [φx', x', Fin.val_cast, hm_eq]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos_nat
  have hL_term : |ℓ' x - ℓ' φx'| ≤ ε / 4 := by
    calc |ℓ' x - ℓ' φx'| ≤ L * ‖x - φx'‖ := hLip x hx φx' (grid_to_unitCube hk3 x')
      _ ≤ L * (1 / (2 * (m : ℝ))) := mul_le_mul_of_nonneg_left hnorm hL
      _ = L / (2 * (m : ℝ)) := by ring
      _ ≤ ε / 4 := by
        have hmL : 2 * L ≤ (m : ℝ) * ε := (div_le_iff₀ hε).1
          ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_left _ _)))
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hq_ne : q ≠ 0 := hq0.ne'
  have hBm_pow : (B / (m : ℝ)) ^ q ≤ ε / (8 * (n : ℝ)) := by
    have hmB : B * ((8 * (n : ℝ) / ε) ^ (1 / q)) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
    have hbase_pos : 0 < (8 * (n : ℝ) / ε) ^ (1 / q) := Real.rpow_pos_of_pos (by positivity) _
    have hBm_le : B / (m : ℝ) ≤ ((8 * (n : ℝ) / ε) ^ (1 / q))⁻¹ := by
      rw [div_le_iff₀ hm_pos, inv_mul_eq_div, le_div_iff₀ hbase_pos]; exact hmB
    calc (B / (m : ℝ)) ^ q ≤ (((8 * (n : ℝ) / ε) ^ (1 / q))⁻¹) ^ q :=
          Real.rpow_le_rpow (by positivity) hBm_le hq0.le
      _ = (((8 * (n : ℝ) / ε) ^ (1 / q)) ^ q)⁻¹ := Real.inv_rpow hbase_pos.le q
      _ = (8 * (n : ℝ) / ε)⁻¹ := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq_ne, Real.rpow_one]
      _ = ε / (8 * (n : ℝ)) := inv_div _ _
  have hq_term (i : Fin n) :
      |(|B * (2 * x i - 1)| ^ q - |B * (2 * φx' i - 1)| ^ q)| ≤ ε / (4 * (n : ℝ)) := by
    have hxi := hx i (Set.mem_univ i)
    have hdiff : |B * (2 * x i - 1) - B * (2 * φx' i - 1)| ≤ B / (m : ℝ) := by
      rw [show B * (2 * x i - 1) - B * (2 * φx' i - 1) = 2 * B * (x i - φx' i) by ring,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * B)]
      calc 2 * B * |x i - φx' i| ≤ 2 * B * (1 / (2 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left (hcoord i) (by positivity)
        _ = B / (m : ℝ) := by field_simp [hm_pos.ne']
    have hstep (h1 : B * (2 * x i - 1) ≠ 0) (h2 : B * (2 * φx' i - 1) ≠ 0)
        (hsgn : 0 < (B * (2 * φx' i - 1)) * (B * (2 * x i - 1)))
        (hbd : B / (m : ℝ) ≤ |B * (2 * φx' i - 1)|) :
        |(|B * (2 * x i - 1)| ^ q - |B * (2 * φx' i - 1)| ^ q)| ≤ ε / (4 * (n : ℝ)) := by
      have hlip := lem_lqnormLipschitz hq0 hq1 h2 h1 hsgn
      have hpow_le : (max |B * (2 * x i - 1)| |B * (2 * φx' i - 1)|) ^ (q - 1) ≤
          (B / (m : ℝ)) ^ (q - 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (le_max_of_le_right hbd) (by linarith)
      calc |(|B * (2 * x i - 1)| ^ q - |B * (2 * φx' i - 1)| ^ q)|
          ≤ 2 * (max |B * (2 * x i - 1)| |B * (2 * φx' i - 1)|) ^ (q - 1) *
              |B * (2 * x i - 1) - B * (2 * φx' i - 1)| := hlip
        _ ≤ 2 * (B / (m : ℝ)) ^ (q - 1) * (B / (m : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hdiff
                (abs_nonneg _) (by positivity)
        _ = 2 * (B / (m : ℝ)) ^ q := by
              rw [mul_assoc, ← Real.rpow_add_one (by positivity : B / (m : ℝ) ≠ 0),
                sub_add_cancel]
        _ ≤ 2 * (ε / (8 * (n : ℝ))) := mul_le_mul_of_nonneg_left hBm_pow (by norm_num)
        _ = ε / (4 * (n : ℝ)) := by ring
    rcases lt_trichotomy (x i) (1 / 2) with hlt | heq | hgt
    · have hlt2 := (gridSnap_lt_half hm_pos_nat hxi.1 hlt).1; rw [← hφ_eq i] at hlt2
      have h1 : B * (2 * x i - 1) < 0 := mul_neg_of_pos_of_neg hB (by linarith)
      have h2 : B * (2 * φx' i - 1) ≤ -B / (m : ℝ) := by
        have : 2 * φx' i - 1 ≤ -(1 / (m : ℝ)) := by
          have : 2 * (1 / (2 * (m : ℝ))) = 1 / (m : ℝ) := by field_simp [hm_pos.ne']
          linarith
        calc B * (2 * φx' i - 1) ≤ B * (-(1 / (m : ℝ))) := mul_le_mul_of_nonneg_left this hB.le
          _ = -B / (m : ℝ) := by ring
      have h2neg : B * (2 * φx' i - 1) < 0 :=
        lt_of_le_of_lt h2 (div_neg_of_neg_of_pos (neg_lt_zero.2 hB) hm_pos)
      refine hstep h1.ne h2neg.ne (mul_pos_of_neg_of_neg h2neg h1) ?_
      rw [abs_of_neg h2neg]; linarith [show -(-B / (m : ℝ)) = B / (m : ℝ) by ring]
    · rw [hφ_eq i, heq, gridSnap_half hm_pos_nat, sub_self, abs_zero]; positivity
    · have hgt2 := (gridSnap_gt_half hm_pos_nat hxi.2 hgt).1; rw [← hφ_eq i] at hgt2
      have h1 : 0 < B * (2 * x i - 1) := mul_pos hB (by linarith)
      have h2 : B / (m : ℝ) ≤ B * (2 * φx' i - 1) := by
        have : 1 / (m : ℝ) ≤ 2 * φx' i - 1 := by
          have : 2 * (1 / (2 * (m : ℝ))) = 1 / (m : ℝ) := by field_simp [hm_pos.ne']
          linarith
        calc B / (m : ℝ) = B * (1 / (m : ℝ)) := by ring
          _ ≤ B * (2 * φx' i - 1) := mul_le_mul_of_nonneg_left this hB.le
      have h2pos : 0 < B * (2 * φx' i - 1) := lt_of_lt_of_le (by positivity) h2
      exact hstep h1.ne' h2pos.ne' (mul_pos h2pos h1) (le_trans h2 (le_abs_self _))
  have hsum_term :
      |lqNormPow q (fun i ↦ B * (2 * x i - 1)) - lqNormPow q (fun i ↦ B * (2 * φx' i - 1))| ≤
        ε / 4 := by
    rw [lqNormPow_of_ne_zero hq_ne, lqNormPow_of_ne_zero hq_ne, ← Finset.sum_sub_distrib]
    calc |∑ i : Fin n, (|B * (2 * x i - 1)| ^ q - |B * (2 * φx' i - 1)| ^ q)|
        ≤ ∑ i : Fin n, |(|B * (2 * x i - 1)| ^ q - |B * (2 * φx' i - 1)| ^ q)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ε / (4 * (n : ℝ)) := Finset.sum_le_sum fun i _ ↦ hq_term i
      _ = ε / 4 := by simp; field_simp [hn_pos.ne']
  dsimp only [F]
  rw [show (ℓ' x + lqNormPow q fun i ↦ B * (2 * x i - 1)) -
      (ℓ' φx' + lqNormPow q fun i ↦ B * (2 * φx' i - 1)) = (ℓ' x - ℓ' φx') +
      (lqNormPow q (fun i ↦ B * (2 * x i - 1)) - lqNormPow q (fun i ↦ B * (2 * φx' i - 1)))
      by ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- **Non-Lipschitz `ℓ_0` discretization (`prop:lqnormDiscretization`, `q = 0` case)**:
for all `0 ≤ L`, taking `k = max 3 (2 * ⌈L / ε⌉ + 1)` preserves the support of `B * (2x - 1)` on
the grid snap, preserves DS representability of `F` and `F'` (normalized by `- F 0`), and incurs
minimum error at most `ε / 2` (extending `2 * ⌈L / ε⌉ + 1` to `L = 0`). -/
theorem prop_lqnormDiscretization_zero {n : ℕ} {B ε L : ℝ}
    (hε : 0 < ε) (hL : 0 ≤ L) {ℓ' : (Fin n → ℝ) → ℝ}
    (hℓ_ds : IsDSOn (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) (fun x ↦ ℓ' x - ℓ' 0))
    (hLip : ∀ x ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
      ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1), |ℓ' x - ℓ' y| ≤ L * ‖x - y‖)
    {k : ℕ} (hk : k = max 3 (2 * Nat.ceil (L / ε) + 1)) :
    let unitCube : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
    let F : (Fin n → ℝ) → ℝ := fun x ↦ ℓ' x + lqNormPow 0 (fun i ↦ B * (2 * x i - 1))
    let F' : (Fin n → Fin k) → ℝ := fun x ↦ F (fun i ↦ (x i : ℝ) / ((k : ℝ) - 1))
    3 ≤ k ∧
    IsDSOn unitCube (fun x ↦ F x - F 0) ∧
    IsDSOn Set.univ (fun x ↦ F' x - F 0) ∧
    ∀ hne : (Finset.univ : Finset (Fin n → Fin k)).Nonempty,
      let minF' : ℝ := Finset.univ.inf' hne F'
      (minF' - ε / 2 ≤ sInf (F '' unitCube) ∧ sInf (F '' unitCube) ≤ minF') ∧
      ∀ xStar : Fin n → Fin k, (∀ x : Fin n → Fin k, F' xStar ≤ F' x) →
        (fun i ↦ (xStar i : ℝ) / ((k : ℝ) - 1)) ∈ unitCube ∧
        F (fun i ↦ (xStar i : ℝ) / ((k : ℝ) - 1)) ≤ sInf (F '' unitCube) + ε / 2 := by
  intro unitCube F F'
  let m : ℕ := max 1 (Nat.ceil (L / ε))
  have hm_eq : k = 2 * m + 1 := by simp only [m, hk]; omega
  have hm_pos_nat : 1 ≤ m := le_max_left _ _
  have hk3 : 3 ≤ k := by omega
  obtain ⟨hF_ds, hF'_ds⟩ := isDSOn_lqnorm_discretization hk3 0 B hℓ_ds
  refine ⟨hk3, hF_ds, hF'_ds, fun hne ↦ discretization_sInf_and_minimizer hk3 (fun x hx ↦ ?_) hne⟩
  let x' : Fin n → Fin k := fun i ↦ (gridSnap m (x i)).cast hm_eq.symm
  let φx' : Fin n → ℝ := fun i ↦ (x' i : ℝ) / ((k : ℝ) - 1)
  refine ⟨x', ?_⟩
  obtain ⟨_, hnorm⟩ := gridSnap_norm_le hm_pos_nat hm_eq hx
  have hφ_eq (i : Fin n) :
      φx' i = ((gridSnap m (x i) : ℕ) : ℝ) / (((2 * m + 1 : ℕ) : ℝ) - 1) := by
    simp only [φx', x', Fin.val_cast, hm_eq]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos_nat
  have hL_term : |ℓ' x - ℓ' φx'| ≤ ε / 2 := by
    calc |ℓ' x - ℓ' φx'| ≤ L * ‖x - φx'‖ := hLip x hx φx' (grid_to_unitCube hk3 x')
      _ ≤ L * (1 / (2 * (m : ℝ))) := mul_le_mul_of_nonneg_left hnorm hL
      _ = L / (2 * (m : ℝ)) := by ring
      _ ≤ ε / 2 := by
        have hmL : L ≤ (m : ℝ) * ε :=
          (div_le_iff₀ hε).1 ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _)))
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hl0_eq :
      lqNormPow 0 (fun i ↦ B * (2 * x i - 1)) = lqNormPow 0 (fun i ↦ B * (2 * φx' i - 1)) := by
    classical simp only [lqNormPow_zero]; congr 1; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, mul_eq_zero, not_or]
    have hxi := hx i (Set.mem_univ i)
    refine and_congr_right fun _ ↦ ?_
    rcases lt_trichotomy (x i) (1 / 2) with hlt | heq | hgt
    · have hlt2 := (gridSnap_lt_half hm_pos_nat hxi.1 hlt).1; rw [← hφ_eq i] at hlt2
      have hφ_lt : φx' i < 1 / 2 :=
        lt_of_le_of_lt hlt2 (by linarith [show 0 < 1 / (2 * (m : ℝ)) by positivity])
      constructor <;> intro _ <;> linarith
    · have hφ_eq' : φx' i = 1 / 2 := by rw [hφ_eq i, heq, gridSnap_half hm_pos_nat]
      simp [heq, hφ_eq']
    · have hgt2 := (gridSnap_gt_half hm_pos_nat hxi.2 hgt).1; rw [← hφ_eq i] at hgt2
      have hφ_gt : 1 / 2 < φx' i :=
        lt_of_lt_of_le (by linarith [show 0 < 1 / (2 * (m : ℝ)) by positivity]) hgt2
      constructor <;> intro _ <;> linarith
  dsimp only [F]
  rw [hl0_eq, show (ℓ' x + lqNormPow 0 fun i ↦ B * (2 * φx' i - 1)) -
      (ℓ' φx' + lqNormPow 0 fun i ↦ B * (2 * φx' i - 1)) = ℓ' x - ℓ' φx' by ring]
  exact hL_term

/-- For `0 < ε` and `0 < L`, the `ℓ_0` grid size `max 3 (2 * ⌈L / ε⌉ + 1)` coincides with the
paper's formula `2 * ⌈L / ε⌉ + 1`. -/
theorem prop_lqnormDiscretization_zero_k_eq_of_pos {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) :
    max 3 (2 * Nat.ceil (L / ε) + 1) = 2 * Nat.ceil (L / ε) + 1 := by
  have hm : 1 ≤ Nat.ceil (L / ε) := Nat.ceil_pos.2 (div_pos hL hε)
  omega

/-- **Positive-`L` specialization of `prop_lqnormDiscretization_zero`**: when `0 < L`,
`max 3 (2 * ⌈L / ε⌉ + 1) = 2 * ⌈L / ε⌉ + 1`, matching `prop:lqnormDiscretization` for `q = 0`. -/
theorem prop_lqnormDiscretization_zero_of_pos {n : ℕ} {B ε L : ℝ}
    (hε : 0 < ε) (hL : 0 < L) {ℓ' : (Fin n → ℝ) → ℝ}
    (hℓ_ds : IsDSOn (unitCube n) (fun x ↦ ℓ' x - ℓ' 0))
    (hLip : ∀ x ∈ unitCube n, ∀ y ∈ unitCube n, |ℓ' x - ℓ' y| ≤ L * ‖x - y‖)
    {k : ℕ} (hk : k = 2 * Nat.ceil (L / ε) + 1) :
    let F : (Fin n → ℝ) → ℝ := fun x ↦ ℓ' x + lqNormPow 0 (fun i ↦ B * (2 * x i - 1))
    3 ≤ k ∧ IsDSOn (unitCube n) (fun x ↦ F x - F 0) ∧
    IsDSOn Set.univ (fun x : Fin n → Fin k ↦ F (fun i ↦ (x i : ℝ) / ((k : ℝ) - 1)) - F 0) ∧
    ∀ hne : (Finset.univ : Finset (Fin n → Fin k)).Nonempty,
      let minF' := Finset.univ.inf' hne fun x ↦ F (fun i ↦ (x i : ℝ) / ((k : ℝ) - 1))
      (minF' - ε / 2 ≤ sInf (F '' unitCube n) ∧ sInf (F '' unitCube n) ≤ minF') ∧
      ∀ xStar : Fin n → Fin k,
        (∀ x : Fin n → Fin k, F (fun i ↦ (xStar i : ℝ) / ((k : ℝ) - 1)) ≤
          F (fun i ↦ (x i : ℝ) / ((k : ℝ) - 1))) →
        (fun i ↦ (xStar i : ℝ) / ((k : ℝ) - 1)) ∈ unitCube n ∧
        F (fun i ↦ (xStar i : ℝ) / ((k : ℝ) - 1)) ≤ sInf (F '' unitCube n) + ε / 2 := by
  have huniv : unitCube n = Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := rfl
  rw [huniv] at hℓ_ds hLip ⊢
  exact prop_lqnormDiscretization_zero hε hL.le hℓ_ds hLip
    (hk.trans (prop_lqnormDiscretization_zero_k_eq_of_pos hε hL).symm)

/-- Witness showing why `prop_lqnormDiscretization` / `prop_lqnormDiscretization_zero` normalize
`F'` by `- F 0` (`= - F' 0`): for `n = 1`, `B = 1`, `ℓ' = 0`, and `q ∈ {0, 1/2}`, unshifted `F'`
satisfies `F' 0 = 1 ≠ 0`, so `¬ IsDSOn Set.univ F'`. -/
theorem not_isDSOn_unshifted_lqnormDiscretization {k : ℕ} [NeZero k] (q : ℝ)
    (hq : q = 1 / 2 ∨ q = 0) :
    let F : (Fin 1 → ℝ) → ℝ := fun x ↦ (0 : (Fin 1 → ℝ) → ℝ) x +
      lqNormPow q (fun i ↦ 1 * (2 * x i - 1))
    let F' : (Fin 1 → Fin k) → ℝ := fun x ↦ F (fun i ↦ (x i : ℝ) / ((k : ℝ) - 1))
    ¬ IsDSOn Set.univ F' := by
  intro F F' hds
  obtain ⟨xMin, _, hmin, hF0⟩ := hds.isNormalizedOn
  obtain rfl : xMin = 0 := le_antisymm (hmin 0 (Set.mem_univ _)) fun i ↦ Fin.zero_le (xMin i)
  have hval : F' 0 = 1 := by
    dsimp only [F', F]; rw [Pi.zero_apply, zero_add]
    rcases hq with rfl | rfl
    · rw [lqNormPow_of_ne_zero (by norm_num)]; simp [Real.one_rpow]
    · classical rw [lqNormPow_zero]; simp
  linarith

end NonLipDiscretization

end Papers.arxiv_2506_07952
